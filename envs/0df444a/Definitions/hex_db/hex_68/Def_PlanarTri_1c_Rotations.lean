-- Prove2me | Definitions.hex_db.hex_68.Def_PlanarTri_1c_Rotations
-- name    : PlanarTri_1c_Rotations
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:53:22.582846+00:00
-- url     : https://prove2.me/theorems/db68c80d-8e81-4232-b18a-7150065929ad
-- title:
--   Angles, sectors and rotation systems for polygonal plane drawings in $\mathbb C$
-- statement:
--   Library module (part 1 of 3) (This is the variant with targeted Mathlib imports; it supersedes the earlier upload with the same title, whose import closure was too large for the platform's import parser.) supporting the theorem that a maximal planar drawing carries a triangular map (`WilliamsonShmoys.TriangularMap`).
--
--   It provides:
--
--   1. counterclockwise angles $\operatorname{ccw}(a,c)\in(0,2\pi]$ between nonzero complex directions, open sectors $\mathrm{Sec}(x,a,\gamma,R)$ and thin strips beside segments, with the connectivity and intersection facts used to link them;
--   2. the counterclockwise successor among finitely many directions with distinct arguments, which is a single cyclic permutation;
--   3. the structure `WSPlanar.PDraw H`: a drawing of a finite simple graph $H$ in $\mathbb C$ whose edges are simple polygonal chains, distinct edges meeting only at common end vertices; its point set $K$, the rotation $\sigma_u$ at each vertex (counterclockwise order of initial edge directions), the face permutation $\varphi(u\to v)=(v\to\sigma_v^{-1}u)$ and corner points;
--   4. local structure at a vertex (near $u$ the drawing is the union of the initial segments of its edges), and corner sectors missing $K$;
--   5. a purely combinatorial lemma: a rotation system on a connected graph with at least $3$ vertices whose face walks only visit pairwise adjacent vertices and never have four consecutive distinct vertices with both diagonals present is a `TriangularMap`.
--
--   **Formalization Note.** Sorry-free definitions and lemmas, namespace `WSPlanar`.
-- source:
--   Standard argument that a maximal plane graph is a triangulation; see R. Diestel, Graph Theory (5th ed., Springer 2017), Section 4.2 (Proposition 4.2.8: every maximal plane graph with at least three vertices is a triangulation); polygonal Jordan curve and plane-graph facts from the Schoenflies_* platform library.

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_6f.hex_5c.Def_WilliamsonShmoys_TriangularMap

-- ===== from Solutions/PL/Ang.lean =====
section
/-! # Angles, sectors and strips in the complex plane -/

set_option autoImplicit false

open Complex Set Real

namespace WSPlanar

noncomputable section

/-- The counterclockwise angle from direction `a` to direction `c`, in `(0, 2π]`. -/
def ccw (a c : ℂ) : ℝ := toIocMod Real.two_pi_pos 0 (arg c - arg a)

theorem ccw_mem (a c : ℂ) : ccw a c ∈ Ioc 0 (2 * π) := by
  have := toIocMod_mem_Ioc Real.two_pi_pos 0 (arg c - arg a)
  unfold ccw; simpa using this

theorem ccw_pos (a c : ℂ) : 0 < ccw a c := (ccw_mem a c).1
theorem ccw_le (a c : ℂ) : ccw a c ≤ 2 * π := (ccw_mem a c).2

theorem ccw_eq_of_angle {a c : ℂ} {θ : ℝ} (hθ : θ ∈ Ioc 0 (2 * π))
    (h : ((arg c - arg a : ℝ) : Real.Angle) = θ) : ccw a c = θ := by
  unfold ccw
  rw [toIocMod_eq_iff]
  refine ⟨by simpa using hθ, ?_⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨k, by rw [zsmul_eq_mul]; linarith⟩

theorem ccw_self (a : ℂ) : ccw a a = 2 * π :=
  ccw_eq_of_angle ⟨by positivity, le_rfl⟩ (by simp)

/-- The unit vector at angle `θ` counterclockwise from `a`. -/
def ray (a : ℂ) (θ : ℝ) : ℂ := exp (↑(arg a + θ) * I)

theorem norm_ray (a : ℂ) (θ : ℝ) : ‖ray a θ‖ = 1 := by
  unfold ray; rw [norm_exp_ofReal_mul_I]

theorem ray_ne_zero (a : ℂ) (θ : ℝ) : ray a θ ≠ 0 := by
  unfold ray; exact exp_ne_zero _

theorem arg_ray_angle (a : ℂ) (θ : ℝ) : (arg (ray a θ) : Real.Angle) = ↑(arg a + θ) := by
  unfold ray
  rw [arg_exp_mul_I, Real.Angle.coe_toIocMod]

theorem continuous_ray (a : ℂ) : Continuous (ray a) := by
  unfold ray; fun_prop

/-- The open sector at `x`, of radius `R`, swept counterclockwise from `a` through angle `γ`. -/
def Sec (x a : ℂ) (γ R : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => x + (p.1 : ℂ) * ray a p.2) '' (Ioo 0 R ×ˢ Ioo 0 γ)

theorem isConnected_Sec (x a : ℂ) {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    IsConnected (Sec x a γ R) := by
  apply IsConnected.image
  · exact (isConnected_Ioo hR).prod (isConnected_Ioo hγ)
  · apply Continuous.continuousOn
    have := continuous_ray a
    fun_prop

theorem arg_angle_of_eq_mul_ray {c a : ℂ} {r θ : ℝ} (hc : c ≠ 0) (hr : 0 < r)
    (h : c = (r : ℂ) * ray a θ) : ((arg c - arg a : ℝ) : Real.Angle) = θ := by
  have h1 : (arg c : Real.Angle) = arg (ray a θ) := by
    rw [h, arg_real_mul _ hr]
  rw [Real.Angle.coe_sub, h1, arg_ray_angle, Real.Angle.coe_add]
  abel

/-- A point `x + c` lies in the sector exactly when its angle from `a` is inside the sweep. -/
theorem mem_Sec_iff {x a c : ℂ} {γ R : ℝ} (hc : c ≠ 0) (hγ : γ ≤ 2 * π) :
    x + c ∈ Sec x a γ R ↔ ccw a c < γ ∧ ‖c‖ < R := by
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hrR⟩, ⟨hθ0, hθγ⟩⟩, hxc⟩
    simp only at hxc
    have hc' : c = (r : ℂ) * ray a θ := by linear_combination -hxc
    have hn : ‖c‖ = r := by
      rw [hc', norm_mul, norm_ray, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    refine ⟨?_, by rw [hn]; exact hrR⟩
    rw [ccw_eq_of_angle ⟨hθ0, by linarith⟩ (arg_angle_of_eq_mul_ray hc hr0 hc')]
    exact hθγ
  · rintro ⟨hθ, hn⟩
    refine ⟨⟨‖c‖, ccw a c⟩, ⟨⟨norm_pos_iff.2 hc, hn⟩, ⟨ccw_pos a c, hθ⟩⟩, ?_⟩
    simp only
    congr 1
    have key : exp (↑(arg a + ccw a c) * I) = exp (↑(arg c) * I) := by
      have h1 := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (arg c - arg a)
      set n := toIocDiv Real.two_pi_pos 0 (arg c - arg a)
      have h2 : arg a + ccw a c = arg c + (-n : ℤ) * (2 * π) := by
        unfold ccw; rw [zsmul_eq_mul] at h1; push_cast; linarith
      rw [h2]; push_cast
      rw [show (↑(arg c) + -(n : ℂ) * (2 * ↑π)) * I = ↑(arg c) * I + ((-n : ℤ) : ℂ) * (2 * ↑π * I) by
        push_cast; ring, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    unfold ray
    rw [key, norm_mul_exp_arg_mul_I]

/-- The thin strip on the left of the segment from `q` to `q + a`. -/
def Strip (q a : ℂ) (t1 t2 ε : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => q + ((p.1 : ℂ) + (p.2 : ℂ) * I) * a) '' (Ioo t1 t2 ×ˢ Ioo 0 ε)

theorem isConnected_Strip (q a : ℂ) {t1 t2 ε : ℝ} (ht : t1 < t2) (hε : 0 < ε) :
    IsConnected (Strip q a t1 t2 ε) := by
  apply IsConnected.image
  · exact (isConnected_Ioo ht).prod (isConnected_Ioo hε)
  · apply Continuous.continuousOn; fun_prop

theorem arg_small_eventually {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in nhds (0 : ℝ), |arg ((t : ℂ) + (s : ℂ) * I)| < δ := by
  have hc : ContinuousAt (fun s : ℝ => arg ((t : ℂ) + (s : ℂ) * I)) 0 := by
    apply ContinuousAt.comp (g := arg)
    · apply continuousAt_arg
      simp [slitPlane, ht]
    · fun_prop
  have h0 : arg ((t : ℂ) + ((0 : ℝ) : ℂ) * I) = 0 := by
    simp [arg_ofReal_of_nonneg ht.le]
  rw [ContinuousAt, h0] at hc
  filter_upwards [hc (Metric.ball_mem_nhds 0 hδ)] with s hs
  simpa [Real.dist_eq] using hs

theorem arg_pos_of {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : 0 < arg ((t : ℂ) + (s : ℂ) * I) := by
  have h1 : 0 ≤ arg ((t : ℂ) + (s : ℂ) * I) := arg_nonneg_iff.2 (by simp [hs.le])
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    have := (arg_eq_zero_iff.1 h.symm).2
    simp at this; linarith

theorem arg_neg_of {t s : ℝ} (hs : 0 < s) : arg ((t : ℂ) - (s : ℂ) * I) < 0 :=
  arg_neg_iff.2 (by simp [hs])

/-- The start of the strip enters the sector that starts along the segment. -/
theorem strip_meets_Sec_start {q a : ℂ} {t1 t2 ε γ R : ℝ} (ha : a ≠ 0) (ht1 : 0 ≤ t1)
    (ht : t1 < t2) (hε : 0 < ε) (hγ : 0 < γ) (hγ2 : γ ≤ 2 * π) (hR : t1 * ‖a‖ < R) :
    (Strip q a t1 t2 ε ∩ Sec q a γ R).Nonempty := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  -- pick t slightly above t1
  obtain ⟨t, htt1, htt2, htR⟩ : ∃ t, t1 < t ∧ t < t2 ∧ t * ‖a‖ < R := by
    obtain ⟨t, h1, h2⟩ := exists_between (lt_min ht ((lt_div_iff₀ hna).2 hR))
    exact ⟨t, h1, lt_of_lt_of_le h2 (min_le_left _ _),
      (lt_div_iff₀ hna).1 (lt_of_lt_of_le h2 (min_le_right _ _))⟩
  have htpos : 0 < t := lt_of_le_of_lt ht1 htt1
  have hev1 := arg_small_eventually htpos (lt_min hγ (by positivity : (0:ℝ) < π / 2))
  have hcont : ContinuousAt (fun s : ℝ => ‖((t : ℂ) + (s : ℂ) * I) * a‖) 0 := by fun_prop
  have hev2 : ∀ᶠ s : ℝ in nhds (0 : ℝ), ‖((t : ℂ) + (s : ℂ) * I) * a‖ < R := by
    apply hcont.eventually (gt_mem_nhds _)
    simp only [ofReal_zero, zero_mul, add_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg htpos.le]
    exact htR
  have hev3 : ∀ᶠ s : ℝ in nhds (0 : ℝ), s < ε := gt_mem_nhds hε
  obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, hs0⟩ :=
    ((hev1.and hev2).and hev3).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
      |>.exists (f := nhdsWithin (0:ℝ) (Ioi 0))
  have hs0' : 0 < s := hs0
  have hne : ((t : ℂ) + (s : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  refine ⟨q + ((t : ℂ) + (s : ℂ) * I) * a, ⟨⟨t, s⟩, ⟨⟨htt1, htt2⟩, ⟨hs0', h3⟩⟩, rfl⟩, ?_⟩
  rw [mem_Sec_iff (mul_ne_zero hne ha) hγ2]
  refine ⟨?_, h2⟩
  have hpos := arg_pos_of htpos hs0'
  have hlt : arg ((t : ℂ) + (s : ℂ) * I) < min γ (π / 2) := lt_of_abs_lt h1
  rw [ccw_eq_of_angle (θ := arg ((t : ℂ) + (s : ℂ) * I)) ⟨hpos, by
      linarith [min_le_right γ (π / 2), Real.pi_pos]⟩]
  · exact lt_of_lt_of_le hlt (min_le_left _ _)
  · rw [Real.Angle.coe_sub, arg_mul_coe_angle hne ha]; abel

/-- The end of the strip enters the sector at `q + a` that ends along the segment's reverse. -/
theorem strip_meets_Sec_end {q a b : ℂ} {t1 t2 ε R : ℝ} (ha : a ≠ 0) (ht2 : t2 ≤ 1)
    (ht : t1 < t2) (hε : 0 < ε) (hR : (1 - t2) * ‖a‖ < R) :
    (Strip q a t1 t2 ε ∩ Sec (q + a) b (ccw b (-a)) R).Nonempty := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  set γ := ccw b (-a)
  have hγ : 0 < γ := ccw_pos _ _
  obtain ⟨t, htt1, htt2, htR⟩ : ∃ t, t1 < t ∧ t < t2 ∧ (1 - t) * ‖a‖ < R := by
    have hR' : 1 - t2 < R / ‖a‖ := (lt_div_iff₀ hna).2 hR
    have hm : max t1 (1 - R / ‖a‖) < t2 := max_lt ht (by linarith)
    refine ⟨(max t1 (1 - R / ‖a‖) + t2) / 2, ?_, ?_, ?_⟩
    · linarith [le_max_left t1 (1 - R / ‖a‖)]
    · linarith
    · have h3 : 1 - (max t1 (1 - R / ‖a‖) + t2) / 2 < R / ‖a‖ := by
        linarith [le_max_right t1 (1 - R / ‖a‖)]
      exact (lt_div_iff₀ hna).1 h3
  have hu : 0 < 1 - t := by linarith
  have hev1 := arg_small_eventually hu (lt_min hγ (by positivity : (0:ℝ) < π / 2))
  have hcont : ContinuousAt (fun s : ℝ => ‖((1 - t : ℝ) : ℂ) - (s : ℂ) * I‖ * ‖a‖) 0 := by fun_prop
  have hev2 : ∀ᶠ s : ℝ in nhds (0 : ℝ), ‖((1 - t : ℝ) : ℂ) - (s : ℂ) * I‖ * ‖a‖ < R := by
    apply hcont.eventually (gt_mem_nhds _)
    simp only [ofReal_zero, zero_mul, sub_zero, Complex.norm_real, Real.norm_of_nonneg hu.le]
    exact htR
  have hev3 : ∀ᶠ s : ℝ in nhds (0 : ℝ), s < ε := gt_mem_nhds hε
  have hev1' : ∀ᶠ s : ℝ in nhds (0 : ℝ), |arg (((1 - t : ℝ) : ℂ) - (s : ℂ) * I)| < min γ (π / 2) := by
    have hneg : Filter.Tendsto (fun s : ℝ => -s) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg.tendsto (0:ℝ))
    filter_upwards [hneg.eventually hev1] with s hs
    simpa [sub_eq_add_neg] using hs
  obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, hs0⟩ :=
    ((hev1'.and hev2).and hev3).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
      |>.exists (f := nhdsWithin (0:ℝ) (Ioi 0))
  have hs0' : 0 < s := hs0
  set w : ℂ := ((1 - t : ℝ) : ℂ) - (s : ℂ) * I
  have hw : w ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [w] at this; linarith
  have hc : ((t : ℂ) + (s : ℂ) * I) * a - a = -a * w := by simp only [w]; push_cast; ring
  refine ⟨q + ((t : ℂ) + (s : ℂ) * I) * a, ⟨⟨t, s⟩, ⟨⟨htt1, htt2⟩, ⟨hs0', h3⟩⟩, rfl⟩, ?_⟩
  have heq : q + ((t : ℂ) + (s : ℂ) * I) * a = (q + a) + (-a * w) := by rw [← hc]; ring
  rw [heq, mem_Sec_iff (mul_ne_zero (neg_ne_zero.2 ha) hw) (ccw_le _ _)]
  refine ⟨?_, by rw [norm_mul, norm_neg, mul_comm]; exact h2⟩
  have hneg := arg_neg_of (t := 1 - t) hs0'
  have hlt : |arg w| < min γ (π / 2) := h1
  have habs : -arg w < γ := by
    have := neg_abs_le (arg w); rw [abs_of_neg hneg] at hlt
    linarith [min_le_left γ (π / 2)]
  rw [ccw_eq_of_angle (θ := γ + arg w) ⟨by linarith, by linarith [ccw_le b (-a)]⟩]
  · linarith
  · have h4 : ((arg (-a) - arg b : ℝ) : Real.Angle) = γ := by
      simp only [γ, ccw]; rw [Real.Angle.coe_toIocMod]
    rw [Real.Angle.coe_sub, arg_mul_coe_angle (neg_ne_zero.2 ha) hw, Real.Angle.coe_add, ← h4,
      Real.Angle.coe_sub]
    abel

end

end WSPlanar
end

-- ===== from Solutions/PL/Loc.lean =====
section
/-! # Local structure of a drawing at a point, and faces -/

set_option autoImplicit false

open Complex Set Real

namespace WSPlanar

noncomputable section

theorem ccw_smul_right (a c : ℂ) {s : ℝ} (hs : 0 < s) : ccw a ((s : ℂ) * c) = ccw a c := by
  unfold ccw; rw [arg_real_mul _ hs]

theorem ccw_smul_left (a c : ℂ) {s : ℝ} (hs : 0 < s) : ccw ((s : ℂ) * a) c = ccw a c := by
  unfold ccw; rw [arg_real_mul _ hs]

theorem ccw_angle (a c : ℂ) : (ccw a c : Real.Angle) = ((arg c - arg a : ℝ) : Real.Angle) := by
  unfold ccw; rw [Real.Angle.coe_toIocMod]

/-- Additivity of counterclockwise angles. -/
theorem ccw_add (a b c : ℂ) (h : ccw a b + ccw b c ≤ 2 * π) : ccw a c = ccw a b + ccw b c := by
  apply ccw_eq_of_angle ⟨by linarith [ccw_pos a b, ccw_pos b c], h⟩
  rw [Real.Angle.coe_add, ccw_angle, ccw_angle, ← Real.Angle.coe_add]; congr 1; ring

theorem ccw_add' (a b c : ℂ) (h : 2 * π < ccw a b + ccw b c) :
    ccw a c = ccw a b + ccw b c - 2 * π := by
  apply ccw_eq_of_angle ⟨by linarith, by linarith [ccw_le a b, ccw_le b c]⟩
  rw [Real.Angle.coe_sub (ccw a b + ccw b c) (2 * π), Real.Angle.coe_two_pi, sub_zero,
    Real.Angle.coe_add, ccw_angle, ccw_angle, ← Real.Angle.coe_add]; congr 1; ring

theorem ccw_eq_two_pi_iff {a c : ℂ} : ccw a c = 2 * π ↔ arg a = arg c := by
  constructor
  · intro h
    have h1 := ccw_angle a c
    rw [h, Real.Angle.coe_two_pi] at h1
    have h2 : ((arg c : ℝ) : Real.Angle) = arg a := by
      rw [← sub_eq_zero, ← Real.Angle.coe_sub, ← h1]
    exact ((arg_coe_angle_eq_iff).1 h2).symm
  · intro h
    exact ccw_eq_of_angle ⟨by positivity, le_rfl⟩ (by rw [h, sub_self]; simp)

theorem ccw_add_swap {a c : ℂ} (h : arg a ≠ arg c) : ccw a c + ccw c a = 2 * π := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := ccw_add a c a hlt.le
    rw [ccw_self] at this
    linarith [ccw_le a c, ccw_le c a, ccw_pos a c, ccw_pos c a,
      (ccw_eq_two_pi_iff (a := a) (c := c)).not.2 h]
  · have := ccw_add' a c a hgt
    rw [ccw_self] at this
    have h1 := ccw_le a c; have h2 := ccw_le c a
    have : ccw a c = 2 * π := by linarith
    exact h (ccw_eq_two_pi_iff.1 this)

/-! ### Local structure -/

/-- Near `x` (within distance `R`), the set `K` consists of `x` and points on rays from `x` in
the directions `Dir`. -/
def LocalAt (K : Set ℂ) (x : ℂ) (Dir : Set ℂ) (R : ℝ) : Prop :=
  ∀ z ∈ K, ‖z - x‖ < R → z = x ∨ ∃ c ∈ Dir, ∃ s : ℝ, 0 < s ∧ z = x + (s : ℂ) * c

/-- A sector sweeping through no direction of `Dir` misses `K`. -/
theorem Sec_disjoint {K : Set ℂ} {x a : ℂ} {Dir : Set ℂ} {γ R : ℝ} (hL : LocalAt K x Dir R)
    (hγ : γ ≤ 2 * π) (hD : ∀ c ∈ Dir, c ≠ 0 ∧ γ ≤ ccw a c) : Disjoint (Sec x a γ R) K := by
  rw [Set.disjoint_left]
  intro z hz hzK
  obtain ⟨⟨r, θ⟩, ⟨⟨hr0, hrR⟩, ⟨hθ0, hθγ⟩⟩, rfl⟩ := hz
  simp only at hzK
  have hnorm : ‖x + (r : ℂ) * ray a θ - x‖ < R := by
    rw [add_sub_cancel_left, norm_mul, norm_ray, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]; exact hrR
  rcases hL _ hzK hnorm with h | ⟨c, hc, s, hs, hzc⟩
  · have : (r : ℂ) * ray a θ = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · simp at h1; linarith
    · exact ray_ne_zero a θ h1
  · obtain ⟨hc0, hcγ⟩ := hD c hc
    have hmem : x + (s : ℂ) * c ∈ Sec x a γ R := by
      rw [← hzc]; exact ⟨⟨r, θ⟩, ⟨⟨hr0, hrR⟩, ⟨hθ0, hθγ⟩⟩, rfl⟩
    rw [mem_Sec_iff (mul_ne_zero (by exact_mod_cast hs.ne') hc0) hγ, ccw_smul_right _ _ hs] at hmem
    linarith [hmem.1]

/-! ### Faces -/

/-- `z` and `w` lie in the same face of `K` (a component of the complement). -/
def SameFace (K : Set ℂ) (z w : ℂ) : Prop :=
  z ∉ K ∧ w ∉ K ∧ connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ w

theorem SameFace.symm {K : Set ℂ} {z w : ℂ} (h : SameFace K z w) : SameFace K w z :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem SameFace.trans {K : Set ℂ} {z w y : ℂ} (h1 : SameFace K z w) (h2 : SameFace K w y) :
    SameFace K z y := ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

theorem sameFace_of_connected {K S : Set ℂ} (hS : IsPreconnected S) (hSK : Disjoint S K)
    {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) : SameFace K z w := by
  have hsub : S ⊆ Kᶜ := fun y hy hyK => Set.disjoint_left.1 hSK hy hyK
  refine ⟨hsub hz, hsub hw, ?_⟩
  have h1 := hS.subset_connectedComponentIn hz hsub
  exact (connectedComponentIn_eq (h1 hw))

/-- Two disjoint-from-`K` connected sets that meet put all their points in one face. -/
theorem sameFace_of_meet {K S T : Set ℂ} (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSK : Disjoint S K) (hTK : Disjoint T K) (hST : (S ∩ T).Nonempty) {z w : ℂ} (hz : z ∈ S)
    (hw : w ∈ T) : SameFace K z w := by
  obtain ⟨y, hyS, hyT⟩ := hST
  exact (sameFace_of_connected hS hSK hz hyS).trans (sameFace_of_connected hT hTK hyT hw)

end

end WSPlanar
end

-- ===== from Solutions/PL/Cyc.lean =====
section
/-! # The counterclockwise successor among finitely many directions -/

set_option autoImplicit false

open Complex Set Real

namespace WSPlanar

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Directions with pairwise distinct arguments. -/
structure Dirs (α : Type) where
  dir : α → ℂ
  ne_zero : ∀ i, dir i ≠ 0
  arg_inj : ∀ i j, arg (dir i) = arg (dir j) → i = j

namespace Dirs

variable (D : Dirs α)

theorem exists_next (i : α) : ∃ j, ∀ k, ccw (D.dir i) (D.dir j) ≤ ccw (D.dir i) (D.dir k) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun k => ccw (D.dir i) (D.dir k))
    ⟨i, Finset.mem_univ _⟩
  exact ⟨j, fun k => hj k (Finset.mem_univ _)⟩

/-- The next direction counterclockwise. -/
def next (i : α) : α := (D.exists_next i).choose

theorem next_min (i k : α) : ccw (D.dir i) (D.dir (D.next i)) ≤ ccw (D.dir i) (D.dir k) :=
  (D.exists_next i).choose_spec k

theorem ccw_lt_of_ne {i k : α} (h : i ≠ k) : ccw (D.dir i) (D.dir k) < 2 * π := by
  refine lt_of_le_of_ne (ccw_le _ _) fun he => h ?_
  exact D.arg_inj _ _ (ccw_eq_two_pi_iff.1 he)

theorem next_eq_self_iff (i : α) : D.next i = i ↔ ∀ k, k = i := by
  constructor
  · intro h k
    by_contra hk
    have h1 := D.next_min i k
    rw [h, ccw_self] at h1
    exact absurd h1 (not_le.2 (D.ccw_lt_of_ne (Ne.symm hk)))
  · intro h; exact h _

theorem next_injective : Function.Injective D.next := by
  intro b1 b2 hb
  by_contra hne
  set c := D.next b1 with hc
  have hc1 : c ≠ b1 := fun h => hne ((D.next_eq_self_iff b1).1 h b2).symm
  have hc2 : c ≠ b2 := fun h => hne ((D.next_eq_self_iff b2).1 (hb ▸ h) b1)
  have h1 : ccw (D.dir b1) (D.dir c) ≤ ccw (D.dir b1) (D.dir b2) := D.next_min b1 b2
  have h2 : ccw (D.dir b2) (D.dir c) ≤ ccw (D.dir b2) (D.dir b1) := by
    rw [hb]; exact D.next_min b2 b1
  have hsw := ccw_add_swap (fun h => hne (D.arg_inj _ _ h))
  have hadd := ccw_add (D.dir b1) (D.dir b2) (D.dir c) (by linarith)
  linarith [ccw_pos (D.dir b2) (D.dir c)]

theorem next_bijective : Function.Bijective D.next :=
  D.next_injective.bijective_of_finite

/-- The successor as a permutation. -/
def perm : Equiv.Perm α := Equiv.ofBijective D.next D.next_bijective

@[simp] theorem perm_apply (i : α) : D.perm i = D.next i := rfl

/-- No direction lies strictly between `i` and its successor. -/
theorem between (i k : α) (hk : k ≠ D.next i) :
    ccw (D.dir i) (D.dir (D.next i)) < ccw (D.dir i) (D.dir k) := by
  refine lt_of_le_of_ne (D.next_min i k) fun h => hk ?_
  -- equal angles from `i` force equal arguments
  have h1 := ccw_angle (D.dir i) (D.dir (D.next i))
  have h2 := ccw_angle (D.dir i) (D.dir k)
  rw [h] at h1
  rw [h1] at h2
  have : ((arg (D.dir k) : ℝ) : Real.Angle) = arg (D.dir (D.next i)) := by
    have := congrArg (· + ((arg (D.dir i) : ℝ) : Real.Angle)) h2
    simpa [Real.Angle.coe_sub] using this.symm
  exact D.arg_inj _ _ ((arg_coe_angle_eq_iff).1 this)

/-- Every direction is reached from every other by iterating the successor. -/
theorem transitive (i j : α) : ∃ k : ℕ, D.next^[k] i = j := by
  classical
  by_contra hno
  push Not at hno
  set O : Finset α := Finset.univ.filter (fun x => ∃ k : ℕ, D.next^[k] i = x)
  have hjO : j ∉ O := by simp [O, hno]
  obtain ⟨m, hmO, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (· ∉ O))
    (fun x => ccw (D.dir i) (D.dir x)) ⟨j, by simp [hjO]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmO hmin
  have hiO : i ∈ O := by simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩
  obtain ⟨p, hp⟩ := D.next_bijective.2 m
  have hpO : p ∈ O := by
    by_contra hpO
    have hmi : m ≠ i := fun h => hmO (h ▸ hiO)
    have hpi : p ≠ i := by
      rintro rfl
      exact hmO (by simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨1, by simpa using hp⟩)
    have h1 := hmin p hpO
    have h2 : ccw (D.dir p) (D.dir m) ≤ ccw (D.dir p) (D.dir i) := by
      rw [← hp]; exact D.next_min p i
    have hsw := ccw_add_swap (a := D.dir i) (c := D.dir p) (fun h => hpi (D.arg_inj _ _ h).symm)
    have hadd := ccw_add (D.dir i) (D.dir p) (D.dir m) (by linarith)
    linarith [ccw_pos (D.dir p) (D.dir m)]
  simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hpO
  obtain ⟨k, hk⟩ := hpO
  exact hmO (by simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, hp]⟩)

end Dirs

end

end WSPlanar
end

-- ===== from Solutions/PL/Core.lean =====
section
set_option linter.unusedSectionVars false

/-! # Core definitions for the planar triangulation argument

A `PDraw H` is a polygonal drawing of `H` in `ℂ` whose edges are simple chains with a
straight-line plane structure. -/

set_option autoImplicit false

open Complex Set Real

namespace WSPlanar

noncomputable section

open Classical

/-- Polygonal chain through a list of points (in `ℂ`). -/
def cpoly : List ℂ → Set ℂ
  | [] => ∅
  | [v] => {v}
  | u :: v :: rest => segment ℝ u v ∪ cpoly (v :: rest)

/-- An arc in `ℂ` from `p` to `q`. -/
def CArc (A : Set ℂ) (p q : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧ f '' Icc 0 1 = A ∧ f 0 = p ∧ f 1 = q

/-- `z` sees `x` (with respect to `K`): the half-open segment from `x` (excluded) to `z`
(included) misses `K`. -/
def Sees (K : Set ℂ) (x z : ℂ) : Prop :=
  z ≠ x ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → x + (t : ℂ) * (z - x) ∉ K

/-- `(a, b)` is a pair of consecutive entries of `l`. -/
def ConsecPair (l : List ℂ) (a b : ℂ) : Prop :=
  ∃ i : ℕ, ∃ h : i + 1 < l.length, l[i] = a ∧ l[i + 1] = b

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A polygonal plane drawing of `H` in `ℂ` with simple chains as edges. -/
structure PDraw (H : SimpleGraph V) where
  pos : V → ℂ
  pos_inj : Function.Injective pos
  path : V → V → List ℂ
  path_rev : ∀ u v, path v u = (path u v).reverse
  path_len : ∀ u v, H.Adj u v → 2 ≤ (path u v).length
  path_head : ∀ u v, H.Adj u v → (path u v).head? = some (pos u)
  path_last : ∀ u v, H.Adj u v → (path u v).getLast? = some (pos v)
  path_nodup : ∀ u v, H.Adj u v → (path u v).Nodup
  /-- each edge chain is an arc -/
  arc : ∀ u v, H.Adj u v → CArc (cpoly (path u v)) (pos u) (pos v)
  /-- arcs avoid other vertices -/
  arc_vert : ∀ u v w, H.Adj u v → pos w ∈ cpoly (path u v) → w = u ∨ w = v
  /-- arcs of distinct edges meet only at common end vertices -/
  arc_inter : ∀ u v x y, H.Adj u v → H.Adj x y → s(u, v) ≠ s(x, y) →
    ∀ z ∈ cpoly (path u v), z ∈ cpoly (path x y) →
      ∃ w, z = pos w ∧ (w = u ∨ w = v) ∧ (w = x ∨ w = y)
  /-- distinct segments of one chain meet only at common end points -/
  seg_meet : ∀ u v, H.Adj u v → ∀ a b c d, ConsecPair (path u v) a b →
    ConsecPair (path u v) c d → s(a, b) ≠ s(c, d) →
    ∀ z ∈ segment ℝ a b, z ∈ segment ℝ c d → z = a ∨ z = b
  /-- no node of a chain lies inside a segment of that chain -/
  seg_avoid : ∀ u v, H.Adj u v → ∀ a b, ConsecPair (path u v) a b →
    ∀ x ∈ path u v, x ∈ segment ℝ a b → x = a ∨ x = b

namespace PDraw

variable {H : SimpleGraph V} (D : PDraw H)

/-- The point set of the drawing. -/
def K : Set ℂ :=
  (⋃ (u : V) (v : V) (_ : H.Adj u v), cpoly (D.path u v)) ∪ range D.pos

/-- The second point of the chain from `u` to `v`. -/
def snd (u v : V) : ℂ := (D.path u v).getD 1 0

/-- The initial direction of the edge from `u` to `v`. -/
def dir (u v : V) : ℂ := D.snd u v - D.pos u

end PDraw

/-- The face permutation of a rotation system: `(u → v) ↦ (v → σ_v⁻¹ u)`. -/
def phiOf {H : SimpleGraph V} (σ : ∀ u, Equiv.Perm (H.neighborSet u)) (d : H.Dart) : H.Dart :=
  ⟨(d.snd, ((σ d.snd).symm ⟨d.fst, H.mem_neighborSet _ _ |>.2 d.adj.symm⟩).1),
    ((σ d.snd).symm ⟨d.fst, H.mem_neighborSet _ _ |>.2 d.adj.symm⟩).2⟩

end

end WSPlanar

namespace WSPlanar

noncomputable section

open Classical

theorem consec_mem_cpoly : ∀ {l : List ℂ} {a b : ℂ}, ConsecPair l a b → segment ℝ a b ⊆ cpoly l
  | [], _, _, ⟨i, h, _⟩ => by simp at h
  | [_], _, _, ⟨i, h, _⟩ => by simp at h
  | u :: v :: rest, a, b, ⟨i, h, ha, hb⟩ => by
    rcases i with _ | i
    · simp at ha hb; subst ha hb; exact subset_union_left
    · have : ConsecPair (v :: rest) a b := ⟨i, by simp at h ⊢; omega, by simpa using ha,
        by simpa using hb⟩
      exact (consec_mem_cpoly this).trans subset_union_right

theorem mem_cpoly_of_mem : ∀ {l : List ℂ} {x : ℂ}, x ∈ l → x ∈ cpoly l
  | [], _, h => by simp at h
  | [v], x, h => by simp at h; simp [cpoly, h]
  | u :: v :: rest, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (mem_cpoly_of_mem (by simpa using h))

variable {V : Type} [Fintype V] [DecidableEq V]

namespace PDraw

variable {H : SimpleGraph V} (D : PDraw H)

theorem path_get0 {u v : V} (h : H.Adj u v) (h0 : 0 < (D.path u v).length) :
    (D.path u v)[0] = D.pos u := by
  have := D.path_head u v h
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at this
  simpa using this

theorem snd_eq {u v : V} (h : H.Adj u v) :
    D.snd u v = (D.path u v)[1]'(by have := D.path_len u v h; omega) := by
  unfold snd
  rw [List.getD_eq_getElem]

theorem snd_consec {u v : V} (h : H.Adj u v) : ConsecPair (D.path u v) (D.pos u) (D.snd u v) :=
  ⟨0, by have := D.path_len u v h; omega, D.path_get0 h _, (D.snd_eq h).symm⟩

theorem snd_ne {u v : V} (h : H.Adj u v) : D.snd u v ≠ D.pos u := by
  have hl := D.path_len u v h
  rw [D.snd_eq h, ← D.path_get0 h (by omega)]
  intro he
  have := (List.Nodup.getElem_inj_iff (D.path_nodup u v h)).1 he
  omega

theorem dir_ne_zero {u v : V} (h : H.Adj u v) : D.dir u v ≠ 0 :=
  sub_ne_zero.2 (D.snd_ne h)

theorem mem_K_of_mem_cpoly {u v : V} (h : H.Adj u v) {z : ℂ} (hz : z ∈ cpoly (D.path u v)) :
    z ∈ D.K := Or.inl (mem_iUnion₂.2 ⟨u, v, mem_iUnion.2 ⟨h, hz⟩⟩)

theorem pos_mem_K (u : V) : D.pos u ∈ D.K := Or.inr ⟨u, rfl⟩

/-- Two initial segments at a vertex cannot point the same way. -/
theorem arg_dir_inj {u v w : V} (hv : H.Adj u v) (hw : H.Adj u w)
    (harg : arg (D.dir u v) = arg (D.dir u w)) : v = w := by
  by_contra hvw
  -- WLOG the `v`-segment is shorter
  have key : ∀ v w : V, H.Adj u v → H.Adj u w → v ≠ w → arg (D.dir u v) = arg (D.dir u w) →
      ‖D.dir u v‖ ≤ ‖D.dir u w‖ → False := by
    intro v w hv hw hvw harg hle
    set a := D.dir u v
    set b := D.dir u w
    have ha := D.dir_ne_zero hv
    have hb := D.dir_ne_zero hw
    have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
    -- a = (‖a‖/‖b‖) • b
    have hab : a = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * b := by
      have h1 := Complex.norm_mul_exp_arg_mul_I a
      have h2 := Complex.norm_mul_exp_arg_mul_I b
      have hnb' : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnb.ne'
      calc a = (‖a‖ : ℂ) * cexp (↑(arg a) * I) := h1.symm
        _ = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * ((‖b‖ : ℂ) * cexp (↑(arg b) * I)) := by
          rw [harg]; push_cast; field_simp
        _ = _ := by rw [h2]
    set t : ℝ := ‖a‖ / ‖b‖
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hnb).2 hle
    have hmem : D.snd u v ∈ segment ℝ (D.pos u) (D.snd u w) := by
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      have : D.snd u v = D.pos u + a := by simp [a, dir]
      rw [this, hab]
      simp only [b, dir, Complex.real_smul]
      push_cast; ring
    have h1 : D.snd u v ∈ cpoly (D.path u w) := consec_mem_cpoly (D.snd_consec hw) hmem
    have h2 : D.snd u v ∈ cpoly (D.path u v) :=
      consec_mem_cpoly (D.snd_consec hv) (right_mem_segment ℝ _ _)
    have hne : s(u, v) ≠ s(u, w) := by
      intro he
      rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h1, h2⟩
      · exact hvw h
      · exact hv.ne h2.symm
    obtain ⟨z, hz, hz1, hz2⟩ := D.arc_inter u v u w hv hw hne _ h2 h1
    have hzu : z = u := by
      rcases hz1 with rfl | rfl
      · rfl
      · rcases hz2 with h | rfl
        · exact h
        · exact absurd rfl hvw
    subst hzu
    exact D.snd_ne hv hz
  rcases le_total ‖D.dir u v‖ ‖D.dir u w‖ with hle | hle
  · exact key v w hv hw hvw harg hle
  · exact key w v hw hv (Ne.symm hvw) harg.symm hle

/-- The initial directions at `u`. -/
def dirs (u : V) : Dirs (H.neighborSet u) where
  dir := fun v => D.dir u v
  ne_zero := fun v => D.dir_ne_zero v.2
  arg_inj := fun v w h => Subtype.ext (D.arg_dir_inj v.2 w.2 h)

/-- The counterclockwise rotation at `u`. -/
def σ (u : V) : Equiv.Perm (H.neighborSet u) := (D.dirs u).perm

/-- The face permutation. -/
def phi : H.Dart → H.Dart := phiOf D.σ

/-- The angle of the corner following the dart `d` counterclockwise. -/
def gap (d : H.Dart) : ℝ :=
  ccw (D.dir d.fst d.snd)
    (D.dir d.fst (D.σ d.fst ⟨d.snd, (H.mem_neighborSet _ _).2 d.adj⟩).1)

/-- `z` is a point of the corner following `d` counterclockwise (at the tail of `d`),
inside a corner sector that misses `K`. -/
def CornerPt (d : H.Dart) (z : ℂ) : Prop :=
  ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧ θ < D.gap d ∧
    z = D.pos d.fst + (r : ℂ) * ray (D.dir d.fst d.snd) θ ∧
    Disjoint (Sec (D.pos d.fst) (D.dir d.fst d.snd) (D.gap d) (2 * r)) D.K

end PDraw

end

end WSPlanar
end

-- ===== from Solutions/PL/Geo.lean =====
section
/-! # Local geometry of a `PDraw` at its vertices -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Complex Set Real Classical

namespace WSPlanar

/-! ### Chains -/

theorem isCompact_cpoly : ∀ l : List ℂ, IsCompact (cpoly l)
  | [] => isCompact_empty
  | [_] => isCompact_singleton
  | u :: v :: rest => by
    have : IsCompact (segment ℝ u v) := by
      rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    exact this.union (isCompact_cpoly (v :: rest))

theorem cpoly_snoc : ∀ (l : List ℂ) (a b : ℂ),
    cpoly (l ++ [a, b]) = cpoly (l ++ [a]) ∪ segment ℝ a b
  | [], a, b => by
    show segment ℝ a b ∪ {b} = {a} ∪ segment ℝ a b
    rw [union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ a b)),
      union_eq_right.2 (singleton_subset_iff.2 (left_mem_segment ℝ a b))]
  | [x], a, b => by
    show segment ℝ x a ∪ cpoly [a, b] = (segment ℝ x a ∪ {a}) ∪ segment ℝ a b
    have h0 := cpoly_snoc [] a b
    simp only [List.nil_append] at h0
    rw [h0]
    show segment ℝ x a ∪ ({a} ∪ segment ℝ a b) = _
    rw [union_assoc]
  | x :: y :: l, a, b => by
    show segment ℝ x y ∪ cpoly (y :: l ++ [a, b]) = (segment ℝ x y ∪ cpoly (y :: l ++ [a]))
      ∪ segment ℝ a b
    rw [cpoly_snoc (y :: l) a b, union_assoc]

theorem cpoly_reverse : ∀ l : List ℂ, cpoly l.reverse = cpoly l
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    have ih := cpoly_reverse (y :: rest)
    have h1 : (x :: y :: rest).reverse = rest.reverse ++ [y, x] := by simp
    have h2 : (y :: rest).reverse = rest.reverse ++ [y] := by simp
    rw [h1, cpoly_snoc, ← h2, ih, segment_symm]
    show _ = segment ℝ x y ∪ cpoly (y :: rest)
    rw [union_comm]

theorem mem_cpoly : ∀ {l : List ℂ} {z : ℂ}, z ∈ cpoly l →
    z ∈ l ∨ ∃ a b, ConsecPair l a b ∧ z ∈ segment ℝ a b
  | [], _, h => by simp [cpoly] at h
  | [v], z, h => by left; simpa [cpoly] using h
  | u :: v :: rest, z, h => by
    rcases h with h | h
    · right; exact ⟨u, v, ⟨0, by simp, rfl, rfl⟩, h⟩
    · rcases mem_cpoly h with h | ⟨a, b, ⟨i, hi, ha, hb⟩, hz⟩
      · left; exact List.mem_cons_of_mem _ h
      · right
        exact ⟨a, b, ⟨i + 1, by simp at hi ⊢; omega, by simpa using ha, by simpa using hb⟩, hz⟩

theorem ConsecPair.cons {l : List ℂ} {a b : ℂ} (h : ConsecPair l a b) (x : ℂ) :
    ConsecPair (x :: l) a b := by
  obtain ⟨i, hi, ha, hb⟩ := h
  exact ⟨i + 1, by simp; omega, by simpa using ha, by simpa using hb⟩

theorem ConsecPair.mem {l : List ℂ} {a b : ℂ} (h : ConsecPair l a b) : a ∈ l ∧ b ∈ l := by
  obtain ⟨i, hi, ha, hb⟩ := h
  exact ⟨ha ▸ List.getElem_mem _, hb ▸ List.getElem_mem _⟩

namespace PDraw

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} (D : PDraw H)

theorem path_eq_cons {u v : V} (h : H.Adj u v) :
    ∃ rest, D.path u v = D.pos u :: D.snd u v :: rest := by
  have hl := D.path_len u v h
  have hh := D.path_head u v h
  unfold snd
  generalize D.path u v = l at hl hh ⊢
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hl
  · simp at hl
  · simp at hh
    exact ⟨rest, by simp [hh]⟩

theorem isClosed_K : IsClosed D.K := by
  apply IsClosed.union
  · apply isClosed_iUnion_of_finite; intro u
    apply isClosed_iUnion_of_finite; intro v
    apply isClosed_iUnion_of_finite; intro _
    exact (isCompact_cpoly _).isClosed
  · exact (Set.finite_range D.pos).isClosed

theorem init_seg_mem {u v : V} (h : H.Adj u v) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    D.pos u + (s : ℂ) * D.dir u v ∈ cpoly (D.path u v) := by
  apply consec_mem_cpoly (D.snd_consec h)
  refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
  simp only [dir, Complex.real_smul]; push_cast; ring

/-- The part of the drawing away from the vertex `u`. -/
def far (u : V) : Set ℂ :=
  ((⋃ (x : V) (y : V) (_ : H.Adj x y) (_ : x ≠ u) (_ : y ≠ u), cpoly (D.path x y)) ∪
    (⋃ (w : V) (_ : w ≠ u), {D.pos w})) ∪
  (⋃ (v : V) (_ : H.Adj u v), cpoly (D.path u v).tail)

theorem isClosed_far (u : V) : IsClosed (D.far u) := by
  refine (IsClosed.union (IsClosed.union ?_ ?_) ?_)
  · apply isClosed_iUnion_of_finite; intro x
    apply isClosed_iUnion_of_finite; intro y
    apply isClosed_iUnion_of_finite; intro _
    apply isClosed_iUnion_of_finite; intro _
    apply isClosed_iUnion_of_finite; intro _
    exact (isCompact_cpoly _).isClosed
  · apply isClosed_iUnion_of_finite; intro w
    apply isClosed_iUnion_of_finite; intro _
    exact isClosed_singleton
  · apply isClosed_iUnion_of_finite; intro v
    apply isClosed_iUnion_of_finite; intro _
    exact (isCompact_cpoly _).isClosed

theorem pos_not_mem_far (u : V) : D.pos u ∉ D.far u := by
  simp only [far, mem_union, mem_iUnion, mem_singleton_iff]
  rintro ((⟨x, y, hxy, hx, hy, hz⟩ | ⟨w, hw, he⟩) | ⟨v, hv, hz⟩)
  · rcases D.arc_vert x y u hxy hz with h | h
    · exact hx h.symm
    · exact hy h.symm
  · exact hw (D.pos_inj he).symm
  · obtain ⟨rest, hpe⟩ := D.path_eq_cons hv
    have hnd := D.path_nodup u v hv
    rw [hpe] at hnd hz
    simp only [List.tail_cons] at hz
    have hnot : D.pos u ∉ D.snd u v :: rest := (List.nodup_cons.1 hnd).1
    rcases mem_cpoly hz with h | ⟨a, b, hab, hzab⟩
    · exact hnot h
    · have hab' : ConsecPair (D.path u v) a b := by rw [hpe]; exact hab.cons _
      have hmem : D.pos u ∈ D.path u v := by rw [hpe]; simp
      rcases D.seg_avoid u v hv a b hab' _ hmem hzab with h | h
      · exact hnot (h ▸ hab.mem.1)
      · exact hnot (h ▸ hab.mem.2)

/-- Near a vertex, the drawing consists of the initial segments of its edges. -/
theorem local_at (u : V) : ∃ R > 0,
    LocalAt D.K (D.pos u) (Set.range fun v : H.neighborSet u => D.dir u v) R ∧
    ∀ v : H.neighborSet u, R < ‖D.dir u v‖ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (D.isClosed_far u).isOpen_compl (D.pos u)
    (D.pos_not_mem_far u)
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ v : H.neighborSet u, m ≤ ‖D.dir u v‖ := by
    by_cases hne : Nonempty (H.neighborSet u)
    · obtain ⟨v0, hv0⟩ := Finite.exists_min (fun v : H.neighborSet u => ‖D.dir u v‖)
      exact ⟨_, norm_pos_iff.2 (D.dir_ne_zero v0.2), hv0⟩
    · exact ⟨1, one_pos, fun v => absurd ⟨v⟩ hne⟩
  refine ⟨min ε (m / 2), lt_min hε (by positivity), ?_,
    fun v => lt_of_le_of_lt (min_le_right _ _) (by linarith [hmle v])⟩
  intro z hz hzR
  have hzF : z ∉ D.far u := hball (by
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hzR (min_le_left _ _))
  have key : ∀ y, H.Adj u y → z ∈ cpoly (D.path u y) → z = D.pos u ∨
      ∃ c ∈ Set.range (fun v : H.neighborSet u => D.dir u v), ∃ s : ℝ, 0 < s ∧
        z = D.pos u + (s : ℂ) * c := by
    intro y hy hzy
    obtain ⟨rest, hpe⟩ := D.path_eq_cons hy
    rw [hpe] at hzy
    rcases hzy with hseg | htail
    · obtain ⟨a, b, ha, hb, hab, hzab⟩ := hseg
      rcases hb.eq_or_lt with hb0 | hb'
      · left; rw [← hzab, ← hb0, show a = 1 by linarith]; simp
      · right
        refine ⟨D.dir u y, ⟨⟨y, hy⟩, rfl⟩, b, hb', ?_⟩
        rw [← hzab]
        simp only [dir, Complex.real_smul]; rw [show a = 1 - b by linarith]; push_cast; ring
    · refine (hzF ?_).elim
      simp only [far, mem_union, mem_iUnion]
      exact Or.inr ⟨y, hy, by rw [hpe]; exact htail⟩
  simp only [PDraw.K, mem_union, mem_iUnion, mem_range] at hz
  rcases hz with ⟨x, y, hxy, hz⟩ | ⟨w, rfl⟩
  · by_cases hx : x = u
    · rw [hx] at hxy hz; exact key y hxy hz
    by_cases hy : y = u
    · rw [hy] at hxy hz
      rw [D.path_rev u x, cpoly_reverse] at hz
      exact key x hxy.symm hz
    · refine (hzF ?_).elim
      simp only [far, mem_union, mem_iUnion]
      exact Or.inl (Or.inl ⟨x, y, hxy, hx, hy, hz⟩)
  · by_cases hw : w = u
    · left; rw [hw]
    · refine (hzF ?_).elim
      simp only [far, mem_union, mem_iUnion, mem_singleton_iff]
      exact Or.inl (Or.inr ⟨w, hw, rfl⟩)

theorem exists_cornerPt (d : H.Dart) : ∃ z, D.CornerPt d z := by
  obtain ⟨R, hR, hL, -⟩ := D.local_at d.fst
  have hg : 0 < D.gap d := ccw_pos _ _
  refine ⟨_, R / 4, D.gap d / 2, by positivity, by positivity, by linarith, rfl, ?_⟩
  apply Sec_disjoint (Dir := Set.range fun v : H.neighborSet d.fst => D.dir d.fst v)
  · intro z hz hzR; exact hL z hz (by linarith)
  · exact ccw_le _ _
  · rintro c ⟨w, rfl⟩
    exact ⟨D.dir_ne_zero w.2, (D.dirs d.fst).next_min _ w⟩

theorem cornerPt_sameFace {d : H.Dart} {z z' : ℂ} (hz : D.CornerPt d z) (hz' : D.CornerPt d z') :
    SameFace D.K z z' := by
  obtain ⟨r, θ, hr, hθ, hθg, rfl, hd⟩ := hz
  obtain ⟨r', θ', hr', hθ', hθg', rfl, hd'⟩ := hz'
  have hg : 0 < D.gap d := lt_trans hθ hθg
  rcases le_total r r' with h | h
  · exact sameFace_of_connected (isConnected_Sec _ _ hg (by positivity)).isPreconnected hd'
      ⟨(r, θ), ⟨⟨hr, by linarith⟩, ⟨hθ, hθg⟩⟩, rfl⟩
      ⟨(r', θ'), ⟨⟨hr', by linarith⟩, ⟨hθ', hθg'⟩⟩, rfl⟩
  · exact sameFace_of_connected (isConnected_Sec _ _ hg (by positivity)).isPreconnected hd
      ⟨(r, θ), ⟨⟨hr, by linarith⟩, ⟨hθ, hθg⟩⟩, rfl⟩
      ⟨(r', θ'), ⟨⟨hr', by linarith⟩, ⟨hθ', hθg'⟩⟩, rfl⟩

theorem cornerPt_sees {d : H.Dart} {z : ℂ} (hz : D.CornerPt d z) :
    Sees D.K (D.pos d.fst) z := by
  obtain ⟨r, θ, hr, hθ, hθg, rfl, hd⟩ := hz
  refine ⟨?_, fun t ht0 ht1 hK => ?_⟩
  · intro h
    have : (r : ℂ) * ray (D.dir d.fst d.snd) θ = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hr.ne' (by exact_mod_cast h1)
    · exact ray_ne_zero _ _ h1
  · refine Set.disjoint_left.1 hd ?_ hK
    refine ⟨(t * r, θ), ⟨⟨by positivity, by nlinarith⟩, ⟨hθ, hθg⟩⟩, ?_⟩
    simp only; push_cast; ring

end PDraw

end WSPlanar
end

-- ===== from Solutions/PL/Comb.lean =====
section
/-! # Combinatorics: a rotation system whose faces are triangles gives a `TriangularMap` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Classical

namespace WSPlanar

namespace CombAux

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
  (σ : ∀ u, Equiv.Perm (H.neighborSet u))

theorem succ_ne (d : H.Dart) : (phiOf σ d).fst ≠ d.fst := d.adj.ne.symm

theorem sigma_phi (d : H.Dart) :
    σ d.snd ⟨(phiOf σ d).snd, (phiOf σ d).adj⟩ =
      ⟨d.fst, (H.mem_neighborSet _ _).2 d.adj.symm⟩ :=
  Equiv.apply_symm_apply _ _

theorem fix_all (htrans : ∀ u (a b : H.neighborSet u), ∃ k : ℕ, (σ u)^[k] a = b)
    {u : V} {a : H.neighborSet u} (h : σ u a = a) (b : H.neighborSet u) : b = a := by
  obtain ⟨k, hk⟩ := htrans u a b
  rw [Function.iterate_fixed h] at hk
  exact hk.symm

theorem deg1 (htrans : ∀ u (a b : H.neighborSet u), ∃ k : ℕ, (σ u)^[k] a = b)
    (x : H.Dart) (h : (phiOf σ x).snd = x.fst) : ∀ b, H.Adj x.snd b → b = x.fst := by
  have hs := sigma_phi σ x
  have e : (⟨(phiOf σ x).snd, (phiOf σ x).adj⟩ : H.neighborSet x.snd) =
      ⟨x.fst, (H.mem_neighborSet _ _).2 x.adj.symm⟩ := Subtype.ext h
  rw [e] at hs
  intro b hb
  exact congrArg Subtype.val (fix_all σ htrans hs ⟨b, hb⟩)

theorem reach_closed (S : Set V) (hS : ∀ a b, H.Adj a b → a ∈ S → b ∈ S) {a b : V}
    (h : H.Reachable a b) (ha : a ∈ S) : b ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hadj p ih => exact ih (hS _ _ hadj ha)

theorem no_back (htrans : ∀ u (a b : H.neighborSet u), ∃ k : ℕ, (σ u)^[k] a = b)
    (hconn : H.Connected) (hV : 3 ≤ Fintype.card V)
    (hface : ∀ (d : H.Dart) (k : ℕ), ((phiOf σ)^[k] d).fst ≠ d.fst →
      H.Adj d.fst ((phiOf σ)^[k] d).fst) (d : H.Dart) :
    ((phiOf σ)^[2] d).fst ≠ d.fst := by
  intro h
  change (phiOf σ d).snd = d.fst at h
  have hA := deg1 σ htrans d h
  by_cases h3 : (phiOf σ (phiOf σ d)).snd = (phiOf σ d).fst
  · have hB := deg1 σ htrans (phiOf σ d) h3
    rw [h] at hB
    change ∀ b, H.Adj d.fst b → b = d.snd at hB
    let S : Set V := {d.fst, d.snd}
    have hS : ∀ a b, H.Adj a b → a ∈ S → b ∈ S := by
      rintro a b hab (rfl | rfl)
      · exact Or.inr (hB b hab)
      · exact Or.inl (hA b hab)
    have hex : ∃ x, x ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {d.fst, d.snd} := fun x _ => by
        have := hall x
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at this
        simp [this]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_univ] at h1
      have h2 := Finset.card_insert_le d.fst ({d.snd} : Finset V)
      rw [Finset.card_singleton] at h2
      omega
    obtain ⟨x, hx⟩ := hex
    exact hx (reach_closed S hS (hconn.preconnected d.fst x) (Or.inl rfl))
  · have hadj := hface (phiOf σ d) 2 h3
    have h4 := hA _ hadj
    apply (phiOf σ (phiOf σ d)).adj.ne
    change (phiOf σ d).snd = (phiOf σ (phiOf σ d)).snd
    rw [h]
    exact h4.symm

theorem walk3 (htrans : ∀ u (a b : H.neighborSet u), ∃ k : ℕ, (σ u)^[k] a = b)
    (hconn : H.Connected) (hV : 3 ≤ Fintype.card V)
    (hface : ∀ (d : H.Dart) (k : ℕ), ((phiOf σ)^[k] d).fst ≠ d.fst →
      H.Adj d.fst ((phiOf σ)^[k] d).fst)
    (hcross : ∀ d : H.Dart,
      (∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → ((phiOf σ)^[i] d).fst ≠ ((phiOf σ)^[j] d).fst) →
      H.Adj ((phiOf σ)^[0] d).fst ((phiOf σ)^[2] d).fst →
      H.Adj ((phiOf σ)^[1] d).fst ((phiOf σ)^[3] d).fst → False) (d : H.Dart) :
    ((phiOf σ)^[3] d).fst = d.fst := by
  by_contra h30
  have h10 : ((phiOf σ)^[1] d).fst ≠ ((phiOf σ)^[0] d).fst := succ_ne σ d
  have h21 : ((phiOf σ)^[2] d).fst ≠ ((phiOf σ)^[1] d).fst := succ_ne σ _
  have h32 : ((phiOf σ)^[3] d).fst ≠ ((phiOf σ)^[2] d).fst := succ_ne σ _
  have h20 : ((phiOf σ)^[2] d).fst ≠ ((phiOf σ)^[0] d).fst :=
    no_back σ htrans hconn hV hface d
  have h31 : ((phiOf σ)^[3] d).fst ≠ ((phiOf σ)^[1] d).fst :=
    no_back σ htrans hconn hV hface (phiOf σ d)
  have h30' : ((phiOf σ)^[3] d).fst ≠ ((phiOf σ)^[0] d).fst := h30
  refine hcross d ?_ (hface d 2 h20) (hface (phiOf σ d) 2 h31)
  intro i j hi hj hij
  interval_cases i <;> interval_cases j <;>
    first | exact absurd rfl hij | assumption | exact Ne.symm ‹_›

theorem phi3 (htrans : ∀ u (a b : H.neighborSet u), ∃ k : ℕ, (σ u)^[k] a = b)
    (hconn : H.Connected) (hV : 3 ≤ Fintype.card V)
    (hface : ∀ (d : H.Dart) (k : ℕ), ((phiOf σ)^[k] d).fst ≠ d.fst →
      H.Adj d.fst ((phiOf σ)^[k] d).fst)
    (hcross : ∀ d : H.Dart,
      (∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → ((phiOf σ)^[i] d).fst ≠ ((phiOf σ)^[j] d).fst) →
      H.Adj ((phiOf σ)^[0] d).fst ((phiOf σ)^[2] d).fst →
      H.Adj ((phiOf σ)^[1] d).fst ((phiOf σ)^[3] d).fst → False) (d : H.Dart) :
    (phiOf σ)^[3] d = d := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact walk3 σ htrans hconn hV hface hcross d
  · change ((phiOf σ)^[3] (phiOf σ d)).fst = (phiOf σ d).fst
    exact walk3 σ htrans hconn hV hface hcross (phiOf σ d)

section Build

variable (hp3 : ∀ d : H.Dart, (phiOf σ)^[3] d = d)
  (hnb : ∀ d : H.Dart, ((phiOf σ)^[2] d).fst ≠ d.fst)

include hp3 in
theorem iter_mod (x : H.Dart) (i : ℕ) : (phiOf σ)^[i] x = (phiOf σ)^[i % 3] x := by
  conv_lhs => rw [← Nat.mod_add_div i 3]
  rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed (hp3 x)]

def dsetoid : Setoid H.Dart where
  r x y := ∃ i : ℕ, (phiOf σ)^[i] x = y
  iseqv := by
    refine ⟨fun x => ⟨0, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨i, rfl⟩
      refine ⟨2 * i, ?_⟩
      rw [← Function.iterate_add_apply, show 2 * i + i = 3 * i by ring, Function.iterate_mul,
        Function.iterate_fixed (hp3 x)]
    · rintro x y z ⟨i, rfl⟩ ⟨j, rfl⟩
      exact ⟨j + i, Function.iterate_add_apply _ _ _ _⟩

noncomputable def dmap (p : Quotient (dsetoid σ hp3) × Fin 3) : H.Dart :=
  (phiOf σ)^[p.2.val] (Quotient.out p.1)

include hnb in
theorem iter_inj (x : H.Dart) (i j : Fin 3)
    (h1 : ((phiOf σ)^[i.val] x).fst = ((phiOf σ)^[j.val] x).fst) : i = j := by
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h1 (succ_ne σ x).symm
    | exact absurd h1 (succ_ne σ x)
    | exact absurd h1 (hnb x).symm
    | exact absurd h1 (hnb x)
    | exact absurd h1 (succ_ne σ (phiOf σ x)).symm
    | exact absurd h1 (succ_ne σ (phiOf σ x))

theorem drel_iff (x y : H.Dart) :
    (dsetoid σ hp3).r x y ↔ ∃ i : ℕ, (phiOf σ)^[i] x = y := Iff.rfl

theorem class_iter (x : H.Dart) (i : ℕ) :
    (⟦(phiOf σ)^[i] x⟧ : Quotient (dsetoid σ hp3)) = ⟦x⟧ :=
  Quotient.sound ((dsetoid σ hp3).iseqv.symm ((drel_iff σ hp3 _ _).2 ⟨i, rfl⟩))

include hnb in
theorem dmap_bij : Function.Bijective (dmap σ hp3) := by
  constructor
  · rintro ⟨f, i⟩ ⟨g, j⟩ h
    simp only [dmap] at h
    have hfg : f = g := by
      rw [← Quotient.out_eq f, ← Quotient.out_eq g, ← class_iter σ hp3 f.out i.val,
        ← class_iter σ hp3 g.out j.val, h]
    subst hfg
    rw [iter_inj σ hnb f.out i j (congrArg (fun d : H.Dart => d.fst) h)]
  · intro e
    obtain ⟨i, hi⟩ := (drel_iff σ hp3 _ _).1 (Quotient.mk_out (s := dsetoid σ hp3) e)
    refine ⟨(⟦e⟧, ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
    simp only [dmap]
    rw [← iter_mod σ hp3]
    exact hi

theorem dmap_succ (f : Quotient (dsetoid σ hp3)) (i : Fin 3) :
    dmap σ hp3 (f, i + 1) = phiOf σ (dmap σ hp3 (f, i)) := by
  simp only [dmap]
  rw [Fin.val_add, show ((1 : Fin 3) : ℕ) = 1 from rfl, ← iter_mod σ hp3,
    Function.iterate_succ_apply']

end Build

end CombAux

/-- If every face walk of a rotation system on a connected graph with at least three vertices
visits only pairwise adjacent vertices and never has four consecutive distinct vertices with
both "diagonals" present, then the graph carries a `TriangularMap`. -/
theorem triangular_of_rot {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (σ : ∀ u, Equiv.Perm (H.neighborSet u))
    (htrans : ∀ u (a b : H.neighborSet u), ∃ k : ℕ, (σ u)^[k] a = b)
    (hconn : H.Connected) (hV : 3 ≤ Fintype.card V)
    (hface : ∀ (d : H.Dart) (k : ℕ), ((phiOf σ)^[k] d).fst ≠ d.fst →
      H.Adj d.fst ((phiOf σ)^[k] d).fst)
    (hcross : ∀ d : H.Dart,
      (∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → ((phiOf σ)^[i] d).fst ≠ ((phiOf σ)^[j] d).fst) →
      H.Adj ((phiOf σ)^[0] d).fst ((phiOf σ)^[2] d).fst →
      H.Adj ((phiOf σ)^[1] d).fst ((phiOf σ)^[3] d).fst → False) :
    ∃ (F : Type) (instF : Fintype F),
      Nonempty (@WilliamsonShmoys.TriangularMap V ‹Fintype V› H F instF) := by
  have hnb := CombAux.no_back σ htrans hconn hV hface
  have hp3 := CombAux.phi3 σ htrans hconn hV hface hcross
  let E : (Quotient (CombAux.dsetoid σ hp3) × Fin 3) ≃ H.Dart :=
    Equiv.ofBijective _ (CombAux.dmap_bij σ hp3 hnb)
  have hE : ∀ p, E p = CombAux.dmap σ hp3 p := fun _ => rfl
  have hR : ∀ a : H.Dart, E ((E.symm a.symm).1, (E.symm a.symm).2 + 1) = phiOf σ a.symm := by
    intro a
    rw [hE, CombAux.dmap_succ, ← hE]
    simp
  refine ⟨Quotient (CombAux.dsetoid σ hp3), inferInstance, ⟨
    { corner := fun f i => (E (f, i)).fst
      dart := E
      dart_tail := fun _ _ => rfl
      dart_head := ?_
      corners_distinct := ?_
      vertex_covered := ?_
      connected := hconn
      rotation_transitive := ?_ }⟩⟩
  · intro f i
    show (E (f, i)).snd = (E (f, i + 1)).fst
    rw [hE, hE, CombAux.dmap_succ]
    rfl
  · intro f i j h
    exact CombAux.iter_inj σ hnb f.out i j h
  · intro v
    obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := hconn.preconnected v u
    cases p with
    | nil => exact absurd rfl hu
    | cons hadj _ =>
      obtain ⟨⟨f, i⟩, hfi⟩ := E.surjective ⟨(v, _), hadj⟩
      exact ⟨f, i, by rw [hfi]⟩
  · intro d e hde
    set R : H.Dart → H.Dart :=
      fun a => E ((E.symm a.symm).1, (E.symm a.symm).2 + 1) with hRdef
    let g : H.neighborSet d.fst → H.Dart := fun b => ⟨(d.fst, b.1), b.2⟩
    have hg : ∀ b, R (g b) = g ((σ d.fst).symm b) := by
      intro b
      rw [hRdef]
      simp only
      rw [hR]
      rfl
    have hgk : ∀ (k : ℕ) b, R^[k] (g b) = g (((σ d.fst).symm)^[k] b) := by
      intro k
      induction k with
      | zero => intro b; rfl
      | succ k ih =>
        intro b
        rw [Function.iterate_succ_apply', ih, hg, ← Function.iterate_succ_apply' (f := ⇑(σ d.fst).symm)]
    let b : H.neighborSet d.fst := ⟨d.snd, d.adj⟩
    let c : H.neighborSet d.fst := ⟨e.snd, by rw [hde]; exact e.adj⟩
    have he : e = g c := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext hde.symm rfl
    obtain ⟨k, hk⟩ := htrans d.fst c b
    refine ⟨k, ?_⟩
    calc R^[k] d = R^[k] (g b) := rfl
      _ = g (((σ d.fst).symm)^[k] b) := hgk k b
      _ = g c := by
        rw [← hk]
        have hli : Function.LeftInverse (⇑(σ d.fst).symm) (⇑(σ d.fst)) := (σ d.fst).symm_apply_apply
        rw [hli.iterate k c]
      _ = e := he.symm

end WSPlanar
end


