-- Prove2me | Definitions.hex_b4.hex_9e.Def_SQChunk058b
-- name    : SQChunk058b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:39:01.14023+00:00
-- url     : https://prove2.me/theorems/b49e2d61-7736-5cd5-a3fc-9f396188c458
-- title:
--   SQChunk058b
-- statement:
--   SQChunk058b is a continuation chunk in the square-exponent matrix development, following the published chunk 057b. It continues the filtration and motion constructions with the same statements and proofs as the staged 058 development, importing the published 057b predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/058b/chunk_58b.lean (gate run190).

import Definitions.hex_c1.hex_d2.Def_SQChunk057b
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Cocardinal

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Prices.Motion.FourArms -/

/-!
# First displacement in a decreasing filtration of isometric actions

Orbit centers bound the change in distance to the fixed set.
The unique nearest fixed point inherits all symmetries of that set
fixing the original mark.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Routing Set
variable {X G : Type*} [MetricSpace X] [Group G] [MulAction G X]

def displacement (H : Subgroup G) (x : X) : ℝ := ⨆ g : H, dist x ((g : G) • x)

def fixed (H : Subgroup G) : Set X := {x | ∀ g ∈ H, g • x = x}

variable {H : Subgroup G} {x : X}

theorem displacement_le {r : ℝ} (h : ∀ g ∈ H, dist x (g • x) ≤ r) :
    displacement H x ≤ r := ciSup_le fun g => h g g.property

theorem le_displacement {M : ℝ} (h : ∀ g ∈ H, dist x (g • x) ≤ M) {g : G} (hg : g ∈ H) :
    dist x (g • x) ≤ displacement H x := by
  have hb : BddAbove (range fun g : H => dist x ((g : G) • x)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact h i i.property
  exact le_ciSup hb ⟨g, hg⟩

theorem displacement_eq {g : G} (hg : g ∈ H) (h : ∀ a ∈ H, dist x (a • x) ≤ dist x (g • x)) :
    displacement H x = dist x (g • x) :=
  le_antisymm (displacement_le h) (le_displacement h hg)

theorem displacement_fixed (h : x ∈ fixed H) : displacement H x = 0 := by
  unfold displacement
  have hz (g : H) : dist x ((g : G) • x) = 0 := by rw [h _ g.property, dist_self]
  simp only [hz, ciSup_const]

variable [CompleteSpace X] [IsIsometricSMul G X] (C : Comparison X)

private theorem nearby (C : Comparison X) {M : ℝ} (h : ∀ g ∈ H, dist x (g • x) ≤ M) :
    ∃ y ∈ fixed H, dist x y ≤ displacement H x := by
  have h₀ := dist_nonneg.trans (le_displacement h H.one_mem)
  obtain ⟨y, hy, hd⟩ := C.orbit H x (displacement H x ^ 2)
    (fun _ hg => pow_le_pow_left₀ dist_nonneg (le_displacement h hg) 2)
  exact ⟨y, hy, (sq_le_sq₀ dist_nonneg h₀).mp (by linarith [sq_nonneg (dist x y)])⟩

private theorem project (C : Comparison X) (H : Subgroup G)
    (x : X) (hn : (fixed H : Set X).Nonempty) :
    ∃ y ∈ fixed H, ∀ z ∈ fixed H, dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  have closed : IsClosed (fixed H : Set X) := by
    unfold fixed
    simp only [ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq
      (isometry_smul X g).continuous continuous_id
  let Y := ↥(fixed H : Set X)
  have : CompleteSpace Y := closed.completeSpace_coe
  let F (_ : Unit) (z : Y) := dist x z.val ^ 2
  obtain ⟨z, hz⟩ := hn
  obtain ⟨o, a, ha, ho⟩ := Routing.minimize F (fun _ => by unfold F; fun_prop)
    (fun _ _ => sq_nonneg _) ⟨dist x z ^ 2, ⟨z, hz⟩, fun _ => le_rfl⟩ (by
      intro p q t ht hu
      let u : Fraction := ⟨t, ht, hu⟩
      let m := C.seg u p.val q.val
      have hm := C.along u p.val q.val
      have stable : m ∈ fixed H := by
        intro g hg
        apply Along.unique _ hm
        intro v
        have hd (a b : X) : dist a (g⁻¹ • b) = dist (g • a) b := by
          rw [← dist_smul g, smul_inv_smul]
        simpa only [hd, p.property g hg, q.property g hg] using hm (g⁻¹ • v)
      refine ⟨⟨m, stable⟩, fun _ => ?_⟩
      change dist x m ^ 2 ≤ (1 - t) * dist x p.val ^ 2 + t * dist x q.val ^ 2 -
        t * (1 - t) * dist p.val q.val ^ 2
      simpa only [dist_comm _ x] using hm x)
  exact ⟨o.val, o.property, fun y hy =>
    (add_le_add_left (ha ()) _).trans (ho ⟨y, hy⟩ (dist x y ^ 2) fun _ => le_rfl)⟩

/-- The center at the critical radius is fixed by every symmetry fixing
the base mark and mapping the fixed set into itself. -/
theorem motion_scale (C : Comparison X) (H : ℝ → Subgroup G)
    (hm : AntitoneOn H (Ioi 0)) {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M)
    (hs : ∀ x : X, RationalSecants (fun r => displacement (H r) x))
    (o : X) (hmoved : ∃ a : ℝ, 0 < a ∧ o ∉ fixed (H a))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ b, 0 < b ∧ displacement (H b) o < ε) :
    ∃ (r : ℝ) (A : X) (k : ℝ), 0 < r ∧ 0 < k ∧ A ∈ fixed (H r) ∧
      (∀ φ : X → X, Isometry φ → φ o = o → MapsTo φ (fixed (H r)) (fixed (H r)) → φ A = A) ∧
      Kink (fun s => displacement (H s) A) r k := by
  have bound (x : X) (r : ℝ) : ∀ g ∈ H r, dist x (g • x) ≤ M := fun _ _ => hM _ _
  have ne (r : ℝ) : (fixed (H r) : Set X).Nonempty := by
    obtain ⟨x, hx, _⟩ := nearby C (bound o r)
    exact ⟨x, hx⟩
  choose A hA hproj using fun r => project C (H r) o (ne r)
  let f (r : ℝ) := dist o (A r)
  have hmin (r : ℝ) (y : X) (hy : y ∈ fixed (H r)) : f r ≤ dist o y :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hproj r y hy))
  have sub {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : (fixed (H s) : Set X) ⊆ fixed (H t) :=
    fun _ hx g hg => hx g (hm hs (hs.trans_le hst) hst hg)
  have anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : f t ≤ f s :=
    hmin t (A s) (sub hs hst (hA s))
  obtain ⟨a, ha, hn⟩ := hmoved
  have hfa : 0 < f a := dist_pos.mpr (fun he => hn (he.symm ▸ hA a))
  obtain ⟨b, hb, hb'⟩ := hsmall _ hfa
  obtain ⟨z, hz, hz'⟩ := nearby C (bound o b)
  have hf := ((hmin b z hz).trans hz').trans_lt hb'
  have hab : a < b := lt_of_not_ge fun h => hf.not_ge (anti hb h)
  obtain ⟨r, hr, k, hk, he⟩ := first_displacement ha hab hf
    (fun t _ => hs (A t))
    (fun t _ x hx y hy hxy => displacement_le fun g hg =>
      le_displacement (bound _ x) (hm hx hy hxy hg))
    (fun t ht x htx => displacement_fixed (sub (ha.trans_le ht.1) htx (hA t)))
    (fun t _ => displacement_le (bound _ (a / 2))) (by
      intro s hs t _ hst
      obtain ⟨y, hy, he⟩ := nearby C (bound (A t) s)
      refine ⟨anti (ha.trans_le hs.1) hst, ?_⟩
      exact sub_le_iff_le_add'.mpr ((hmin s y hy).trans
        ((dist_triangle o (A t) y).trans (add_le_add le_rfl he))))
  refine ⟨r, A r, k, ha.trans hr.1, hk, hA r, ?_, he⟩
  intro φ hi hφ hm
  have hd := hproj r (φ (A r)) (hm (hA r))
  rw [show dist o (φ (A r)) = dist o (A r) by rw [← hφ, hi.dist_eq, hφ]] at hd
  exact (dist_eq_zero.mp (by nlinarith : dist (A r) (φ (A r)) = 0)).symm

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

section
/-! # Zooming into the onset of displacement along rational radii -/

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Filter
open scoped Topology

variable {R : ℝ → ℝ} {r k : ℝ}

theorem Kink.slope (h : Kink R r k) {v z : ℕ → ℝ} {w : ℝ}
    (hv : ∀ n, 0 < v n) (hv0 : Tendsto v atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => R (r + v n * z n) / v n) atTop (𝓝 (k * max (-w) 0)) := by
  have hu : Tendsto (fun n => k * max (-z n) 0) atTop (𝓝 (k * max (-w) 0)) :=
    (hz.neg.max tendsto_const_nhds).const_mul k
  have ht : Tendsto (fun n => v n * z n) atTop (𝓝 0) := by simpa using hv0.mul hz
  let M := |w| + 1
  have hM : 0 < M := by unfold M; positivity
  have he : Tendsto (fun n => R (r + v n * z n) / v n - k * max (-z n) 0) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := h (ε / M) (div_pos hε hM)
    filter_upwards [ht.abs.eventually_lt_const (by simpa using hδ),
      hz.abs.eventually_lt_const (show |w| < M by unfold M; linarith)] with n hn hn'
    have hd := H _ hn
    have e : max (-(v n * z n)) 0 = v n * max (-z n) 0 := by
      rw [mul_max_of_nonneg _ _ (hv n).le, mul_neg, mul_zero]
    have a : R (r + v n * z n) / v n - k * max (-z n) 0 =
        (R (r + v n * z n) - k * max (-(v n * z n)) 0) / v n := by
      rw [e, sub_div, mul_left_comm k, mul_div_cancel_left₀ _ (hv n).ne']
    rw [Real.dist_eq, sub_zero, a, abs_div, abs_of_pos (hv n), div_lt_iff₀ (hv n)]
    refine hd.trans_lt ?_
    rw [abs_mul, abs_of_pos (hv n), mul_comm (v n), ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (hv n)
    exact (mul_lt_mul_of_pos_left hn' (div_pos hε hM)).trans_eq (div_mul_cancel₀ _ hM.ne')
  simpa only [zero_add, sub_add_cancel] using he.add hu

/-- A single choice of rational dilation and origin works for all slopes. -/
theorem Kink.zoom (h : Kink R r k) (hk : 0 < k) :
    ∃ e t : ℕ → ℚ, (∀ n, 0 < e n) ∧ Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r) ∧ ∀ u : ℚ,
        Tendsto (fun n => (2 / (k * e n)) * R ↑(t n + e n * u)) atTop
          (𝓝 (2 * max (1 - (u : ℝ)) 0)) := by
  obtain ⟨e, _, he, he'⟩ := Real.exists_seq_rat_strictAnti_tendsto 0
  choose t hl hu using fun n => exists_rat_btwn (show r - e n < r - e n + (e n : ℝ) ^ 2
    from lt_add_of_pos_right _ (sq_pos_of_pos (he n)))
  let s (n : ℕ) := ((t n : ℝ) - (r - e n)) / e n
  have hs : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (sub_nonneg.mpr (hl n).le) (he n).le) ?_ he'
    intro n
    exact (div_le_iff₀ (he n)).mpr (by linarith [hu n])
  have heq (n : ℕ) : (t n : ℝ) = r + e n * (s n - 1) := by
    have h' : s n * e n = (t n : ℝ) - (r - e n) := div_mul_cancel₀ _ (he n).ne'
    linarith
  have ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r) := by
    simp only [heq]
    simpa using (he'.mul (hs.sub_const 1)).const_add r
  refine ⟨e, t, fun n => by exact_mod_cast he n, he', ht, fun u => ?_⟩
  have H := (h.slope he he' ((hs.sub_const 1).add_const (u : ℝ))).const_mul (2 / k)
  have ea (n : ℕ) : 2 / (k * e n) * R ↑(t n + e n * u) =
      (2 / k) * (R (r + ↑(e n) * (s n - 1 + (u : ℝ))) / e n) := by
    rw [Rat.cast_add, Rat.cast_mul, heq, mul_add, add_assoc]
    ring
  have ek : (2 / k) * (k * max (-(0 - 1 + (u : ℝ))) 0) = 2 * max (1 - (u : ℝ)) 0 := by
    rw [show -(0 - 1 + (u : ℝ)) = 1 - (u : ℝ) by ring, ← mul_assoc, div_mul_cancel₀ _ hk.ne']
  simp only [ea]
  rwa [ek] at H

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

section
/-!
# Distances of individual leaves

Use two inner arms and one outer arm, all of the same length.
Move the inward radius to the corner of the limiting profile.
The cost of the perturbation on the second inner arm then vanishes.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Filter
open scoped Topology

/-- A scalar squeeze for the distance at a nongeneric parameter. -/
theorem zoom_leaf {R : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    {e t : ℕ → ℚ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (he : ∀ n, 0 < e n)
    (he0 : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r))
    (hlim : ∀ u : ℚ, Tendsto (fun n => f n * R ↑(t n + e n * u)) atTop
      (𝓝 (2 * max (1 - (u : ℝ)) 0)))
    (u : ℚ) (d : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n ≤ R ↑(t n + e n * u) ∧
      ∀ s : ℚ, 0 < s → s < t n + e n * u →
        3 * R ↑(t n + e n * u) ≤ 2 * R ↑(t n + e n * u + s) + R ↑(t n + e n * u - s) + d n) :
    Tendsto (fun n => f n * d n) atTop (𝓝 (2 * max (1 - (u : ℝ)) 0)) := by
  have hu : ∀ᶠ n in atTop, f n * d n ≤ f n * R ↑(t n + e n * u) :=
    hd.mono fun n hn => mul_le_mul_of_nonneg_left hn.2.1 (hf n)
  rcases le_or_gt 1 u with hge | hlt
  · have h : (1 : ℝ) ≤ u := by exact_mod_cast hge
    have hl := hlim u
    rw [max_eq_right (sub_nonpos.mpr h), mul_zero] at hl ⊢
    exact squeeze_zero' (hd.mono fun n hn => mul_nonneg (hf n) hn.1) hu hl
  let v := 2 * u - 1
  let w (a : ℚ) (n : ℕ) := f n * R ↑(t n + e n * a)
  have hlow : Tendsto (fun n => 3 * w u n - 2 * w 1 n - w v n) atTop
      (𝓝 (2 * max (1 - (u : ℝ)) 0)) := by
    have h := (((hlim u).const_mul 3).sub ((hlim 1).const_mul 2)).sub (hlim v)
    have hv : (v : ℝ) = 2 * u - 1 := by simp [v]
    have hh : (u : ℝ) < 1 := by exact_mod_cast hlt
    convert h using 1
    rw [hv, Rat.cast_one, sub_self, max_self, max_eq_left (by linarith : 0 ≤ 1 - (u : ℝ)),
      max_eq_left (by linarith : 0 ≤ 1 - (2 * (u : ℝ) - 1))]
    congr 1
    ring
  have hrad : Tendsto (fun n => ((t n + e n * v : ℚ) : ℝ)) atTop (𝓝 r) := by
    simpa only [Rat.cast_add, Rat.cast_mul, zero_mul, add_zero] using ht.add (he0.mul_const (v : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (hlim u) ?_ hu
  filter_upwards [hd, hrad.eventually_const_lt hr] with n hn hv
  let s := e n * (1 - u)
  have h₁ : t n + e n * u + s = t n + e n * 1 := by unfold s; ring
  have h₂ : t n + e n * u - s = t n + e n * v := by unfold s v; ring
  have hpos : 0 < t n + e n * v := by exact_mod_cast hv
  have h := hn.2.2 s (mul_pos (he n) (sub_pos.mpr hlt)) (sub_pos.mp (h₂.symm ▸ hpos))
  rw [h₁, h₂] at h
  unfold w
  linarith only [mul_le_mul_of_nonneg_left h (hf n)]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-!
# The translation groups of valuation disks

Use multiplicative notation for the additive group of the open
valuation disk to apply the metric group-action lemmas.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

open Filter
open scoped Topology

def disk (E : Type*) [Field E] : AddSubgroup (K0 E) where
  carrier := {z | 0 < val E z}
  zero_mem' := by simp
  add_mem' := (val E).map_lt_add
  neg_mem' {z} h := by simpa using h

abbrev G (E : Type*) [Field E] := Multiplicative (disk E)

variable {E : Type*} [Field E]

def idx (g : G E) : K0 E := (Multiplicative.toAdd g : disk E).val

def shift (z : K0 E) : G E := if h : 0 < val E z then Multiplicative.ofAdd ⟨z, h⟩ else 1

theorem idx_pos (g : G E) : 0 < val E (idx g) := (Multiplicative.toAdd g).property

@[simp] theorem idx_one : idx (1 : G E) = 0 := rfl
@[simp] theorem idx_mul (g h : G E) : idx (g * h) = idx g + idx h := rfl
@[simp] theorem idx_inv (g : G E) : idx g⁻¹ = -idx g := rfl

theorem idx_injective : Function.Injective (idx (E := E)) := by
  intro a b h
  exact Multiplicative.toAdd.injective (Subtype.ext h)

@[simp] theorem idx_shift {z : K0 E} (h : 0 < val E z) : idx (shift z) = z := by
  rw [shift, dif_pos h]
  rfl

@[simp] theorem shift_idx (g : G E) : shift (idx g) = g :=
  idx_injective (idx_shift (idx_pos g))

@[simp] theorem shift_zero : shift (0 : K0 E) = 1 := shift_idx 1

theorem shift_add {x y : K0 E} (hx : 0 < val E x) (hy : 0 < val E y) :
    shift (x + y) = shift x * shift y := by
  apply idx_injective
  simp [idx_shift ((val E).map_lt_add hx hy), hx, hy]

def level (E : Type*) [Field E] (r : ℝ) : Subgroup (G E) where
  carrier := {g | ∃ q : ℚ, r ≤ q ∧ ↑q ≤ val E (idx g)}
  one_mem' := by
    obtain ⟨q, hq⟩ := exists_rat_gt r
    exact ⟨q, hq.le, by simp⟩
  inv_mem' := by
    rintro g ⟨q, hq, hm⟩
    exact ⟨q, hq, by simpa using hm⟩
  mul_mem' := by
    rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    refine ⟨min p q, by rw [Rat.cast_min]; exact le_min hp hq, ?_⟩
    exact (val E).map_le_add ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans ha)
      ((WithTop.coe_le_coe.mpr (min_le_right _ _)).trans hb)

theorem level_anti : Antitone (level E) := by
  rintro s t h g ⟨q, hq, hg⟩
  exact ⟨q, h.trans hq, hg⟩

theorem mem_level (q : ℚ) (g : G E) : g ∈ level E q ↔ ↑q ≤ val E (idx g) := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact (WithTop.coe_le_coe.mpr (Rat.cast_le.mp hr)).trans h
  · exact fun h => ⟨q, le_rfl, h⟩

def zoom (e t₀ : ℚ) (he : 0 < e) (z : K0 E) : K0 E := t t₀ * dilate e he z

theorem val_zoom (e t₀ : ℚ) (he : 0 < e) {z : K0 E} {s : ℚ} (hz : val E z = ↑s) :
    val E (zoom e t₀ he z) = ↑(t₀ + e * s) := by
  simp [zoom, val_dilate, hz]

theorem zoom_pos {r : ℝ} (hr : 0 < r) {e t₀ : ℕ → ℚ} (he : ∀ n, 0 < e n)
    (he0 : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (t₀ n : ℝ)) atTop (𝓝 r)) (z : K0 E) :
    ∀ᶠ n in atTop, 0 < val E (zoom (e n) (t₀ n) (he n) z) := by
  by_cases h : z = 0
  · simp [zoom, h]
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ((val E).ne_top_iff.mpr h)
  have H : Tendsto (fun n => ((t₀ n + e n * s : ℚ) : ℝ)) atTop (𝓝 r) := by
    simpa only [Rat.cast_add, Rat.cast_mul, zero_mul, add_zero] using ht.add (he0.mul_const (s : ℝ))
  filter_upwards [H.eventually_const_lt hr] with n hn
  rw [val_zoom _ _ _ hs.symm]
  exact_mod_cast hn

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-!
# Wire tests imply radial estimates

Specialization permits using any integral parameter on the left.
There is no need to choose the same generic parameter in every test.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

variable {E X : Type*} [Field E] [MetricSpace X] [MulAction (G E) X]

def cost (A : X) (z : K0 E) : ℝ := dist A (shift z • A)
def profile (E : Type*) [Field E] [MulAction (G E) X] (A : X) (q : ℝ) : ℝ :=
  displacement (level E q) A

/-- The one-inner-arm and equal-length two-inner-arm distance tests. -/
structure RadialStars (E X : Type*) [Field E] [MetricSpace X] [MulAction (G E) X] : Prop where
  secant : ∀ (A : X) (a b c : ℚ), 0 < a → a < b → b < c → ∀ w : K0 E, 0 ≤ val E w →
    ∃ u : K0 E, 0 ≤ val E u ∧
      ((c : ℝ) - a) * cost A (t b * w) ≤ ((c : ℝ) - b) * cost A (t a * u) + ((b : ℝ) - a) * cost A (t c * u)
  branch : ∀ (A : X) (q s : ℚ), 0 < s → s < q → ∀ w v : K0 E, 0 ≤ val E w → val E v = 0 →
    ∃ u : K0 E, 0 ≤ val E u ∧ 3 * cost A (t q * w) ≤ cost A (t (q + s) * u) +
      cost A (t q * (v + t s * u)) + cost A (t (q - s) * u)

theorem scaled_le (q : ℚ) {z : K0 E} (hz : 0 ≤ val E z) :
    ↑q ≤ val E (t q * z) := by
  rw [AddValuation.map_mul, val_t]
  exact le_add_of_nonneg_right hz

theorem scaled_pos {q : ℚ} (hq : 0 < q) {z : K0 E} (hz : 0 ≤ val E z) :
    0 < val E (t q * z) :=
  (WithTop.coe_pos.mpr hq).trans_le (scaled_le q hz)

theorem unscale (q : ℚ) (z : K0 E) : t q * (t (-q) * z) = z := by
  rw [← mul_assoc, ← t_add, add_neg_cancel, t_zero, one_mul]

theorem le_unscale {q : ℚ} {z : K0 E} (hz : ↑q ≤ val E z) :
    0 ≤ val E (t (-q) * z) := by
  rw [AddValuation.map_mul, val_t]
  have h := add_le_add_right hz ((-q : ℚ) : WithTop ℚ)
  rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero] at h
  exact h

theorem profile_le {A : X} {q : ℚ} {L : ℝ}
    (h : ∀ u : K0 E, 0 ≤ val E u → cost A (t q * u) ≤ L) : profile E A q ≤ L := by
  apply displacement_le
  intro g hg
  have h' := h _ (le_unscale ((mem_level q g).mp hg))
  simpa only [unscale, cost, shift_idx] using h'

theorem cost_le {A : X} {q : ℚ} (hq : 0 < q) {z : K0 E} (hz : ↑q ≤ val E z)
    {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M) : cost A z ≤ profile E A q := by
  apply le_displacement (fun _ _ => hM _ _)
  rw [mem_level, idx_shift ((WithTop.coe_pos.mpr hq).trans_le hz)]
  exact hz

theorem RadialStars.secants (h : RadialStars E X) {M : ℝ}
    (hM : ∀ x y : X, dist x y ≤ M) (A : X) : RationalSecants (profile E A) := by
  intro a b c ha hab hbc
  have h₁ : (a : ℝ) < b := Rat.cast_lt.mpr hab
  have h₂ : (b : ℝ) < c := Rat.cast_lt.mpr hbc
  rw [mul_comm, ← le_div_iff₀ (sub_pos.mpr (h₁.trans h₂))]
  apply profile_le
  intro w hw
  obtain ⟨u, hu, hs⟩ := h.secant A a b c ha hab hbc w hw
  rw [le_div_iff₀ (sub_pos.mpr (h₁.trans h₂)), mul_comm]
  exact hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left (cost_le ha (scaled_le a hu) hM) (sub_nonneg.mpr h₂.le))
    (mul_le_mul_of_nonneg_left (cost_le (ha.trans (hab.trans hbc)) (scaled_le c hu) hM)
      (sub_nonneg.mpr h₁.le)))

variable [IsIsometricSMul (G E) X]

theorem cost_add (A : X) {a b : K0 E} (ha : 0 < val E a) (hb : 0 < val E b) :
    cost A (a + b) ≤ cost A a + cost A b := by
  unfold cost
  rw [shift_add ha hb, mul_smul]
  simpa only [dist_smul] using dist_triangle A (shift a • A) (shift a • shift b • A)

theorem RadialStars.star (h : RadialStars E X) {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M)
    (A : X) {q s : ℚ} (hs : 0 < s) (hsq : s < q) {z : K0 E} (hz : val E z = ↑q) :
    3 * profile E A q ≤ 2 * profile E A ↑(q + s) + profile E A ↑(q - s) + cost A z := by
  have hq := hs.trans hsq
  let v := t (-q) * z
  have hv : val E v = 0 := by
    unfold v
    rw [AddValuation.map_mul, val_t, hz, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  rw [mul_comm 3, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  apply profile_le
  intro w hw
  obtain ⟨u, hu, h'⟩ := h.branch A q s hs hsq w v hw hv
  have heq : t q * (v + t s * u) = z + t (q + s) * u := by
    rw [mul_add, t_add, mul_assoc, show t q * v = z from unscale q z]
  rw [heq] at h'
  have he := cost_add A (hz.symm ▸ WithTop.coe_pos.mpr hq) (scaled_pos (add_pos hq hs) hu)
  have hi := cost_le (A := A) (add_pos hq hs) (scaled_le (q + s) hu) hM
  have ho := cost_le (A := A) (sub_pos.mpr hsq) (scaled_le (q - s) hu) hM
  linarith only [h', he, hi, ho]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! The generic rate and comparisons along a single arm. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

variable {F : Type} [Field F] {E : Type*} [Field E]

structure Branches (E : Type*) [Field E] where
  pos : Four (K0 E)
  integral : ∀ i, 0 ≤ val E (pos i)
  separate : ∀ i j, i ≠ j → val E (pos i - pos j) = 0

instance [Infinite E] : Nonempty (Branches E) := by
  let e := Infinite.natEmbedding E
  refine ⟨fun i => C (e i.val), fun i => ?_, fun i j h => ?_⟩
  · by_cases h : e i.val = 0 <;> simp [h]
  · rw [← map_sub, val_C (sub_ne_zero.mpr (e.injective.ne (Fin.val_injective.ne h)))]

namespace Branches

variable (B : Branches E) (H : MotionTree F E)

def pts (z : K0 E) : Four (K0 E) := fun i => if i = 3 then z else B.pos i

def rate (z : K0 E) (l : Four ℚ) := H.rate (B.pts z) l

theorem rate_nonneg (z : K0 E) (l : Four ℚ) (hl : ∀ i, l i ≤ 1) :
    0 ≤ B.rate H z l := H.nonneg _ _ hl

theorem bound {z : K0 E} (h : 0 ≤ val E z) {l : ℚ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    B.rate H z (fun _ => l) ≤ 6 * (l : ℝ) := by
  have hi (i) : 0 ≤ val E (B.pts z i) := by unfold pts; split <;> first | exact h | exact B.integral _
  have hb (i j) : diskGap (B.pts z i) (B.pts z j) l l ≤ 2 * l := by
    have he := gap_bound hl hl zero_le_one
      ((le_min (hi i) (hi j)).trans ((val E).map_sub _ _))
    linarith
  refine (H.path _ _ (fun _ => hl') 0 1 2 3 (by decide)).trans ?_
  exact_mod_cast (show diskGap (B.pts z 0) (B.pts z 1) l l +
    diskGap (B.pts z 1) (B.pts z 2) l l + diskGap (B.pts z 2) (B.pts z 3) l l ≤ 6 * l by
    linarith only [hb 0 1, hb 1 2, hb 2 3])

def generic (l : ℚ) := sSup {r | ∃ z, 0 ≤ val E z ∧ B.rate H z (fun _ => l) = r}

theorem generic_le {l : ℚ} {D : ℝ} (h : ∀ z, 0 ≤ val E z → B.rate H z (fun _ => l) ≤ D) :
    B.generic H l ≤ D :=
  csSup_le ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

theorem le_generic {l : ℚ} (hl : 0 ≤ l) (hl' : l ≤ 1) {z : K0 E} (hz : 0 ≤ val E z) :
    B.rate H z (fun _ => l) ≤ B.generic H l :=
  le_csSup ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact B.bound H hz hl hl'⟩ ⟨z, hz, rfl⟩

def X (l : ℚ) := B.generic H l / (2 * (l : ℝ))

theorem generic_eq {l : ℚ} (hl : 0 < l) : B.generic H l = 2 * (l : ℝ) * B.X H l := by
  unfold X
  rw [mul_div_cancel₀ _ (by positivity)]

private theorem radial {l L : ℚ} (hl : 0 < l) (h : l ≤ L) (hL : L ≤ 1)
    {z : K0 E} (hz : 0 ≤ val E z) :
    B.rate H z (fun _ => l) ≤ (l : ℝ) / L * B.rate H z (fun _ => L) := by
  have hp := hl.trans_le h
  have hch := H.chord (B.pts z) (B.pts z) (B.pts z) (fun _ => 0) (fun _ => L) (fun _ => l)
    (fun _ => zero_le_one) (fun _ => hL) (fun _ => h.trans hL) (l / L) (by positivity)
    ((div_le_one hp).mpr h) (fun i => by
      rw [gap_same _ hl.le zero_le_one, gap_same _ hp.le zero_le_one, sub_zero, sub_zero,
        div_mul_cancel₀ _ hp.ne']) (fun i => by
      rw [gap_same _ h (h.trans hL), gap_same _ hp.le zero_le_one, sub_zero, sub_mul, one_mul,
        div_mul_cancel₀ _ hp.ne'])
  have hzero : H.rate (B.pts z) (fun _ => 0) = 0 := le_antisymm
    (by simpa [rate] using B.bound H hz (l := 0) le_rfl zero_le_one) (H.nonneg _ _ fun _ => zero_le_one)
  simpa only [hzero, mul_zero, zero_add, Rat.cast_div, rate] using hch

theorem monotone_X : MonotoneOn (B.X H) (Set.Ioc 0 1) := by
  intro l hl L hL h
  have hbound : B.generic H l ≤ (l : ℝ) / L * B.generic H L := by
    refine B.generic_le H fun z hz => (B.radial H hl.1 h hL.2 hz).trans ?_
    exact mul_le_mul_of_nonneg_left (B.le_generic H hL.1.le hL.2 hz)
      (div_nonneg (Rat.cast_nonneg.mpr hl.1.le) (Rat.cast_nonneg.mpr hL.1.le))
  rw [B.generic_eq H hl.1, B.generic_eq H hL.1] at hbound
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.1
  have he : (l : ℝ) / L * (2 * L * B.X H L) = 2 * l * B.X H L := by field_simp
  rw [he] at hbound
  exact le_of_mul_le_mul_left hbound (mul_pos (by norm_num) (Rat.cast_pos.mpr hl.1))

theorem star {n : ℕ} (a b : K0 E) (c : Fin n → K0 E)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j)
    (l : Four ℚ) (k : Option (Fin n) → Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hk : ∀ j i, k j i ≤ 1)
    (harmonic : ∀ i, ∑ j, (k j i - l i) / r j = 0) (v : K0 E) (hv : 0 ≤ val E v) :
    ∃ u : Option (Fin n) → K0 E, (∀ j, 0 ≤ val E (u j)) ∧
      0 ≤ ∑ j, (B.rate H (a + b * armEnd c r (u j) j) (k j) - B.rate H (a + b * v) l) / (r j : ℝ) := by
  let w : Four (K0 E) := fun i => if i = 3 then b else 0
  have he (u : K0 E) : diskAffine (B.pts a) w u = B.pts (a + b * u) := by
    funext i
    by_cases hi : i = 3 <;> simp [hi, diskAffine, pts, w]
  simpa only [he, rate] using H.star (B.pts a) w c hc hd r hr l k hl hk harmonic v hv

theorem ray {a : K0 E} {r t₁ t₂ : ℚ} (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (l k m : Four ℚ) (hl : ∀ i, l i ≤ 1) (hk : ∀ i, k i ≤ 1) (hm : ∀ i, m i ≤ 1)
    (harmonic : ∀ i, (k i - l i) * t₂ + (m i - l i) * t₁ = 0)
    {v : K0 E} (hv : 0 ≤ val E v) :
    ∃ u w : K0 E, 0 ≤ val E u ∧ 0 ≤ val E w ∧
      ((t₁ : ℝ) + t₂) * B.rate H (a + t r * v) l ≤
        t₂ * B.rate H (a + t (r + t₁) * u) k + t₁ * B.rate H (a + t (r - t₂) * w) m := by
  let s : Option (Fin 1) → ℚ := fun j => j.elim t₂ (fun _ => t₁)
  let d : Option (Fin 1) → Four ℚ := fun j => j.elim m (fun _ => k)
  have he i : ∑ j, (d j i - l i) / s j = 0 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, s, d, Option.elim_none, Option.elim_some]
    field_simp
    linarith only [harmonic i]
  obtain ⟨u, hu, hw⟩ := B.star H a (t r) (fun _ : Fin 1 => 0) (by simp)
    (fun i j h => (h (Subsingleton.elim _ _)).elim) s (by rintro (_|j) <;> assumption) l d hl
    (by rintro (_|j) <;> assumption) he v hv
  refine ⟨u (some 0), u none, hu _, hu _, ?_⟩
  simp only [Fintype.sum_option, Fin.sum_univ_one, s, d, Option.elim_none, Option.elim_some, armEnd,
    zero_add, ← mul_assoc, ← t_add, ← sub_eq_add_neg] at hw
  have h₁' : (0 : ℝ) < t₁ := Rat.cast_pos.mpr h₁
  have h₂' : (0 : ℝ) < t₂ := Rat.cast_pos.mpr h₂
  field_simp at hw
  linarith only [hw]

end Branches
end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! The three collision arms and their two-pair endpoints. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Branches

open Spectral
variable {F : Type} [Field F] {E : Type*} [Field E] (B : Branches E) (H : MotionTree F E)

def depth (j : Fin 4) (l r : ℚ) : Four ℚ :=
  fun i => if i = j ∨ i = 3 then l + r / 2 else l - r / 2

theorem depth_le (j : Fin 4) {l r : ℚ} (hu : l ≤ 1 / 2) (h : r ∈ Set.Icc 0 (2 * l)) :
    ∀ i, depth j l r i ≤ 1 := by
  intro i
  unfold depth
  split <;> linarith [h.1, h.2]

theorem merged (j : Fin 4) (hj : j ≠ 3) {l : ℚ} (hl : l ∈ Set.Ioc 0 (1 / 2))
    (u : K0 E) (hu : 0 ≤ val E u) :
    B.rate H (B.pos j + t (2 * l) * u) (depth j l (2 * l)) ≤ 2 * (l : ℝ) := by
  obtain ⟨a, b, ha, hb, ha', hb', he⟩ :
      ∃ a b : Fin 4, a ≠ j ∧ b ≠ j ∧ a ≠ 3 ∧ b ≠ 3 ∧ ({a, b, j, 3} : Finset (Fin 4)) = Finset.univ := by
    fin_cases j
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 1, by decide⟩
    · exact (hj rfl).elim
  let z := B.pos j + t (2 * l) * u
  have hL : 2 * l ≤ 1 := by linarith [hl.2]
  have hpos : 0 ≤ 2 * l := by linarith [hl.1]
  have hab : diskGap (B.pos a) (B.pos b) 0 0 = 0 := by
    rw [gap_of_le le_rfl ((le_min (B.integral a) (B.integral b)).trans ((val E).map_sub _ _))
      zero_le_one, sub_self]
  have hbj : diskGap (B.pos b) (B.pos j) 0 (2 * l) = 2 * l := by
    rw [gap_of_le hpos (by simp [B.separate b j hb]) zero_le_one, sub_zero]
  have hjz : diskGap (B.pos j) z (2 * l) (2 * l) = 0 := by
    rw [gap_symm, gap_of_le le_rfl (by simpa [z] using scaled_le (2 * l) hu) hL, sub_self]
  have hp := H.path (B.pts z) (depth j l (2 * l)) (depth_le j hl.2 ⟨hpos, le_rfl⟩) a b j 3 he
  simpa [pts, depth, ha, hb, ha', hb', hj, ← two_mul, hab, hbj, hjz, rate] using hp

private theorem displacement (i j : Fin 4) (hij : i ≠ j) {r : ℚ} (hr : 0 < r) :
    val E (B.pos i - (B.pos j + t r)) = 0 := by
  rw [show B.pos i - (B.pos j + t r) = (B.pos i - B.pos j) + (-t r) by ring]
  have h : val E (B.pos i - B.pos j) < val E (-t r) := by
    rw [B.separate i j hij, AddValuation.map_neg, val_t]
    exact WithTop.coe_pos.mpr hr
  rw [AddValuation.map_add_of_distinct_val _ h.ne, min_eq_left h.le, B.separate i j hij]

theorem collision_point {l h : ℚ} (hl : l ∈ Set.Ioc 0 (1 / 2)) (hh : h ∈ Set.Ioc 0 (2 * l)) :
    ∃ z : K0 E, val E (B.pos 0 - z) = 0 ∧ val E (B.pos 1 - z) = 0 ∧ val E (B.pos 2 - z) = ↑(2 * l - h) ∧
      B.rate H z (depth 2 l (2 * l - h)) ≤ 2 * (l : ℝ) + h * (B.X H l - 1) := by
  let r := 2 * l - h
  have hr : 0 ≤ r := sub_nonneg.mpr hh.2
  have hu : r ≤ 2 * l := sub_le_self _ hh.1.le
  let k := depth 2 l r
  have hk : ∀ i, k i ≤ 1 := depth_le _ hl.2 ⟨hr, hu⟩
  have hl' : l ≤ 1 := by linarith [hl.2]
  change ∃ z, _ ∧ _ ∧ val E (B.pos 2 - z) = ↑r ∧ B.rate H z k ≤ _
  rcases hr.eq_or_lt with he | he
  · have hk₀ : k = fun _ => l := by ext; simp [k, depth, ← he]
    refine ⟨B.pos 3, B.separate _ _ (by decide), B.separate _ _ (by decide), by simp [← he, B.separate 2 3 (by decide)], ?_⟩
    rw [hk₀, show h = 2 * l by unfold r at he; linarith]
    have H' := B.le_generic H hl.1.le hl' (B.integral 3)
    rw [B.generic_eq H hl.1] at H'
    push_cast
    linarith only [H']
  · refine ⟨B.pos 2 + t r, B.displacement 0 2 (by decide) he, B.displacement 1 2 (by decide) he, by simp, ?_⟩
    obtain ⟨u, w, hu', hw, e⟩ := B.ray H (a := B.pos 2) (r := r) hh.1 he k (depth 2 l (2 * l))
      (fun _ => l) hk (depth_le _ hl.2 ⟨by linarith [hl.1], le_rfl⟩) (fun _ => hl')
      (fun i => by unfold k depth; split <;> unfold r <;> ring) (v := 1) (by simp)
    rw [show r + h = 2 * l by unfold r; ring, sub_self, t_zero, one_mul, mul_one] at e
    have h₁ := B.merged H 2 (by decide) hl u hu'
    have h₂ := B.le_generic H hl.1.le hl' ((le_min (B.integral 2) hw).trans ((val E).map_add _ _))
    rw [B.generic_eq H hl.1] at h₂
    have hi := e.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (Rat.cast_nonneg.mpr hr))
      (mul_le_mul_of_nonneg_left h₂ (Rat.cast_nonneg.mpr hh.1.le)))
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * l by exact_mod_cast (show 0 < 2 * l by linarith [hl.1]))
    rw [show (r : ℝ) = 2 * l - h by simp [r]] at hi
    linarith only [hi]


end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Branches
end

/-! A shrinking outer arm is controlled by a larger generic placement. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Branches

variable {F : Type} [Field F] {E : Type*} [Field E] (B : Branches E) (H : MotionTree F E)

def outer (l r : ℚ) : Four ℚ := fun i => if i = 3 then l - 2 * r else l

def Y (l : ℚ) := B.rate H 0 (outer l l) / (2 * (l : ℝ))

theorem outer_le {l r : ℚ} (hl : l ≤ 1) (hr : 0 ≤ r) : ∀ i, outer l r i ≤ 1 := by
  intro i
  unfold outer
  split <;> linarith

theorem outer_bound {l : ℚ} (hl : l ∈ Set.Ioc 0 1) :
    B.rate H 0 (outer l l) ≤ 6 * (l : ℝ) := by
  have hh (i j : Fin 4) : diskGap (B.pos i) (B.pos j) l l ≤ 2 * l := by
    have e := gap_bound hl.1.le hl.1.le zero_le_one
      ((le_min (B.integral i) (B.integral j)).trans ((val E).map_sub _ _))
    linarith
  have h : diskGap (B.pos 2) 0 l (-l) ≤ 2 * l := by
    have hv : ((-l : ℚ) : WithTop ℚ) ≤ val E (B.pos 2 - 0) := by
      rw [sub_zero]
      exact (WithTop.coe_le_coe.mpr (neg_nonpos.mpr hl.1.le)).trans (B.integral _)
    have := gap_bound (by linarith [hl.1] : -l ≤ l) le_rfl (by linarith [hl.1]) hv
    linarith
  have hp := H.path (B.pts 0) (outer l l) (outer_le hl.2 hl.1.le) 0 1 2 3 (by decide)
  change B.rate H 0 (outer l l) ≤
    (diskGap (B.pos 0) (B.pos 1) l l + diskGap (B.pos 1) (B.pos 2) l l +
      diskGap (B.pos 2) 0 l (l - 2 * l) : ℚ) at hp
  rw [show l - 2 * l = -l by ring] at hp
  exact hp.trans (by exact_mod_cast (show _ ≤ 6 * l by linarith only [hh 0 1, hh 1 2, h]))

theorem outer_merge {l : ℚ} (hl : l ∈ Set.Ioc 0 1) (u : K0 E) (hu : 0 ≤ val E u) :
    B.rate H (t (-l) * u) (outer l l) ≤ B.rate H 0 (outer l l) := by
  apply H.same _ _ _ (outer_le hl.2 hl.1.le)
  intro i
  by_cases hi : i = 3
  · simpa only [pts, outer, if_pos hi, sub_zero, show l - 2 * l = -l by ring] using scaled_le (-l) hu
  · simp [pts, hi]

private theorem outer_radial {l L : ℚ} (hl : 0 < l) (h : l < L) (hL : L ≤ 1) :
    B.rate H 0 (outer l l) ≤ (l : ℝ) / L * B.rate H (t (-l)) (outer L l) := by
  have hp := hl.trans h
  have hl' := h.le.trans hL
  have h₁ (i : Fin 4) : diskGap (B.pts 0 i) (B.pts 0 i) 0 (outer l l i) = l := by
    by_cases hi : i = 3
    · rw [outer, if_pos hi, gap_symm, gap_same _ (by linarith) (by linarith)]
      ring
    · rw [outer, if_neg hi, gap_same _ hl.le zero_le_one, sub_zero]
  have hv : val E (0 - t (-l)) = ↑(-l) := by rw [zero_sub, AddValuation.map_neg, val_t]
  have h₂ (i : Fin 4) : diskGap (B.pts 0 i) (B.pts (t (-l)) i) 0 (outer L l i) = L := by
    by_cases hi : i = 3
    · simp only [pts, outer, if_pos hi]
      rw [gap_branch (by linarith) (by linarith) hv]
      ring
    · simp only [pts, outer, if_neg hi, gap_same _ hp.le zero_le_one, sub_zero]
  have h₃ (i : Fin 4) :
      diskGap (B.pts 0 i) (B.pts (t (-l)) i) (outer l l i) (outer L l i) = L - l := by
    by_cases hi : i = 3
    · simp only [pts, outer, if_pos hi]
      rw [gap_branch (by linarith) (by linarith) hv]
      ring
    · simp only [pts, outer, if_neg hi, gap_same _ h.le hl']
  have hch := H.chord (B.pts 0) (B.pts (t (-l))) (B.pts 0) (fun _ => 0) (outer L l) (outer l l)
    (fun _ => zero_le_one) (outer_le hL hl.le) (outer_le hl' hl.le) (l / L)
    (by positivity) ((div_le_one hp).mpr h.le)
    (fun i => by rw [h₁, h₂, div_mul_cancel₀ _ hp.ne'])
    (fun i => by rw [h₃, h₂, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne'])
  have he : H.rate (B.pts 0) (fun _ => 0) = 0 := le_antisymm
    (by simpa [rate] using B.bound H (z := 0) (by simp) (l := 0) le_rfl zero_le_one)
    (H.nonneg _ _ fun _ => zero_le_one)
  simpa only [he, mul_zero, zero_add, Rat.cast_div, rate] using hch

theorem negative_limit {L : ℚ} (hL : L ∈ Set.Ioc 0 1) (δ : ℝ) (hd : 0 < δ) :
    ∃ r : ℚ, 0 < r ∧ ∀ l ∈ Set.Ioc 0 r, B.Y H l ≤ B.X H L + δ := by
  have hpos : (0 : ℝ) < L := Rat.cast_pos.mpr hL.1
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min hpos (by positivity : (0 : ℝ) < L * δ / 3))
  refine ⟨r, Rat.cast_pos.mp hr, fun l hl => ?_⟩
  have he := (Rat.cast_le.mpr hl.2 : (l : ℝ) ≤ r).trans_lt hr'
  have h : l < L := Rat.cast_lt.mp (he.trans_le (min_le_left _ _))
  have hs : (l : ℝ) < L * δ / 3 := he.trans_le (min_le_right _ _)
  have hp : (0 : ℝ) < l := Rat.cast_pos.mpr hl.1
  obtain ⟨u, v, hu, hv, hb⟩ := B.ray H (a := 0) (r := -l) hl.1 (sub_pos.mpr h)
    (outer L l) (fun _ => L) (outer L L) (outer_le hL.2 hl.1.le) (fun _ => hL.2)
    (outer_le hL.2 hL.1.le) (fun i => by unfold outer; split <;> ring) (v := 1) (by simp)
  simp only [zero_add, mul_one, neg_add_cancel, t_zero, one_mul, show -l - (L - l) = -L by ring,
    Rat.cast_sub, add_sub_cancel] at hb
  have hi := B.le_generic H hL.1.le hL.2 hu
  have hj := (B.outer_merge H hL v hv).trans (B.outer_bound H hL)
  have hx : 0 ≤ B.generic H L := (B.rate_nonneg H _ _ (fun _ => hL.2)).trans hi
  have hu' := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (Rat.cast_le.mpr h.le : (l : ℝ) ≤ L))
  have hv' := mul_le_mul_of_nonneg_left hj hp.le
  have hm : B.rate H (t (-l)) (outer L l) ≤ B.generic H L + 6 * l := by
    refine le_of_mul_le_mul_left ?_ hpos
    linarith only [hb, hu', hv', mul_nonneg hp.le hx]
  have hb' := (B.outer_radial H hl.1 h hL.2).trans
    (mul_le_mul_of_nonneg_left hm (div_nonneg hp.le hpos.le))
  rw [B.generic_eq H hL.1] at hb'
  unfold Y
  rw [div_le_iff₀ (by positivity)]
  refine hb'.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left hs.le hp.le]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Branches
end

/-! Applying the submean test on the collision, unused, and outer arms. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

variable {F : Type} [Field F] {E : Type*} [Field E]

namespace Branches

variable (B : Branches E) (H : MotionTree F E)

private def lengths (l : ℚ) : Option (Fin 4) → ℚ
  | none => l
  | some j => if j = 3 then l else 2 * l

private def depths (l : ℚ) : Option (Fin 4) → Four ℚ
  | none => outer l l
  | some j => if j = 3 then fun _ => 3 * l / 2 else depth j l (2 * l)

private theorem weights {l : ℚ} (hl : 0 < l) (i : Fin 4) :
    ∑ j, (depths l j i - l) / lengths l j = 0 := by
  rw [Fintype.sum_option, Fin.sum_univ_four]
  fin_cases i <;> simp [depths, lengths, depth, outer] <;> field_simp <;> ring

private theorem scalar_star {l a b c d e f : ℝ} (hl : 0 < l)
    (h : 0 ≤ (b - a) / l + ((c - a) / (2 * l) + (d - a) / (2 * l) + (e - a) / (2 * l) + (f - a) / l)) :
    7 * a ≤ 2 * b + c + d + e + 2 * f := by
  field_simp at h
  linarith only [h]

theorem five_arms {l : ℚ} (hl : l ∈ Set.Ioc 0 (1 / 2)) :
    7 * B.X H l ≤ 3 + 2 * B.Y H l + 3 * B.X H (3 * l / 2) := by
  have hl' : l ∈ Set.Ioc 0 1 := ⟨hl.1, by linarith [hl.2]⟩
  have hL : 3 * l / 2 ∈ Set.Ioc 0 1 := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hp : (0 : ℝ) < l := Rat.cast_pos.mpr hl.1
  have hr : ∀ j, 0 < lengths l j := by
    rintro (_|j)
    · exact hl.1
    · simp only [lengths]
      split <;> linarith [hl.1]
  have hk : ∀ j i, depths l j i ≤ 1 := by
    rintro (_|j) i
    · exact outer_le hl'.2 hl.1.le _
    · simp only [depths]
      split
      · exact hL.2
      · exact depth_le _ hl.2 ⟨by linarith [hl.1], le_rfl⟩ _
  have h : B.generic H l ≤ (2 * B.rate H 0 (outer l l) + 6 * l + 2 * B.generic H (3 * l / 2)) / 7 := by
    apply B.generic_le H
    intro v hv
    obtain ⟨u, hu, he⟩ := B.star H 0 1 B.pos B.integral B.separate (lengths l) hr
      (fun _ => l) (depths l) (fun _ => hl'.2) hk (weights hl.1) v hv
    simp only [Fintype.sum_option, Fin.sum_univ_four, one_mul, zero_add,
      armEnd, lengths, depths, Fin.reduceEq, ↓reduceIte, Rat.cast_mul, Rat.cast_ofNat] at he
    have h₀ := B.merged H 0 (by decide) hl _ (hu (some 0))
    have h₁ := B.merged H 1 (by decide) hl _ (hu (some 1))
    have h₂ := B.merged H 2 (by decide) hl _ (hu (some 2))
    have h₃ := B.le_generic H hL.1.le hL.2
      ((le_min (B.integral 3) (scaled_pos hl.1 (hu (some 3))).le).trans ((val E).map_add _ _))
    have h₄ := B.outer_merge H hl' _ (hu none)
    linarith only [scalar_star hp he, h₀, h₁, h₂, h₃, h₄]
  rw [B.generic_eq H hl.1, B.generic_eq H hL.1,
    show B.rate H 0 (outer l l) = 2 * (l : ℝ) * B.Y H l by unfold Y; rw [mul_div_cancel₀ _ (by positivity)]] at h
  push_cast at h
  exact le_of_mul_le_mul_left (by linarith only [h]) hp

/-- The common label near the branch point has normalized price at most
three halves in the limit. An infimum avoids any derivative assumptions. -/
theorem small_X {ε : ℝ} (hε : 0 < ε) :
    ∃ l ∈ Set.Ioc 0 (1 / 2 : ℚ), B.X H l ≤ 3 / 2 + ε := by
  by_contra! lower
  let S := B.X H '' Set.Ioc 0 (1 / 2 : ℚ)
  have hs : S.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hb : 3 / 2 + ε ∈ lowerBounds S := by
    rintro _ ⟨l, hl, rfl⟩
    exact (lower l hl).le
  have he := le_csInf hs hb
  obtain ⟨_, ⟨t, ht, rfl⟩, hsmall⟩ := exists_lt_of_csInf_lt hs
    (show sInf S < sInf S + ε / 4 by linarith)
  have ht' : t ∈ Set.Ioc 0 (1 : ℚ) := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨r, hr, hr'⟩ := B.negative_limit H ht' (ε / 4) (by positivity)
  let l := min (t / 3) r
  have hl : 0 < l := lt_min (by linarith [ht.1]) hr
  have hu : l ≤ t / 3 := min_le_left _ _
  have hlt : l ∈ Set.Ioc 0 (1 / 2 : ℚ) := ⟨hl, by linarith [ht.2]⟩
  have hi : sInf S ≤ B.X H l := csInf_le ⟨_, hb⟩ ⟨l, hlt, rfl⟩
  have hy := hr' l ⟨hl, min_le_right _ _⟩
  have hx := B.monotone_X H (show 3 * l / 2 ∈ Set.Ioc 0 (1 : ℚ) by constructor <;> linarith [ht.2]) ht'
    (show 3 * l / 2 ≤ t by linarith)
  linarith only [B.five_arms H hlt, hy, hx, hi, he, hsmall, hε]

end Branches

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Prices.Motion.Zoom -/

/-! # Realizing the leaf distances as limits of translated points -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

open Filter
open scoped Topology

structure Dilation where
  e : ℕ → ℚ
  origin : ℕ → ℚ
  r : ℝ
  factor : ℕ → ℝ
  pos : ∀ n, 0 < e n
  pos_r : 0 < r
  pos_factor : ∀ n, 0 < factor n
  he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0)
  ht : Tendsto (fun n => (origin n : ℝ)) atTop (𝓝 r)

variable {E X : Type*} [Field E]

def Dilation.index (D : Dilation) (n : ℕ) (z : K0 E) : K0 E :=
  zoom (D.e n) (D.origin n) (D.pos n) z

@[simp] theorem Dilation.index_sub (D : Dilation) (n : ℕ) (z w : K0 E) :
    D.index n (z - w) = D.index n z - D.index n w := by simp [index, zoom, mul_sub]

theorem Dilation.positive (D : Dilation) (z : K0 E) :
    ∀ᶠ n in atTop, 0 < val E (D.index n z) := zoom_pos D.pos_r D.pos D.he D.ht z

variable [MetricSpace X] [MulAction (G E) X] [IsIsometricSMul (G E) X]

def Dilation.point (D : Dilation) (A : X) (n : ℕ) (z : K0 E) : X := shift (D.index n z) • A

theorem RadialStars.leaves [CompleteSpace X] (h : RadialStars E X) (C : Routing.Comparison X)
    {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M) (o : X)
    (hm : ∃ a : ℝ, 0 < a ∧ o ∉ fixed (level E a))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ b, 0 < b ∧ profile E o b < ε) :
    ∃ (A : X) (D : Dilation),
      (∀ φ : X → X, Isometry φ → φ o = o →
        Set.MapsTo φ (fixed (level E D.r)) (fixed (level E D.r)) → φ A = A) ∧
      ∀ z w : K0 E, Tendsto (fun n => D.factor n * dist (D.point A n z) (D.point A n w))
        atTop (𝓝 (diskDist (leaf z) (leaf w) : ℝ)) := by
  obtain ⟨r, A, k, hr, hk, _, hfix, hh⟩ :=
    motion_scale C (level E) (level_anti.antitoneOn _) hM (h.secants hM) o hm hs
  obtain ⟨e, t₀, he, he0, ht, hlim⟩ := hh.zoom hk
  let D : Dilation := ⟨e, t₀, r, fun n => 2 / (k * e n), he, hr,
    fun n => div_pos (by norm_num) (mul_pos hk (Rat.cast_pos.mpr (he n))), he0, ht⟩
  refine ⟨A, D, hfix, fun z w => ?_⟩
  by_cases hz : z = w
  · subst w
    simp
  obtain ⟨s, hv⟩ := WithTop.ne_top_iff_exists.mp ((val E).ne_top_iff.mpr (sub_ne_zero.mpr hz))
  rw [leaf_dist hv.symm, Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
    Rat.cast_one, Rat.cast_ofNat]
  refine zoom_leaf (R := profile E A) hr (fun n => (D.pos_factor n).le) he he0 ht hlim s _ ?_
  filter_upwards [D.positive z, D.positive w, D.positive (z - w)] with n hn hm hd
  have hval : val E (D.index n (z - w)) = ↑(t₀ n + e n * s) := val_zoom _ _ _ hv.symm
  have hq : 0 < t₀ n + e n * s := WithTop.coe_pos.mp (hval ▸ hd)
  have hshift : shift (D.index n z) = shift (D.index n w) * shift (D.index n (z - w)) := by
    rw [← shift_add hm hd, D.index_sub, add_sub_cancel]
  unfold Dilation.point
  rw [hshift, mul_smul, dist_smul, dist_comm]
  exact ⟨dist_nonneg, cost_le hq hval.ge hM, fun _ ha hb => h.star hM A ha hb hval⟩

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-!
# Sparse products with a common error space

Each output of a rectangular multiplication uses private simple
products and a linear combination of common bilinear forms.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Spectral Finset
open scoped Classical

abbrev Out (s : ℕ) := Fin s × Fin s
abbrev Leg (s j : ℕ) := Fin s × Fin j

variable {s j r p : ℕ}

def entry (F : Type) [Field F] (e : Out s) (x y : Leg s j) : F :=
  if (x.1, y.1) = e ∧ x.2 = y.2 then 1 else 0

def short (F : Type) [Field F] (u v : Out s → Fin p → Leg s j → F) (e : Out s) (x y : Leg s j) :=
  ∑ t, u e t x * v e t y

def Decodes (F : Type) [Field F] (s j r p : ℕ) : Prop :=
  ∃ (u v : Out s → Fin p → Leg s j → F) (c : Out s → Fin r → F)
    (b : Fin r → Leg s j → Leg s j → F),
    ∀ e x y, entry F e x y = short F u v e x y + ∑ t, c e t * b t x y

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

/-- Sparse private products and shared error coordinates from a finite rank formula. -/
def SparseApprox (F : Type) [Field F] : Prop :=
  ∀ n : ℕ, ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ ∀ s j r b : ℕ,
    r ≤ 2 ^ b → s * s ≤ 2 ^ b → Rectangle.RankLE F s s j r →
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ C * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * b) ∧
      Decodes F (s ^ (n + 1)) (j ^ (n + 1)) t (2 ^ (2 * b))

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-!
# Binary padding of rectangular tensor powers

Use zero for every unused column of the common factor matrix. The same
matrix on each register acts independently on each digit of every
matrix-product index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Finset Classical

variable {F : Type} [Field F] {s j r m : ℕ}

private theorem padded (hr : r ≤ 2 ^ m) (hs : s * s ≤ 2 ^ m) (h : Rectangle.RankLE F s s j r) :
    ∃ (M : Matrix (Bits m) (Bits m) F) (row : Out s → Bits m)
      (u v : Bits m → Leg s j → F), ∀ e x y,
      entry F e x y = ∑ t, M (row e) t * (u t x * v t y) := by
  obtain ⟨a, b, c, h⟩ := h
  let row : Out s ↪ Bits m := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Out, Bits] using hs))
  let col : Fin r ↪ Bits m := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Bits] using hr))
  let pad (z : Fin r → F) := Function.extend col z (fun _ => 0)
  let M := Function.extend row (fun e => pad (fun t => c t e)) (fun _ _ => 0)
  refine ⟨M, row, fun t x => pad (fun i => a i x) t, fun t y => pad (fun i => b i y.swap) t,
    fun e x y => ?_⟩
  unfold M
  rw [row.injective.extend_apply]
  let f (t : Bits m) := pad (fun i => c i e) t *
    (pad (fun i => a i x) t * pad (fun i => b i y.swap) t)
  change entry F e x y = ∑ t, f t
  calc
    _ = ∑ i, a i x * b i y.swap * c i e := by
      rw [h]
      simp [entry, Prod.ext_iff, and_assoc, and_comm]
    _ = ∑ t ∈ univ.image col, f t := by
      rw [sum_image col.injective.injOn]
      simp only [f, pad, col.injective.extend_apply, mul_comm]
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro t _ ht
      have hn : ¬ ∃ i, col i = t := by simpa using ht
      simp [f, pad, Function.extend, hn]

private def digit (s k : ℕ) : Fin (s ^ k) ≃ (Fin k → Fin s) :=
  Fintype.equivOfCardEq (by simp)

private def split {k : ℕ} (x : Leg (s ^ k) (j ^ k)) (i : Fin k) : Leg s j :=
  (digit s k x.1 i, digit j k x.2 i)

private theorem entry_prod {k : ℕ} (e : Out (s ^ k)) (x y : Leg (s ^ k) (j ^ k)) :
    entry F e x y = ∏ i, entry F (split e i) (split x i) (split y i) := by
  unfold entry
  by_cases h : (x.1, y.1) = e ∧ x.2 = y.2
  · obtain ⟨rfl, he⟩ := h
    simp [split, he]
  · rw [if_neg h]
    have hn : ∃ i, ¬ (((split x i).1, (split y i).1) = split e i ∧
        (split x i).2 = (split y i).2) := by
      by_contra! h'
      apply h
      refine ⟨Prod.ext ?_ ?_, (digit j k).injective (funext fun i => (h' i).2)⟩
      · exact (digit s k).injective (funext fun i => congrArg Prod.fst (h' i).1)
      · exact (digit s k).injective (funext fun i => congrArg Prod.snd (h' i).1)
    obtain ⟨i, hi⟩ := hn
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem padded_power (n : ℕ) (hr : r ≤ 2 ^ m) (hs : s * s ≤ 2 ^ m)
    (h : Rectangle.RankLE F s s j r) :
    ∃ (M : Matrix (Bits m) (Bits m) F) (row : Out (s ^ (n + 1)) → Registers n m)
      (u v : Registers n m → Leg (s ^ (n + 1)) (j ^ (n + 1)) → F), ∀ e x y,
      entry F e x y = ∑ t, (matPower (fun _ : Fin (n + 1) => M)) (row e) t * (u t x * v t y) := by
  obtain ⟨M, row, u, v, he⟩ := padded hr hs h
  refine ⟨M, fun e i => row (split e i), fun t x => ∏ i, u (t i) (split x i),
    fun t y => ∏ i, v (t i) (split y i), fun e x y => ?_⟩
  rw [entry_prod]
  simp only [he, Fintype.prod_sum, prod_mul_distrib, matPower]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-!
# One-sided short output sums

Duplicate the output at sites 0 and 1 while the inputs are on 2 and 3.
The resulting tensor contains two overlapping three-site labels and
an inner wire. The error space is transmitted only once across the cut.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Spectral Finset
open scoped Classical

variable {F : Type} [Field F] {s j r p : ℕ}

abbrev Both (s j : ℕ) := Out s × Fin j

private def left (x : Both s j) : Leg s j := (x.1.1, x.2)
private def right (x : Both s j) : Leg s j := (x.1.2, x.2)

private def oneSide (A : Out s → Leg s j → Leg s j → F) (x : Fin 4 → Both s j) :=
  if (x 0).1 = (x 1).1 then A (x 0).1 (left (x 2)) (right (x 3)) else 0

def label (F : Type) [Field F] (i : Fin 4) (n : ℕ) : Tensor F (Fin 4) :=
  Tensor.shared F {i, 0, 1} n
local notation "wire" => Tensor.wire (S := Fin 4) F

private theorem oneSide_lower [NeZero s] [NeZero j] :
    label F 2 s * label F 3 s * wire 2 3 j ≤
      Tensor.array (oneSide (s := s) (j := j) (entry F)) := by
  let a := Raw.port (n := s) ({2, 0, 1} : Finset (Fin 4))
  let b := Raw.port (n := s) ({3, 0, 1} : Finset (Fin 4))
  let c := Raw.port (n := j) ({2, 3} : Finset (Fin 4))
  let g (i : Fin 4) (t : Both s j) : Both s j := ((a i t.1.1, b i t.1.2), c i t.2)
  have hg : Tensor.signals F g = label F 2 s * label F 3 s * wire 2 3 j := by
    rw [show Tensor.signals F g = _ from
      Tensor.signals_mul (fun i (t : Out s) => (a i t.1, b i t.2)) c, Tensor.signals_mul a b]
    rfl
  rw [← hg]
  let P := Raw.ofTable (fun _ : Fin 4 => Both s j) (oneSide (entry F))
  let v (i : Fin 4) (t : Both s j) : F := if t = g i t then 1 else 0
  let L (i : Fin 4) (x y : Both s j) := if y = x then v i x else 0
  refine ⟨L, fun x => ?_⟩
  change Fin 4 → Both s j at x
  change (∑ t : Both s j, ∏ i, if x i = g i t then (1 : F) else 0) =
    ∑ t : P.term, ∏ i, ∑ y : Both s j, (if y = x i then v i (x i) else 0) * P.factor t i y
  have hv (t : P.term) (i : Fin 4) :
      (∑ y : Both s j, (if y = x i then v i (x i) else 0) * P.factor t i y) =
        v i (x i) * P.factor t i (x i) := by
    rw [Fintype.sum_eq_single (x i)]
    · simp
    · intro y h; simp [h]
  simp only [hv, prod_mul_distrib, ← mul_sum]
  rw [show (∑ t : P.term, ∏ i, P.factor t i (x i)) = _ from Raw.coeff_ofTable _ _ x]
  rw [Fintype.sum_eq_single ((x 0).1, (x 2).2)]
  · simp [oneSide, entry, left, right, v, g, a, b, c, Raw.port, Fin.prod_univ_four, Prod.ext_iff]
    grind
  · intro t ht
    by_cases he : x 0 = g 0 t
    · apply prod_eq_zero (mem_univ 2)
      refine if_neg fun h => ht (Prod.ext ?_ ?_)
      · simpa [g, a, b, Raw.port] using (congrArg Prod.fst he).symm
      · simpa [g, c, Raw.port] using (congrArg Prod.snd h).symm
    · exact prod_eq_zero (mem_univ 0) (if_neg he)

private theorem short_le (u v : Out s → Fin p → Leg s j → F) :
    Tensor.array (oneSide (short F u v)) ≤ ((s * s : ℕ) : Tensor F (Fin 4)) * wire 2 3 p := by
  let g (i : Fin 4) (y : Both s p) : Both s p := (y.1, Raw.port {2, 3} i y.2)
  have hg : Tensor.signals F g = ((s * s : ℕ) : Tensor F (Fin 4)) * wire 2 3 p := by
    rw [show Tensor.signals F g = _ from
      Tensor.signals_mul (fun (_ : Fin 4) (e : Out s) => e) (Raw.port (n := p) {2, 3})]
    change Tensor.ofRaw (Raw.diag F (Fin 4) (Out s)) * _ = _
    rw [Tensor.diag_eq_natCast, Fintype.card_prod, Fintype.card_fin]
    rfl
  rw [← hg]
  let M (i : Fin 4) (x : Both s j) (y : Both s p) : F :=
    ![if x.1 = y.1 then 1 else 0, if x.1 = y.1 then 1 else 0,
      u y.1 y.2 (left x), v y.1 y.2 (right x)] i
  refine ⟨M, fun x => ?_⟩
  change Fin 4 → Both s j at x
  rw [Raw.coeff_ofTable]
  change oneSide _ _ = ∑ t : Both s p, ∏ i, ∑ y : Both s p,
    M i (x i) y * if y = g i t then 1 else 0
  have delta (i) (t : Both s p) :
      (∑ y : Both s p, M i (x i) y * if y = g i t then 1 else 0) = M i (x i) (g i t) := by
    rw [Fintype.sum_eq_single (g i t)]
    · simp
    · intro y hy; simp [hy]
  simp_rw [delta, Fin.prod_univ_four]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (x 0).1]
  · by_cases h : (x 1).1 = (x 0).1
    · simp [oneSide, short, g, Raw.port, M, h]
    · simp [oneSide, g, M, h, Ne.symm h]
  · intro e he
    simp [g, M, Ne.symm he]

theorem Decodes.one_side (h : Decodes F s j r p) (hs : 0 < s) (hj : 0 < j) :
    label F 2 s * label F 3 s * wire 2 3 j ≤
      ((s * s : ℕ) : Tensor F (Fin 4)) * wire 2 3 p +
        wire 0 2 r * wire 0 1 (s * s * j) * wire 2 3 (s * s * j) := by
  have : NeZero s := ⟨hs.ne'⟩
  have : NeZero j := ⟨hj.ne'⟩
  obtain ⟨u, v, c, b, he⟩ := h
  let L t (x : Fin 4 → Both s j) := if (x 0).1 = (x 1).1 then c (x 0).1 t else 0
  let R t (x : Fin 4 → Both s j) := b t (left (x 2)) (right (x 3))
  let err x := ∑ t, L t x * R t x
  let g (i : Fin 4) : Fin 4 := if i.val < 2 then 0 else 2
  let E := Raw.ofTable (fun _ => Both s j) err
  have hcut : Tensor.place g (Tensor.ofRaw E) ≤ wire 0 2 r := by
    have h := Tensor.separated_le (fun _ => Both s j) err (fun i => i.val < 2) L R
      (fun _ => rfl) (fun t x y h => by unfold L; rw [h 0 (by decide), h 1 (by decide)])
      (fun t x y h => by unfold R; rw [h 2 (by decide), h 3 (by decide)]) (0 : Fin 4) 2
    rwa [Fintype.card_fin] at h
  have hg := Tensor.transport E g id
  rw [Tensor.place_id, Fin.prod_univ_four] at hg
  have hc (i : Fin 4) : Fintype.card (E.leg i) = s * s * j := by change Fintype.card (Both s j) = _; simp
  simp [hc, show g 0 = 0 from rfl, show g 1 = 0 from rfl, show g 2 = 2 from rfl, show g 3 = 2 from rfl,
    Tensor.wire_self F _ (by positivity : 0 < s * s * j)] at hg
  have herr : Tensor.array err ≤ wire 0 2 r * wire 0 1 (s * s * j) * wire 2 3 (s * s * j) := by
    rw [mul_assoc]
    apply hg.trans
    rw [mul_comm (Tensor.place _ _), mul_comm (wire 0 2 r)]
    exact Tensor.mul_le_mul_left _ _ _ hcut
  refine oneSide_lower.trans ?_
  rw [show oneSide (entry F) = fun x => oneSide (short F u v) x + err x by
    funext x
    by_cases h : (x 0).1 = (x 1).1 <;> simp [oneSide, L, R, err, h, he]]
  refine (Tensor.array_sum _ _).trans ((Tensor.add_le_add_right _ _ _ (short_le u v)).trans ?_)
  rw [add_comm _ (Tensor.array err), add_comm _ (wire 0 2 r * wire 0 1 (s * s * j) * wire 2 3 (s * s * j))]
  exact Tensor.add_le_add_right _ _ _ herr

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-! The one-sided test bounds the sum of two three-terminal label rates. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Spectral
variable {F : Type} [Field F] {a h ε δ : ℝ}
local notation "wire" => Tensor.wire (S := Fin 4) F

private theorem label_rate (f : Tensor F (Fin 4) →+* ℝ) (hf : Monotone f) (i : Fin 4)
    {n : ℕ} (hn : 0 < n) :
    f (label F i n) = (n : ℝ) ^ Tensor.values 1 f (label F i 2) := by
  have hm : Monotone (label F i) := fun _ _ h => Tensor.shared_mono F {i, 0, 1} (by simp) h
  have hu (s : ℕ) (hs : 0 < s) : 1 ≤ f (label F i s) ∧ f (label F i s) ≤ (s : ℝ) := by
    constructor
    · simpa [label, Tensor.shared_one] using hf (hm hs)
    · have he := Tensor.shared_subset F (Finset.subset_univ ({i, 0, 1} : Finset (Fin 4))) s
      rw [Tensor.shared_all] at he
      simpa [label] using hf he
  obtain ⟨p, _, _, he⟩ := TensorSpectrum.exists_power_of_monotone_multiplicative (fun n => f (label F i n))
    (fun _ _ _ _ => (congrArg f (Tensor.shared_mul F _ _ _)).trans (f.map_mul _ _))
    (fun _ _ _ h => hf (hm h)) hu
  have hp : Tensor.values 1 f (label F i 2) = p := by
    rw [Tensor.values, one_mul, he 2 (by decide), Nat.cast_ofNat, Real.log_rpow (by norm_num),
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hp, he n hn]

private theorem logs {L R E : ℝ} (hl : 0 < L) (hr : 0 < R) (he : 0 < E) (h : L ≤ R + E) :
    Real.log L ≤ Real.log 2 + Real.log R ∨ Real.log L ≤ Real.log 2 + Real.log E := by
  rcases le_total E R with h' | h'
  · left
    rw [← Real.log_mul (by norm_num) hr.ne']
    exact Real.log_le_log hl (by linarith)
  · right
    rw [← Real.log_mul (by norm_num) he.ne']
    exact Real.log_le_log hl (by linarith)

private theorem finite_cost {s j r p : ℕ} (hs : 0 < s) (hj : 0 < j) (hr : 0 < r) (hp : 0 < p)
    (H : Decodes F s j r p) {D : ℝ} {P : Tensor F (Fin 4) → ℝ}
    (hP : P ∈ Tensor.ordinary F (Fin 4) D) (ha : P (wire 0 2 2) = a)
    (hh : P (wire 0 1 2) = h) (hh' : P (wire 2 3 2) = h) :
    let L := (P (label F 2 2) + P (label F 3 2)) * Real.log s + h * Real.log j
    L ≤ P 2 * (Real.log 2 + 2 * Real.log s) + h * Real.log p ∨
      L ≤ P 2 * Real.log 2 + a * Real.log r + 2 * h * (2 * Real.log s + Real.log j) := by
  obtain ⟨d, hd, f, hf, rfl⟩ := hP
  have ht := hf (H.one_side hs hj)
  rw [f.map_add, f.map_mul, f.map_mul, f.map_mul, f.map_mul, f.map_mul, map_natCast f] at ht
  simp only [label_rate f hf _ hs, Tensor.price_wire f hf _ _ hj,
    Tensor.price_wire f hf _ _ hp, Tensor.price_wire f hf _ _ hr,
    Tensor.price_wire f hf _ _ (by positivity : 0 < s * s * j), Nat.cast_mul] at ht
  have he := logs (by positivity) (by positivity) (by positivity) ht
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at he
  have htwo : Tensor.values d f 2 = d := by
    rw [Tensor.values, map_ofNat, div_self (Real.log_pos (by norm_num)).ne', mul_one]
  change d * Tensor.dist f 0 2 = a at ha
  change d * Tensor.dist f 0 1 = h at hh
  change d * Tensor.dist f 2 3 = h at hh'
  have hm (i : Fin 4) : d * Tensor.values 1 f (label F i 2) = Tensor.values d f (label F i 2) := by
    simp [Tensor.values]
  dsimp only
  rw [htwo]
  rcases he with he | he
  all_goals
    have he' := mul_le_mul_of_nonneg_left he hd.1
    simp only [mul_add, ← mul_assoc, hm, ha, hh, hh'] at he'
  · exact .inl (by linarith only [he'])
  · exact .inr (by linarith only [he'])

theorem one_rate
    (H : ∀ n : ℕ, ∃ s j r p : ℕ, n ≤ s ∧ 0 < r ∧ 0 < p ∧ (s : ℝ) ^ (1 / 2 - ε) * p ≤ j ∧
      (r : ℝ) ≤ (s : ℝ) ^ (2 - δ) ∧ j ≤ s ^ 3 ∧ Decodes F s j r p)
    {D : ℝ} {P : Tensor F (Fin 4) → ℝ} (hP : P ∈ Tensor.ordinary F (Fin 4) D)
    (ha : P (wire 0 2 2) = a) (hh : P (wire 0 1 2) = h) (hh' : P (wire 2 3 2) = h)
    (ha' : 0 ≤ a) (hh₀ : 0 ≤ h) (hgap : 7 * h < a * δ)
    (hlo : 2 * a ≤ P (label F 2 2) + P (label F 3 2)) :
    P (label F 2 2) + P (label F 3 2) + (1 / 2 - ε) * h ≤ 2 * P 2 := by
  by_contra! bad
  let L := P (label F 2 2) + P (label F 3 2) + (1 / 2 - ε) * h - 2 * P 2
  have h₁ : 0 < L := sub_pos.mpr bad
  have h₂ := sub_pos.mpr hgap
  let B := P 2 * Real.log 2
  let M := max (B / L) (B / (a * δ - 7 * h))
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp M)
  obtain ⟨s, j, r, p, hs, hr, hp, hj, hr', hc, hd⟩ := H n
  have hm := hn.trans_le (Nat.cast_le.mpr hs : (n : ℝ) ≤ s)
  have hs' := (Real.exp_pos M).trans hm
  have he : 0 < (s : ℝ) ^ (1 / 2 - ε) * p := by positivity
  have hj' := he.trans_le hj
  have hl := (Real.lt_log_iff_exp_lt hs').mpr hm
  have hL := (div_lt_iff₀ h₁).mp ((le_max_left _ _).trans_lt hl)
  have hR := (div_lt_iff₀ h₂).mp ((le_max_right _ _).trans_lt hl)
  rcases finite_cost (Nat.cast_pos.mp hs') (Nat.cast_pos.mp hj') hr hp hd hP ha hh hh' with h | h
  · have hv := Real.log_le_log he hj
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hs'] at hv
    unfold L B at hL
    linarith only [h, hL, mul_le_mul_of_nonneg_left hv hh₀]
  · have ht := Real.log_le_log (Nat.cast_pos.mpr hr) hr'
    have hu := Real.log_le_log hj' (show (j : ℝ) ≤ (s : ℝ) ^ 3 by exact_mod_cast hc)
    rw [Real.log_pow, Nat.cast_ofNat] at hu
    rw [Real.log_rpow hs'] at ht
    unfold B at hR
    linarith only [h, hR, mul_le_mul_of_nonneg_left hu hh₀, mul_le_mul_of_nonneg_left ht ha',
      mul_le_mul_of_nonneg_right hlo (show 0 ≤ Real.log (s : ℝ) by positivity)]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Routing.GeometryComparison -/

/-!
# A fixed schedule of local interventions

There is one unit of injection at every round. Use all locally
available moves, even when the mean price is low. At high prices the
aggregate saving pays for an entire injection. No global price test
or packing algorithm is required by the schedule.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Stock Finset

section Run

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (L : Finset I) (a : I → ℝ) (Q : (I → ℕ) → Intervention I E) (budget : ℝ)

def Runs : ℕ → (I → ℕ) → ℝ → Prop
  | 0, z, v => v + total a z ≤ budget
  | k + 1, z, v => (Q z).take ≤ z ∧ ∀ j,
      Runs k ((Q z).next z j + Stock.copies L 1) (v + (Q z).cost j)

theorem Runs.plan {P : Intervention I E → Prop} (hp : ∀ z, P (Q z))
    (k : ℕ) (z : I → ℕ) (v : ℝ) (h : Runs L a Q budget k z v) :
    Plan a P budget k (z + Stock.copies L k) v := by
  induction k generalizing z v with
  | zero =>
    rw [show Stock.copies L 0 = 0 by ext i; simp [Stock.copies], add_zero]
    exact Plan.close h
  | succ k ih =>
    obtain ⟨hz, hn⟩ := h
    apply Plan.step (z := z + Stock.copies L (k + 1)) (Q z) (hp z) (fun i => (hz i).trans (Nat.le_add_right _ _))
    intro j
    have he : (Q z).next (z + Stock.copies L (k + 1)) j = ((Q z).next z j + Stock.copies L 1) + Stock.copies L k := by
      funext i
      have hh : (Q z).take i ≤ z i := hz i
      by_cases h : i ∈ L <;> simp [Intervention.next, Stock.copies, h]
      omega
    rw [he]
    exact ih _ _ (hn j)

private theorem runs_of_change {μ : ℝ} (hμ : 0 < μ) (r : ℝ)
    (h : ∀ z, (Q z).take ≤ z ∧ ∀ j,
      potential μ a ((Q z).next z j + Stock.copies L 1) + (Q z).cost j ≤ potential μ a z + r)
    (k : ℕ) (z : I → ℕ) (v : ℝ)
    (hv : v + potential μ a z + r * k + μ * (∑ i, a i ^ 2) / 2 ≤ budget) : Runs L a Q budget k z v := by
  induction k generalizing z v with
  | zero =>
    have he : total a z ≤ potential μ a z + μ * (∑ i, a i ^ 2) / 2 := by
      simpa only [total, mul_comm] using potential_close (z := z) (a := a) hμ
    change v + total a z ≤ budget
    simp only [Nat.cast_zero, mul_zero, add_zero] at hv
    linarith
  | succ k ih =>
    obtain ⟨hq, hg⟩ := h z
    refine ⟨hq, fun j => ih _ _ ?_⟩
    rw [Nat.cast_succ] at hv
    linarith only [hv, hg j]

end Run

theorem schedule (N B A m₀ : ℕ) {δ ρ C : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ h μ W : ℕ, m₀ ≤ 2 ^ h ∧ 0 < μ ∧ 4 ≤ W ∧
      ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (L : Finset I)
        (a : I → ℝ) (Q : (I → ℕ) → Intervention I E),
        Fintype.card I ≤ A * L.card → (∀ i, 0 ≤ a i ∧ a i ≤ A) →
        (∀ z : I → ℕ, let p := fun i => price μ (a i) (z i)
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention I E),
            (C * L.card < ∑ i ∈ L, p i → ρ * L.card ≤ Fintype.card J) ∧
            Intervention.Overlap q N ∧ (∀ j, (q j).Efficient p δ B (2 ^ h)) ∧
            Q z = Intervention.parallel q) →
        Runs L a Q ((C + 2) * L.card * W) W 0 0 := by
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (max (m₀ : ℝ) (A / (ρ * δ))) (by norm_num : (1 : ℝ) < 2)
  let m : ℕ := 2 ^ h
  have hm : m₀ ≤ 2 ^ h := by exact_mod_cast ((le_max_left _ _).trans_lt hh).le
  have hpay : (A : ℝ) ≤ (m : ℝ) * (ρ * δ) := by
    simpa [m] using ((div_lt_iff₀ (mul_pos hρ hδ)).mp ((le_max_right _ _).trans_lt hh)).le
  let R := N * (B * m)
  obtain ⟨μ, hμ⟩ := exists_nat_gt (max ((R : ℝ) / δ) ((A : ℝ) * ((R : ℝ) + 1) ^ 2))
  have hsize := ((div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hμ)).le
  have herr := ((le_max_right _ _).trans_lt hμ).le
  have hμpos : (0 : ℝ) < μ := (show (0 : ℝ) ≤ _ by positivity).trans_lt hμ
  let W := μ * (A ^ 3 + 4)
  have hW : 4 ≤ W := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.cast_pos.mp hμpos))
  refine ⟨h, μ, W, hm, Nat.cast_pos.mp hμpos, hW, ?_⟩
  intro I E _ _ _ L a Q hi ha hact
  have hi' : (Fintype.card I : ℝ) ≤ A * (L.card : ℝ) := by exact_mod_cast hi
  have hl : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have error : (Fintype.card I : ℝ) * ((R : ℝ) + 1) ^ 2 / (2 * μ) ≤ L.card := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left herr hl, mul_nonneg hl hμpos.le,
      mul_le_mul_of_nonneg_right hi' (sq_nonneg ((R : ℝ) + 1))]
  apply runs_of_change L a Q _ hμpos ((C + 1) * L.card)
  · intro z
    let p i := price (μ : ℝ) (a i) (z i)
    obtain ⟨J, _, _, q, hd, ho, he, hq⟩ := hact z
    rw [hq]
    obtain ⟨hz, ht⟩ := Intervention.parallel_change q (Stock.copies L 1) (M := 1)
      (by intro i; unfold Stock.copies; split <;> omega) hμpos ho he hsize
    have cost : ∑ i ∈ L, p i ≤ C * L.card + Fintype.card J * ((m : ℝ) * δ) := by
      by_cases hp : C * L.card < ∑ i ∈ L, p i
      · have hmax : ∑ i ∈ L, p i ≤ L.card * (A : ℝ) := by
          simpa using sum_le_sum (s := L) (fun i _ => (show p i ≤ (A : ℝ) from price_le.trans (ha i).2))
        linarith only [hmax, mul_nonneg hC hl, mul_le_mul_of_nonneg_left hpay hl,
          mul_le_mul_of_nonneg_right (hd hp) (by positivity : 0 ≤ (m : ℝ) * δ)]
      · exact (le_of_not_gt hp).trans (le_add_of_nonneg_right (by positivity))
    refine ⟨hz, fun j => ?_⟩
    have hg := ht j
    rw [total_copies, Nat.cast_one, one_mul] at hg
    change _ + _ + Fintype.card J * ((m : ℝ) * δ) ≤ _ + ∑ i ∈ L, p i +
      (Fintype.card I : ℝ) * ((R : ℝ) + 1) ^ 2 / (2 * μ) at hg
    linarith only [hg, error, cost]
  · have hsum : ∑ i, a i ^ 2 ≤ L.card * (A : ℝ) ^ 3 := calc
      _ ≤ ∑ _ : I, (A : ℝ) ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀ (ha i).1 (ha i).2 _
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hi' (sq_nonneg (A : ℝ))]
    rw [potential_zero (fun i => (ha i).1)]
    unfold W
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hsum hμpos.le, mul_nonneg hl hμpos.le,
      show 0 ≤ (L.card : ℝ) * (μ : ℝ) * (A : ℝ) ^ 3 by positivity]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Reserving extra supplies to round each frequency

Add one repetition per alphabet symbol on the supply side. A large
enough fixed number of repetitions absorbs this slack.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Proposal

open Spectral Stock Finset

variable {K S I E J : Type} [Field K] [Fintype S] [Fintype J]
  [DecidableEq I] [DecidableEq E] [DecidableEq J] {T : J → Tensor K S} {H : ℝ}
  (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)

/-- Stock consumption is unchanged. Outcomes and supplies have rounding room. -/
def flex : Intervention I E :=
  { q.trade g u (m + Fintype.card q.move.letter) with take := (q.trade g u m).take }

theorem flex_support {i : I} (h : (q.flex g u m).affects i) : ∃ j, g j = .inl i := by
  rcases h with h | h
  · exact q.trade_support g u m (.inl h)
  · exact q.trade_support g u _ (.inr h)

variable [Fintype I] [Fintype E]

theorem flex_efficient (hg : Function.Injective g)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i)
    (hu : ∀ j ∈ u, ∃ e, g j = .inr e) (hc : (u.card : ℝ) ≤ H)
    {p : I → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : q.Works δ (Sum.elim p (fun _ => 1) ∘ g))
    {B : ℕ} (hb : q.move.block ≤ B) (ho : ∀ j, ∑ k, q.move.count j k ≤ B)
    (hm : Fintype.card q.move.letter ≤ m)
    (hm' : (Fintype.card q.move.letter : ℝ) * q.move.block *
      (∑ j ∈ q.demand, (Sum.elim p (fun _ => 1) ∘ g) j) ≤ m * (δ / 2)) :
    (q.flex g u m).Efficient p (δ / 2) (2 * B) m := by
  let k := Fintype.card q.move.letter
  have he (n) := q.trade_efficient g u n hg hd hu hc hδ hw hb ho
  constructor
  · intro i
    obtain ⟨hi, hk⟩ := (he m).1 i
    exact ⟨hi.trans (by rw [mul_assoc]; omega), fun e => (half_le_self hδ).trans (hk e)⟩
  intro j
  obtain ⟨hi, hs⟩ := (he (m + k)).2 j
  refine ⟨fun i => (hi i).trans ?_, ?_⟩
  · calc
      _ ≤ B * (m + m) := Nat.mul_le_mul_left B (Nat.add_le_add_left hm _)
      _ = _ := by ring
  let v := ∑ j ∈ q.demand, (Sum.elim p (fun _ => 1) ∘ g) j
  have cost (n : ℕ) : total p (q.trade g u n).take = (q.move.block * n : ℕ) * v := by
    unfold v
    rw [← total_copies, ← total_collect, total_split]
    simp only [q.take_core g n hd, sum_const_zero, Nat.cast_zero, add_zero]
    rfl
  change total p ((q.trade g u (m + k)).put j) + (q.trade g u (m + k)).cost j + _ ≤
    total p (q.trade g u m).take
  rw [cost] at hs ⊢
  change (k : ℝ) * q.move.block * v ≤ m * (δ / 2) at hm'
  push_cast at hs ⊢
  linarith only [hs, hm', mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ]

end OAI.LinearAlgebra.MatrixExponent.Routing.Proposal
end

/-!
# Interpolation and the midpoint criterion

Subdivision and uniqueness give constant speed. Doubling a segment
parameter halves the maximal defect in squared-distance comparison.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {Y : Type*} [PseudoMetricSpace Y] (h : Busemann Y) (s : Segments Y)

def Segments.pt (t : Fraction) (x y : Y) : Y := (s t x y).choose

theorem Segments.divides (t : Fraction) (x y : Y) : Divides t x y (s.pt t x y) :=
  (s t x y).choose_spec

theorem Divides.rev {x y m : Y} {t : Fraction} (hm : Divides t x y m) :
    Divides t.rev y x m := by
  simp only [Divides, Fraction.rev, sub_sub_cancel, dist_comm y m, dist_comm y x, dist_comm m x]
  exact ⟨hm.2, hm.1⟩

include h s in
theorem nested {x y a b : Y} {t u v : Fraction} (ha : Divides t x y a)
    (hb : Divides u x y b) (he : t.val = v.val * u.val) : Divides v x b a := by
  obtain ⟨m, hm⟩ := s v x b
  have hm' : Divides t x y m := by
    apply Divides.of_le
    · rw [hm.1, hb.1, he, mul_assoc]
    · have hd := dist_triangle m b y
      rw [hm.2, hb.1, hb.2] at hd
      rw [he]
      linarith only [hd]
  exact hm.replace (h.unique hm' ha)

include h s in
theorem speed {x y a b : Y} {t u : Fraction} (ha : Divides t x y a)
    (hb : Divides u x y b) : dist a b = |t.val - u.val| * dist x y := by
  wlog hle : t.val ≤ u.val generalizing a b t u
  · rw [dist_comm, abs_sub_comm]
    exact this hb ha (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  rcases u.2.1.eq_or_lt with hz | hp
  · have he : t = u := Subtype.ext (le_antisymm hle (hz ▸ t.2.1))
    subst t
    rw [h.unique ha hb, sub_self, neg_zero, zero_mul]
  let v : Fraction := ⟨t.val / u.val, div_nonneg t.2.1 hp.le, (div_le_one hp).mpr hle⟩
  have he : t.val = v.val * u.val := (div_mul_cancel₀ _ hp.ne').symm
  rw [(nested h s ha hb he).2, hb.1, he]
  ring

include h in
theorem Segments.radial (x y z : Y) {t u : Fraction} (hle : t.val ≤ u.val) :
    u.val * dist (s.pt t x y) (s.pt t x z) ≤ t.val * dist (s.pt u x y) (s.pt u x z) := by
  rcases u.2.1.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact mul_nonneg t.2.1 dist_nonneg
  let v : Fraction := ⟨t.val / u.val, div_nonneg t.2.1 hp.le, (div_le_one hp).mpr hle⟩
  have he : t.val = v.val * u.val := (div_mul_cancel₀ _ hp.ne').symm
  have hv (w : Y) := nested h s (s.divides t x w) (s.divides u x w) he
  have hh := h v _ _ _ _ _ _ (hv y) (hv z)
  rw [dist_self, mul_zero, zero_add] at hh
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hh hp.le]

def half : Fraction := ⟨1 / 2, by norm_num, by norm_num⟩

def MidpointBound (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ x y m : Y, Divides half x y m → Along half x y m

private def excess (x y z m : Y) (t : Fraction) :=
  dist m z ^ 2 - (1 - t.val) * dist x z ^ 2 - t.val * dist y z ^ 2 +
    t.val * (1 - t.val) * dist x y ^ 2

private theorem excess_rev (x y z m : Y) (t : Fraction) :
    excess y x z m t.rev = excess x y z m t := by
  unfold excess Fraction.rev
  rw [dist_comm y x]
  ring

include h s in
private theorem double_excess (hm : MidpointBound Y) (x y z m : Y) (t : Fraction)
    (ht : Divides t x y m) (hle : t.val ≤ 1 / 2) :
    ∃ b u, Divides u x y b ∧ 2 * excess x y z m t ≤ excess x y z b u := by
  let u : Fraction := ⟨2 * t.val, mul_nonneg (by norm_num) t.2.1, by linarith⟩
  obtain ⟨b, hb⟩ := s u x y
  have he : t.val = half.val * u.val := by dsimp [u, half]; ring
  have hh := hm x b m (nested h s ht hb he) z
  rw [hb.1] at hh
  refine ⟨b, u, hb, ?_⟩
  dsimp only [excess, half, u] at hh ⊢
  linarith only [hh]

include h s in
theorem MidpointBound.all (hm : MidpointBound Y) {x y m : Y} {t : Fraction}
    (ht : Divides t x y m) : Along t x y m := by
  intro z
  let E := {a : ℝ | ∃ b u, Divides u x y b ∧ a = excess x y z b u}
  have ht' : excess x y z m t ∈ E := ⟨m, t, ht, rfl⟩
  have hbd : BddAbove E := by
    refine ⟨(dist x y + dist x z) ^ 2 + dist x y ^ 2, ?_⟩
    rintro _ ⟨b, u, hb, rfl⟩
    have hu := u.2.1
    have hu' := sub_nonneg.mpr u.2.2
    have hd : dist b z ≤ dist x y + dist x z := by
      have := dist_triangle b x z
      rw [dist_comm b x, hb.1] at this
      linarith [mul_nonneg hu' (dist_nonneg (x := x) (y := y))]
    have he : u.val * (1 - u.val) ≤ 1 := by nlinarith
    unfold excess
    linarith only [pow_le_pow_left₀ dist_nonneg hd 2, mul_nonneg hu' (sq_nonneg (dist x z)),
      mul_nonneg hu (sq_nonneg (dist y z)), mul_le_mul_of_nonneg_right he (sq_nonneg (dist x y))]
  have hsup : sSup E ≤ sSup E / 2 := by
    apply csSup_le ⟨_, ht'⟩
    rintro _ ⟨b, u, hb, rfl⟩
    by_cases hu : u.val ≤ 1 / 2
    · obtain ⟨c, v, hc, he⟩ := double_excess h s hm x y z b u hb hu
      exact (le_div_iff₀ (by norm_num)).mpr (by linarith [le_csSup hbd ⟨c, v, hc, rfl⟩])
    · have hu' : u.rev.val ≤ 1 / 2 := by change 1 - u.val ≤ _; linarith
      obtain ⟨c, v, hc, he⟩ := double_excess h s hm y x z b u.rev hb.rev hu'
      rw [excess_rev, ← excess_rev y x z c] at he
      linarith [le_csSup hbd ⟨c, v.rev, hc.rev, rfl⟩]
  have he := le_csSup hbd ht'
  unfold excess at he
  linarith only [hsup, he]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Distances on affine sectors

Sliding both endpoints along parallel segments does not change their
distance. This gives a seminorm on the whole coordinate plane, also
when the sector collapses to a line.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {Y : Type*} [PseudoMetricSpace Y] {F : Coord → Y}

private theorem slide_le (hf : AffineSector F) (hb : Busemann Y)
    {a b x y : Coord} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : a - b = x - y) : dist (F a) (F b) ≤ dist (F x) (F y) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let M := dist (F a) (F x) + dist (F b) (F y) + 1
  have hM : 0 < M := by unfold M; positivity
  let t : Fraction := ⟨min 1 (ε / M), (lt_min zero_lt_one (div_pos hε hM)).le, min_le_left _ _⟩
  have ht : 0 < t.val := lt_min zero_lt_one (div_pos hε hM)
  have heps : t.val * M ≤ ε := (le_div_iff₀ hM).mp (min_le_right _ _)
  let A := mix t a x
  let B := mix t b y
  have hA : 0 ≤ A := add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) ha) (smul_nonneg ht.le hx)
  have hB : 0 ≤ B := add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) hb') (smul_nonneg ht.le hy)
  have hh : mix t A B = mix t a y := by
    have eqb : b = a - x + y := by rw [show a - x + y = a - (x - y) by abel, ← he]; abel
    unfold A B mix
    rw [eqb]
    module
  have h₁ := hf t a x ha hx
  have h₂ := hf t b y hb' hy
  have hd : dist (F A) (F B) ≤ dist (F x) (F y) := by
    apply le_of_mul_le_mul_left _ ht
    rw [← (hf t A B hA hB).1, hh]
    simpa only [dist_self, mul_zero, zero_add] using hb t _ _ _ _ _ _ h₁ (hf t a y ha hy)
  have ht' := dist_triangle4 (F a) (F A) (F B) (F b)
  rw [dist_comm (F B), h₁.1, h₂.1] at ht'
  unfold M at heps
  linarith

/-- A common translation into the quadrant induces the same distance. -/
private theorem same_length (hf : AffineSector F) (hb : Busemann Y)
    {a b x y : Coord} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : a - b = x - y) : dist (F a) (F b) = dist (F x) (F y) :=
  le_antisymm (slide_le hf hb ha hb' hx hy he) (slide_le hf hb hx hy ha hb' he.symm)

private theorem translate (s : Finset Coord) : ∃ z, ∀ x ∈ s, 0 ≤ x + z := by
  obtain ⟨y, hy⟩ := s.finite_toSet.bddBelow
  exact ⟨-y, fun x hx => by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (hy hx)⟩

theorem AffineSector.seminorm (hf : AffineSector F) (hb : Busemann Y) :
    ∃ p : Seminorm ℝ Coord, ∀ x y : Coord, 0 ≤ x → 0 ≤ y → p (x - y) = dist (F x) (F y) := by
  have hdec (x : Coord) : ∃ a b : Coord, 0 ≤ a ∧ 0 ≤ b ∧ x = a - b := by
    obtain ⟨z, hz⟩ := translate {0, x}
    exact ⟨x + z, z, hz _ (by simp), by simpa using hz 0 (by simp), by abel⟩
  choose a b ha hb' heq using hdec
  let p := fun x => dist (F (a x)) (F (b x))
  have hp (x y : Coord) (hx : 0 ≤ x) (hy : 0 ≤ y) : p (x - y) = dist (F x) (F y) :=
    same_length hf hb (ha _) (hb' _) hx hy (heq _).symm
  have hneg (x : Coord) : p (-x) = p x := by
    rw [heq x, neg_sub, hp _ _ (hb' _) (ha _), hp _ _ (ha _) (hb' _), dist_comm]
  have hadd (x y : Coord) : p (x + y) ≤ p x + p y := by
    obtain ⟨z, hz⟩ := translate {0, x, x + y}
    have hz' : 0 ≤ z := by simpa using hz 0 (by simp)
    have hx := hz x (by simp)
    have hy := hz (x + y) (by simp)
    have h := dist_triangle (F (x + y + z)) (F (x + z)) (F z)
    rw [← hp _ _ hy hz', ← hp _ _ hy hx, ← hp _ _ hx hz'] at h
    rwa [add_sub_cancel_right, show x + y + z - (x + z) = y by abel, add_sub_cancel_right, add_comm (p y)] at h
  have hsmul (t : Fraction) (x : Coord) : p (t.val • x) = t.val * p x := by
    have h := (hf t (b x) (a x) (hb' x) (ha x)).1
    have hy : 0 ≤ mix t (b x) (a x) :=
      add_nonneg (smul_nonneg (sub_nonneg.mpr t.2.2) (hb' x)) (smul_nonneg t.2.1 (ha x))
    have he : mix t (b x) (a x) - b x = t.val • x := by
      rw [show t.val • x = t.val • (a x - b x) by rw [← heq]]
      unfold mix
      module
    rw [dist_comm (F (b x)), ← hp _ _ hy (hb' x), he, dist_comm (F (b x))] at h
    exact h
  have hpos (r : ℝ) (hr : 0 ≤ r) (x : Coord) : p (r • x) = r * p x := by
    rcases le_total r 1 with hl | hl
    · exact hsmul ⟨r, hr, hl⟩ x
    have h₀ : r ≠ 0 := (zero_lt_one.trans_le hl).ne'
    have h := hsmul ⟨r⁻¹, inv_nonneg.mpr hr, inv_le_one_of_one_le₀ hl⟩ (r • x)
    dsimp only at h
    rw [inv_smul_smul₀ h₀] at h
    rw [h, mul_inv_cancel_left₀ h₀]
  refine ⟨Seminorm.of p hadd ?_, hp⟩
  intro r x
  rw [Real.norm_eq_abs]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, hpos r hr]
  · rw [abs_of_nonpos hr, ← hpos (-r) (neg_nonneg.mpr hr), neg_smul, hneg]

theorem sector_cuts (h : CutBound (dist : Y → Y → ℝ)) (p : Seminorm ℝ Coord)
    (hf : ∀ x y : Coord, 0 ≤ x → 0 ≤ y → p (x - y) = dist (F x) (F y)) :
    CutBound (fun x y => p (x - y)) := by
  intro x x' y y' z z' w w' t u α β ht hu hα hβ hh
  let S : Finset Coord := {x, x', y, y', z, z', w, w'}
  obtain ⟨a, ha⟩ := translate S
  let f := fun v => F (v + a)
  have he (v v' : Coord) (hv : v ∈ S) (hv' : v' ∈ S) :
      dist (f v) (f v') = p (v - v') := by
    rw [← hf _ _ (ha v hv) (ha v' hv'), add_sub_add_right_eq_sub]
  have H := h (f x) (f x') (f y) (f y') (f z) (f z') (f w) (f w') t u α β ht hu hα hβ hh
  simpa (disch := simp [S]) only [he] using H

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-!
# Comparison for three rays

The parallelogram law makes the second differences constant along
integer translates of an axis. For opposite rays the triangle
inequality then controls the linear coefficient.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

private theorem quadratic (p : Seminorm ℝ Coord) (hc : CutBound (fun x y => p (x - y)))
    (x y : Coord) (n : ℕ) :
    p ((n : ℝ) • x - y) ^ 2 =
      n * p (x - y) ^ 2 + n * ((n : ℝ) - 1) * p x ^ 2 - ((n : ℝ) - 1) * p y ^ 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    have h := parallelogram_of_cuts p hc (((n : ℝ) + 1) • x - y) x
    have he : ((n : ℝ) + 1) • x - y + x = ((n : ℝ) + 2) • x - y := by module
    have he' : ((n : ℝ) + 1) • x - y - x = (n : ℝ) • x - y := by module
    push_cast at h₁ ⊢
    rw [he, he', h₀, h₁] at h
    linarith only [h]

variable {Y : Type*} [PseudoMetricSpace Y]

theorem dist_match {x y z t : Y} (h : dist x z = 0) (h' : dist y t = 0) :
    dist x y = dist z t := by
  linarith only [h, h', dist_triangle4 x z t y, dist_triangle4 z x y t, dist_comm x z, dist_comm y t]

theorem ray_polynomial (h : Busemann Y) (hs : Segments Y) (hc : CutBound (@dist Y _))
    {a b : ℝ → Y} {A B c : ℝ} (ha : Ray a A) (hb : Ray b B)
    (he : ∀ r, 0 ≤ r → dist (a r) (b r) = r * c) (n : ℕ) :
    dist (a n) (b 1) ^ 2 = n * c ^ 2 + n * ((n : ℝ) - 1) * A ^ 2 - ((n : ℝ) - 1) * B ^ 2 := by
  obtain ⟨F, hF, hab⟩ := exists_sector h hs ha hb he
  obtain ⟨p, hp⟩ := hF.seminorm h
  have h₁ (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      p ((r, 0) - (0, s)) = dist (a r) (b s) :=
    (hp (r, 0) (0, s) ⟨hr, le_rfl⟩ ⟨le_rfl, hs⟩).trans (dist_match (hab r hr).1 (hab s hs).2)
  have h₀ : dist (a 0) (b 0) = 0 := by simpa using he 0 le_rfl
  have hA : p (1, 0) = A := by
    have hx := h₁ 1 0 zero_le_one le_rfl
    rw [← dist_match (dist_self (a 1)) h₀, ha 1 0 zero_le_one le_rfl] at hx
    simpa using hx
  have hB : p (0, 1) = B := by
    have hx := h₁ 0 1 le_rfl zero_le_one
    rw [dist_match h₀ (dist_self (b 1)), hb 0 1 le_rfl zero_le_one] at hx
    change p (0 - (0, 1)) = _ at hx
    rw [zero_sub, map_neg_eq_map] at hx
    simpa using hx
  have H := quadratic p (sector_cuts hc p hp) (1, 0) (0, 1) n
  rw [show (n : ℝ) • ((1, 0) : Coord) = ((n : ℝ), 0) by simp,
    h₁ _ _ (by positivity) zero_le_one, h₁ _ _ zero_le_one zero_le_one, he 1 zero_le_one,
    one_mul, hA, hB] at H
  exact H

/-- Midpoint comparison at the common origin in the infinitesimal geometry. -/
theorem opposite_rays (h : Busemann Y) (hs : Segments Y) (hc : CutBound (@dist Y _))
    {a b z : ℝ → Y} {A B X Z : ℝ} (ha : Ray a A) (hb : Ray b A) (hz : Ray z B)
    (ho : ∀ r, 0 ≤ r → dist (a r) (b r) = 2 * r * A)
    (hx : ∀ r, 0 ≤ r → dist (a r) (z r) = r * X)
    (hy : ∀ r, 0 ≤ r → dist (b r) (z r) = r * Z) :
    2 * (A ^ 2 + B ^ 2) ≤ X ^ 2 + Z ^ 2 := by
  by_contra! bad
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B ^ 2 / (2 * (A ^ 2 + B ^ 2) - (X ^ 2 + Z ^ 2)))
  rw [div_lt_iff₀ (sub_pos.mpr bad)] at hn
  have hh := pow_le_pow_left₀ dist_nonneg (dist_triangle (a n) (z 1) (b n)) 2
  rw [ho _ (Nat.cast_nonneg _), dist_comm (z 1)] at hh
  linarith only [hh, hn, ray_polynomial h hs hc ha hz hx n, ray_polynomial h hs hc hb hz hy n,
    sq_nonneg (dist (a n) (z 1) - dist (b n) (z 1))]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Infinitesimal rays from scaled segment distances

The distance of two equal-time points, divided by elapsed time,
is nondecreasing by Busemann convexity. Its limiting slope is
therefore independent of the parametrization used in the limit.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Filter
open scoped Topology

private def time (n : ℕ) (r : ℝ) : Fraction :=
  if h : 0 ≤ r ∧ r ≤ (n : ℝ) + 1
  then ⟨r / (n + 1), div_nonneg h.1 (by positivity), (div_le_one (by positivity)).mpr h.2⟩
  else ⟨0, le_rfl, zero_le_one⟩

private theorem time_scale {n : ℕ} {r : ℝ} (h : 0 ≤ r ∧ r ≤ (n : ℝ) + 1) :
    ((n : ℝ) + 1) * (time n r).val = r := by
  rw [time, dif_pos h]
  exact mul_div_cancel₀ _ (by positivity)

private theorem eventually_large (r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ (n : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hN.le.trans (Nat.cast_le.mpr hn)).trans (le_add_of_nonneg_right zero_le_one)

variable {Y Z : Type} [PseudoMetricSpace Y] [PseudoMetricSpace Z]

def rescale (s : Segments Y) (o : Y) (n : ℕ) (p : Y × ℝ) := s.pt (time n p.2) o p.1

theorem rescale_bound (s : Segments Y) (o : Y) (p : Y × ℝ) :
    ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist (rescale s o n p) o ≤ D := by
  refine ⟨|p.2| * dist o p.1, fun n => ?_⟩
  unfold rescale
  rw [dist_comm, (s.divides _ _ _).1, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  by_cases h : 0 ≤ p.2 ∧ p.2 ≤ (n : ℝ) + 1
  · rw [time_scale h]; exact le_abs_self _
  · simp only [time, dif_neg h, mul_zero]; exact abs_nonneg _

def Rescaled (s : Segments Y) (o : Y) (g : Y × ℝ → Z) (v : Filter ℕ) : Prop :=
  ∀ a b, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (rescale s o n a) (rescale s o n b))
    v (𝓝 (dist (g a) (g b)))

namespace Rescaled

variable {s : Segments Y} {o : Y} {g : Y × ℝ → Z} {v : Filter ℕ} [v.NeBot]
  (h : Rescaled s o g v) (hv : v ≤ atTop) (hb : Busemann Y)

include h hv hb in
theorem ray (x : Y) : Ray (fun r => g (x, r)) (dist o x) := by
  intro r t hr ht
  refine tendsto_nhds_unique (h (x, r) (x, t)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [hv (eventually_large r), hv (eventually_large t)] with n hn hn'
  simp only [rescale]
  rw [speed hb s (s.divides _ _ _) (s.divides _ _ _), ← mul_assoc,
    show ((n : ℝ) + 1) * |(time n r).val - (time n t).val| =
      |((n : ℝ) + 1) * ((time n r).val - (time n t).val)| by rw [abs_mul, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)],
    mul_sub, time_scale ⟨hr, hn⟩, time_scale ⟨ht, hn'⟩]

include h hv hb in
private theorem lower (x y : Y) {r : ℝ} (hr : 0 ≤ r) (u : Fraction) (hu : 0 < u.val) :
    u.val * dist (g (x, r)) (g (y, r)) ≤ r * dist (s.pt u o x) (s.pt u o y) := by
  apply le_of_tendsto ((h (x, r) (y, r)).const_mul u.val)
  filter_upwards [hv (eventually_large r), hv (eventually_large (r / u.val))] with n hn hn'
  rw [div_le_iff₀ hu] at hn'
  have he := time_scale ⟨hr, hn⟩
  have hl : (time n r).val ≤ u.val :=
    le_of_mul_le_mul_left (he.le.trans hn') (by positivity)
  have hd := mul_le_mul_of_nonneg_left (Segments.radial hb s o x y hl)
    (show 0 ≤ (n : ℝ) + 1 by positivity)
  rw [← mul_assoc _ (time n r).val, he, mul_left_comm] at hd
  exact hd

include h hv hb in
private theorem slope (x y : Y) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    t * dist (g (x, r)) (g (y, r)) ≤ r * dist (g (x, t)) (g (y, t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact mul_nonneg hr dist_nonneg
  apply ge_of_tendsto ((h (x, t) (y, t)).const_mul r)
  filter_upwards [hv (eventually_large t)] with n hn
  have he := time_scale ⟨ht.le, hn⟩
  have hu : 0 < (time n t).val := by
    apply pos_of_mul_pos_right (he.symm ▸ ht) (by positivity)
  have hd := mul_le_mul_of_nonneg_left (h.lower hv hb x y hr _ hu)
    (show 0 ≤ (n : ℝ) + 1 by positivity)
  rw [← mul_assoc, he, mul_left_comm] at hd
  exact hd

include h hv hb in
theorem linear (x y : Y) (r : ℝ) (hr : 0 ≤ r) :
    dist (g (x, r)) (g (y, r)) = r * dist (g (x, 1)) (g (y, 1)) := by
  simpa only [one_mul] using le_antisymm (h.slope hv hb x y hr zero_le_one)
    (h.slope hv hb x y zero_le_one hr)

include h hb in
theorem contract (x y : Y) : dist (g (x, 1)) (g (y, 1)) ≤ dist x y := by
  apply le_of_tendsto' (h (x, 1) (y, 1))
  intro n
  let t := time n 1
  have he : ((n : ℝ) + 1) * t.val = 1 := time_scale ⟨zero_le_one, by linarith⟩
  have hh := hb t _ _ _ _ _ _ (s.divides t o x) (s.divides t o y)
  rw [dist_self, mul_zero, zero_add] at hh
  simpa only [rescale, ← mul_assoc, he, one_mul] using
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (n : ℝ) + 1 by positivity)

include h hb in
theorem opposite {x y : Y} (heq : dist x o + dist o y = dist x y) :
    dist (g (x, 1)) (g (y, 1)) = dist x y := by
  refine le_antisymm (h.contract hb _ _) (ge_of_tendsto' (h (x, 1) (y, 1)) ?_)
  intro n
  let t := time n 1
  have he : ((n : ℝ) + 1) * t.val = 1 := time_scale ⟨zero_le_one, by linarith⟩
  have hh := dist_triangle4 x (s.pt t o x) (s.pt t o y) y
  rw [dist_comm x (s.pt t o x), (s.divides t o x).2, (s.divides t o y).2,
    dist_comm o x, ← heq] at hh
  have hd : t.val * dist x y ≤ dist (s.pt t o x) (s.pt t o y) := by rw [← heq]; linarith
  simpa only [rescale, ← mul_assoc, he, one_mul] using
    mul_le_mul_of_nonneg_left hd (show 0 ≤ (n : ℝ) + 1 by positivity)

end Rescaled
end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-!
# Spectral squared-distance comparison

Blow up three segments about their common origin. In the limit the
first two rays are opposite, and each pair spans an affine sector.
The shifted crossing theorem forces the parallelogram law on these
sectors. The comparison for opposite rays gives the midpoint
inequality downstairs, which implies the inequality at every fraction.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Filter

theorem WireModels.midpoints {K Y : Type} [Field K] [PseudoMetricSpace Y]
    (h : WireModels K Y) (s : Segments Y) : MidpointBound Y := by
  intro x y m hm z
  let v := Ultrafilter.of (atTop : Filter ℕ)
  have hv : (v : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Z, _, g, hg, hs, hu⟩ := h.zoom s m (rescale s m) (rescale_bound s m) v
  change Rescaled s m g v at hu
  have hb := h.busemann
  have hx := hm.1
  have hy := hm.2
  dsimp only [half] at hx hy ⊢
  have he : dist m y = dist m x := by rw [dist_comm m x]; linarith
  have ho := hu.opposite hb (show dist x m + dist m y = dist x y by linarith)
  have hy' := hu.ray hv hb y
  rw [he] at hy'
  have hc (t : ℝ) (ht : 0 ≤ t) : dist (g (x, t)) (g (y, t)) = 2 * t * dist m x := by
    rw [hu.linear hv hb _ _ t ht, ho, dist_comm m x, hx]
    ring
  have hbnd := opposite_rays hg.busemann hs (hg.cuts (Sphere.shifted_crossing K))
    (hu.ray hv hb x) hy' (hu.ray hv hb z) hc (hu.linear hv hb x z) (hu.linear hv hb y z)
  rw [dist_comm m x, hx] at hbnd
  linarith only [hbnd, pow_le_pow_left₀ dist_nonneg (hu.contract hb x z) 2,
    pow_le_pow_left₀ dist_nonneg (hu.contract hb y z) 2]

/-- Comparison holds at any spectral site which divides a wire in the
prescribed ratio. The argument applies over every coefficient field. -/
theorem spectralComparison (K : Type) [Field K] : SpectralComparison K := by
  intro S _ _ _ f hf a m b u hm z
  let := TermModel.termMetric hf 1 zero_le_one
  have hd (x y : Term S) : dist x y = TermModel.length hf x y := one_mul _
  have h : WireModels K (Term S) := by
    intro B _ _ _ x D hD hx
    simp only [hd] at hx ⊢
    exact TermModel.length_ordinary hf B x D hD hx
  have hs : Segments (Term S) := by
    intro t x y
    refine ⟨.seg t x y, ?_⟩
    simp only [Divides, hd]
    exact TermModel.length_seg hf t x y
  have ht : Divides u (Term.mark a) (.mark b) (.mark m) := by
    simp only [Divides, hd, TermModel.length_mark]
    exact hm
  have he := (h.midpoints hs).all h.busemann hs ht (.mark z)
  simpa only [hd, TermModel.length_mark] using he

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! Fusion candidates at the actual collision blocks of an affine arrangement. -/

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Motion

open Polynomial Sphere Finset
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] (a : A → Fin 2 → F) (d : Option F)

def centers : Finset F := univ.image fun i => projection (a i) d

abbrev Index := Fin (centers a d).card

def label : Index a d ≃ ↥(centers a d) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def point (j : Index a d) : F := (label a d j).1

def group (i : A) := (label a d).symm
  ⟨projection (a i) d, mem_image_of_mem (fun j => projection (a j) d) (mem_univ i)⟩

theorem group_spec (i : A) : point a d (group a d i) = projection (a i) d := by
  simp [point, group]

theorem point_inj : Function.Injective (point a d) :=
  Subtype.val_injective.comp (label a d).injective

theorem point_mem (j : Index a d) : point a d j ∈ centers a d := (label a d j).2

theorem at_block (j : Index a d) (i : A) :
    group a d i = j ↔ i ∈ pointsOn a (d, point a d j) := by
  rw [← (point_inj a d).eq_iff, group_spec]
  simp [pointsOn]

theorem block_index (k : Option F × F) (h : k ∈ blocks a) : ∃ j, point a k.1 j = k.2 := by
  obtain ⟨i, hi⟩ := (mem_blocks.mp h).2
  exact ⟨group a k.1 i, (group_spec _ _ _).trans (mem_filter.mp hi).2⟩

theorem sum_blocks {R : Type*} [AddCommMonoid R] (b : Option F × F → R) :
    ∑ k ∈ blocks a, b k = ∑ d ∈ directions a, ∑ j, b (d, point a d j) := by
  rw [← sum_fiberwise_of_maps_to (fun k h => (mem_blocks.mp h).1) b]
  refine sum_congr rfl fun d hd => ?_
  symm
  refine sum_bij (fun j _ => (d, point a d j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    obtain ⟨i, _, hi⟩ := mem_image.mp (point_mem a d j)
    exact mem_filter.mpr ⟨mem_blocks.mpr ⟨hd, i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, rfl⟩
  · exact fun _ _ _ _ h => point_inj a d (congrArg Prod.snd h)
  · intro k h
    obtain ⟨hk, rfl⟩ := mem_filter.mp h
    obtain ⟨j, hj⟩ := block_index a k hk
    exact ⟨j, mem_univ _, Prod.ext rfl hj⟩

abbrev Choice (M : ℕ) := Pattern (centers a d).card M

variable {M : ℕ}

def budget (t : Choice a d M) := ∑ j, (t j).val

def term (t : Choice a d M) {e : A → ℕ} : States 1 e → F :=
  fusedTerm (point a d) (group a d) (fun i => collisionOffset (a i) d) (fun i => (t i).val)

def form (e : A → ℕ) (s : F) (x : States 1 e) : F :=
  wick (fun i j => fieldKernel (position (a i.1) s 1, i.2) (position (a j.1) s 1, j.2)) (inputs x)

def degree (e : A → ℕ) := ((directions a).card - 1) * ((∑ i, e i) / 2)

theorem jets (hd : d ∈ directions a) (e : A → ℕ) (hM : 2 * degree a e < M)
    {i : ℕ} (hi : i ≤ degree a e) :
    (fun b : States 1 e => jetAt (degree a e) d i (correlatorPoly a (X : F[X]) 1 (inputs b))) ∈
      Submodule.span F {v | ∃ t : Choice a d M, budget a d t ≤ 2 * i ∧ term a d t = v} := by
  obtain ⟨c, hc⟩ := fusion_terms (r := 1) (e := e) (point a d) (point_inj a d)
    (group a d) (fun j => collisionOffset (a j) d) (jetVar F M) M (jetVar_pow F M)
  rw [show point a d ∘ group a d = fun j => projection (a j) d from funext (group_spec a d)] at hc
  have h := jets_of_fusion a (inputs (r := 1) (e := e)) d hd ((∑ i, e i) / 2)
    (degree a e) M (fun b => by rw [weight_inputs]) rfl hM
    (fun t : Choice a d M => c • term a d t) (budget a d) hc _ hi
  apply (Submodule.span_le.mpr ?_) h
  rintro _ ⟨t, ht, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)

theorem select (e : A → ℕ) (hM : 2 * degree a e < M) (W : Submodule F (States 1 e → F))
    (s : F) (hs : denominator (directions a) s 1 ≠ 0) (he : form a e s ∉ W) :
    ∃ t : ∀ d, Choice a d M, (∀ d ∈ directions a, term a d (t d) ∉ W) ∧
      ∑ d ∈ directions a, budget a d (t d) ≤ 2 * degree a e := by
  let P (x : States 1 e) := correlatorPoly a (X : F[X]) 1 (inputs x)
  refine select_fusions (directions a) P (degree a e)
    (fun d (t : Choice a d M) => term a d t (e := e)) (fun d t => budget a d t)
    ?_ (fun d hd _ hi => jets a d hd e hM hi) W s ?_
  · intro b
    simpa [P, degree, weight_inputs] using (correlator_form a (inputs b)).1
  · have eqn : (fun b => (P b).eval s) =
        (denominator (directions a) s 1 ^ ((∑ i, e i) / 2)) • form a e s := by
      funext b
      have e := correlator_map (aeval s) a (X : F[X]) 1 (inputs b)
      simp only [aeval_X, map_one, correlator_specialize a s 1 hs, weight_inputs] at e
      simpa [P, form] using e
    rw [eqn, W.smul_mem_iff (pow_ne_zero _ hs)]
    exact he

def menu (e : A → ℕ) (M : ℕ) : Finset (States 1 e → F) :=
  (directions a).biUnion fun d => univ.image (fun t : Choice a d M => term a d t)

theorem menu_size (e : A → ℕ) (M : ℕ) :
    (menu a e M).card ≤ (directions a).card * (M + 1) ^ Fintype.card A := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ => card_image_le.trans ?_
  simp only [card_univ, Choice, Pattern, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) card_image_le

/-- Every block has its own cut decomposition of an expensive term, paid
for from a common budget of doubled energy. -/
theorem select_cuts (e : A → ℕ) (hM : 2 * degree a e < M) (W : Submodule F (States 1 e → F))
    (s : F) (hs : denominator (directions a) s 1 ≠ 0) (he : form a e s ∉ W) :
    ∃ b : Option F × F → ℕ, (∑ k ∈ blocks a, b k) ≤ 2 * degree a e ∧
      ∀ k ∈ blocks a, ∃ T ∈ menu a e M, T ∉ W ∧
        ∃ L R : Level 1 (b k) → States 1 e → F,
          (∀ x, T x = ∑ j, L j x * R j x) ∧
          (∀ j x y, (∀ i ∈ pointsOn a k, x i = y i) → L j x = L j y) ∧
          (∀ j x y, (∀ i ∉ pointsOn a k, x i = y i) → R j x = R j y) := by
  obtain ⟨t, ht, hcost⟩ := select a e hM W s hs he
  let b (k : Option F × F) := if h : k.2 ∈ centers a k.1 then
    (t k.1 ((label a k.1).symm ⟨k.2, h⟩)).val else 0
  have hb (d : Option F) (j : Index a d) : b (d, point a d j) = (t d j).val := by
    simp [b, point]
  refine ⟨b, ?_, ?_⟩
  · simpa [sum_blocks, hb, budget] using hcost
  · rintro ⟨d, v⟩ hk
    have hd := (mem_blocks.mp hk).1
    obtain ⟨j, hj⟩ := block_index a _ hk
    change Index a d at j
    change point a d j = v at hj
    subst v
    refine ⟨term a d (t d), mem_biUnion.mpr ⟨d, hd, mem_image_of_mem _ (mem_univ _)⟩, ht d hd, ?_⟩
    rw [hb]
    simp_rw [← at_block a d j]
    exact fused_separates (point a d) (group a d) (fun i => collisionOffset (a i) d) (fun i => (t d i).val) j

end OAI.LinearAlgebra.MatrixExponent.Routing.Motion
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Prices.Chord -/

/-!
# Compatible ordinary prices

A single choice of prices on all finite placements permits comparing
tests that use different subsets of sites. Repeated marks are allowed.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices

open Spectral

structure Atlas (K : Type) (X : Type*) [Field K] [PseudoMetricSpace X] where
  price {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → X) : Tensor K S → ℝ
  valid {S : Type} [Fintype S] [DecidableEq S] [Nontrivial S] (v : S → X) :
    ∃ D, price v ∈ Tensor.ordinary K S D
  wire {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → X) (i j : S) :
    price v (Tensor.wire K i j 2) = dist (v i) (v j)
  place {S T : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype T] [DecidableEq T] [Nonempty T] (v : T → X) (f : S → T) :
    price (v ∘ f) = price v ∘ Tensor.place f

namespace Atlas
variable {K S T : Type} [Field K] [Fintype S] [DecidableEq S]

theorem sum_nontrivial (S T : Type) [Nonempty S] [Nonempty T] : Nontrivial (S ⊕ T) :=
  ⟨.inl (Classical.arbitrary S), .inr (Classical.arbitrary T), by simp⟩

section Pseudo
variable {X : Type*} [PseudoMetricSpace X] (A : Atlas K X)

theorem bounded [Nontrivial S] (x : S → X) {E : ℝ}
    (he : ∀ i j, dist (x i) (x j) ≤ E) :
    A.price x ∈ Tensor.ordinary K S (E * Fintype.card S) := by
  obtain ⟨D, hD⟩ := A.valid x
  have h := Tensor.ordinary_restrict hD id (fun i j => (A.wire x i j).le.trans (he i j))
  simpa only [Function.comp_def, Tensor.place_id] using h

theorem congr [Nonempty S] (x y : S → X) (h : ∀ i, dist (x i) (y i) = 0) :
    A.price x = A.price y := by
  let _ := sum_nontrivial S S
  let z := Sum.elim x y
  obtain ⟨D, d, hd, f, hf, he⟩ := A.valid z
  change A.price (z ∘ Sum.inl) = A.price (z ∘ Sum.inr)
  rw [A.place, A.place, he]
  funext B
  change Tensor.values d f (Tensor.place Sum.inl B) = Tensor.values d f (Tensor.place Sum.inr B)
  by_cases hz : d = 0
  · simp [Tensor.values, hz]
  have hh (i : S) : Tensor.dist f (.inl i) (.inr i) = 0 := by
    have e := (A.wire z (.inl i) (.inr i)).trans (h i)
    rw [he] at e
    exact (mul_eq_zero.mp e).resolve_left hz
  rw [Tensor.values, Tensor.values, Tensor.price_place_eq f hf Sum.inl Sum.inr hh]

def pullback {Y : Type*} [PseudoMetricSpace Y] (f : Y → X)
    (h : ∀ a b, dist (f a) (f b) = dist a b) : Atlas K Y where
  price v := A.price (f ∘ v)
  valid v := A.valid (f ∘ v)
  wire v i j := (A.wire (f ∘ v) i j).trans (h _ _)
  place v g := A.place (f ∘ v) g

end Pseudo

variable {X : Type*} [MetricSpace X] (A : Atlas K X) [Nonempty S]

theorem realized (x : S → X) {D : ℝ} (hd : ∀ i j, dist (x i) (x j) ≤ D) :
    Routing.Realized x (A.price x) D := by
  refine ⟨hd, fun U _ _ _ y hy => ?_⟩
  let _ := sum_nontrivial S U
  let z := Sum.elim x y
  refine ⟨A.price z, A.bounded z hy, fun B => ?_, A.wire z⟩
  rw [← Tensor.place_inl]
  exact congrFun (A.place z Sum.inl).symm B

include A in
theorem space : Routing.SpectralSpace K X :=
  fun _ _ _ _ x => ⟨A.price x, A.wire x, fun _ _ h => A.realized x h⟩

theorem represents (x : S → X) : Routing.Represents K (A.price x) x := by
  refine ⟨A.wire x, fun _ _ _ _ z _ _ h => ?_⟩
  rw [← A.place]
  exact A.realized _ h

end Atlas
end OAI.LinearAlgebra.MatrixExponent.Prices
end

/-! # A common limit for all finite placement prices -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas

open Spectral Filter Topology
variable {K : Type} {X I : Type*} [Field K] [PseudoMetricSpace X]

theorem of_limit (l : Ultrafilter I)
    (P : ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S], (S → X) → I → Tensor K S → ℝ)
    (hv : ∀ {S : Type} [Fintype S] [DecidableEq S] [Nontrivial S] (x : S → X),
      ∃ D, ∀ᶠ i in (l : Filter I), P x i ∈ Tensor.ordinary K S D)
    (hw : ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X) (a b : S),
      Tendsto (fun i => P x i (Tensor.wire K a b 2)) (l : Filter I) (𝓝 (dist (x a) (x b))))
    (hc : ∀ {S T : Type} [Fintype S] [DecidableEq S] [Nonempty S]
      [Fintype T] [DecidableEq T] [Nonempty T] (x : T → X) (y : S → T) (i : I),
      P (x ∘ y) i = P x i ∘ Tensor.place y) :
    ∃ A : Atlas K X, ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X),
      Tendsto (P x) (l : Filter I) (𝓝 (A.price x)) := by
  have lim {S : Type} [Fintype S] [DecidableEq S] [Nontrivial S] (x : S → X) :
      ∃ D, ∃ Q ∈ Tensor.ordinary K S D, Tendsto (P x) (l : Filter I) (𝓝 Q) := by
    obtain ⟨D, hD⟩ := hv x
    exact ⟨D, (Tensor.compact_ordinary _).ultrafilter_le_nhds' (l.map (P x)) (Filter.mem_map.mpr hD)⟩
  have existsQ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X) :
      ∃ Q, Tendsto (P x) (l : Filter I) (𝓝 Q) := by
    let _ := sum_nontrivial S S
    let z := Sum.elim x x
    obtain ⟨_, Q, _, hQ⟩ := lim z
    refine ⟨Q ∘ Tensor.place Sum.inl, tendsto_pi_nhds.mpr fun B => ?_⟩
    exact (tendsto_pi_nhds.mp hQ (Tensor.place Sum.inl B)).congr'
      (Eventually.of_forall fun i => congrFun (hc z Sum.inl i).symm B)
  let A : Atlas K X :=
    { price := fun x => (existsQ x).choose
      valid := fun x => by
        obtain ⟨D, Q, hQ, h⟩ := lim x
        exact ⟨D, tendsto_nhds_unique h (existsQ x).choose_spec ▸ hQ⟩
      wire := fun x a b => tendsto_nhds_unique
        (tendsto_pi_nhds.mp (existsQ x).choose_spec _) (hw x a b)
      place := fun x y => by
        funext B
        apply tendsto_nhds_unique (tendsto_pi_nhds.mp (existsQ (x ∘ y)).choose_spec B)
        exact (tendsto_pi_nhds.mp (existsQ x).choose_spec (Tensor.place y B)).congr'
          (Eventually.of_forall fun i => congrFun (hc x y i).symm B) }
  exact ⟨A, fun x => (existsQ x).choose_spec⟩

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

/-! Compatible prices on a limit of rescaled finite placements. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
open Spectral Filter Topology
variable {K : Type} [Field K] {X I : Type*} [PseudoMetricSpace X]

theorem scaled_limit (l : Ultrafilter I) (Y : I → Type*) [∀ i, PseudoMetricSpace (Y i)]
    (A : ∀ i, Atlas K (Y i)) (w : ∀ i, X → Y i) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hdist : ∀ a b, Tendsto (fun i => s i * dist (w i a) (w i b)) (l : Filter I)
      (𝓝 (dist a b))) :
    ∃ B : Atlas K X, ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
      (x : S → X) (U : Tensor K S),
      Tendsto (fun i => s i * (A i).price (fun s => w i (x s)) U)
        (l : Filter I) (𝓝 (B.price x U)) := by
  let P {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X) (i : I)
      (U : Tensor K S) := s i * (A i).price (fun s => w i (x s)) U
  obtain ⟨B, hB⟩ := Atlas.of_limit l P (by
    intro S _ _ _ x
    obtain ⟨m, hm⟩ := (Set.finite_range (fun u : S × S => dist (x u.1) (x u.2))).bddAbove
    have h : ∀ᶠ i in (l : Filter I), ∀ a b, s i * dist (w i (x a)) (w i (x b)) ≤ m + 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      exact (hdist _ _).eventually_le_const ((hm ⟨(a, b), rfl⟩).trans_lt (lt_add_one _))
    refine ⟨(m + 1) * Fintype.card S, h.mono fun i hi => ?_⟩
    obtain ⟨_, d, hd, f, hf, he⟩ := (A i).valid (fun s => w i (x s))
    have hv : P x i ∈ Tensor.ordinary K S (s i * d) :=
      ⟨_, ⟨mul_nonneg (hs i) hd.1, le_rfl⟩, f, hf, funext fun U => by
        simp only [P, he, Tensor.values, mul_assoc]⟩
    have hw (a b) : P x i (Tensor.wire K a b 2) ≤ m + 1 := by
      unfold P
      rw [(A i).wire]
      exact hi _ _
    simpa only [Function.comp_def, Tensor.place_id] using Tensor.ordinary_restrict hv id hw) (by
    intro S _ _ _ x a b
    simp only [P, Atlas.wire]
    exact hdist _ _) (by
    intro S T _ _ _ _ _ _ x y i
    funext U
    exact congrArg (s i * ·) (congrFun ((A i).place (fun s => w i (x s)) y) U))
  exact ⟨B, fun x U => tendsto_pi_nhds.mp (hB x) U⟩

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

/-!
# Pointed limits of rescaled spectral spaces

Points are represented by bounded sections. The pseudometric keeps
zero-distance representatives distinct. All prices agree on such points.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices
open Spectral Filter Topology

structure Rescale (I : Type*) where
  Y : I → Type
  [metric : ∀ i, MetricSpace (Y i)]
  o : ∀ i, Y i
  d : I → ℝ
  hn : ∀ i, 0 ≤ d i
  l : Ultrafilter I

attribute [instance] Rescale.metric

namespace Rescale
variable {I : Type*} (R : Rescale I)

def Site := {x : ∀ i, R.Y i // ∃ M : ℝ, ∀ᶠ i in (R.l : Filter I), R.d i * dist (x i) (R.o i) ≤ M}

private theorem lim (x y : R.Site) :
    ∃ v : ℝ, Tendsto (fun i => R.d i * dist (x.val i) (y.val i)) (R.l : Filter I) (𝓝 v) := by
  obtain ⟨a, ha⟩ := x.property
  obtain ⟨b, hb⟩ := y.property
  let f := fun i => R.d i * dist (x.val i) (y.val i)
  have h : ∀ᶠ i in (R.l : Filter I), f i ∈ Set.Icc 0 (a + b) := by
    filter_upwards [ha, hb] with i hx hy
    refine ⟨mul_nonneg (R.hn i) dist_nonneg, ?_⟩
    exact (mul_le_mul_of_nonneg_left (dist_triangle_right _ _ (R.o i)) (R.hn i)).trans
      ((mul_add _ _ _).trans_le (add_le_add hx hy))
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' (R.l.map f) (Filter.mem_map.mpr h)
  exact ⟨v, hv⟩

instance : PseudoMetricSpace R.Site where
  dist x y := (R.lim x y).choose
  dist_self x := tendsto_nhds_unique (R.lim x x).choose_spec (by simp)
  dist_comm x y := tendsto_nhds_unique (R.lim x y).choose_spec
    ((R.lim y x).choose_spec.congr' (Eventually.of_forall (fun i => by rw [dist_comm])))
  dist_triangle x y z := le_of_tendsto_of_tendsto' (R.lim x z).choose_spec
    ((R.lim x y).choose_spec.add (R.lim y z).choose_spec)
    (fun i => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (R.hn i))

theorem distance (x y : R.Site) :
    Tendsto (fun i => R.d i * dist (x.val i) (y.val i)) (R.l : Filter I) (𝓝 (dist x y)) :=
  (R.lim x y).choose_spec

variable (C : ∀ i, Routing.Comparison (R.Y i))

def seg (t : Routing.Fraction) (x y : R.Site) : R.Site := by
  refine ⟨fun i => (C i).seg t (x.val i) (y.val i), ?_⟩
  obtain ⟨a, ha⟩ := x.property
  refine ⟨(dist x y + 1) + a, ?_⟩
  filter_upwards [ha, (R.distance x y).eventually_lt_const
    (lt_add_one (dist x y))] with i hx hxy
  let m := (C i).seg t (x.val i) (y.val i)
  have h : dist m (x.val i) ≤ dist (x.val i) (y.val i) := by
    rw [dist_comm, ((C i).along t _ _).start]
    exact mul_le_of_le_one_left dist_nonneg t.2.2
  calc
    R.d i * dist m (R.o i) ≤ R.d i * (dist m (x.val i) + dist (x.val i) (R.o i)) :=
      mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (R.hn i)
    _ ≤ _ := by rw [mul_add]; exact add_le_add ((mul_le_mul_of_nonneg_left h (R.hn i)).trans hxy.le) hx

theorem along (t : Routing.Fraction) (x y : R.Site) : Routing.Along t x y (R.seg C t x y) := by
  intro z
  apply le_of_tendsto_of_tendsto' ((R.distance _ _).pow 2)
    ((((R.distance x z).pow 2).const_mul _ |>.add (((R.distance y z).pow 2).const_mul _)).sub
      (((R.distance x y).pow 2).const_mul _))
  intro i
  change (R.d i * dist ((C i).seg t _ _) _) ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left ((C i).along t (x.val i) (y.val i) (z.val i))
    (sq_nonneg (R.d i))]

variable {K : Type} [Field K]

theorem atlas (A : ∀ i, Atlas K (R.Y i)) :
    ∃ B : Atlas K R.Site, ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
      (x : S → R.Site) (U : Tensor K S),
      Tendsto (fun i => R.d i * (A i).price (fun s => (x s).val i) U)
        (R.l : Filter I) (𝓝 (B.price x U)) := by
  exact Atlas.scaled_limit R.l R.Y A (fun i (x : R.Site) => x.val i) R.d R.hn R.distance

end Rescale
end OAI.LinearAlgebra.MatrixExponent.Prices
end

/-! # Passing compatible prices to the metric completion -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
open Filter Topology
variable {K X Y : Type} [Field K] [PseudoMetricSpace X] [MetricSpace Y]

theorem dense (A : Atlas K X) (f : X → Y) (hf : Isometry f) (hd : DenseRange f) :
    ∃ B : Atlas K Y, ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X),
      B.price (f ∘ x) = A.price x := by
  have appr (y : Y) : ∃ t : ℕ → X, Tendsto (fun n => f (t n)) atTop (𝓝 y) := by
    obtain ⟨x, hx, he⟩ := mem_closure_iff_seq_limit.mp (hd y)
    choose t ht using hx
    exact ⟨t, by simpa only [ht] using he⟩
  choose t ht using appr
  let e := Sum.elim f id
  let _ : PseudoMetricSpace (X ⊕ Y) := PseudoMetricSpace.induced e inferInstance
  let w (n : ℕ) := Sum.elim id (fun y => t y n)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hw (x : X ⊕ Y) : Tendsto (fun n => f (w n x)) (l : Filter ℕ) (𝓝 (e x)) := by
    cases x with
    | inl x => exact tendsto_const_nhds
    | inr y => exact (ht y).mono_left (Ultrafilter.of_le _)
  obtain ⟨B, hB⟩ := scaled_limit l (fun _ => X) (fun _ => A) w (fun _ => 1)
    (fun _ => zero_le_one) (fun a b => by
      change Tendsto _ _ (𝓝 (dist (e a) (e b)))
      simpa only [one_mul, hf.dist_eq] using (hw a).dist (hw b))
  refine ⟨B.pullback Sum.inr (fun _ _ => rfl), fun _ _ _ _ x => ?_⟩
  change B.price (Sum.inr ∘ f ∘ x) = _
  rw [B.congr (Sum.inr ∘ f ∘ x) (Sum.inl ∘ x) fun i => dist_self (f (x i))]
  funext T
  exact tendsto_nhds_unique (hB (Sum.inl ∘ x) T) (by simp [w])

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

/-! # Propagating submean estimates through geodesic constructions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
open Spectral

variable {K S U : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype U] [DecidableEq U] [Nonempty U] {X J : Type*} [PseudoMetricSpace X] [Fintype J]

def Submean (A : Atlas K X) (w : J → ℝ) (x : S → X) (y : J → S → X) : Prop :=
  ∀ B, A.price x B ≤ ∑ j, w j * A.price (y j) B

namespace Submean
variable {A : Atlas K X} {w : J → ℝ} {x : S → X} {y : J → S → X}

theorem reindex (h : A.Submean w x y) (e : U → S) :
    A.Submean w (x ∘ e) (fun j => y j ∘ e) := by
  intro B
  simp only [A.place, Function.comp_apply]
  exact h (Tensor.place e B)

theorem wire (h : A.Submean w x y) (a b : S) :
    dist (x a) (x b) ≤ ∑ j, w j * dist (y j a) (y j b) := by
  simpa only [A.wire] using h (Tensor.wire K a b 2)

theorem extend (h : A.Submean w x y) (hw : ∀ j, 0 ≤ w j)
    (p : U → X) (q : J → U → X)
    (he : ∀ u, ∃ a b : S, ∃ t : ℝ,
      dist (x a) (p u) = t * dist (x a) (x b) ∧
      dist (p u) (x b) = (1 - t) * dist (x a) (x b) ∧
      (∑ j, w j * dist (y j a) (q j u)) ≤ dist (x a) (p u) ∧
      (∑ j, w j * dist (q j u) (y j b)) ≤ dist (p u) (x b)) :
    A.Submean w (Sum.elim x p) (fun j => Sum.elim (y j) (q j)) := by
  let _ := sum_nontrivial S U
  let z := Sum.elim x p
  let v j := Sum.elim (y j) (q j)
  obtain ⟨D, hP⟩ := A.valid z
  let Q (B : Tensor K (S ⊕ U)) := ∑ j, w j * A.price (v j) B
  have hc : Tensor.Cap Q := Tensor.Cap.weighted (fun j =>
    Tensor.cap_ordinary (A.valid (v j)).choose_spec) w hw
  have init (y : S → X) (p : U → X) (B : Tensor K S) :
      A.price (Sum.elim y p) (Tensor.pad U B) = A.price y B := by
    rw [← Tensor.place_inl]
    change (A.price (Sum.elim y p) ∘ Tensor.place Sum.inl) B = _
    rw [← A.place]
    rfl
  have hl (B : Tensor K S) : A.price z (Tensor.place Sum.inl B) ≤ Q (Tensor.pad U B) := by
    simp only [Q, v, z, Tensor.place_inl, init]
    exact h B
  have hh := Tensor.Cap.geodesic_le hP hc Sum.inl Sum.inr hl (fun u => by
    obtain ⟨a, b, t, h₁, h₂, h₃, h₄⟩ := he u
    refine ⟨a, b, t, ?_, ?_, ?_⟩
    · simpa only [Tensor.AtFraction, Tensor.gap, A.wire, z, Sum.elim_inl, Sum.elim_inr]
        using And.intro h₁ h₂
    · simpa only [Tensor.gap, Q, A.wire, z, v, Sum.elim_inl, Sum.elim_inr] using h₃
    · simpa only [Tensor.gap, Q, A.wire, z, v, Sum.elim_inl, Sum.elim_inr] using h₄)
  have id' : Sum.elim Sum.inl Sum.inr = (id : S ⊕ U → S ⊕ U) := by funext i; cases i <;> rfl
  intro B
  simpa only [id', Tensor.place_id] using hh B

end Submean
end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

/-! Convexity and transport for compatible prices on a pseudometric space. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
open Spectral

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] (A : Atlas K X)
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

theorem chord {x y z : S → X} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : ∀ i, dist (x i) (z i) = t * dist (x i) (y i))
    (h₂ : ∀ i, dist (z i) (y i) = (1 - t) * dist (x i) (y i)) (T : Tensor K S) :
    A.price z T ≤ (1 - t) * A.price x T + t * A.price y T := by
  let w : Fin 2 → ℝ := ![1 - t, t]
  let v := Sum.elim x y
  let q : Fin 2 → S → X := ![x, y]
  have h : A.Submean w v (fun _ => v) := by
    intro T
    simp [Fin.sum_univ_two, w, sub_mul]
  have h' := h.extend (fun j => by fin_cases j <;> simp [w, ht, ht']) z q (fun i => by
    refine ⟨.inl i, .inr i, t, h₁ i, h₂ i, ?_, ?_⟩ <;> simp [Fin.sum_univ_two, w, q, v, h₁, h₂])
  have he := h'.reindex (Sum.inr : S → (S ⊕ S) ⊕ S) T
  simpa [Fin.sum_univ_two, w, q, Function.comp_def] using he

theorem move_cost (T : Raw K S) (x y : S → X) :
    |A.price x (Tensor.ofRaw T) - A.price y (Tensor.ofRaw T)| ≤
      ∑ i, dist (x i) (y i) * (Real.log (Fintype.card (T.leg i)) / Real.log 2) := by
  let _ := sum_nontrivial S S
  let z := Sum.elim x y
  obtain ⟨D, d, hd, f, hf, he⟩ := A.valid z
  change |A.price (z ∘ Sum.inl) _ - A.price (z ∘ Sum.inr) _| ≤ _
  rw [A.place, A.place, he]
  have hw (i : S) : d * Tensor.dist f (.inl i) (.inr i) = dist (x i) (y i) := by
    have h := A.wire z (.inl i) (.inr i)
    rw [he] at h
    exact h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hT : Tensor.ofRaw T = 0
  · simp only [hT, Function.comp_apply, Tensor.place_zero, sub_self, abs_zero]
    positivity
  have h := Tensor.price_transport f hf T hT Sum.inl Sum.inr
  have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hd.1) hl.le
  simp only [Finset.mul_sum, ← mul_assoc, hw, Finset.sum_div, mul_div_assoc] at h'
  simp only [Function.comp_apply, Tensor.values, ← mul_sub, ← sub_div, abs_mul, abs_of_nonneg hd.1,
    abs_div, abs_of_pos hl]
  exact h'

theorem label_move (x y : S → X) : |A.price x 2 - A.price y 2| ≤ ∑ i, dist (x i) (y i) := by
  have h := A.move_cost (Raw.shared K Finset.univ 2) x y
  have hd (i : S) : Fintype.card ((Raw.shared K Finset.univ 2).leg i) = 2 := Fintype.card_fin _
  rw [show Tensor.ofRaw (Raw.shared K Finset.univ 2) = 2 from Tensor.shared_all K 2] at h
  simpa [hd, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using h

theorem nonnegative (x : S → X) (T : Tensor K S) : 0 ≤ A.price x T := by
  let _ := sum_nontrivial S S
  let v := Sum.elim x x
  obtain ⟨D, d, hd, f, hf, he⟩ := A.valid v
  change 0 ≤ A.price (v ∘ Sum.inl) T
  rw [A.place, he]
  exact Tensor.values_nonneg hd.1 hf _

theorem collapsed (x : S → X) (h : ∀ i j, dist (x i) (x j) = 0) (T : Tensor K S) :
    A.price x T = 0 := by
  let _ := sum_nontrivial S S
  let v := Sum.elim x x
  have hv (i j : S ⊕ S) : dist (v i) (v j) ≤ 0 := by
    cases i <;> cases j <;> exact (h _ _).le
  obtain ⟨d, hd, f, _, he⟩ := A.bounded v hv
  change A.price (v ∘ Sum.inl) T = 0
  rw [A.place, he, show d = 0 by simpa using hd]
  simp [Tensor.values]

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

/-!
# Simultaneous finite approximations

Approximate the completed placement by finite models. One common
ultrafilter records all finite lists of sites. Original markings
are included by name, even when two marks coincide in the completion.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
open Spectral Filter Topology

variable {K S Y : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
    [MetricSpace Y] {f : Tensor K S →+* ℝ}

theorem approximate (hf : Monotone f) (d : ℝ) (p : Term S → Y) (hd : DenseRange p)
    (he : ∀ (M : TermModel f) (a b), M.Valid a → M.Valid b →
      dist (p a) (p b) = d * Tensor.dist M.g (M.point a) (M.point b)) :
    ∃ (I : Type) (l : Ultrafilter I) (m : I → TermModel f)
      (z : (i : I) → S ⊕ Y → (m i).Site),
      (∀ i a, z i (.inl a) = (m i).point (.mark a)) ∧
      ∀ a b, Tendsto (fun i => d * Tensor.dist (m i).g (z i a) (z i b)) (l : Filter I)
        (𝓝 (dist (Sum.elim (p ∘ Term.mark) id a) (Sum.elim (p ∘ Term.mark) id b))) := by
  classical
  have dense (y : Y) : ∃ t : ℕ → Term S, Tendsto (fun n => p (t n)) atTop (𝓝 y) := by
    obtain ⟨x, hx, he⟩ := mem_closure_iff_seq_limit.mp (hd y)
    choose t ht using hx
    exact ⟨t, by simpa only [ht] using he⟩
  choose t ht using dense
  let I := ℕ × Finset Y
  let l := Ultrafilter.of (atTop : Filter I)
  have hl : (l : Filter I) ≤ atTop := Ultrafilter.of_le _
  have hn : Tendsto (fun i : I => i.1) (l : Filter I) atTop :=
    tendsto_atTop.mpr fun n => hl (eventually_atTop.mpr ⟨(n, ∅), fun _ hi => hi.1⟩)
  let A (i : I) := i.2.image (fun y => t y i.1)
  choose m hm using fun i => exists_model hf (A i)
  let w (i : I) := Sum.elim Term.mark (fun y => t y i.1)
  have valid (a : S ⊕ Y) : ∀ᶠ i in (l : Filter I), (m i).Valid (w i a) := by
    cases a with
    | inl s => exact Eventually.of_forall (fun i => trivial)
    | inr y =>
      apply hl
      refine eventually_atTop.mpr ⟨(0, {y}), fun i hi => ?_⟩
      exact hm i _ (Finset.mem_image.mpr ⟨y, hi.2 (Finset.mem_singleton_self _), rfl⟩)
  have lim (a : S ⊕ Y) : Tendsto (fun i => p (w i a)) (l : Filter I)
      (𝓝 (Sum.elim (p ∘ Term.mark) id a)) := by
    cases a with
    | inl s => exact tendsto_const_nhds
    | inr y => exact (ht y).comp hn
  refine ⟨I, l, m, fun i a => (m i).point (w i a), fun _ _ => rfl, fun a b => ?_⟩
  apply ((lim a).dist (lim b)).congr'
  filter_upwards [valid a, valid b] with i ha hb
  exact he (m i) _ _ ha hb

end OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
end

/-!
# Spectral realization

Assuming squared-distance comparison on finite spectral placements,
complete the geodesic terms generated by the original marking.
Pointwise limits recover compatible ordinary prices for arbitrary
finite placements in the completed space.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Filter Topology

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

variable (K S) in
omit [Nonempty S] in
theorem realize_zero :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (x : S → Y),
      Comparison Y ∧ SpectralSpace K Y ∧ Represents K (0 : Tensor K S → ℝ) x := by
  have eq0 (a b : Unit) : dist a b = 0 := dist_eq_zero.mpr (Subsingleton.elim _ _)
  have H (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (y : T → Unit)
      (D : ℝ) (hD : 0 < D) : Realized y (0 : Tensor K T → ℝ) D := by
    refine ⟨fun i j => (eq0 _ _).le.trans hD.le, ?_⟩
    intro U _ _ _ z _
    let _ := Prices.Atlas.sum_nontrivial T U
    exact ⟨0, Tensor.zero_ordinary (by positivity), fun _ => rfl, fun _ _ => (eq0 _ _).symm⟩
  refine ⟨Unit, inferInstance, inferInstance, fun _ => (), ?_, ?_, ?_⟩
  · intro a b t _ _
    exact ⟨(), by simp, by simp⟩
  · intro T _ _ _ x
    exact ⟨0, fun _ _ => (eq0 _ _).symm, fun D hD _ => H T x D hD⟩
  · exact ⟨fun _ _ => (eq0 _ _).symm, fun T _ _ _ _ D hD _ => H T _ D hD⟩

theorem realize_atlas (hc : SpectralComparison K) {D : ℝ} {P : Tensor K S → ℝ}
    (hp : P ∈ Tensor.ordinary K S D) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (x : S → Y),
      Comparison Y ∧ ∃ A : Prices.Atlas K Y, A.price x = P := by
  classical
  obtain ⟨d, ⟨hd, _⟩, f, hf, rfl⟩ := hp
  obtain ⟨Y, _, _, p, C, hp, he⟩ := TermModel.complete hc hf d hd
  obtain ⟨I, l, M, z, hz, hdist⟩ := TermModel.approximate hf d p hp he
  let x := p ∘ Term.mark
  let π := Sum.elim x id
  let _ : PseudoMetricSpace (S ⊕ Y) := PseudoMetricSpace.induced π inferInstance
  let Q {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] (a : T → S ⊕ Y) (i : I) :=
    Tensor.values d (M i).g ∘ Tensor.place (z i ∘ a)
  obtain ⟨A, hl⟩ := Prices.Atlas.of_limit l Q (by
    intro T _ _ _ a
    refine ⟨d * Fintype.card T, Eventually.of_forall fun i => ?_⟩
    have hm : Tensor.values d (M i).g ∈ Tensor.ordinary K (M i).Site d :=
      ⟨d, ⟨hd, le_rfl⟩, (M i).g, (M i).mono, rfl⟩
    refine Tensor.ordinary_restrict hm _ fun j k => ?_
    exact (mul_le_mul_of_nonneg_left (Tensor.dist_le_one _ (M i).mono _ _) hd).trans_eq (mul_one d)) (by
    intro T _ _ _ a j k
    simp only [Q, Function.comp_apply, Tensor.place_wire]
    exact hdist _ _) (by
    intro T U _ _ _ _ _ _ a b i
    funext B
    simp only [Q, Function.comp_apply, ← Tensor.place_comp, Function.comp_assoc])
  refine ⟨Y, inferInstance, inferInstance, x, C, A.pullback Sum.inr (fun _ _ => rfl), ?_⟩
  change A.price (Sum.inr ∘ x) = _
  have eq : A.price (Sum.inr ∘ x) = A.price Sum.inl :=
    A.congr _ _ fun i => dist_self (x i)
  rw [eq]
  apply tendsto_nhds_unique (hl Sum.inl)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  funext B
  have e : z i ∘ Sum.inl = (M i).point ∘ Term.mark := funext (hz i)
  simp only [Q, Function.comp_apply, e, Tensor.values, (M i).initial]

theorem realize (hc : SpectralComparison K) {D : ℝ} {P : Tensor K S → ℝ}
    (hp : P ∈ Tensor.ordinary K S D) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (x : S → Y),
      Comparison Y ∧ SpectralSpace K Y ∧ Represents K P x := by
  obtain ⟨Y, _, _, x, C, A, rfl⟩ := realize_atlas hc hp
  exact ⟨Y, inferInstance, inferInstance, x, C, A.space, A.represents x⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Finite models for an invariant family of markings

A model for a finite set of group elements realizes all its prices.
Two models containing the support of the same pair of terms agree
on their distance, even after translating the second support.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas

open Routing
open scoped Classical
variable {G K : Type} [Group G] [Field K] [PseudoMetricSpace G]

def Invariant (A : Atlas K G) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → G) (g : G),
    A.price (fun i => g * x i) = A.price x

structure Model (A : Atlas K G) (s : Finset G) where
  Site : Type
  [metric : MetricSpace Site]
  cmp : Comparison Site
  B : Atlas K Site
  mark : G → Site
  prices : ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → G),
    (∀ i, x i ∈ s) → B.price (mark ∘ x) = A.price x

attribute [instance] Model.metric

theorem exists_model (A : Atlas K G) (s : Finset G) : Nonempty (Model A s) := by
  let T := ↥s ⊕ Bool
  have : Nontrivial T := ⟨Sum.inr false, Sum.inr true, fun e => Bool.false_ne_true (Sum.inr.inj e)⟩
  let z : T → G := Sum.elim Subtype.val (fun _ => 1)
  let y (g : G) : T := if h : g ∈ s then .inl ⟨g, h⟩ else .inr false
  obtain ⟨_, h⟩ := A.valid z
  obtain ⟨Y, _, _, p, C, B, hB⟩ := realize_atlas (spectralComparison K) h
  refine ⟨{ Site := Y, cmp := C, B := B, mark := p ∘ y, prices := ?_ }⟩
  intro S _ _ _ x hx
  rw [Function.comp_assoc, B.place, hB, ← A.place]
  have he : z ∘ y ∘ x = x := by funext i; simp [y, z, hx i]
  rw [he]

namespace Model
variable {A : Atlas K G} {s t : Finset G} (M : Model A s)

def sq (a b : Term G) := dsq (a.eval M.cmp M.mark) (b.eval M.cmp M.mark)

omit [Group G] in
theorem marked {x y : G} (hx : x ∈ s) (hy : y ∈ s) :
    dist (M.mark x) (M.mark y) = dist x y := by
  have h := M.prices ![x, y] (by intro i; fin_cases i <;> assumption)
  simpa only [Atlas.wire, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    using congrFun h (Spectral.Tensor.wire K 0 1 2)

private theorem coord {Y Z S : Type} [MetricSpace Y] [MetricSpace Z]
    [Fintype S] [DecidableEq S] [Nonempty S] {x : S → Y} {y : S → Z} (C : Comparison Y)
    (D : Comparison Z) (P : Atlas K Y) (Q : Atlas K Z)
    (he : P.price x = Q.price y) (a b : Term S) :
    dsq (a.eval C x) (b.eval C x) = dsq (a.eval D y) (b.eval D y) := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i : S × S => dist (x i.1) (x i.2))).bddAbove
  have hx i j := hB ⟨(i, j), rfl⟩
  have hy (i j : S) : dist (y i) (y j) ≤ B := by rw [← Q.wire y, ← he, P.wire]; exact hx i j
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  obtain ⟨_, δ, hδ, h⟩ := finite_terms_tests K {a, b} B hε
  exact h C D (P.realized _ hx) (Q.realized _ hy) (by simp [he, hδ.le]) a (by simp) b (by simp)

def names (a b : Term G) : Finset G := insert 1 (a.support ∪ b.support)

theorem invariant (N : Model A t) (H : A.Invariant) (g : G) (a b : Term G)
    (hs : names a b ⊆ s) (ht : ∀ i ∈ names a b, g * i ∈ t) :
    M.sq a b = N.sq (g • a) (g • b) := by
  let W := names a b
  let _ : Nonempty ↥W := ⟨⟨1, Finset.mem_insert_self _ _⟩⟩
  let lift (i : G) : W := if h : i ∈ W then ⟨i, h⟩ else Classical.arbitrary _
  let x (i : W) := i.val
  let y (i : W) := g * i.val
  have he : M.B.price (M.mark ∘ x) = N.B.price (N.mark ∘ y) := by
    rw [M.prices _ (fun i => hs i.property), N.prices _ (fun i => ht _ i.property)]
    exact (H _ x g).symm
  have ev (u : Term G) (h : u.support ⊆ W) :
      (u.map lift).eval M.cmp (M.mark ∘ x) = u.eval M.cmp M.mark ∧
      (u.map lift).eval N.cmp (N.mark ∘ y) = (g • u).eval N.cmp N.mark := by
    change _ ∧ _ = (u.map (g * ·)).eval _ _
    simp only [Term.eval_map]
    constructor <;> apply Term.eval_congr <;> intro i hi <;> simp [lift, x, y, h hi]
  obtain ⟨ha, ha'⟩ := ev a (fun _ hi => Finset.mem_insert_of_mem (Finset.mem_union_left _ hi))
  obtain ⟨hb, hb'⟩ := ev b (fun _ hi => Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))
  have h := coord M.cmp N.cmp M.B N.B he (a.map lift) (b.map lift)
  rwa [ha, hb, ha', hb'] at h

end Model
end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

/-!
# Completing an invariant family of marked points

On each pair of formal segments the distance stabilizes as soon as
the finite model contains all their marks. The resulting table gives
an isometric action on a completion. Take simultaneous limits of
prices to retain the marking on this completion.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas

open Routing Filter Topology
open scoped Classical
variable {G F : Type} [Group G] [Field F] [PseudoMetricSpace G] {A : Atlas F G}

private theorem table (M : ∀ s, Model A s) (H : A.Invariant) :
    ∃ R : Term G → Term G → ℝ, Routing.Table R ∧ (∀ (g : G) a b, R (g • a) (g • b) = R a b) ∧
      ∀ a b, ∀ᶠ s : Finset G in atTop, R a b = (M s).sq a b := by
  let R (a b) := (M (Model.names a b)).sq a b
  have inv (g : G) (a b) : ∀ᶠ s : Finset G in atTop, R a b = (M s).sq (g • a) (g • b) := by
    filter_upwards [eventually_ge_atTop ((Model.names a b).image (g * ·))] with s hs
    exact Model.invariant _ _ H g a b le_rfl fun i hi => hs (Finset.mem_image_of_mem _ hi)
  have he (a b) : ∀ᶠ s : Finset G in atTop, R a b = (M s).sq a b := by simpa using inv 1 a b
  refine ⟨R, ⟨fun _ _ => sq_nonneg _, fun a => ?_, fun a b => ?_, fun a b c => ?_,
    fun t a b c => ?_⟩, fun g a b => ?_, he⟩
  · simp [R, Model.sq, dsq]
  · obtain ⟨s, hs, ht⟩ := ((he a b).and (he b a)).exists
    rw [hs, ht]
    simp only [Model.sq, dsq, dist_comm]
  · obtain ⟨s, h₁, h₂, h₃⟩ := ((he a c).and ((he a b).and (he b c))).exists
    simp only [h₁, h₂, h₃, Model.sq, dsq, Real.sqrt_sq dist_nonneg]
    exact dist_triangle _ _ _
  · obtain ⟨s, h₁, h₂, h₃, h₄⟩ :=
      ((he (.seg t a b) c).and ((he a c).and ((he b c).and (he a b)))).exists
    rw [h₁, h₂, h₃, h₄]
    exact (M s).cmp.along t _ _ _
  · obtain ⟨s, h₁, h₂⟩ := ((he (g • a) (g • b)).and (inv g a b)).exists
    exact h₁.trans h₂.symm

theorem action_hull (A : Atlas F G) (hd : ∀ i j : G, dist i j ≤ 1) (hinv : A.Invariant) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : MulAction G Y)
      (_ : IsIsometricSMul G Y) (C : Comparison Y) (B : Atlas F Y) (o : Y),
        DenseRange (Term.eval C (fun g : G => g • o)) ∧
        (∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → G),
          B.price (fun i => x i • o) = A.price x) ∧ ∀ x y : Y, dist x y ≤ 2 := by
  let M := fun s => Classical.choice (A.exists_model s)
  obtain ⟨R, hR, hg, he⟩ := table M hinv
  obtain ⟨Y, _, _, _, _, C, f, hf, hseg, hr, hact⟩ := hR.realize hg
  let _ : PseudoMetricSpace (Term G) := PseudoMetricSpace.induced f inferInstance
  let l := Ultrafilter.of (atTop : Filter (Finset G))
  have hl : (l : Filter (Finset G)) ≤ atTop := Ultrafilter.of_le _
  let u (s : Finset G) := Term.eval (M s).cmp (M s).mark
  obtain ⟨B, hB⟩ := scaled_limit l (fun s => (M s).Site) (fun s => (M s).B) u
    (fun _ => 1) (fun _ => zero_le_one) (fun a b => by
      apply tendsto_const_nhds.congr'
      filter_upwards [hl (he a b)] with s hs
      rw [one_mul]
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((hr a b).trans hs))
  obtain ⟨D, hD⟩ := B.dense f (Isometry.of_dist_eq fun _ _ => rfl) hf
  let o := f (.mark 1)
  have ho (i : G) : i • o = f (.mark i) := by
    rw [← hact]
    change f (.mark (i * 1)) = _
    rw [mul_one]
  have eval : Term.eval C (fun g : G => g • o) = f := by
    funext a
    induction a with
    | mark i => exact ho i
    | seg t a b ha hb => rw [Term.eval, ha, hb, hseg]
  have hp (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → G) :
      D.price (fun i => x i • o) = A.price x := by
    simp only [ho]
    change D.price (f ∘ Term.mark ∘ x) = _
    rw [hD]
    funext T
    refine tendsto_nhds_unique (hB (Term.mark ∘ x) T) ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [hl (eventually_ge_atTop (Finset.univ.image x))] with s hs
    rw [one_mul]
    exact congrFun ((M s).prices x (fun i => hs (Finset.mem_image_of_mem x (Finset.mem_univ i)))).symm T
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, C, D, o, eval.symm ▸ hf, hp, ?_⟩
  have near (a : Term G) : dist (f a) o ^ 2 ≤ 1 := by
    induction a with
    | mark g =>
      have h := congrFun (hp _ ![g, 1]) (Spectral.Tensor.wire F 0 1 2)
      simp only [Atlas.wire, Matrix.cons_val_zero, Matrix.cons_val_one, ho] at h
      have hg : dist (f (.mark g)) o ≤ 1 := h.le.trans (hd g 1)
      simpa using pow_le_pow_left₀ dist_nonneg hg 2
    | seg t a b ha hb =>
      rw [hseg]
      have ht := t.2.1
      have ht' := sub_nonneg.mpr t.2.2
      refine ((C.along t (f a) (f b) o).trans (sub_le_self _ (by positivity))).trans ?_
      linarith only [mul_le_mul_of_nonneg_left ha ht', mul_le_mul_of_nonneg_left hb ht]
  have radius (x : Y) : dist x o ≤ 1 := by
    refine hf.induction_on (p := fun y => dist y o ≤ 1) x (isClosed_le (by fun_prop) continuous_const) ?_
    exact fun a => (sq_le_sq₀ dist_nonneg zero_le_one).mp (by simpa using near a)
  exact fun x y => by linarith only [dist_triangle_right x y o, radius x, radius y]

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

/-!
# Optimizing the sphere price

Transport makes the quadratic objective coercive. One-site controls
therefore apply to actual maximizers. Their increments and the completed
square bound determine the limiting normalized price and widths.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Sphere Spectral Filter Finset
open scoped Topology

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]
  {Y : Type*} [MetricSpace Y] {x : A → Y} {P : Tensor F A → ℝ}

omit [DecidableEq A] in
private theorem unit_objective (z : A → F) (n : ℕ) (e : A → ℕ) :
    Budget.value (spherePrice P z) (fun _ => 1) n e = objective P z n e := by
  simp [Budget.value, objective]

theorem saturation_of_controlled (h : Controlled F Y) : Saturation F Y := by
  intro A _ _ _ x o ho z hz
  obtain ⟨P, hP, htest⟩ := h x o ho z hz
  let D := ∑ i, dist o (x i) ^ 2
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  let R := 4 * (D + 1) / entropy ^ 2
  have hR : 0 < R := div_pos (by positivity) (sq_pos_of_pos entropy_pos)
  obtain ⟨C, hc⟩ := htest R hR
  have transport (e : A → ℕ) : spherePrice P z e ≤ ∑ i, dist o (x i) * (1 * width (e i)) := by
    simpa using hP.spherePrice_le z e o
  choose e he using Budget.maximizer transport le_rfl zero_lt_one (fun _ => le_rfl)
    z (hP.spherePrice_nonneg _ _) (fun _ ht => hP.spherePrice_zero ht)
  simp only [unit_objective] at he
  let w (n : ℕ) i := width (e n i) / n
  let B (n : ℕ) := objective P z n (e n)
  have hb (n : ℕ) (hn : 0 < n) (i : A) : w n i ≤ 2 * (D + 1) ∧ (e n i : ℝ) ≤ R * (n : ℝ) ^ 2 := by
    have hh := Budget.bounds transport le_rfl zero_lt_one (fun _ => le_rfl) n hn (e n)
      (by rw [unit_objective]; exact (he n hn).1) i
    simpa only [one_mul] using hh
  have hlim : (∀ i, Tendsto (fun n => w n i) atTop (𝓝 (dist o (x i)))) ∧
      Tendsto (fun n => B n / n) atTop (𝓝 (D / 2)) := by
    apply optimizer_limits (C := C) (by positivity : 0 ≤ 2 * (D + 1))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (he n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact fun i => ⟨div_nonneg (width_nonneg _) (by positivity), (hb n hn i).1⟩
    · filter_upwards [eventually_gt_atTop 0, hc] with n hn htest
      obtain ⟨_, hne, hm⟩ := he n hn
      obtain ⟨δ, hδ, hδ', hδ''⟩ := htest (e n) hm (fun i => (hb n hn i).2) hne
      refine ⟨δ, hδ, hδ', fun i g hg => ?_⟩
      rw [mul_assoc, ← width]
      unfold w
      rw [div_mul_eq_mul_div]
      exact hδ'' i g hg
    · filter_upwards with n
      simpa only [unit_objective, one_mul] using Budget.squares transport n (e n)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      unfold w B
      have hi := Budget.increment (μ := fun _ => 1) (p := spherePrice P z) (e n) n hn
      simp only [unit_objective, one_mul] at hi
      rw [hi]
      gcongr
      exact (he (n + 1) (by omega)).2.2 _
  refine ⟨P, hP, e, hlim.1, ?_⟩
  have hs : Tendsto (fun n => ∑ i, (w n i) ^ 2) atTop (𝓝 D) :=
    tendsto_finsetSum _ (fun i _ => (hlim.1 i).pow 2)
  have ht := hlim.2.add (hs.div_const 2)
  rw [add_halves] at ht
  apply ht.congr'
  filter_upwards with n
  unfold w B
  have hi := Budget.normalize (μ := fun _ => 1) (p := spherePrice P z) n (e n)
  simp only [unit_objective, one_mul] at hi
  rw [hi, sub_add_cancel]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Prices.Motion.Rigidity -/

/-! # Submean tests on a valuation disk -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
open Filter
variable {F E : Type} [Field F] [Field E] {X : Type*} [PseudoMetricSpace X]

def weight {n : ℕ} (r : Option (Fin n) → ℚ) (j : Option (Fin n)) : ℝ :=
  (r j : ℝ)⁻¹ / ∑ k, (r k : ℝ)⁻¹

def MovingAt (E : Type) [Field E] [MulAction (G E) X] (A : Atlas F X) (x : X) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (a b : S → K0 E) (v : K0 E), 0 ≤ val E v →
    ∀ {n : ℕ} (c : Fin n → K0 E) (r : Option (Fin n) → ℚ),
      (∀ j, 0 ≤ val E (c j)) → (∀ i j, i ≠ j → val E (c i - c j) = 0) →
      (∀ j, 0 < r j) → (∀ i, 0 < val E (a i)) → (∀ i, 0 < val E (b i)) →
      (∀ i, 0 < val E (t (-r none) * b i)) →
      ∀ᶠ u : E in cocountable, A.Submean (weight r)
        (fun i => shift (a i + b i * v) • x)
        (fun j i => shift (a i + b i * armEnd c r (C u) j) • x)

def Moving (E : Type) [Field E] [MulAction (G E) X] (A : Atlas F X) : Prop :=
  ∀ x, MovingAt E A x

def LeafTests (A : Atlas F X) (L : K0 E → X) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (a b : S → K0 E) (v : K0 E),
    0 ≤ val E v → ∀ {n : ℕ} (c : Fin n → K0 E) (r : Option (Fin n) → ℚ),
      (∀ j, 0 ≤ val E (c j)) → (∀ i j, i ≠ j → val E (c i - c j) = 0) →
      (∀ j, 0 < r j) →
      ∃ u : K0 E, 0 ≤ val E u ∧ A.Submean (weight r)
        (fun i => L (a i + b i * v)) (fun j i => L (a i + b i * armEnd c r u j))

theorem cocountable_neBot (E : Type) [Uncountable E] : (cocountable (α := E)).NeBot := by
  constructor
  intro h
  have he : (∅ : Set E) ∈ cocountable := by simp [h]
  exact Set.not_countable_univ (by simpa using mem_cocountable.mp he)

theorem cocountable_countable (E : Type) : CountableInterFilter (cocountable (α := E)) :=
  cardinalInterFilter_aleph_one_iff.mp inferInstance

theorem integral_C (a : E) : 0 ≤ val E (C a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [val_C ha]

variable {n : ℕ} {r : Option (Fin n) → ℚ}

private theorem denominator_pos (h : ∀ j, 0 < r j) : 0 < ∑ j, (r j : ℝ)⁻¹ :=
  Finset.sum_pos (fun i _ => inv_pos.mpr (Rat.cast_pos.mpr (h i))) Finset.univ_nonempty

theorem weight_pos (h : ∀ j, 0 < r j) (j) : 0 < weight r j :=
  div_pos (inv_pos.mpr (Rat.cast_pos.mpr (h j))) (denominator_pos h)

theorem weight_sum (h : ∀ j, 0 < r j) : ∑ j, weight r j = 1 := by
  unfold weight
  rw [← Finset.sum_div, div_self (denominator_pos h).ne']

theorem weight_scale (e : ℚ) (he : 0 < e) : weight (fun j => e * r j) = weight r := by
  funext j
  simp only [weight, Rat.cast_mul, mul_inv_rev, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (inv_ne_zero (Rat.cast_ne_zero.mpr he.ne'))

theorem weight_iff (h : ∀ j, 0 < r j) (v : ℝ) (w : Option (Fin n) → ℝ) :
    v ≤ ∑ j, weight r j * w j ↔ 0 ≤ ∑ j, (w j - v) / (r j : ℝ) := by
  simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div, le_div_iff₀ (denominator_pos h),
    sub_div, Finset.sum_sub_distrib, sub_nonneg]
  simp only [div_eq_mul_inv, Finset.mul_sum, mul_comm]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-!
# From leaves to points of the disk tree

The leaf metric alone does not locate midpoints in the ambient space.
A three-arm test with a moving midpoint supplies the missing estimate.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
open Routing

structure Leaves (F E X : Type) [Field F] [Field E] [PseudoMetricSpace X] where
  A : Atlas F X
  L : K0 E → X
  along : ∀ (u : Fraction) (x y : X), ∃ m, Along u x y m
  gap : ∀ x y, dist (L x) (L y) = (diskGap x y 1 1 : ℝ)
  tests : LeafTests A L

namespace Leaves
variable {F E X : Type} [Field F] [Field E] [PseudoMetricSpace X] (M : Leaves F E X)

def pt (z : K0 E) (l : ℚ) := (M.along ⟨1 / 2, by norm_num, by norm_num⟩ (M.L z) (M.L (z + t l))).choose

theorem near_leaf {x y : K0 E} {r : ℚ} (hr : r ≤ 1) (h : ↑r ≤ val E (x - y)) :
    dist (M.L x) (M.L y) ≤ 2 * (1 - (r : ℝ)) := by
  rw [M.gap]
  have hb := gap_bound hr hr hr h
  exact_mod_cast (show diskGap x y 1 1 ≤ 2 * (1 - r) by linarith)

theorem branch_leaf {x y : K0 E} {r : ℚ} (hr : r ≤ 1) (h : val E (x - y) = ↑r) :
    dist (M.L x) (M.L y) = 2 * (1 - (r : ℝ)) := by
  rw [M.gap, gap_branch hr hr h]
  push_cast
  ring

theorem ends (z : K0 E) {l : ℚ} (hl : l ≤ 1) :
    dist (M.L z) (M.L (z + t l)) = 2 * (1 - (l : ℝ)) :=
  M.branch_leaf hl (by rw [AddValuation.map_sub_swap, add_sub_cancel_left, val_t])

theorem midpoint (z : K0 E) {l : ℚ} (hl : l ≤ 1) :
    dist (M.L z) (M.pt z l) = 1 - (l : ℝ) ∧ dist (M.pt z l) (M.L (z + t l)) = 1 - (l : ℝ) := by
  have h := (M.along ⟨1 / 2, by norm_num, by norm_num⟩ (M.L z) (M.L (z + t l))).choose_spec
  have h₁ := h.start
  have h₂ := h.rev.start
  rw [dist_comm (M.L (z + t l)) _, dist_comm (M.L (z + t l)) _] at h₂
  rw [M.ends z hl] at h₁ h₂
  change dist (M.L z) (M.pt z l) = (1 / 2) * _ at h₁
  change dist (M.pt z l) (M.L (z + t l)) = (1 - 1 / 2) * _ at h₂
  constructor <;> linarith

private theorem test (z : K0 E) {l : ℚ} (hl : l ≤ 1) (b v : K0 E) (hv : 0 ≤ val E v)
    {n : ℕ} (c : Fin n → K0 E) (r : Option (Fin n) → ℚ)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (hr : ∀ j, 0 < r j) (p : Option (Fin n) → X)
    (hp : ∑ j, weight r j * dist (M.L z) (p j) ≤ 1 - (l : ℝ))
    (hq : ∑ j, weight r j * dist (p j) (M.L (z + t l)) ≤ 1 - (l : ℝ)) :
    ∃ u : K0 E, 0 ≤ val E u ∧
      0 ≤ ∑ j, (dist (p j) (M.L (z + b * armEnd c r u j)) - dist (M.pt z l) (M.L (z + b * v))) / (r j : ℝ) := by
  let a := ![z, z + t l, z]
  let b' := ![0, 0, b]
  obtain ⟨u, hu, h⟩ := M.tests (Fin 3) a b' v hv c r hc hd hr
  refine ⟨u, hu, (weight_iff hr _ _).mp ?_⟩
  obtain ⟨h₁, h₂⟩ := M.midpoint z hl
  have H := h.extend (fun j => (weight_pos hr j).le) (fun _ : Unit => M.pt z l)
    (fun j _ => p j) (by
      intro _
      refine ⟨0, 1, 1 / 2, ?_⟩
      simp only [a, b', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, h₁, h₂, M.ends z hl]
      exact ⟨by ring, by ring, hp, hq⟩)
  exact H.wire (.inr ()) (.inl 2)

private theorem outward (z : K0 E) {l a : ℚ} (hl : l ≤ 1) (ha : a ≤ l)
    (w : K0 E) (hw : 0 ≤ val E w) :
    dist (M.pt z l) (M.L (z + t a * w)) ≤ (1 - (l : ℝ)) + 2 * (1 - (a : ℝ)) := by
  refine (dist_triangle _ (M.L z) _).trans ?_
  rw [dist_comm (M.pt z l) _, (M.midpoint z hl).1, dist_comm (M.L z) _]
  exact add_le_add le_rfl (M.near_leaf (ha.trans hl) (by rw [add_sub_cancel_left]; exact scaled_le a hw))

private theorem unlimited {a b : ℝ} (h : ∀ s : ℚ, 0 < s → (s : ℝ) * a ≤ b) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨s, hs⟩ := exists_rat_gt (max 0 (b / a))
  exact (h s (Rat.cast_pos.mp ((le_max_left _ _).trans_lt hs))).not_gt
    ((div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hs))

/-- Points in the unit disk of the midpoint comparison. -/
theorem inner (z : K0 E) {l : ℚ} (hl : l ≤ 1) (v : K0 E) (hv : 0 ≤ val E v) :
    dist (M.pt z l) (M.L (z + t l * v)) ≤ 1 - (l : ℝ) := by
  rcases hl.eq_or_lt with rfl | hl
  · simpa using M.outward z le_rfl le_rfl v hv
  let h := 1 - l
  have hh : 0 < h := sub_pos.mpr hl
  have hh' : (0 : ℝ) < h := Rat.cast_pos.mpr hh
  have ee : (h : ℝ) = 1 - l := by simp [h]
  let J := dist (M.pt z l) (M.L (z + t l * v))
  have I : 2 * (J - h) ≤ 0 := by
    refine unlimited (b := (3 * (h : ℝ) - J) * h) fun s hs => ?_
    let r : Option (Fin 2) → ℚ := fun j => j.elim s (fun _ => h)
    let c : Fin 2 → K0 E := ![0, 1]
    let p : Option (Fin 2) → X := fun j => j.elim (M.pt z l) ![M.L z, M.L (z + t l)]
    have hs' : (0 : ℝ) < s := Rat.cast_pos.mpr hs
    have hr (j) : 0 < r j := by cases j <;> assumption
    have hc (j) : 0 ≤ val E (c j) := by fin_cases j <;> simp [c]
    have hd (i j) (hne : i ≠ j) : val E (c i - c j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [c]
    have e : weight r (some 0) = weight r (some 1) := rfl
    have sum := weight_sum hr
    rw [Fintype.sum_option, Fin.sum_univ_two, e] at sum
    have es : (weight r none + (weight r (some 1) + weight r (some 1))) * (1 - (l : ℝ)) = 1 - l := by
      rw [sum, one_mul]
    obtain ⟨u, hu, H⟩ := M.test z hl.le (t l) v hv c r hc hd hr p (by
      simp only [Fintype.sum_option, Fin.sum_univ_two, p, Option.elim_none, Option.elim_some,
        Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, (M.midpoint z hl.le).1, M.ends z hl.le]
      linarith only [es]) (by
      simp only [Fintype.sum_option, Fin.sum_univ_two, p, Option.elim_none, Option.elim_some,
        Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, (M.midpoint z hl.le).2, M.ends z hl.le, e]
      linarith only [es])
    simp only [Fintype.sum_option, Fin.sum_univ_two, p, c, r, armEnd, Option.elim_none, Option.elim_some,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_add, mul_one,
      ← mul_assoc, ← t_add, ← sub_eq_add_neg, show l + h = 1 by unfold h; ring] at H
    have vanish (a : K0 E) : dist (M.L a) (M.L (a + t 1 * u)) = 0 := by
      rw [dist_comm]
      apply le_antisymm _ dist_nonneg
      simpa using M.near_leaf (x := a + t 1 * u) (y := a) le_rfl
        (by rw [add_sub_cancel_left]; exact scaled_le 1 hu)
    rw [← add_assoc z (t l), vanish, vanish] at H
    have hu' := M.outward z hl.le (show l - s ≤ l by linarith) u hu
    rw [Rat.cast_sub] at hu'
    change 0 ≤ (_ - J) / _ + ((0 - J) / _ + (0 - J) / _) at H
    rw [← add_div, div_add_div _ _ hs'.ne' hh'.ne', le_div_iff₀ (mul_pos hs' hh')] at H
    rw [ee] at H ⊢
    linarith only [H, mul_le_mul_of_nonneg_right hu' (ee ▸ hh'.le)]
  linarith

/-- Any distant leaf lies on an arm through the same midpoint. -/
theorem outer (z : K0 E) {l a : ℚ} (hl : l ≤ 1) (ha : a ≤ l) (v : K0 E) (hv : 0 ≤ val E v) :
    dist (M.pt z l) (M.L (z + t a * v)) ≤ 1 + (l : ℝ) - 2 * a := by
  rcases ha.eq_or_lt with rfl | ha
  · linarith only [M.inner z hl v hv]
  let J := dist (M.pt z l) (M.L (z + t a * v))
  have e : J - (1 + (l : ℝ) - 2 * a) ≤ 0 := by
    refine unlimited (b := (3 - (l : ℝ) - 2 * a - J) * (l - a)) fun s hs => ?_
    let r : Option (Fin 1) → ℚ := fun j => j.elim s (fun _ => l - a)
    have hr : ∀ j, 0 < r j := by
      intro j; cases j
      · exact hs
      · exact sub_pos.mpr ha
    have hs' : (0 : ℝ) < s := Rat.cast_pos.mpr hs
    have ha' : (0 : ℝ) < l - a := sub_pos.mpr (Rat.cast_lt.mpr ha)
    obtain ⟨u, hu, H⟩ := M.test z hl (t a) v hv (fun _ => 0) r (by simp)
      (fun i j h => (h (Subsingleton.elim _ _)).elim) hr (fun _ => M.pt z l)
      (by simp only [← Finset.sum_mul, weight_sum hr, one_mul, (M.midpoint z hl).1, le_refl])
      (by simp only [← Finset.sum_mul, weight_sum hr, one_mul, (M.midpoint z hl).2, le_refl])
    simp only [Fintype.sum_option, Fin.sum_univ_one, r, armEnd, Option.elim_none, Option.elim_some,
      zero_add, ← mul_assoc, ← t_add, ← sub_eq_add_neg, add_sub_cancel, Rat.cast_sub] at H
    have hu' := M.outward z hl (show a - s ≤ l by linarith) u hu
    rw [Rat.cast_sub] at hu'
    change 0 ≤ (_ - J) / _ + (_ - J) / _ at H
    rw [div_add_div _ _ hs'.ne' ha'.ne', le_div_iff₀ (mul_pos hs' ha')] at H
    linarith only [H, mul_le_mul_of_nonneg_right hu' ha'.le,
      mul_le_mul_of_nonneg_left (M.inner z hl u hu) hs'.le]
  exact sub_nonpos.mp e

end Leaves
end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! # Distances between the chosen disk midpoints -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Leaves
open Routing
variable {F E X : Type} [Field F] [Field E] [PseudoMetricSpace X] (M : Leaves F E X)

include M in
/-- Two ordered points on a common segment have distance equal to
the difference of their distances from the initial endpoint. -/
private theorem ordered (a b x y : X)
    (hx : dist a x + dist x b = dist a b) (hy : dist a y + dist y b = dist a b)
    (hxy : dist a x ≤ dist a y) : dist x y = dist a y - dist a x := by
  refine le_antisymm ?_ (by linarith [dist_triangle a x y])
  by_cases h : dist a b = 0
  · linarith [dist_nonneg (x := x) (y := b), dist_triangle_left x y a]
  have hh : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm h)
  let s : Fraction := ⟨dist a x / dist a b, div_nonneg dist_nonneg hh.le,
    (div_le_one hh).mpr (by linarith [dist_nonneg (x := x) (y := b)])⟩
  obtain ⟨p, hp⟩ := M.along s a b
  have e : s.val * dist a b = dist a x := div_mul_cancel₀ _ h
  have bound (z : X) (hz : dist a z + dist z b = dist a b) :
      dist p z ^ 2 ≤ (dist a z - dist a x) ^ 2 := by
    refine (hp z).trans_eq ?_
    rw [dist_comm b z, show dist z b = dist a b - dist a z by linarith, ← e]
    ring
  have h₁ : dist p x = 0 := by nlinarith only [bound x hx]
  have h₂ := (sq_le_sq₀ dist_nonneg (sub_nonneg.mpr hxy)).mp (bound y hy)
  linarith [dist_triangle_left x y p]

private theorem reached {z w : K0 E} {l a : ℚ} (hl : l ≤ 1) (ha : a ≤ l)
    (h : ↑a ≤ val E (w - z)) : dist (M.pt z l) (M.L w) ≤ 1 + (l : ℝ) - 2 * a := by
  have hb := M.outer z hl ha _ (le_unscale h)
  rwa [unscale, add_sub_cancel] at hb

theorem across {z w : K0 E} {l a : ℚ} (hl : l ≤ 1) (ha : a ≤ l)
    (h : val E (w - z) = ↑a) :
    dist (M.L z) (M.pt z l) + dist (M.pt z l) (M.L w) = dist (M.L z) (M.L w) := by
  apply le_antisymm _ (dist_triangle _ _ _)
  rw [(M.midpoint z hl).1, dist_comm (M.L z) (M.L w), M.branch_leaf (ha.trans hl) h]
  linarith only [M.reached hl ha h.ge]

private theorem nested {z w : K0 E} {l m : ℚ} (hl : l ≤ m) (hm : m ≤ 1)
    (h : ↑l ≤ val E (w - z)) : dist (M.pt z l) (M.pt w m) = (m : ℝ) - l := by
  have hl' := hl.trans hm
  let u := w + t l
  have hv : val E (u - w) = ↑l := by unfold u; rw [add_sub_cancel_left, val_t]
  have hu : ↑l ≤ val E (u - z) := by
    rw [show u - z = (u - w) + (w - z) by ring]
    exact (val E).map_le_add hv.ge h
  have hx := M.reached hl' le_rfl h
  have hy := M.reached hl' le_rfl hu
  rw [dist_comm] at hx
  have hb : dist (M.L w) (M.L u) = 2 * (1 - (l : ℝ)) := M.ends w hl'
  have H := dist_triangle (M.L w) (M.pt z l) (M.L u)
  have h₁ : dist (M.L w) (M.pt z l) = 1 - (l : ℝ) := by linarith
  have h₂ := (M.midpoint w hm).1
  rw [dist_comm, M.ordered (M.L w) (M.L u) _ _ (M.across hm hl hv)
    (by linarith) (by rw [h₁, h₂]; exact sub_le_sub_left (Rat.cast_le.mpr hl) _), h₁, h₂]
  ring

private theorem separate {z w : K0 E} {l m r : ℚ} (hl : l ≤ 1) (hm : m ≤ 1)
    (hr : r ≤ l) (hr' : r ≤ m) (h : val E (z - w) = ↑r) :
    dist (M.pt z l) (M.pt w m) = (l : ℝ) + m - 2 * r := by
  have hw := M.across hm hr' h
  rw [dist_comm (M.L w) (M.L z), dist_comm (M.pt w m) (M.L z),
    dist_comm (M.L w) (M.pt w m), add_comm] at hw
  have hx := M.across hl hr ((val E).map_sub_swap w z |>.trans h)
  have h₁ := (M.midpoint z hl).1
  have h₂ := (M.midpoint w hm).1
  rw [dist_comm] at h₂
  have hd := M.branch_leaf (hr.trans hl) h
  have hr₁ : (r : ℝ) ≤ l := Rat.cast_le.mpr hr
  have hr₂ : (r : ℝ) ≤ m := Rat.cast_le.mpr hr'
  rw [M.ordered _ _ _ _ hx hw (by linarith)]
  linarith

theorem metric (z w : K0 E) {l m : ℚ} (hl : l ≤ 1) (hm : m ≤ 1) :
    dist (M.pt z l) (M.pt w m) = (diskGap z w l m : ℝ) := by
  wlog h : l ≤ m generalizing z w l m
  · rw [dist_comm, gap_symm]
    exact this w z hm hl (le_of_not_ge h)
  rcases le_or_gt (l : WithTop ℚ) (val E (z - w)) with hle | hlt
  · rw [gap_of_le h hle hl, Rat.cast_sub]
    exact M.nested h hm (by rwa [AddValuation.map_sub_swap])
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  have hrl : r ≤ l := WithTop.coe_le_coe.mp (hr.trans_le hlt.le)
  rw [gap_branch hrl (hrl.trans h) hr.symm, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  exact M.separate hl hm hrl (hrl.trans h) hr.symm

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Leaves
end

/-!
# Submean comparison on the branches of the disk tree

For each moving leaf choose a distant endpoint whose distance
from that leaf is constant throughout the star. Harmonic depths
then give harmonic distances to both endpoints of the segment.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
variable {F E X : Type} [Field F] [Field E] [PseudoMetricSpace X]

theorem arm_bound {n : ℕ} {c : Fin n → K0 E} (hc : ∀ j, 0 ≤ val E (c j))
    {r : Option (Fin n) → ℚ} (hr : ∀ j, 0 < r j) {u : K0 E} (hu : 0 ≤ val E u)
    (j : Option (Fin n)) : ↑(-r none) ≤ val E (armEnd c r u j) := by
  cases j with
  | none => exact scaled_le _ hu
  | some j =>
    exact (WithTop.coe_le_coe.mpr (neg_nonpos.mpr (hr _).le)).trans
      ((val E).map_le_add (hc j) (scaled_pos (hr _) hu).le)

private theorem far {n : ℕ} (a b : K0 E) (s l : ℚ) (k : Option (Fin n) → ℚ) :
    ∃ (w : K0 E) (q : ℚ), q < 1 ∧ q ≤ l ∧ (∀ j, q ≤ k j) ∧
      ∀ v : K0 E, ↑(-s) ≤ val E v → val E (w - (a + b * v)) = ↑q := by
  obtain ⟨d, hd⟩ := (Set.finite_range k).bddBelow
  obtain ⟨e, he⟩ : ∃ e : ℚ, ↑e ≤ val E b := by
    cases val E b
    · exact ⟨0, le_top⟩
    · exact ⟨_, le_rfl⟩
  let q := min (min 0 (e - s - 1)) (min l d)
  have hq : q < e - s := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (sub_one_lt _))
  refine ⟨a + t q, q, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt zero_lt_one),
    (min_le_right _ _).trans (min_le_left _ _),
    fun j => ((min_le_right _ _).trans (min_le_right _ _)).trans (hd ⟨j, rfl⟩), fun v hv => ?_⟩
  have hval : val E (t q) < val E (-(b * v)) := by
    rw [val_t, AddValuation.map_neg, AddValuation.map_mul]
    refine (WithTop.coe_lt_coe.mpr hq).trans_le ?_
    rw [sub_eq_add_neg, WithTop.coe_add]
    exact add_le_add he hv
  rw [show a + t q - (a + b * v) = t q + -(b * v) by ring, (val E).map_add_eq_of_lt_left hval, val_t]

private theorem average {n : ℕ} (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j)
    (l : ℚ) (k : Option (Fin n) → ℚ) (h : ∑ j, (k j - l) / r j = 0) :
    ∑ j, weight r j * (k j : ℝ) = (l : ℝ) := by
  have hz : ∑ j, ((k j : ℝ) - l) / r j = 0 := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_sub, Rat.cast_zero] using
      congrArg (fun t : ℚ => (t : ℝ)) h
  apply le_antisymm _ ((weight_iff hr _ _).mpr hz.ge)
  have ha : 0 ≤ ∑ j, (-(k j : ℝ)- -(l : ℝ)) / r j := by
    simp only [neg_sub_neg, ← neg_sub (k _ : ℝ), neg_div, Finset.sum_neg_distrib, hz, neg_zero, le_refl]
  simpa using (weight_iff hr _ _).mpr ha

theorem Leaves.harmonic (M : Leaves F E X) {n : ℕ} (a b : Four (K0 E)) (c : Fin n → K0 E)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j)
    (l : Four ℚ) (k : Option (Fin n) → Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hk : ∀ j i, k j i ≤ 1)
    (h : ∀ i, ∑ j, (k j i - l i) / r j = 0) (v : K0 E) (hv : 0 ≤ val E v) :
    ∃ u : K0 E, 0 ≤ val E u ∧ M.A.Submean (weight r)
      (fun i => M.pt (diskAffine a b v i) (l i))
      (fun j i => M.pt (diskAffine a b (armEnd c r u j) i) (k j i)) := by
  choose w q hq hq₁ hq₂ hw using fun i => far (a i) (b i) (r none) (l i) (fun j => k j i)
  let x (t : K0 E) := Sum.elim (fun i => M.L (diskAffine a b t i)) (fun i => M.L (w i))
  let p (t : K0 E) (d : Four ℚ) (i : Fin 4) := M.pt (diskAffine a b t i) (d i)
  have H (u : K0 E) :
      (fun i => M.L (Sum.elim a w i + Sum.elim b (fun _ => 0) i * u)) = x u := by
    funext i
    cases i <;> simp [x, diskAffine]
  obtain ⟨u, hu, hh⟩ := M.tests _ (Sum.elim a w) (Sum.elim b (fun _ => 0)) v hv c r hc hd hr
  rw [H v, show (fun j i => M.L (Sum.elim a w i + Sum.elim b (fun _ => 0) i * armEnd c r u j)) =
    (fun j => x (armEnd c r u j)) from funext (fun j => H _)] at hh
  let e := armEnd c r u
  have he (i : Fin 4) (t : K0 E) (ht : ↑(-r none) ≤ val E t)
      (d : Four ℚ) (hd : d i ≤ 1) (hqd : q i ≤ d i) :
      dist (x t (.inl i)) (x t (.inr i)) = 2 * (1 - (q i : ℝ)) ∧
      dist (x t (.inl i)) (p t d i) = 1 - (d i : ℝ) ∧
      dist (p t d i) (x t (.inr i)) = (1 - 2 * (q i : ℝ)) + d i := by
    have H := hw i t ht
    change val E (w i - diskAffine a b t i) = _ at H
    have h₁ := M.branch_leaf (hq i).le H
    rw [dist_comm] at h₁
    have h₂ := (M.midpoint (diskAffine a b t i) hd).1
    have h₃ := M.across hd hqd H
    exact ⟨h₁, h₂, by dsimp [x, p]; linarith only [h₁, h₂, h₃]⟩
  have hh' := hh.extend (fun j => (weight_pos hr j).le) (p v l) (fun j => p (e j) (k j)) (by
    intro i
    obtain ⟨hi, h₁, h₂⟩ := he i v ((WithTop.coe_le_coe.mpr (neg_nonpos.mpr (hr _).le)).trans hv)
      l (hl i) (hq₁ i)
    have hj (j) := he i (e j) (arm_bound hc hr hu j) (k j) (hk j i) (hq₂ i j)
    have hd : 2 * (1 - (q i : ℝ)) ≠ 0 := by
      have ht : (q i : ℝ) < 1 := by exact_mod_cast hq i
      positivity
    let t := (1 - (l i : ℝ)) / (2 * (1 - (q i : ℝ)))
    have ht : t * (2 * (1 - (q i : ℝ))) = 1 - l i := div_mul_cancel₀ _ hd
    refine ⟨.inl i, .inr i, t, ?_, ?_, ?_, ?_⟩
    · rw [hi, h₁, ht]
    · rw [hi, h₂, sub_mul, ht]
      ring
    · change (∑ j, weight r j * dist (x (e j) (.inl i)) (p (e j) (k j) i)) ≤ _
      simp_rw [(hj _).2.1]
      rw [h₁]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, weight_sum hr,
        average r hr _ _ (h i), le_refl]
    · change (∑ j, weight r j * dist (p (e j) (k j) i) (x (e j) (.inr i))) ≤ _
      simp_rw [(hj _).2.2]
      rw [h₂]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, weight_sum hr, one_mul,
        average r hr _ _ (h i), le_refl])
  exact ⟨u, hu, hh'.reindex Sum.inr⟩

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-!
# Submean tests on the geodesic hull

First allow a different orbit mark at every slot. Simultaneous
geodesic interpolation then gives the tests for terms. A countable
intersection and continuity in placement pass them to the closure.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices
open Spectral Filter Topology

variable {F S : Type} [Field F] [Fintype S] [DecidableEq S] [Nonempty S]
  {X : Type*} [PseudoMetricSpace X] (A : Atlas F X)

theorem Atlas.transport (T : Raw F S) (ht : Tensor.ofRaw T ≠ 0) (x y : S → X) :
    |A.price x (Tensor.ofRaw T) - A.price y (Tensor.ofRaw T)| ≤
      (∑ i, dist (x i) (y i) * Real.log (Fintype.card (T.leg i))) / Real.log 2 := by
  let _ := sum_nontrivial S S
  let z := Sum.elim x y
  obtain ⟨D, d, hd, f, hf, he⟩ := A.valid z
  have hw (i : S) : d * Tensor.dist f (.inl i) (.inr i) = dist (x i) (y i) := by
    have h := A.wire z (.inl i) (.inr i)
    rw [he] at h
    exact h
  change |A.price (z ∘ Sum.inl) _ - A.price (z ∘ Sum.inr) _| ≤ _
  rw [A.place, A.place, he]
  simp only [Function.comp_apply, Tensor.values, ← mul_sub, ← sub_div, ← mul_div_assoc,
    abs_div, abs_of_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num)), abs_mul, abs_of_nonneg hd.1]
  have h := mul_le_mul_of_nonneg_left (Tensor.price_transport f hf T ht Sum.inl Sum.inr) hd.1
  rw [Finset.mul_sum] at h
  simp only [← mul_assoc, hw] at h
  exact div_le_div_of_nonneg_right h (Real.log_nonneg (by norm_num))

theorem Atlas.continuous_price (T : Tensor F S) : Continuous (fun x : S → X => A.price x T) := by
  refine Quotient.inductionOn T fun t => ?_
  change Continuous (fun x : S → X => A.price x (Tensor.ofRaw t))
  by_cases ht : Tensor.ofRaw t = 0
  · have he (x : S → X) : A.price x 0 = 0 := by
      let _ := sum_nontrivial S S
      let z := Sum.elim x x
      obtain ⟨D, d, _, f, _, he⟩ := A.valid z
      change A.price (z ∘ Sum.inl) 0 = _
      rw [A.place, he]
      simp [Tensor.place_zero, Tensor.values]
    simp only [ht, he]
    exact continuous_const
  apply continuous_iff_continuousAt.mpr
  intro x
  let g (y : S → X) := (∑ i, dist (y i) (x i) * Real.log (Fintype.card (t.leg i))) / Real.log 2
  have hg : Continuous g := by unfold g; fun_prop
  have hzero : g x = 0 := by simp [g]
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (g := g) ?_ ?_)
  · intro y
    rw [Real.dist_eq]
    exact A.transport t ht y x
  · rw [← hzero]
    exact hg.continuousAt

end OAI.LinearAlgebra.MatrixExponent.Prices

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
open Filter Routing
open scoped Topology

variable {E F : Type} [Field F] [Field E] {X : Type*} [MetricSpace X]
  [MulAction (G E) X] [IsIsometricSMul (G E) X] {A : Atlas F X} {o : X}

private def depth : Term (G E) → ℕ
  | .mark _ => 0
  | .seg _ x y => max (depth x) (depth y) + 1

omit [IsIsometricSMul (G E) X] in
private theorem split_term (C : Comparison X) (o : X) {d : ℕ} (t : Term (G E)) (ht : depth t ≤ d + 1) :
    let ev := Term.eval C (fun g : G E => g • o)
    ∃ l r : Term (G E), depth l ≤ d ∧ depth r ≤ d ∧ ∃ u : ℝ,
      dist (ev l) (ev t) = u * dist (ev l) (ev r) ∧
      dist (ev t) (ev r) = (1 - u) * dist (ev l) (ev r) := by
  cases t with
  | mark g => exact ⟨.mark g, .mark g, Nat.zero_le _, Nat.zero_le _, 0, by simp, by simp⟩
  | seg u l r =>
    have h := C.along u (Term.eval C (fun g => g • o) l) (Term.eval C (fun g => g • o) r)
    refine ⟨l, r, (le_max_left _ _).trans (Nat.le_of_succ_le_succ ht),
      (le_max_right _ _).trans (Nat.le_of_succ_le_succ ht), u.val, h.start, ?_⟩
    have he := h.rev.start
    rw [dist_comm, dist_comm (Term.eval C _ r) (Term.eval C _ l)] at he
    exact he

theorem MovingAt.term (ho : MovingAt E A o) (C' : Comparison X) (T : Term (G E)) :
    MovingAt E A (T.eval C' (fun g => g • o)) := by
  intro S _ _ _ a b v hv n c r hc hd hr ha hb he
  let ev := Term.eval C' (fun g : G E => g • o)
  let m (w : K0 E) (i : S) := a i + b i * w
  let e (u : E) := armEnd c r (K0.C u)
  have mulpos {x y : K0 E} (hx : 0 < val E x) (hy : 0 ≤ val E y) : 0 < val E (x * y) := by
    rw [AddValuation.map_mul]
    exact hx.trans_le (le_add_of_nonneg_right hy)
  have hmv i : 0 < val E (m v i) := (val E).map_lt_add (ha i) (mulpos (hb i) hv)
  have hme u j i : 0 < val E (m (e u j) i) := by
    apply (val E).map_lt_add (ha i)
    cases j with
    | none =>
      rw [show e u none = t (-r none) * K0.C u from rfl, ← mul_assoc, mul_comm (b i)]
      exact mulpos (he i) (integral_C u)
    | some j =>
      apply mulpos (hb i)
      apply (val E).map_le_add (hc j)
      exact (mulpos (by rw [val_t]; exact WithTop.coe_pos.mpr (hr _)) (integral_C u)).le
  let act {U : Type} (z : U → S) (f : U → Term (G E)) (w : K0 E) (i : U) :=
    shift (m w (z i)) • ev (f i)
  have terms (d : ℕ) : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (z : U → S) (f : U → Term (G E)), (∀ i, depth (f i) ≤ d) →
      ∀ᶠ u : E in cocountable, A.Submean (weight r) (act z f v) (fun j => act z f (e u j)) := by
    induction d with
    | zero =>
      intro U _ _ _ z f hf
      have marks (i : U) : ∃ g, f i = .mark g := by
        cases h : f i with
        | mark g => exact ⟨g, rfl⟩
        | seg _ _ _ => have hw := hf i; simp [h, depth] at hw
      choose g hg using marks
      let a' i := a (z i) + idx (g i)
      have hh := ho U a' (b ∘ z) v hv c r hc hd hr
        (fun i => (val E).map_lt_add (ha _) (idx_pos _)) (fun i => hb _) (fun i => he _)
      have eq (w : K0 E) (hw : ∀ i, 0 < val E (m w i)) :
          act z f w = fun i => shift (a' i + b (z i) * w) • o := by
        funext i
        unfold act
        rw [hg]
        change shift (m w (z i)) • (g i • o) = _
        rw [show a' i + b (z i) * w = m w (z i) + idx (g i) from add_right_comm _ _ _,
          shift_add (hw _) (idx_pos _), shift_idx, mul_smul]
      filter_upwards [hh] with u hu
      simp only [eq v hmv, eq _ (hme u _)]
      exact hu
    | succ d ih =>
      intro U _ _ _ z f hf
      choose l r' hl hr' t ht₁ ht₂ using fun i => split_term C' o (f i) (hf i)
      let z' := Sum.elim z z
      let f' := Sum.elim l r'
      have hf' (i : U ⊕ U) : depth (f' i) ≤ d := by cases i <;> first | exact hl _ | exact hr' _
      filter_upwards [ih (U ⊕ U) z' f' hf'] with u hu
      have hh := hu.extend (fun j => (weight_pos hr j).le) (act z f v)
        (fun j => act z f (e u j)) (fun i => by
          refine ⟨.inl i, .inr i, t i, ?_, ?_, ?_, ?_⟩
          all_goals simp only [act, z', f', Sum.elim_inl, Sum.elim_inr, dist_smul]
          · exact ht₁ i
          · exact ht₂ i
          · rw [← Finset.sum_mul, weight_sum hr, one_mul]
          · rw [← Finset.sum_mul, weight_sum hr, one_mul])
      exact hh.reindex Sum.inr
  exact terms (depth T) S id (fun _ => T) fun _ => le_rfl

theorem Moving.of_dense (ho : MovingAt E A o) (C' : Comparison X)
    (h : DenseRange (Term.eval C' (fun g : G E => g • o))) : Moving E A := by
  intro x S _ _ _ a b v hv n c r hc hd hr ha hb he
  obtain ⟨y, hy, hx⟩ := mem_closure_iff_seq_limit.mp (h x)
  let m (w : K0 E) (x : X) (i : S) := shift (a i + b i * w) • x
  let _ := cocountable_countable E
  have hw : ∀ᶠ u : E in cocountable, ∀ k : ℕ, A.Submean (weight r) (m v (y k))
      (fun j => m (armEnd c r (K0.C u) j) (y k)) := by
    apply eventually_countable_forall.mpr
    intro k
    obtain ⟨t, ht⟩ := hy k
    rw [← ht]
    exact ho.term C' t S a b v hv c r hc hd hr ha hb he
  filter_upwards [hw] with u hu
  intro B
  have hp (w : K0 E) : Continuous (fun z => A.price (m w z) B) :=
    (A.continuous_price B).comp (continuous_pi fun i => (isometry_smul X (shift (a i + b i * w))).continuous)
  have ht : IsClosed {z | A.price (m v z) B ≤
      ∑ j, weight r j * A.price (m (armEnd c r (K0.C u) j) z) B} :=
    isClosed_le (hp v) (continuous_finsetSum _ fun j _ => continuous_const.mul (hp _))
  exact ht.mem_of_tendsto hx (Eventually.of_forall fun k => hu k B)

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! # Restricting the submean comparison to a single wire -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
open Filter
variable {F E : Type} [Field F] [Field E] [Uncountable E]
    {X : Type*} [MetricSpace X] [MulAction (G E) X] {A : Atlas F X}

private theorem Moving.test (h : Moving E A) (x : X) {q : ℚ} (hq : 0 < q)
    (w : K0 E) (hw : 0 ≤ val E w) {n : ℕ} (c : Fin n → K0 E) (r : Option (Fin n) → ℚ)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (hr : ∀ j, 0 < r j) (hr' : r none < q) :
    ∃ u : K0 E, 0 ≤ val E u ∧
      0 ≤ ∑ j, (cost x (t q * armEnd c r u j) - cost x (t q * w)) / (r j : ℝ) := by
  have := cocountable_neBot E
  let b : Fin 2 → K0 E := ![0, t q]
  have hb : ∀ i, 0 < val E (b i) := by intro i; fin_cases i <;> simp [b, hq]
  have ht : ∀ i, 0 < val E (t (-r none) * b i) := by
    intro i
    fin_cases i
    · simp [b]
    change 0 < val E (t (-r none) * t q)
    rw [← t_add, val_t, WithTop.coe_pos]
    linarith
  obtain ⟨u, hu⟩ := (h x (Fin 2) (fun _ => 0) b w hw c r hc hd hr (by simp) hb ht).exists
  refine ⟨C u, integral_C u, (weight_iff hr _ _).mp ?_⟩
  simpa [b, cost] using hu.wire 0 1

theorem Moving.radial (h : Moving E A) : RadialStars E X := by
  constructor
  · intro x a b c ha hab hbc w hw
    let r : Option (Fin 1) → ℚ := fun j => if j = none then b - a else c - b
    have hr : ∀ j, 0 < r j := by
      intro j
      unfold r
      split <;> linarith
    obtain ⟨u, hu, h'⟩ := h.test x (ha.trans hab) w hw (fun _ => 0) r (by simp)
      (fun i j hij => (hij (Subsingleton.elim _ _)).elim) hr (by simp [r, ha])
    simp only [Fintype.sum_option, Fin.sum_univ_one, r, armEnd, zero_add, ite_true,
      Option.some_ne_none, ite_false, ← mul_assoc, ← t_add, Rat.cast_sub] at h'
    rw [show b + -(b - a) = a by ring, show b + (c - b) = c by ring] at h'
    have h₁ : (a : ℝ) < b := Rat.cast_lt.mpr hab
    have h₂ : (b : ℝ) < c := Rat.cast_lt.mpr hbc
    refine ⟨u, hu, ?_⟩
    have he : (cost x (t b * w) - cost x (t a * u)) / ((b : ℝ) - a) ≤
        (cost x (t c * u) - cost x (t b * w)) / ((c : ℝ) - b) := by
      rw [← neg_sub, neg_div]
      linarith only [h']
    rw [div_le_div_iff₀ (sub_pos.mpr h₁) (sub_pos.mpr h₂)] at he
    linarith only [he]
  · intro x q s hs hq w v hw hv
    let c : Fin 2 → K0 E := ![0, v]
    have hc (j) : 0 ≤ val E (c j) := by fin_cases j <;> simp [c, hv]
    have hd (i j) (hn : i ≠ j) : val E (c i - c j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [c]
    obtain ⟨u, hu, h'⟩ := h.test x (hs.trans hq) w hw c (fun _ => s) hc hd (fun _ => hs) hq
    refine ⟨u, hu, ?_⟩
    rw [← Finset.sum_div, le_div_iff₀ (Rat.cast_pos.mpr hs), zero_mul,
      Fintype.sum_option, Fin.sum_univ_two] at h'
    simp only [armEnd, c, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, ← mul_assoc,
      ← t_add, ← sub_eq_add_neg] at h'
    linarith only [h']

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-!
# Submean estimates survive the zoom

Dilation of the coefficients multiplies the lengths of all arms by
the same positive number. A single residue outside countably many
exceptions works throughout the sequence of zooms.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
open Filter Topology Routing
variable {E F : Type} [Field E] [Field F]

private theorem dilate_integral {x : K0 E} (hx : 0 ≤ val E x) {e : ℚ} (he : 0 < e) :
    0 ≤ val E (dilate e he x) := by
  rw [val_dilate]
  generalize val E x = v at *
  cases v with
  | top => simp
  | coe v =>
    rw [WithTop.map_coe, WithTop.coe_nonneg]
    exact mul_nonneg he.le (WithTop.coe_nonneg.mp hx)

private theorem Dilation.affine (D : Dilation) (i : ℕ) (a b z : K0 E) :
    D.index i (a + b * z) = D.index i a + D.index i b * dilate (D.e i) (D.pos i) z := by
  simp only [index, zoom, map_add, map_mul, mul_add, mul_assoc]

private theorem dilate_end {e : ℚ} (he : 0 < e) {n : ℕ} (c : Fin n → K0 E)
    (r : Option (Fin n) → ℚ) (u : E) (j : Option (Fin n)) :
    dilate e he (armEnd c r (C u) j) =
      armEnd (dilate e he ∘ c) (fun k => e * r k) (C u) j := by
  cases j <;> simp [armEnd]

variable {X : Type} [MetricSpace X] [MulAction (G E) X] {A : Atlas F X}

private theorem Moving.zoom [Uncountable E] (h : Moving E A) (D : Dilation) (x : X)
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (a b : S → K0 E) (v : K0 E) (hv : 0 ≤ val E v)
    {n : ℕ} (c : Fin n → K0 E) (r : Option (Fin n) → ℚ)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (hr : ∀ j, 0 < r j) :
    ∃ u : E, ∀ᶠ i in atTop, A.Submean (weight r)
      (fun j => D.point x i (a j + b j * v))
      (fun k j => D.point x i (a j + b j * armEnd c r (C u) k)) := by
  let event (i : ℕ) := ∀ j, 0 < val E (D.index i (a j)) ∧ 0 < val E (D.index i (b j)) ∧
      0 < val E (D.index i (t (-r none) * b j))
  have he : ∀ᶠ i in atTop, event i := eventually_all.mpr fun j =>
    (D.positive _).and ((D.positive _).and (D.positive _))
  have := cocountable_neBot E
  have := cocountable_countable E
  have aux : ∀ᶠ u : E in cocountable, ∀ i, event i → A.Submean (weight r)
      (fun j => D.point x i (a j + b j * v))
      (fun k j => D.point x i (a j + b j * armEnd c r (C u) k)) := by
    refine eventually_countable_forall.mpr fun i => ?_
    by_cases hi : event i
    swap
    · exact Eventually.of_forall (fun _ h => (hi h).elim)
    let f := dilate (E := E) (D.e i) (D.pos i)
    let t' (k) := D.e i * r k
    have hd' (j k) (hj : j ≠ k) : val E ((f ∘ c) j - (f ∘ c) k) = 0 := by
      rw [Function.comp_apply, Function.comp_apply, ← map_sub, val_dilate, hd j k hj]
      simp
    have hb' (j) : 0 < val E (t (-t' none) * D.index i (b j)) := by
      have heq : D.index i (t (-r none) * b j) = t (-t' none) * D.index i (b j) := by
        simp only [Dilation.index, K0.zoom, map_mul, dilate_t, mul_neg, t']
        rw [mul_left_comm]
      rw [← heq]
      exact (hi j).2.2
    have H := h x S (fun j => D.index i (a j)) (fun j => D.index i (b j)) (f v)
      (dilate_integral hv _) (f ∘ c) t' (fun j => dilate_integral (hc j) _) hd'
      (fun j => mul_pos (D.pos i) (hr j)) (fun j => (hi j).1) (fun j => (hi j).2.1) hb'
    filter_upwards [H] with u hu _
    rw [show weight t' = weight r from weight_scale _ (D.pos i)] at hu
    simpa only [Dilation.point, Dilation.affine, dilate_end] using hu
  obtain ⟨u, hu⟩ := aux.exists
  exact ⟨u, he.mono hu⟩

theorem Moving.limit [Uncountable E] [CompleteSpace X] [IsIsometricSMul (G E) X]
    (h : Moving E A) (C : Comparison X) {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M)
    (o : X) (hm : ∃ a : ℝ, 0 < a ∧ o ∉ fixed (level E a))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ b, 0 < b ∧ profile E o b < ε) :
    ∃ (Y : Type) (_ : PseudoMetricSpace Y) (B : Atlas F Y) (L : K0 E → Y),
      (∀ (u : Fraction) (x y : Y), ∃ m, Along u x y m) ∧
      (∀ x y, dist (L x) (L y) = (diskDist (leaf x) (leaf y) : ℝ)) ∧ LeafTests B L := by
  obtain ⟨x, D, _, hw⟩ := h.radial.leaves C hM o hm hs
  let R : Rescale ℕ :=
    { Y := fun _ => X, o := fun _ => x, d := D.factor
      hn := fun i => (D.pos_factor i).le, l := Ultrafilter.of atTop }
  have hl : (R.l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let L (z : K0 E) : R.Site := ⟨fun i => D.point x i z, by
    have hd := (hw z 0).eventually_le_const (lt_add_one _)
    refine ⟨(diskDist (leaf z) (leaf 0) : ℝ) + 1, hl ?_⟩
    have he (i : ℕ) : D.point x i (0 : K0 E) = x := by simp [Dilation.point, Dilation.index, K0.zoom]
    simp only [he] at hd
    exact hd⟩
  obtain ⟨B, hB⟩ := R.atlas (fun _ => A)
  refine ⟨R.Site, inferInstance, B, L, fun t x y => ⟨_, R.along (fun _ => C) t x y⟩,
    fun z w => tendsto_nhds_unique (R.distance (L z) (L w)) ((hw z w).mono_left hl), ?_⟩
  intro S _ _ _ a b v hv n c r hc hd hr
  obtain ⟨u, hu⟩ := h.zoom D x a b v hv c r hc hd hr
  refine ⟨K0.C u, integral_C u, fun Z => ?_⟩
  apply le_of_tendsto_of_tendsto (hB _ Z)
    (tendsto_finsetSum _ (fun j _ => (hB _ Z).const_mul (weight r j)))
  filter_upwards [hl hu] with i hi
  have hy := mul_le_mul_of_nonneg_left (hi Z) (D.pos_factor i).le
  rw [Finset.mul_sum] at hy
  exact hy.trans_eq (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-!
# Rigidity of analytic motion

A nonconstant action with the disk tests and continuity at the origin
produces a configuration of leaves on the disk tree. Excluding
that configuration forces the action to fix the chosen mark.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
variable {F E X : Type} [Field F] [Field E]

def Leaves.tree [PseudoMetricSpace X] (M : Leaves F E X) : MotionTree F E where
  rate x l := M.A.price (fun i => M.pt (x i) (l i)) 2
  realized x l hl := by
    let p := fun i => M.pt (x i) (l i)
    obtain ⟨D, hD⟩ := M.A.valid p
    exact ⟨D, _, hD, rfl, fun i j => (M.A.wire p i j).trans (M.metric _ _ (hl i) (hl j))⟩
  chord x y z l m k hl hm hk θ h₀ h₁ left right := by
    refine M.A.chord (Rat.cast_nonneg.mpr h₀) (by exact_mod_cast h₁) ?_ ?_ 2
    · intro i
      rw [M.metric _ _ (hl i) (hk i), M.metric _ _ (hl i) (hm i), left i, Rat.cast_mul]
    · intro i
      rw [M.metric _ _ (hk i) (hm i), M.metric _ _ (hl i) (hm i), right i,
        Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
  star a b c hc hd r hr l k hl hk he v hv := by
    obtain ⟨u, hu, H⟩ := M.harmonic a b c hc hd r hr l k hl hk he v hv
    exact ⟨fun _ => u, fun _ => hu, (weight_iff hr _ _).mp (H 2)⟩

variable [Uncountable E] [MetricSpace X] [CompleteSpace X]
  [MulAction (G E) X] [IsIsometricSMul (G E) X] {A : Atlas F X}

/-- Continuity need only hold at the chosen mark. -/
theorem Moving.constant (h : Moving E A) (C : Routing.Comparison X) {M : ℝ}
    (hM : ∀ x y : X, dist x y ≤ M) (o : X)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ b, 0 < b ∧ profile E o b < ε)
    (hF : ∀ (Y : Type) [PseudoMetricSpace Y], Leaves F E Y → False) : ∀ g : G E, g • o = o := by
  intro g
  by_contra hn
  have hz : idx g ≠ 0 := by
    intro he
    apply hn
    rw [← shift_idx g, he, shift_zero, one_smul]
  obtain ⟨s, hv⟩ := WithTop.ne_top_iff_exists.mp ((val E).ne_top_iff.mpr hz)
  have hpos : 0 < s := WithTop.coe_pos.mp (hv.symm ▸ idx_pos g)
  have moved : o ∉ fixed (level E s) := fun hy => hn (hy g ((mem_level _ _).mpr hv.le))
  obtain ⟨Y, _, B, L, ha, hw, ht⟩ := h.limit C hM o ⟨s, Rat.cast_pos.mpr hpos, moved⟩ hs
  exact hF Y ⟨B, L, ha, hw, ht⟩

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Routing.Fixed -/

section
/-! # Rounding repetition counts for a scalable substitution -/

namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Finset

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Round each count up to a whole block, charging one extra block per
letter. Put the unused budget on the distinguished letter. -/
def rounded (a₀ : A) (m z : ℕ) (t : A → ℕ) (a : A) : ℕ :=
  t a / z + 1 + if a = a₀ then m - ∑ j, t j / z else 0

theorem rounded_mem (a₀ : A) {m z : ℕ} (hz : 0 < z)
    {t : A → ℕ} (ht : t ∈ histograms A (m * z)) :
    rounded a₀ m z t ∈ histograms A (m + Fintype.card A) := by
  have hs : ∑ a, t a / z ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [sum_mul, ← mem_histograms.mp ht]
    exact sum_le_sum fun a _ => Nat.div_mul_le_self _ _
  apply mem_histograms.mpr
  simp only [rounded, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
    mul_one, sum_ite_eq', mem_univ, ite_true]
  omega

theorem rounded_covers (a₀ : A) (m : ℕ) {z : ℕ} (hz : 0 < z) (t : A → ℕ) (a : A) :
    t a ≤ rounded a₀ m z t a * z := by
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ _ hz).le.trans (Nat.mul_le_mul_left z (Nat.le_add_right _ _))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Local coefficients of a rounded substitution

Occurrences of each letter use consecutive addresses. All addresses
left over after rounding contract to the scalar one.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WordSum

open Finset Control

variable {K S X Y A : Type} [Field K] [Fintype A] [DecidableEq A] {n : ℕ}

def profile (a₀ : A) (m z : ℕ) (w : Fin n → A) : A → ℕ :=
  rounded a₀ m z (fun a => histogram w a none)

theorem profile_mem (a₀ : A) {m z : ℕ} (hn : n = m * z) (hz : 0 < z) (w : Fin n → A) :
    profile a₀ m z w ∈ histograms A (m + Fintype.card A) := by
  apply rounded_mem a₀ hz
  rw [mem_histograms, ← hn]
  simpa only [histogram_none, card_univ, Fintype.card_fin] using
    (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := w) (by simp)).symm

abbrev Address (z : ℕ) (t : A → ℕ) := Σ a : A, Fin (t a * z)

variable [Inhabited Y]

/-- Values on out-of-range addresses only matter for rejected profiles. -/
def factor (L : A → S → X → Y → K) (U : A → S → Y → K)
    (z : ℕ) (w : Fin n → A) (t : A → ℕ) (s : S) (x : Fin n → X) (y : Address z t → Y) : K :=
  (∏ i, L (w i) s (x i) (if h : rank w i < t (w i) * z then y ⟨w i, ⟨rank w i, h⟩⟩ else default)) *
    ∏ u : Address z t, if histogram w u.1 none ≤ u.2.val then U u.1 s (y u) else 1

variable [Fintype S] [DecidableEq S] [Fintype Y]
  (P : A → (S → Y) → K) (L : A → S → X → Y → K) (U : A → S → Y → K)
  (hU : ∀ a, ∑ y, (∏ s, U a s (y s)) * P a y = 1)

include hU in
private theorem contract (w : Fin n → A) {z : ℕ} (t : A → ℕ)
    (ht : ∀ a, histogram w a none ≤ t a * z) (x : Fin n → S → X) :
    (∑ y : Address z t → S → Y,
      (∏ s, factor L U z w t s (fun i => x i s) (fun u => y u s)) * ∏ u, P u.1 (y u)) =
      ∏ i, ∑ y, (∏ s, L (w i) s (x i s) (y s)) * P (w i) y := by
  classical
  have ok (i) := (rank_lt w i).trans_le (ht (w i))
  let send (i : Fin n) : Address z t := ⟨w i, ⟨rank w i, ok i⟩⟩
  have inj : Function.Injective send := fun i j h =>
    rank_injective w (congrArg (fun u : Address z t => (u.1, u.2.val)) h)
  let unused (u : Address z t) := histogram w u.1 none ≤ u.2.val
  have used (i) : ¬ unused (send i) := (rank_lt w i).not_ge
  have spare {u} (hu : u ∉ univ.image send) : unused u := by
    by_contra h
    obtain ⟨i, hi, hr⟩ := (rank_range w u.1 u.2.val).mpr (lt_of_not_ge h)
    refine hu (mem_image.mpr ⟨i, mem_univ _, Sigma.ext hi ?_⟩)
    exact (Fin.heq_ext_iff (congrArg (fun a => t a * z) hi)).mpr hr
  let row (s : S) (u : Address z t) (v : Y) :=
    (∏ i, if send i = u then L (w i) s (x i s) v else 1) *
      if unused u then U u.1 s v else 1
  have split (s) (y : Address z t → Y) :
      factor L U z w t s (fun i => x i s) y = ∏ u, row s u (y u) := by
    unfold row
    rw [prod_mul_distrib, prod_comm]
    simp only [factor, dif_pos (ok _), prod_ite_eq, mem_univ, ite_true]
    rfl
  let weight (u : Address z t) (v : S → Y) := (∏ s, row s u (v s)) * P u.1 v
  have factors (y : Address z t → S → Y) :
      (∏ s, factor L U z w t s (fun i => x i s) (fun u => y u s)) * (∏ u, P u.1 (y u)) =
        ∏ u, weight u (y u) := by
    simp_rw [split]
    rw [prod_comm, ← prod_mul_distrib]
  simp_rw [factors]
  rw [← Fintype.prod_sum weight]
  have empty (u) (_ : u ∈ univ) (hu : u ∉ univ.image send) : ∑ y, weight u y = 1 := by
    have hne (i) : send i ≠ u := fun he => hu (mem_image.mpr ⟨i, mem_univ _, he⟩)
    simpa only [weight, row, hne, ite_false, prod_const_one, spare hu, ite_true, one_mul] using hU u.1
  rw [← prod_subset (subset_univ _) empty, prod_image inj.injOn]
  apply prod_congr rfl
  intro i _
  simp only [weight, row, inj.eq_iff, prod_ite_eq', mem_univ, ite_true, used, ite_false, mul_one]
  rfl

include hU in
/-- Separate the outer histogram from the selector word. Exactly one
histogram contributes per word. The identity does not divide by a
multiplicity and holds in positive characteristic. -/
theorem expand (T : (S → X) → K)
    (hT : ∀ x, T x = ∑ a, ∑ y, (∏ s, L a s (x s) (y s)) * P a y)
    (a₀ : A) {m z : ℕ} (hn : n = m * z) (hz : 0 < z) (x : Fin n → S → X) :
    (∏ i, T (x i)) =
      ∑ t : ↥(histograms A (m + Fintype.card A)), ∑ w : Fin n → A,
        if profile a₀ m z w = t.val then
          ∑ y : Address z t.val → S → Y,
            (∏ s, factor L U z w t.val s (fun i => x i s) (fun u => y u s)) *
              ∏ u, P u.1 (y u)
        else 0 := by
  classical
  rw [sum_comm]
  simp_rw [hT]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  let t : ↥(histograms A (m + Fintype.card A)) := ⟨profile a₀ m z w, profile_mem a₀ hn hz w⟩
  rw [Fintype.sum_eq_single t]
  · rw [if_pos (show profile a₀ m z w = t.val from rfl)]
    exact (contract P L U hU w t.val (rounded_covers a₀ m hz _) x).symm
  · intro u hu
    exact if_neg (fun he => hu (Subtype.ext he.symm))

end OAI.LinearAlgebra.MatrixExponent.Routing.WordSum
end

/-!
# Checking a rounded profile

The total count fixes the distinguished letter. Every other count can
be checked in a separate table on just one logarithmic-width counter.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WordSum

open Control Install Finset

variable {K A R : Type} [Field K] [Fintype A] [DecidableEq A] [Fintype R]
  (a₀ : A) (D : (R → Bool) → A)

private theorem profile_eq {m z n : ℕ} (hn : n = m * z) (hz : 0 < z)
    (t : ↥(histograms A (m + Fintype.card A))) (w : Fin n → A) :
    profile a₀ m z w = t.val ↔ ∀ a ≠ a₀, histogram w a none / z + 1 = t.val a := by
  have e (a : A) (ha : a ≠ a₀) : profile a₀ m z w a = histogram w a none / z + 1 := by
    simp [profile, rounded, ha]
  constructor
  · exact fun he a ha => (e a ha).symm.trans (congrFun he a)
  · intro h
    have h' (a : A) (ha : a ≠ a₀) : profile a₀ m z w a = t.val a := (e a ha).trans (h a ha)
    funext a
    by_cases ha : a ≠ a₀
    · exact h' a ha
    have : a = a₀ := not_ne_iff.mp ha
    subst a
    have hs := (mem_histograms.mp (profile_mem a₀ hn hz w)).trans (mem_histograms.mp t.property).symm
    rw [← sum_erase_add univ _ (mem_univ a₀), ← sum_erase_add univ _ (mem_univ a₀),
      sum_congr rfl (fun i hi => h' i (mem_erase.mp hi).1)] at hs
    exact add_left_cancel hs

/-- Tests on all counters cost linear times logarithmic in the number
of positions, for each fixed alphabet and encoding. -/
theorem check_net : ∃ B : ℕ, ∀ h m z : ℕ, 2 ^ h = m * z → 0 < z →
    ∀ t : ↥(histograms A (m + Fintype.card A)),
      Weight K (fun x : Fin (2 ^ h) × R → Bool =>
        if profile a₀ m z (letters D x) = t.val then 1 else 0) (B * 2 ^ h * (h + 1)) := by
  let B := rankCost R A + Fintype.card A + 20
  refine ⟨Fintype.card R + Fintype.card A * (5 * Fintype.card R + B), fun h m z hn hz t => ?_⟩
  let test (a : A) (x : Fin (2 ^ h) × R → Bool) :=
    if a ≠ a₀ → histogram (letters D x) a none / z + 1 = t.val a then (1 : K) else 0
  have one (a : A) : Weight K (test a) (B * 2 ^ h * (h + 1)) := by
    let q (x : slots (word (h + 1)) → Bool) :=
      if a ≠ a₀ → (decode (h + 1) x).val / z + 1 = t.val a then (1 : K) else 0
    let select (i : slots (word (h + 1))) : (A ⊕ Fin (2 ^ h)) × slots (word (h + 1)) := (.inl a, i)
    have H := (ranks_bnet K R A D h).weight ((Weight.dense K _ q).pull select)
    have he : (fun x => q (x ∘ select)) ∘ ranks D h = test a := by
      funext x
      have hc : histogram (letters D x) a none < 2 ^ (h + 1) :=
        (histogram_le _ _ _).trans_lt (by exact pow_lt_pow_right₀ (by decide) (by omega))
      change q (bits (word (h + 1)) (Lookup.bits (h + 1) (histogram (letters D x) a none))) = _
      simp [q, test, decode, index, Lookup.value_bits hc]
    rw [he] at H
    apply H.mono
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_slots, wd_word, B,
      show Fintype.card (slots .bit) = 1 from rfl, Nat.add_comm 1 h, pow_succ]
    have hp : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
    nlinarith only [Nat.mul_le_mul_right (Fintype.card A * (h + 1)) hp,
      Nat.mul_le_mul_right (h + 1) hp, Nat.zero_le (2 ^ h * h)]
  have hv : (fun x => ∏ a, test a x) =
      (fun x => if profile a₀ m z (letters D x) = t.val then (1 : K) else 0) := by
    funext x
    simp only [profile_eq a₀ hn hz]
    by_cases hp : ∀ a ≠ a₀, histogram (letters D x) a none / z + 1 = t.val a
    · rw [if_pos hp]
      exact prod_eq_one fun a _ => if_pos (hp a)
    · rw [if_neg hp]
      obtain ⟨a, ha⟩ := not_forall.mp hp
      exact prod_eq_zero (mem_univ a) (if_neg ha)
  rw [← hv]
  apply (Weight.finite_product test one).mono
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Routing.WordSum
end

/-! # Exact coverage at arbitrary scale with a fixed selector set -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Proposal

open Spectral Stock Finset

variable {K S B I E J : Type} [Field K] [Fintype S] [Fintype B] [DecidableEq S]
  [DecidableEq B] [Nonempty S] [Fintype I] [Fintype E] [Fintype J]
  [DecidableEq I] [DecidableEq E] [DecidableEq J] {T : J → Tensor K S} {H : ℝ}

/-- After fixing the number of blocks, every positive tensor power
uses the same selector alphabet of rounded histograms. -/
theorem flex_covers (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i) (hu : (2 : Tensor K S) ≤ ∏ j ∈ u, T j)
    (n : S → B) (U : I ⊕ E → Tensor K B) (he : ∀ j, Tensor.place n (T j) = U (g j))
    (hT : ∀ j, 1 ≤ T j) (hm : 0 < m) (z : ℕ) (hz : 0 < z) :
    (q.flex g u m).Covers (fun i => U (.inl i) ^ z) (fun e => U (.inr e) ^ z) := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  let V j := bundle T (q.orders j)
  have hV (j) : 1 ≤ V j := by
    apply Finset.one_le_prod'
    intro i _
    have h := pow_le_pow_left' (hT i) (q.orders j i)
    rw [one_pow] at h
    exact h
  let l := m + Fintype.card q.move.letter
  have round (t) (ht : t ∈ histograms q.move.letter (m * z)) :
      ∃ h ∈ histograms q.move.letter l, bundle V t ≤ (bundle V h) ^ z := by
    have hpos : 0 < ∑ i, t i := by rw [mem_histograms.mp ht]; exact Nat.mul_pos hm hz
    obtain ⟨a, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    refine ⟨rounded a m z t, rounded_mem a hz ht, ?_⟩
    rw [bundle, bundle, ← prod_pow]
    exact Finset.prod_le_prod' fun i _ => by
      rw [← pow_mul]
      exact pow_le_pow_right' (hV i) (rounded_covers a m hz t i)
  have cmp := q.batch_scaled u hu m l z (Nat.le_add_right _ _) round
  refine q.place_trade g u m l hd (fun j => T j ^ z) n (fun j => U j ^ z) ?_ ?_
  · intro j
    have aux (k : ℕ) : Tensor.place n (T j ^ k) = U (g j) ^ k := by
      induction k with
      | zero => simp [Tensor.place_one]
      | succ k ih => rw [pow_succ, Tensor.place_mul, ih, he, pow_succ]
    exact aux z
  · have hp (t) : bundle (fun j => T j ^ z) t = (bundle T t) ^ z := by
      rw [bundle, bundle, ← prod_pow]
      exact prod_congr rfl (fun i _ => pow_right_comm _ _ _)
    simpa only [hp] using cmp

end OAI.LinearAlgebra.MatrixExponent.Routing.Proposal
end

/-!
# A fixed local decision at every center

A price vector restricted to a shape determines whether it acts and
what it does. Acting at every enabled center avoids testing a global
average or computing a packing in the protocol.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ} (a : Atlas N A M ρ)

namespace Atlas

def Enabled (s : Shape N) (p : s.2.Goods A → ℝ) : Prop :=
  ∃ q ∈ a.menu s, q.demand ⊆ s.2.demands A ∧ q.demand.Nonempty ∧ q.Works a.margin p

def select (s : Shape N) (p : s.2.Goods A → ℝ) (h : a.Enabled s p) : s.Move A :=
  Classical.choose h

theorem selected (s : Shape N) (p : s.2.Goods A → ℝ) (h : a.Enabled s p) :
    let q := a.select s p h
    q ∈ a.menu s ∧ q.demand ⊆ s.2.demands A ∧ q.demand.Nonempty ∧ q.Works a.margin p :=
  Classical.choose_spec h

/-- The extra supply for rounding each symbol costs at most half the saving. -/
def Room (m : ℕ) : Prop :=
  ∀ s q, q ∈ a.menu s → Fintype.card q.move.letter ≤ m ∧
    ∀ p : s.2.Goods A → ℝ, p ≤ (fun _ => (M : ℝ)) →
      (Fintype.card q.move.letter : ℝ) * q.move.block * (∑ j ∈ q.demand, p j) ≤ m * (a.margin / 2)

theorem room : ∃ m₀ : ℕ, ∀ m ≥ m₀, a.Room m := by
  obtain ⟨C, hC⟩ := a.bound (fun _ q => Fintype.card q.move.letter)
  obtain ⟨D, hD⟩ := a.bound (fun _ q => Fintype.card q.move.letter * q.move.block * q.demand.card * M)
  obtain ⟨t, ht⟩ := exists_nat_gt ((D : ℝ) / (a.margin / 2))
  refine ⟨max C t, fun m hm s q hq => ⟨(hC _ _ hq).trans ((le_max_left _ _).trans hm), ?_⟩⟩
  intro p hp
  calc
    _ ≤ (Fintype.card q.move.letter : ℝ) * q.move.block * (q.demand.card * M) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using Finset.sum_le_sum (s := q.demand) fun i _ => hp i
    _ ≤ (D : ℝ) := by rw [← mul_assoc]; exact_mod_cast hD _ _ hq
    _ ≤ _ := (div_le_iff₀ (half_pos a.positive)).mp (ht.le.trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hm)))

end Atlas

namespace Market

variable (b : Market I N) (p : b.Request A → ℝ)

def active : Finset I := Finset.univ.filter fun i => a.Enabled (b.code i) (b.rates A p ∘ b.assign A i)

def moveAt (i : b.active a p) : (b.code i).Move A :=
  a.select (b.code i) (b.rates A p ∘ b.assign A i) (Finset.mem_filter.mp i.property).2

omit [DecidableEq I] in
theorem moving (i : b.active a p) :
    let q := b.moveAt a p i
    q ∈ a.menu (b.code i) ∧ q.demand ⊆ (b.shape i).demands A ∧ q.demand.Nonempty ∧
      q.Works a.margin (b.rates A p ∘ b.assign A i) :=
  a.selected _ _ _

def localMove (m : ℕ) (i : b.active a p) : Intervention (b.Request A) b.Edge :=
  (b.moveAt a p i).flex (b.assign A i) ((b.shape i).links A) m

def policy (m : ℕ) : Intervention (b.Request A) b.Edge :=
  Intervention.parallel (b.localMove a p m)

theorem local_overlap [Nonempty S] (m : ℕ) :
    Intervention.Overlap (b.localMove a p m) N := by
  intro x
  let J := b.active a p
  let U := Finset.univ.filter fun j : J => b.home A x ∈ b.support j
  have h : U.map (Function.Embedding.subtype _) ⊆
      Finset.univ.filter (fun j => b.home A x ∈ b.support j) := by
    rintro _ hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  refine ⟨U, ?_, fun j he => ?_⟩
  · simpa only [Finset.card_map] using (Finset.card_le_card h).trans (b.count_support _)
  · obtain ⟨k, hk⟩ := (b.moveAt a p j).flex_support _ _ _ he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.home_mem A j k x hk⟩

omit [DecidableEq I] in
theorem demand_slot (i : b.active a p) :
    ∀ j ∈ (b.moveAt a p i).demand, ∃ l, b.assign A i j = .inl l := by
  intro j hj
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ((b.moving a p i).2.1 hj)
  exact ⟨_, rfl⟩

theorem local_efficient (m : ℕ) (hm : a.Room m) (hM : 1 ≤ M)
    (hp : ∀ i, p i ≤ M) (i : b.active a p) :
    (b.localMove a p m i).Efficient p (a.margin / 2) (2 * a.capacity) m := by
  let E := b.shape i
  let g := b.assign A i
  let q := b.moveAt a p i
  have hs := b.moving a p i
  have hu : ∀ j ∈ E.links A, ∃ l, g j = .inr l := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨_, rfl⟩
  obtain ⟨hb, ho⟩ := a.small _ q hs.1
  obtain ⟨hm₁, hm₂⟩ := hm _ q hs.1
  refine q.flex_efficient g (E.links A) m (b.assign_injective A i) (b.demand_slot a p i) hu
    (by simp [BallShape.links, E]) a.positive.le hs.2.2.2 hb ho hm₁ (hm₂ _ ?_)
  intro j
  change b.rates A p (g j) ≤ _
  cases g j with
  | inl x => exact hp x
  | inr x => exact Nat.one_le_cast.mpr hM

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# A local schedule independent of the payload width
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical BigOperators

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ} (b : Market I N) (a : Atlas N A M ρ)

namespace Market

theorem policy_covers [Nonempty S] (p : b.Request A → ℝ) (ha : 0 ∉ A)
    (m : ℕ) (hm : 0 < m) (z : ℕ) (hz : 0 < z) :
    (b.policy a p m).Covers (fun i => b.tensor A (.inl i) ^ z) (fun e => b.tensor A (.inr e) ^ z) := by
  apply Intervention.parallel_covers
  intro i
  let _ : Nonempty (b.Site i) := ⟨(b.shape i).src⟩
  exact (b.moveAt a p i).flex_covers _ _ _ (b.demand_slot a p i)
    ((b.shape i).broadcast A) (b.name i) (b.tensor A) (b.place_tensor A i)
    (fun j => Tensor.one_le _ ((b.shape i).nonzero A ha j)) hm z hz

omit [DecidableEq I] in
theorem active_count [Nonempty I] (hM : 1 ≤ M) (d : ℕ) (hf : b.Frequent A ρ d)
    (p : b.Request A → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 (M : ℝ)) (hd : ∀ i, |p (.inl i)| ≤ d)
    (h : 1201 * (b.payload A).card < ∑ i ∈ b.payload A, p i) :
    ρ * (b.payload A).card ≤ Fintype.card (b.active a p) := by
  have h' : 1201 < (𝔼 i, p (.inl i)) := by
    rw [Fintype.expect_eq_sum_div_card, lt_div_iff₀ (by positivity)]
    rw [card_payload, payload, Finset.sum_map] at h
    exact h
  obtain ⟨J, hJ, hj⟩ := hf p hd h'
  have sub : J ⊆ b.active a p := by
    intro i hi
    let g := b.assign A i
    have hb (j) : b.rates A p (g j) ∈ Set.Icc 0 (M : ℝ) := by
      cases g j with
      | inl x => exact hp x
      | inr x => exact ⟨zero_le_one, Nat.one_le_cast.mpr hM⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (a.detect (b.code i) (b.rates A p ∘ g)
      ⟨fun j => (hb j).1, fun j => (hb j).2⟩).resolve_left (hj _ hi)⟩
  rw [card_payload, Fintype.card_coe]
  exact hJ.le.trans (Nat.cast_le.mpr (Finset.card_le_card sub))

def decision (μ d m : ℕ) (z : b.Request A → ℕ) : Intervention (b.Request A) b.Edge :=
  b.policy a (fun i => price μ (b.cap A d M i) (z i)) m

end Market

theorem Atlas.schedule [Nonempty S] (hM : 1 ≤ M) (hρ : 0 < ρ) :
    ∃ h μ W : ℕ, a.Room (2 ^ h) ∧ 0 < μ ∧ 4 ≤ W ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (b : Market I N) (d : ℕ), d ≤ M →
        b.Frequent A ρ d →
          Runs (b.payload A) (b.cap A d M) (b.decision a μ d (2 ^ h)) (1203 * Fintype.card I * W) W 0 0 := by
  let C := max M (1 + N ^ Fintype.card S * A.card)
  obtain ⟨m₀, hm₀⟩ := a.room
  obtain ⟨h, μ, W, hm, hμ, hw, hr⟩ := Routing.schedule N (2 * a.capacity) C m₀
    (half_pos a.positive) hρ (show (0 : ℝ) ≤ 1201 by norm_num)
  have room := hm₀ _ hm
  refine ⟨h, μ, W, room, hμ, hw, fun I _ _ _ b d hd hf => ?_⟩
  have hb (i) : 0 ≤ b.cap A d M i ∧ b.cap A d M i ≤ M := by
    cases i with
    | inl x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hd⟩
    | inr x => exact ⟨Nat.cast_nonneg _, le_rfl⟩
  rw [show (1203 : ℝ) = 1201 + 2 by norm_num, ← b.card_payload A]
  apply hr
  · rw [b.card_payload, mul_comm]
    exact (b.card_request A).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · exact fun i => ⟨(hb i).1, (hb i).2.trans (Nat.cast_le.mpr (le_max_left _ _))⟩
  · intro z
    let p i := price μ (b.cap A d M i) (z i)
    have hp (i) : p i ∈ Set.Icc 0 (M : ℝ) :=
      ⟨price_nonneg (Nat.cast_pos.mpr hμ) (hb i).1 (Nat.cast_nonneg _), price_le.trans (hb i).2⟩
    have hv (i) : |p (.inl i)| ≤ d := by
      rw [abs_of_nonneg (hp _).1]
      exact price_le
    exact ⟨b.active a p, inferInstance, inferInstance, b.localMove a p (2 ^ h),
      b.active_count a hM d hf p hp hv, b.local_overlap a p (2 ^ h),
      b.local_efficient a p (2 ^ h) room hM (fun i => (hp i).2), rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # Access to the supply bits selected by a word -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WordSum

open Install Control

abbrev Row (h : ℕ) := Fin (2 ^ h)

variable {A R B C K : Type}

abbrev Input (R B C : Type) (h z : ℕ) (t : A → ℕ) :=
  (Row h × (R ⊕ B)) ⊕ (Address z t × C)

abbrev Work (R B C : Type) (h z : ℕ) (t : A → ℕ) :=
  Input R B C h z t ⊕ ((A ⊕ Row h) × slots (word (h + 1)))

def scale (h : ℕ) := 2 ^ h * (h + 1) ^ 3

theorem rows_le (h : ℕ) : 2 ^ h ≤ scale h := Nat.le_mul_of_pos_right _ (by positivity)

theorem rows_succ_le (h : ℕ) : 2 ^ (h + 1) ≤ 2 * scale h := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (rows_le h)

private theorem row_bits (h : ℕ) : 2 ^ h * (h + 1) ≤ scale h := by
  unfold scale
  ring_nf
  omega

variable [Field K] [Fintype A] [DecidableEq A] [Fintype R] [Fintype B] [Fintype C]
  {h z : ℕ} {t : A → ℕ}

omit [DecidableEq A] in
theorem work_size :
    ∃ M : ℕ, ∀ (h z : ℕ) (t : A → ℕ), (∀ a, t a * z ≤ 2 ^ (h + 1)) →
      Fintype.card (Work R B C h z t) ≤ M * scale h := by
  refine ⟨Fintype.card R + Fintype.card B + 2 * Fintype.card A * Fintype.card C +
    (Fintype.card A + 1), fun h z t ht => ?_⟩
  have ha : Fintype.card (Address z t) ≤ Fintype.card A * (2 * scale h) := by
    rw [Fintype.card_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => (ht a).trans (rows_succ_le h))
  have hi : Fintype.card A + 2 ^ h ≤ (Fintype.card A + 1) * 2 ^ h := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _
  simp only [Work, Input, Row, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word,
    show Fintype.card (slots .bit) = 1 from rfl, Nat.add_comm 1 h]
  calc
    _ ≤ scale h * (Fintype.card R + Fintype.card B) +
        (Fintype.card A * (2 * scale h)) * Fintype.card C +
        ((Fintype.card A + 1) * 2 ^ h) * (h + 1) := by gcongr; exact rows_le h
    _ ≤ _ := by
      have := Nat.mul_le_mul_left (Fintype.card A + 1) (row_bits h)
      ring_nf at this ⊢
      omega

def prepare (D : (R → Bool) → A) (v : Input R B C h z t → Bool) : Work R B C h z t → Bool :=
  Sum.elim v (ranks D h (fun ij => v (.inl (ij.1, .inl ij.2))))

theorem prepare_net (D : (R → Bool) → A) {M : ℕ} (hm : Fintype.card (Work R B C h z t) ≤ M * scale h) :
    BNet K (prepare (B := B) (C := C) (h := h) (z := z) (t := t) D)
      ((7 * M + 2 * Fintype.card R + rankCost R A) * scale h) := by
  let sel (p : Row h × R) : Input R B C h z t := .inl (p.1, .inl p.2)
  apply ((BNet.id K _).pair ((ranks_bnet K R A D h).pull sel)).mono
  have hc : Fintype.card (Input R B C h z t) ≤ M * scale h :=
    (Fintype.card_le_of_injective Sum.inl Sum.inl_injective).trans hm
  rw [Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_right (Fintype.card R) (rows_le h)
  have hk := Nat.mul_le_mul_left (rankCost R A) (row_bits h)
  ring_nf at this hk hc ⊢
  omega

def load (v : Work R B C h z t → Bool) (a : A) (j : ℕ) (c : C) : Bool :=
  if hj : j < t a * z then v (.inl (.inr (⟨a, ⟨j, hj⟩⟩, c))) else false

def number (v : Work R B C h z t → Bool) (i : A ⊕ Row h) : ℕ :=
  (decode (h + 1) (fun j => v (.inr (i, j)))).val

omit [Fintype R] [Fintype B] [Fintype C] [Fintype A] in
theorem number_prepare (D : (R → Bool) → A) (v : Input R B C h z t → Bool) (i : A ⊕ Row h) :
    number (prepare D v) i =
      let w := fun j => D (fun k => v (.inl (j, .inl k)))
      Sum.elim (fun a => histogram w a none) (rank w) i := by
  let w := fun j => D (fun k => v (.inl (j, .inl k)))
  let n := Sum.elim (fun a => histogram w a none) (rank w) i
  have hn : n ≤ 2 ^ h := by
    cases i <;> exact histogram_le w _ _
  have hr : n < 2 ^ (h + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ h := by positivity
    omega
  change ((decode (h + 1)) ((decode (h + 1)).symm ⟨n, hr⟩)).val = n
  rw [Equiv.apply_symm_apply]

def up (i : Row h) : Row (h + 1) := ⟨i, by rw [pow_succ]; have := i.isLt; omega⟩

private def down (i : Row (h + 1)) : Row h := if hi : i.val < 2 ^ h then ⟨i, hi⟩ else 0

private abbrev Buffer (h : ℕ) := Row (h + 1) ⊕ (Row (h + 1) × slots (word (h + 1)))

private def buf (a : A) (c : C) (v : Work R B C h z t → Bool) : Buffer h → Bool
  | .inl j => load v a j c
  | .inr p => v (.inr (.inr (down p.1), p.2))

omit [DecidableEq A] [Fintype A] [Fintype R] [Fintype B] [Fintype C] in
private theorem buf_depends (a : A) (c : C) :
    Depends (buf (R := R) (B := B) (h := h) (z := z) (t := t) a c) 1 := by
  classical
  intro k
  cases k with
  | inl i =>
    by_cases he : i.val < t a * z
    · refine ⟨{.inl (.inr (⟨a, ⟨i, he⟩⟩, c))}, by simp, fun x y hxy => ?_⟩
      simp only [buf, load, he, dite_true]
      exact hxy _ (by simp)
    · exact ⟨∅, by simp, fun x y _ => by simp [buf, load, he]⟩
  | inr p => exact ⟨{.inr (.inr (down p.1), p.2)}, by simp, fun x y hxy => hxy _ (by simp)⟩

/-- Run one batched read for each possible letter and payload bit. -/
def fetchColumn (ac : A × C) (v : Work R B C h z t → Bool) : Row (h + 1) → Bool :=
  read (h + 1) (buf ac.1 ac.2 v)

omit [DecidableEq A] [Fintype A] [Fintype R] [Fintype B] [Fintype C] in
theorem fetchColumn_up (a : A) (c : C) (v : Work R B C h z t → Bool) (i : Row h) :
    fetchColumn (a, c) v (up i) = load v a (number v (.inr i)) c := by
  have hd : down (up i) = i := by simp [up, down, i.isLt]
  simp only [fetchColumn, Control.read, buf, hd, number]

omit [DecidableEq A] in
theorem column_net {M : ℕ} (hm : Fintype.card (Work R B C h z t) ≤ M * scale h) (ac : A × C) :
    BNet K (fetchColumn (R := R) (B := B) (h := h) (z := z) (t := t) ac)
      ((M + 4 * localCost 1 + 160000) * scale h) := by
  apply (((buf_depends ac.1 ac.2).bnet K).comp (read_net K (h + 1))).mono
  have hb : Fintype.card (Buffer h) ≤ 4 * scale h := by
    unfold Buffer
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
    unfold scale
    ring_nf
    omega
  have hr : 10000 * 2 ^ (h + 1) * (h + 1 + 1) ^ 3 ≤ 160000 * scale h := by
    unfold scale
    ring_nf
    omega
  have hb' := Nat.mul_le_mul_left (localCost 1) hb
  ring_nf at hm hb' hr ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Routing.WordSum
end

/-!
# Trivalent implementation of a local rounded-word factor

All bit alphabets are fixed. Query every payload column in parallel,
then select the letter and apply its kernel in a fixed-arity table.
Unused supplies are handled by thresholds on the per-letter counts.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WordSum

open Install Control

variable {K A R B C S : Type} [Field K] [Fintype A] [DecidableEq A]
  [Fintype R] [Fintype B] [Fintype C] {h z : ℕ} {t : A → ℕ}

private def active (L : A → (B → Bool) → (C → Bool) → K) (D : (R → Bool) → A)
    (v : Work R B C h z t → Bool) :=
  ∏ i : Row h,
    let a := D (fun r => v (.inl (.inl (i, .inl r))))
    L a (fun b => v (.inl (.inl (i, .inr b)))) (load v a (number v (.inr i)))

omit [DecidableEq A] in
private theorem active_net (D : (R → Bool) → A) (M : ℕ) :
    ∃ N : ℕ, ∀ h z (t : A → ℕ), Fintype.card (Work R B C h z t) ≤ M * scale h →
      ∀ L : A → (B → Bool) → (C → Bool) → K,
        Weight K (active (h := h) (z := z) (t := t) L D) (N * scale h) := by
  let J := A × C
  let Q := (R ⊕ B) ⊕ J
  let n := M + 4 * localCost 1 + 160000
  let q := 8 * 2 ^ Fintype.card Q
  refine ⟨8 * M + Fintype.card J * (5 * M + n + 2) + 2 * Fintype.card Q + q,
    fun h z t hm L => ?_⟩
  let W := Work R B C h z t
  let cols := BNet.finite_share _ (fun j : J => column_net (K := K) hm j)
  let e (ij : Row h × Q) : W ⊕ (J × Row (h + 1)) :=
    Sum.elim (fun k => .inl (.inl (.inl (ij.1, k)))) (fun k => .inr (k, up ij.1)) ij.2
  let table (v : Q → Bool) :=
    let a := D (fun r => v (.inl (.inl r)))
    L a (fun b => v (.inl (.inr b))) (fun c => v (.inr (a, c)))
  have net := ((BNet.id K W).pair cols).weight (((Weight.dense K Q table).prod h).pull e)
  convert net.mono (n := (8 * M + Fintype.card J * (5 * M + n + 2) +
    2 * Fintype.card Q + q) * scale h) ?_ using 1
  · funext v
    simp only [active, Function.comp_def, table, e, Sum.elim_inl, Sum.elim_inr, id_eq, fetchColumn_up]
  · change 5 * Fintype.card W + Fintype.card W +
      (Fintype.card W + Fintype.card J * (5 * Fintype.card W + n * scale h)) +
      (Fintype.card (W ⊕ (J × Row (h + 1))) + 2 * Fintype.card (Row h × Q) + 2 ^ h * q) ≤ _
    have hc : Fintype.card (W ⊕ (J × Row (h + 1))) =
        Fintype.card W + Fintype.card J * 2 ^ (h + 1) := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hc, show Fintype.card (Row h × Q) = 2 ^ h * Fintype.card Q by
      rw [Fintype.card_prod, Fintype.card_fin]]
    change Fintype.card W ≤ _ at hm
    have h₁ := Nat.mul_le_mul_left (Fintype.card J) hm
    have h₂ := Nat.mul_le_mul_left (Fintype.card J) (rows_succ_le h)
    have h₃ := Nat.mul_le_mul_right (Fintype.card Q) (rows_le h)
    have h₄ := Nat.mul_le_mul_right q (rows_le h)
    ring_nf at hm h₁ h₂ h₃ h₄ ⊢
    omega

private def extra (a : A) (U : (C → Bool) → K) (v : Work R B C h z t → Bool) :=
  ∏ j : Row (h + 1), if j.val < t a * z then
    if number v (.inl a) ≤ j.val then U (load v a j.val) else 1 else 1

private def flags (a : A) (v : Work R B C h z t ⊕ Row (h + 1) → Bool)
    (p : Row (h + 1) × (Unit ⊕ C)) : Bool :=
  if hj : p.1.val < t a * z then
    Sum.elim (fun _ => v (.inr p.1)) (fun c => v (.inl (.inl (.inr (⟨a, ⟨p.1.val, hj⟩⟩, c))))) p.2
  else false

omit [DecidableEq A] [Fintype A] [Fintype R] [Fintype B] [Fintype C] in
private theorem flags_depends (a : A) :
    Depends (flags (R := R) (B := B) (C := C) (h := h) (z := z) (t := t) a) 1 := by
  classical
  rintro ⟨j, k⟩
  by_cases hj : j.val < t a * z
  · cases k with
    | inl u =>
      refine ⟨{.inr j}, by simp, fun x y he => ?_⟩
      simp only [flags, hj, dite_true, Sum.elim_inl]
      exact he _ (by simp)
    | inr c =>
      refine ⟨{.inl (.inl (.inr (⟨a, ⟨j.val, hj⟩⟩, c)))}, by simp, fun x y he => ?_⟩
      simp only [flags, hj, dite_true, Sum.elim_inr]
      exact he _ (by simp)
  · exact ⟨∅, by simp, fun x y _ => by simp [flags, hj]⟩

omit [DecidableEq A] in
private theorem extra_net (M : ℕ) :
    ∃ N : ℕ, ∀ h z (t : A → ℕ), Fintype.card (Work R B C h z t) ≤ M * scale h →
      ∀ (a : A) (U : (C → Bool) → K),
        Weight K (extra (R := R) (B := B) (h := h) (z := z) (t := t) a U) (N * scale h) := by
  let q := 8 * 2 ^ Fintype.card (Unit ⊕ C)
  refine ⟨8 * M + 8004 + 2 * (localCost 1 * Fintype.card (Unit ⊕ C) + q), fun h z t hm a U => ?_⟩
  let W := Work R B C h z t
  let e (k : slots (word (h + 1))) : W := .inr (.inl a, k)
  let table (v : Unit ⊕ C → Bool) := if v (.inl ()) then U (v ∘ Sum.inr) else 1
  have ht := (BNet.id K W).pair ((threshold_bnet K (h + 1)).pull e)
  have net := (ht.comp ((flags_depends a).bnet K)).weight ((Weight.dense K _ table).prod (h + 1))
  convert net.mono (n := (8 * M + 8004 + 2 * (localCost 1 * Fintype.card (Unit ⊕ C) + q)) *
    scale h) ?_ using 1
  · funext v
    unfold extra
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.val < t a * z
    · have hl : load v a j.val = fun c => v (.inl (.inr (⟨a, ⟨j.val, hj⟩⟩, c))) := by
        funext c
        simp [load, hj]
      simp [table, flags, e, number, Function.comp_def, hj, hl]
    · simp [table, flags, hj]
  · change 5 * Fintype.card W + Fintype.card W + (Fintype.card W +
        2 * Fintype.card (slots (word (h + 1))) + 2000 * 2 ^ (h + 1) * (h + 1 + 1)) +
      (Fintype.card (W ⊕ Row (h + 1)) + localCost 1 * Fintype.card (Row (h + 1) × (Unit ⊕ C))) +
      2 ^ (h + 1) * q ≤ _
    rw [card_slots, wd_word,
      show Fintype.card (W ⊕ Row (h + 1)) = Fintype.card W + 2 ^ (h + 1) by
        rw [Fintype.card_sum, Fintype.card_fin],
      show Fintype.card (Row (h + 1) × (Unit ⊕ C)) = 2 ^ (h + 1) * Fintype.card (Unit ⊕ C) by
        rw [Fintype.card_prod, Fintype.card_fin]]
    change Fintype.card W ≤ _ at hm
    have hh : h + 1 ≤ scale h := by
      have hp := Nat.lt_two_pow_self (n := h)
      exact Nat.le_trans hp (rows_le h)
    have ht : 2000 * 2 ^ (h + 1) * (h + 1 + 1) ≤ 8000 * scale h := by
      unfold scale
      ring_nf
      omega
    have hk := Nat.mul_le_mul_right (1 + localCost 1 * Fintype.card (Unit ⊕ C) + q) (rows_succ_le h)
    ring_nf at hh ht hk hm ⊢
    omega

private theorem prod_prefix {m n : ℕ} (hm : m ≤ n) (f : ℕ → K) :
    (∏ i : Fin n, if i.val < m then f i.val else 1) = ∏ i : Fin m, f i.val := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Fin.prod_univ_add]
  simp

omit [Fintype R] [Fintype B] [Fintype C] in
private theorem factor_eq (L : A → S → (B → Bool) → (C → Bool) → K) (U : A → S → (C → Bool) → K)
    (D : (R → Bool) → A) (ht : ∀ a, t a * z ≤ 2 ^ (h + 1)) (s : S)
    (v : Input R B C h z t → Bool) :
    factor L U z (fun i => D (fun k => v (.inl (i, .inl k)))) t s
      (fun i b => v (.inl (i, .inr b))) (fun j c => v (.inr (j, c))) =
      active (fun a => L a s) D (prepare D v) * ∏ a, extra a (U a s) (prepare D v) := by
  have hload (a : A) (j : ℕ) : load (prepare D v) a j =
      if hj : j < t a * z then (fun c => v (.inr (⟨a, ⟨j, hj⟩⟩, c))) else default := by
    funext c
    by_cases hj : j < t a * z <;> simp [load, prepare, hj]
  unfold factor
  apply congrArg₂ (· * ·)
  · simp only [active, number_prepare, Sum.elim_inr, hload]
    rfl
  · rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro a _
    unfold extra
    rw [prod_prefix (ht a) (fun j => if number (prepare D v) (.inl a) ≤ j then
      U a s (load (prepare D v) a j) else 1)]
    apply Finset.prod_congr rfl
    intro j _
    simp only [number_prepare, Sum.elim_inl, hload, dif_pos j.isLt]

/-- The constant is independent of the site, histogram, power and
batch length. Invalid addresses read the all-false word. -/
theorem factor_net (L : A → S → (B → Bool) → (C → Bool) → K) (U : A → S → (C → Bool) → K)
    (D : (R → Bool) → A) :
    ∃ N : ℕ, ∀ h z (t : A → ℕ), (∀ a, t a * z ≤ 2 ^ (h + 1)) → ∀ s,
      Weight K (fun v : Input R B C h z t → Bool =>
        factor L U z (fun i => D (fun k => v (.inl (i, .inl k)))) t s
          (fun i b => v (.inl (i, .inr b))) (fun j c => v (.inr (j, c))))
        (N * 2 ^ h * (h + 1) ^ 3) := by
  obtain ⟨M, hM⟩ := work_size (A := A) (R := R) (B := B) (C := C)
  obtain ⟨N, hN⟩ := active_net (K := K) (B := B) (C := C) D M
  obtain ⟨P, hP⟩ := extra_net (K := K) (A := A) (R := R) (B := B) (C := C) M
  let cost := 13 * M + 2 * Fintype.card R + rankCost R A + N + Fintype.card A * (5 * M + P)
  refine ⟨cost, fun h z t ht s => ?_⟩
  have hm := hM h z t ht
  have ha := hN h z t hm (fun a => L a s)
  have he := Weight.finite_product _ (fun a => hP h z t hm a (U a s))
  have net := (prepare_net (K := K) D hm).weight (ha.mul he)
  rw [mul_assoc]
  change Weight K _ (cost * scale h)
  convert net.mono (n := cost * scale h) ?_ using 1
  · exact funext (factor_eq L U D ht s)
  · have := Nat.mul_le_mul_left (Fintype.card A) hm
    unfold cost
    ring_nf at hm this ⊢
    omega

end OAI.LinearAlgebra.MatrixExponent.Routing.WordSum
end


