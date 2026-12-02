-- Prove2me | solution 1 for OAIHirsch.exists_hpoly_diameter_exceeds_polynomial_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T21:15:07.729177+00:00
-- url     : https://prove2.me/submissions/2603e689-fb8f-42d3-869d-289e349c6156

import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Theorems.hex_ab.hex_fe.Thm_OAI_Geometry_Hirsch_capped

section

set_option linter.all false
noncomputable section
open Set Filter Module
namespace OAI.Geometry.Hirsch.System

variable {Space Row : Type} [AddCommGroup Space] [Module ℝ Space]
variable {sys : System Space Row} {point : Space} {rows : Set Row}

theorem isFace_locus' (sys : System Space Row) (rows : Set Row) :
    IsFace sys.body (sys.locus rows) := by
  constructor
  · intro first hf last hl left right hleft hright hsum
    refine ⟨sys.convex_body hf.1 hl.1 hleft hright hsum, fun row hr => ?_⟩
    change sys.normal row _ = _
    rw [map_add, map_smul, map_smul, show sys.normal row first = _ from hf.2 hr,
      show sys.normal row last = _ from hl.2 hr, ← add_smul, hsum, one_smul]
  · refine ⟨fun _ hp => hp.1, fun _ hf _ hl _ hp hseg => ⟨hf, ?_⟩⟩
    exact hp.2.trans ((active_openSegment hf hl hseg).subset.trans inter_subset_left)

variable [Finite Row]

theorem face_eq_locus' {face : Set Space} (hf : IsFace sys.body face) (hne : face.Nonempty) :
    ∃ point ∈ face, face = sys.locus (sys.active point) := by
  obtain ⟨point, hp, hmin⟩ := (measure fun point => (sys.active point).ncard).wf.has_min face hne
  refine ⟨point, hp, Subset.antisymm ?_ (locus_minimal hf.extreme hp)⟩
  intro last hl
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hm := hf.convex.midpoint_mem hp hl
  have he := active_openSegment (hf.extreme.subset hp) (hf.extreme.subset hl)
    (midpoint_mem_openSegment point last (𝕜 := ℝ))
  have hc : (sys.active point).ncard ≤ (sys.active (midpoint ℝ point last)).ncard :=
    Nat.le_of_not_gt (hmin _ hm)
  rw [he] at hc
  have eqn := Set.eq_of_subset_of_ncard_le inter_subset_left hc
  exact ⟨hf.extreme.subset hl, eqn.symm.subset.trans inter_subset_right⟩

theorem finite_facets' (sys : System Space Row) : (facets sys.body).Finite := by
  apply (Set.finite_range sys.locus).subset
  intro face hf
  obtain ⟨point, _, he⟩ := face_eq_locus' hf.1 hf.2.1
  exact ⟨_, he.symm⟩

theorem Regular.realize' (reg : sys.Regular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) :
    ∃ other ∈ sys.body, sys.active other = rows := by
  classical
  obtain ⟨dir, hd⟩ := reg point hp fun row => if row ∈ rows then 0 else 1
  have hn : ∀ row ∈ sys.active point, 0 ≤ sys.normal row dir := by
    intro row hh
    rw [hd row hh]
    split <;> norm_num
  obtain ⟨scale, _, hf, he⟩ := step hp hn
  refine ⟨_, hf, he.trans ?_⟩
  ext row
  by_cases hh : row ∈ sys.active point
  · simp [hh, hd row hh]
  · simp [hh, mt (fun hm => hr hm) hh]

theorem Regular.injOn_wall' (reg : sys.Regular) : InjOn sys.wall sys.used := by
  intro first hf last _ he
  obtain ⟨point, hp, hh⟩ := hf
  obtain ⟨other, ho, heq⟩ := reg.realize' hp (singleton_subset_iff.mpr hh)
  have hm : other ∈ sys.wall last := he ▸ (show other ∈ sys.wall first from ⟨ho, heq.symm.subset⟩)
  exact (mem_singleton_iff.mp (heq ▸ hm.2 (mem_singleton last))).symm

variable [FiniteDimensional ℝ Space]

theorem Regular.rank' (reg : sys.Regular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) :
    rows.ncard + finrank ℝ (sys.directions rows) = finrank ℝ Space := by
  classical
  let := Fintype.ofFinite rows
  have he := (sys.evaluation rows).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (reg.surjective hp hr), finrank_top, finrank_pi,
    fintypeCard_eq_ncard, ker_evaluation] at he
  exact he

theorem Regular.dim_locus' (reg : sys.Regular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) :
    rows.ncard + dim (sys.locus rows) = finrank ℝ Space := by
  obtain ⟨other, ho, rfl⟩ := reg.realize' hp hr
  rw [dim, vectorSpan_active ho]
  exact reg.rank' ho Subset.rfl

theorem Regular.dim_body' (reg : sys.Regular) (hne : sys.body.Nonempty) :
    dim sys.body = finrank ℝ Space := by
  obtain ⟨point, hp⟩ := hne
  simpa [locus] using reg.dim_locus' hp (empty_subset _)

theorem Regular.used_ncard_le (reg : sys.Regular) (hne : sys.body.Nonempty) :
    sys.used.ncard ≤ (facets sys.body).ncard := by
  have hsub : sys.wall '' sys.used ⊆ facets sys.body := by
    rintro _ ⟨row, ⟨point, hp, hr⟩, rfl⟩
    have hh := singleton_subset_iff.mpr hr
    refine ⟨isFace_locus' _ _, ⟨point, hp, hh⟩, ?_⟩
    rw [reg.dim_body' ⟨point, hp⟩]
    simpa [wall, Nat.add_comm] using reg.dim_locus' hp hh
  rw [← reg.injOn_wall'.ncard_image]
  exact Set.ncard_le_ncard hsub (finite_facets' sys)

end OAI.Geometry.Hirsch.System

end

section

set_option linter.all false
open Set Module

namespace Q554

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem left_mem_extremePoints_segment {u v : E} (h : u ≠ v) :
    u ∈ (segment ℝ u v).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨left_mem_segment ℝ u v, ?_⟩
  rintro x1 ⟨a1, b1, ha1, hb1, hab1, rfl⟩ x2 ⟨a2, b2, ha2, hb2, hab2, rfl⟩ ⟨s, t, hs, ht, hst, hu⟩
  have h1 : b1 + 0 = b1 := add_zero _
  -- u = s (a1 u + b1 v) + t (a2 u + b2 v)  ⇒ (s b1 + t b2) • (v - u) = 0
  have key : (s * b1 + t * b2) • (v - u) = 0 := by
    have : s • (a1 • u + b1 • v) + t • (a2 • u + b2 • v) - u = (s * b1 + t * b2) • (v - u) := by
      have e1 : a1 = 1 - b1 := by linarith
      have e2 : a2 = 1 - b2 := by linarith
      have e3 : s = 1 - t := by linarith
      subst e1 e2 e3
      module
    rw [← this, hu, sub_self]
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr h.symm
  have hz : s * b1 + t * b2 = 0 := by
    rcases smul_eq_zero.mp key with h0 | h0
    · exact h0
    · exact absurd h0 hvu
  have hb1' : b1 = 0 := by
    have : s * b1 = 0 := by nlinarith [mul_nonneg hs.le hb1, mul_nonneg ht.le hb2]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hs.ne'
    · exact h0
  have hb2' : b2 = 0 := by
    have : t * b2 = 0 := by nlinarith [mul_nonneg hs.le hb1, mul_nonneg ht.le hb2]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 ht.ne'
    · exact h0
  subst hb1' hb2'
  have : a1 = 1 := by linarith
  have : a2 = 1 := by linarith
  subst_vars
  simp

theorem dim_segment_le (u v : E) : finrank ℝ (vectorSpan ℝ (segment ℝ u v)) ≤ 1 := by
  rw [vectorSpan_segment]
  simpa using finrank_span_le_card ({v -ᵥ u} : Set E)

end Q554

end

section

set_option linter.all false
noncomputable section
open Set Filter Module OAI.Geometry.Hirsch

namespace Q554

/-- unused rows are redundant: a point satisfying all used rows lies in the body. -/
theorem mem_body_of_used {Space Row : Type} [AddCommGroup Space] [Module ℝ Space] [Finite Row]
    (sys : System Space Row) (hne : sys.body.Nonempty) (x : Space)
    (hx : ∀ r ∈ sys.used, sys.rhs r ≤ sys.normal r x) : x ∈ sys.body := by
  classical
  by_contra hxb
  obtain ⟨p, hp⟩ := hne
  have hviol : {r | sys.normal r x < sys.rhs r}.Nonempty := by
    by_contra hh
    apply hxb
    intro r
    by_contra hr
    exact hh ⟨r, not_le.mp hr⟩
  -- t_r for violated rows
  let t : Row → ℝ := fun r => (sys.normal r p - sys.rhs r) / (sys.normal r p - sys.normal r x)
  obtain ⟨r0, hr0, hmin⟩ := Set.exists_min_image {r | sys.normal r x < sys.rhs r} t
    (Set.toFinite _) hviol
  have hr0' : sys.normal r0 x < sys.rhs r0 := hr0
  have hp0 : sys.rhs r0 ≤ sys.normal r0 p := hp r0
  have hden : 0 < sys.normal r0 p - sys.normal r0 x := by linarith
  set s := t r0 with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hs1 : s ≤ 1 := by
    rw [hs]; simp only [t]; rw [div_le_one hden]; linarith
  let q := p + s • (x - p)
  have hq : ∀ r, sys.normal r q = sys.normal r p + s * (sys.normal r x - sys.normal r p) := by
    intro r; simp [q, map_add, map_smul, map_sub]
  have hqr0 : sys.normal r0 q = sys.rhs r0 := by
    rw [hq]; simp only [hs, t]; field_simp; ring
  have hqb : q ∈ sys.body := by
    intro r
    rw [hq]
    by_cases hr : sys.normal r x < sys.rhs r
    · have hsr : s ≤ t r := hmin r hr
      have hdr : 0 < sys.normal r p - sys.normal r x := by linarith [hp r]
      have : s * (sys.normal r p - sys.normal r x) ≤ sys.normal r p - sys.rhs r := by
        have := mul_le_mul_of_nonneg_right hsr hdr.le
        simpa [t, div_mul_cancel₀ _ hdr.ne'] using this
      nlinarith
    · push Not at hr
      have : s * (sys.normal r x - sys.normal r p) ≥ s * (sys.rhs r - sys.normal r p) := by
        apply mul_le_mul_of_nonneg_left _ hs0; linarith
      have h1 : s * (sys.rhs r - sys.normal r p) ≥ - (sys.normal r p - sys.rhs r) := by
        nlinarith [hp r]
      linarith
  have hused : r0 ∈ sys.used := ⟨q, hqb, hqr0⟩
  exact absurd (hx r0 hused) (not_le.mpr hr0')


theorem isExtreme_preimage {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) {S : Set E} {T : Set F} (h : IsExtreme ℝ (e '' S) T) :
    IsExtreme ℝ S (e ⁻¹' T) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, hyz⟩ := h.subset hz
    have : y = z := e.injective hyz
    exact this ▸ hy
  · intro x hx y hy z hz hseg
    have h1 : e z ∈ openSegment ℝ (e x) (e y) := by
      have := image_openSegment ℝ e.toLinearMap.toAffineMap x y
      exact this ▸ ⟨z, hseg, rfl⟩
    exact h.left_mem_of_mem_openSegment ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hz h1

theorem image_segment_equiv {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (x y : E) : e '' segment ℝ x y = segment ℝ (e x) (e y) :=
  image_segment ℝ e.toLinearMap.toAffineMap x y

open scoped RealInnerProductSpace

theorem bridge_poly (poly : Polytope) (reg : poly.sys.Regular) (m : ℕ) (hm : 1 ≤ m)
    (first last : poly.V) :
    ∃ (d n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
      d = poly.dimension ∧ n ≤ poly.facetCount ∧ (_root_.Hirsch.Hpoly a b).Nonempty ∧
      Bornology.IsBounded (_root_.Hirsch.Hpoly a b) ∧ ∀ B : ℕ, B < poly.dist m first last → ¬ _root_.Hirsch.DiamLE (_root_.Hirsch.Hpoly a b) B := by
  classical
  set sys := poly.sys with hsys
  set d := finrank ℝ poly.Space with hd
  let e : poly.Space ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  let ec : poly.Space ≃L[ℝ] EuclideanSpace ℝ (Fin d) := e.toContinuousLinearEquiv
  let U : Set poly.Row := sys.used
  let n := Nat.card U
  let idx : Fin n → U := (Finite.equivFin U).symm
  let φ : poly.Row → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun r =>
    -(LinearMap.toContinuousLinearMap ((sys.normal r).comp e.symm.toLinearMap))
  let a : Fin n → EuclideanSpace ℝ (Fin d) := fun i =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (φ (idx i).1)
  let b : Fin n → ℝ := fun i => - sys.rhs (idx i).1
  have hmem : ∀ x, x ∈ _root_.Hirsch.Hpoly a b ↔ e.symm x ∈ poly.body := by
    intro x
    constructor
    · intro hx
      apply mem_body_of_used sys poly.nonempty
      intro r hr
      obtain ⟨i, hi⟩ := (Finite.equivFin U).symm.surjective ⟨r, hr⟩
      have h2 := hx i
      have hr' : (idx i).1 = r := by
        have : idx i = ⟨r, hr⟩ := hi
        rw [this]
      simp only [a, b, φ, InnerProductSpace.toDual_symm_apply, hr'] at h2
      simpa using h2
    · intro hx i
      have h2 := hx (idx i).1
      simp only [a, b, φ, InnerProductSpace.toDual_symm_apply]
      simpa using h2
  have himg : _root_.Hirsch.Hpoly a b = e '' poly.body := by
    ext x
    rw [hmem]
    constructor
    · intro h; exact ⟨e.symm x, h, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  refine ⟨d, n, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Polytope.dimension, reg.dim_body' poly.nonempty]
  · exact (by
      have h1 : n = sys.used.ncard := by simp [n, U, Nat.card_coe_set_eq]
      rw [h1]; exact reg.used_ncard_le poly.nonempty)
  · rw [himg]; exact poly.nonempty.image _
  · rw [himg]
    exact (poly.compact.image ec.continuous).isBounded
  · intro B hB hdiam
    have hext : ∀ z : poly.V, e z.1 ∈ (_root_.Hirsch.Hpoly a b).extremePoints ℝ := by
      intro z
      rw [himg, ← image_extremePoints e]
      exact ⟨z.1, z.2, rfl⟩
    obtain ⟨w, hw0, hwB, hstep⟩ := hdiam _ (hext first) _ (hext last)
    have claim : ∀ i ≤ B, ∃ x : poly.V, e x.1 = w i ∧
        ∃ p : (graph poly.body 1).Walk first x, p.length ≤ i := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨first, hw0.symm, SimpleGraph.Walk.nil, le_rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨x, hx, p, hp⟩ := ih (by omega)
        rcases hstep i (by omega) with heq | ⟨hne, hext'⟩
        · exact ⟨x, hx.trans heq, p, by omega⟩
        · -- the segment is extreme
          have hu : w (i+1) ∈ (_root_.Hirsch.Hpoly a b).extremePoints ℝ := by
            have h0 : w (i+1) ∈ (segment ℝ (w (i+1)) (w i)).extremePoints ℝ :=
              left_mem_extremePoints_segment hne.symm
            rw [segment_symm] at h0
            exact hext'.extremePoints_subset_extremePoints h0
          rw [himg, ← image_extremePoints e] at hu
          obtain ⟨z, hz, hzu⟩ := hu
          let y : poly.V := ⟨z, hz⟩
          have hex : IsExtreme ℝ poly.body (segment ℝ x.1 y.1) := by
            have := isExtreme_preimage e (S := poly.body) (T := segment ℝ (w i) (w (i+1)))
              (by rw [← himg]; exact hext')
            have hseg : e ⁻¹' segment ℝ (w i) (w (i+1)) = segment ℝ x.1 y.1 := by
              rw [← hx, ← show e y.1 = w (i+1) from hzu, ← image_segment_equiv]
              exact e.injective.preimage_image _
            rwa [hseg] at this
          have hadj : (graph poly.body 1).Adj x y := by
            refine ⟨?_, segment ℝ x.1 y.1, ⟨convex_segment _ _, hex⟩, ?_,
              left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
            · intro hxy
              apply hne
              rw [← hx, hxy, show e y.1 = w (i+1) from hzu]
            · exact dim_segment_le _ _
          exact ⟨y, hzu, p.concat hadj, by simp [SimpleGraph.Walk.length_concat]; omega⟩
    obtain ⟨x, hx, p, hp⟩ := claim B le_rfl
    have hle : graph poly.body 1 ≤ graph poly.body m := by
      rintro u v ⟨hne, face, hf, hdm, hu, hv⟩
      exact ⟨hne, face, hf, hdm.trans hm, hu, hv⟩
    have hxl : x = last := by
      apply Subtype.ext
      apply e.injective
      rw [hx, hwB]
    subst hxl
    exact absurd (lt_of_lt_of_le hB ((SimpleGraph.dist_le (p.mapLe hle)).trans (by simpa using hp))) (lt_irrefl _)

end Q554

end

section

set_option linter.all false
noncomputable section
open Set Filter Module OAI.Geometry.Hirsch

namespace Q554

theorem bridge_final : ∀ c k : ℕ, ∃ (d n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
    (_root_.Hirsch.Hpoly a b).Nonempty ∧ Bornology.IsBounded (_root_.Hirsch.Hpoly a b) ∧
      ¬ _root_.Hirsch.DiamLE (_root_.Hirsch.Hpoly a b) (c * (n + d) ^ k) := by
  intro c k
  obtain ⟨base, hbase, gamma, hg, hseed⟩ :=
    OAI.Geometry.Hirsch.capped (2 * k + 2) (by omega) (1/2) (by norm_num) (by norm_num)
  obtain ⟨H, hH⟩ := eventually_atTop.mp hseed
  set height := max H (c * 2 ^ k + 1) with hheight
  set s := base ^ height with hs
  have hsh : height < s := by
    calc height < 2 ^ height := Nat.lt_two_pow_self
      _ ≤ base ^ height := Nat.pow_le_pow_left hbase _
  have hsM : c * 2 ^ k < s := by
    have : c * 2 ^ k + 1 ≤ height := le_max_right _ _
    omega
  have hs1 : 1 ≤ s := by omega
  obtain ⟨poly, obj, reg, hdim, hfac, hdist⟩ := hH height (le_max_left _ _) 1 le_rfl
  have hs1r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hm : 1 ≤ ⌊(s : ℝ) ^ gamma⌋₊ := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow hs1r hg.le
  have hgap : obj.gap obj.high obj.low = 1 := by
    unfold Polytope.Objective.gap
    have hp : 0 < obj.lin obj.high.val - obj.lin obj.low.val := by linarith [obj.positive]
    rw [abs_of_pos hp, div_self hp.ne']
  obtain ⟨hl, -⟩ := hdist obj.high obj.low
  have hlow := hl hgap
  obtain ⟨d, n, a, b, hd, hn, hne, hbd, hnd⟩ := bridge_poly poly reg _ hm obj.high obj.low
  refine ⟨d, n, a, b, hne, hbd, hnd _ ?_⟩
  -- numerics
  have hr2 : ∀ x : ℝ, x ≤ (s : ℝ) ^ x → True := fun _ _ => trivial
  have hn2 : n ≤ s ^ 2 := by
    have h1 : (n : ℝ) ≤ (s : ℝ) ^ (1 + (1/2 : ℝ)) := by
      have h2 : (n : ℝ) ≤ poly.facetCount := by exact_mod_cast hn
      have h5 := h2.trans hfac
      rw [Nat.cast_one, one_mul] at h5
      exact h5
    have h3 : (s : ℝ) ^ (1 + (1/2 : ℝ)) ≤ (s : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs1r (by norm_num)
    have h4 : (n : ℝ) ≤ (s : ℝ) ^ 2 := by
      have := h1.trans h3
      simpa using this
    exact_mod_cast h4
  have hd2 : d ≤ s ^ 2 := by
    have h1 : (d : ℝ) ≤ (s : ℝ) ^ (1/2 : ℝ) := by
      have h2 : (d : ℝ) = poly.dimension := by exact_mod_cast hd
      rw [h2]; exact hdim
    have h3 : (s : ℝ) ^ (1/2 : ℝ) ≤ (s : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs1r (by norm_num)
    have h4 : (d : ℝ) ≤ (s : ℝ) ^ 2 := by
      have := h1.trans h3
      simpa using this
    exact_mod_cast h4
  have hsum : n + d ≤ 2 * s ^ 2 := by omega
  have hpow : (n + d) ^ k ≤ (2 * s ^ 2) ^ k := Nat.pow_le_pow_left hsum k
  have hlt : c * (n + d) ^ k < s ^ (2 * k + 2) := by
    calc c * (n + d) ^ k ≤ c * (2 * s ^ 2) ^ k := Nat.mul_le_mul_left _ hpow
      _ = (c * 2 ^ k) * s ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_assoc]
      _ < s * s ^ (2 * k) := Nat.mul_lt_mul_of_pos_right hsM (pow_pos (by omega) _)
      _ = s ^ (2 * k + 1) := by ring
      _ ≤ s ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [one_mul] at hlow
  exact lt_of_lt_of_le hlt hlow

end Q554

end

theorem solution : ∀ c k : ℕ, ∃ (d n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
      (Hirsch.Hpoly a b).Nonempty ∧ Bornology.IsBounded (Hirsch.Hpoly a b) ∧
      ¬ Hirsch.DiamLE (Hirsch.Hpoly a b) (c * (n + d) ^ k) := Q554.bridge_final
