-- Prove2me | Definitions.hex_0e.hex_33.Def_USubmissionJointThirtyCore
-- name    : USubmissionJointThirtyCore
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:23:42.881668+00:00
-- url     : https://prove2.me/theorems/0e334511-dba5-531b-99d7-714a6985fec3
-- title:
--   U module Submission.JointThirtyCore
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_65.hex_92.Def_USubmissionJointThirtyDefs

/-!
# Core/attachments seam for the 30-edge (`6 × 5`) grid

Elementary geometry lemmas reducing the complement kernel of the `K_{6,5}`
bar system to the full kernel, following the verified blueprint in
`research-30/PROOF.md`, section "Core/attachments".

The basic observation is that the bar equation only depends on the velocity
difference: `bar x y v w = barb x y (v - w)`.  In difference form two edges
`x--y` and `x--z` with `area y z x ≠ 0` determine the unknown velocity at `x`
uniquely.  Iterating this along the four attachment triangles of the
complement of `tree` propagates agreement of two motions from the `4 × 3`
core to the whole grid.
-/

namespace GridRefinement.JointThirty

variable {F : Type*} [Field F]

/-! ## The bar form in difference variables -/

/-- The bar equation evaluated on the difference `d = v - w` of the two
velocities: `bar x y v w = barb x y (v - w)`. -/
def barb (x y d : F × F) : F := (x.2 - y.2) * d.1 + (x.1 - y.1) * d.2

lemma bar_eq_barb (x y v w : F × F) : bar x y v w = barb x y (v - w) := by
  simp [bar, barb]

lemma barb_swap (x y d : F × F) : barb x y d = -barb y x d := by
  simp only [barb]; ring

lemma barb_sub (x y d e : F × F) : barb x y (d - e) = barb x y d - barb x y e := by
  simp only [barb, Prod.fst_sub, Prod.snd_sub]; ring

lemma barb_smul (x y d : F × F) (a : F) : barb x y (a • d) = a * barb x y d := by
  simp only [barb, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The bar equation is symmetric under swapping the two endpoints (and
correspondingly the two velocities). -/
lemma bar_comm (x y v w : F × F) : bar x y v w = bar y x w v := by
  simp only [bar]; ring

/-- Two edges through `x` with noncollinear far endpoints force the velocity
difference to vanish. -/
lemma eq_zero_of_barb {x y z d : F × F} (h₁ : barb x y d = 0) (h₂ : barb x z d = 0)
    (ha : area y z x ≠ 0) : d = 0 := by
  have key₁ : d.1 * area y z x = (x.1 - y.1) * barb x z d - (x.1 - z.1) * barb x y d := by
    simp only [barb, area]; ring
  have key₂ : d.2 * area y z x = (x.2 - z.2) * barb x y d - (x.2 - y.2) * barb x z d := by
    simp only [barb, area]; ring
  rw [h₁, h₂] at key₁ key₂
  simp only [mul_zero, sub_zero] at key₁ key₂
  exact Prod.ext ((mul_eq_zero.mp key₁).resolve_right ha)
    ((mul_eq_zero.mp key₂).resolve_right ha)

/-- Two bar equations determine the velocity at `x` uniquely. -/
lemma eq_of_bar_pair {x y z : F × F} (ha : area y z x ≠ 0) {v v' w w' : F × F}
    (h₁ : bar x y v w = 0) (h₂ : bar x z v w' = 0)
    (h₃ : bar x y v' w = 0) (h₄ : bar x z v' w' = 0) : v = v' := by
  have h₁' : barb x y (v - w) = 0 := by rw [← bar_eq_barb]; exact h₁
  have h₂' : barb x z (v - w') = 0 := by rw [← bar_eq_barb]; exact h₂
  have h₃' : barb x y (v' - w) = 0 := by rw [← bar_eq_barb]; exact h₃
  have h₄' : barb x z (v' - w') = 0 := by rw [← bar_eq_barb]; exact h₄
  have hv : barb x y (v - v') = 0 := by
    rw [show v - v' = (v - w) - (v' - w) by ext <;> simp]
    rw [barb_sub, h₁', h₃', sub_zero]
  have hw : barb x z (v - v') = 0 := by
    rw [show v - v' = (v - w') - (v' - w') by ext <;> simp]
    rw [barb_sub, h₂', h₄', sub_zero]
  exact sub_eq_zero.mp (eq_zero_of_barb hv hw ha)

/-! ## Complement attachment propagation -/

section Attach

variable (p : Fin 6 → F × F) (q : Fin 5 → F × F)

/-- A full-grid motion agreeing with `(H, U)` on the core (`i < 4`, `j < 3`)
agrees with it everywhere, provided the four attachment triples are
noncollinear.  This is the "core motion extends uniquely" step. -/
lemma attach_agree (Vp : Fin 6 → F × F) (Vq : Fin 5 → F × F)
    (H : Fin 6 → F × F) (U : Fin 5 → F × F)
    (hV : ∀ e : Edges, e ∉ tree → bar (p e.1) (q e.2) (Vp e.1) (Vq e.2) = 0)
    (hH : ∀ e : Edges, e ∉ tree → bar (p e.1) (q e.2) (H e.1) (U e.2) = 0)
    (hP : ∀ i : Fin 6, i.val < 4 → Vp i = H i)
    (hQ : ∀ j : Fin 5, j.val < 3 → Vq j = U j)
    (nc1 : area (p 0) (p 1) (q 4) ≠ 0) (nc2 : area (p 2) (p 3) (q 3) ≠ 0)
    (nc3 : area (q 0) (q 1) (p 5) ≠ 0) (nc4 : area (q 2) (q 3) (p 4) ≠ 0) :
    (∀ i, Vp i = H i) ∧ ∀ j, Vq j = U j := by
  -- `q 4` is determined by the two core neighbours `p 0`, `p 1`
  have h1 : Vq 4 = U 4 := by
    refine eq_of_bar_pair (x := q 4) (y := p 0) (z := p 1) (w := Vp 0) (w' := Vp 1) nc1 ?_ ?_ ?_ ?_
    · rw [bar_comm]; exact hV (0, 4) (by decide)
    · rw [bar_comm]; exact hV (1, 4) (by decide)
    · rw [hP 0 (by decide), bar_comm]; exact hH (0, 4) (by decide)
    · rw [hP 1 (by decide), bar_comm]; exact hH (1, 4) (by decide)
  -- `q 3` is determined by the core neighbours `p 2`, `p 3`
  have h2 : Vq 3 = U 3 := by
    refine eq_of_bar_pair (x := q 3) (y := p 2) (z := p 3) (w := Vp 2) (w' := Vp 3) nc2 ?_ ?_ ?_ ?_
    · rw [bar_comm]; exact hV (2, 3) (by decide)
    · rw [bar_comm]; exact hV (3, 3) (by decide)
    · rw [hP 2 (by decide), bar_comm]; exact hH (2, 3) (by decide)
    · rw [hP 3 (by decide), bar_comm]; exact hH (3, 3) (by decide)
  -- `p 5` is determined by the core neighbours `q 0`, `q 1`
  have h3 : Vp 5 = H 5 := by
    refine eq_of_bar_pair (x := p 5) (y := q 0) (z := q 1) (w := Vq 0) (w' := Vq 1) nc3 ?_ ?_ ?_ ?_
    · exact hV (5, 0) (by decide)
    · exact hV (5, 1) (by decide)
    · rw [hQ 0 (by decide)]; exact hH (5, 0) (by decide)
    · rw [hQ 1 (by decide)]; exact hH (5, 1) (by decide)
  -- `p 4` is determined by `q 2` and `q 3` (whose agreement is already known)
  have h4 : Vp 4 = H 4 := by
    refine eq_of_bar_pair (x := p 4) (y := q 2) (z := q 3) (w := Vq 2) (w' := Vq 3) nc4 ?_ ?_ ?_ ?_
    · exact hV (4, 2) (by decide)
    · exact hV (4, 3) (by decide)
    · rw [hQ 2 (by decide)]; exact hH (4, 2) (by decide)
    · rw [h2]; exact hH (4, 3) (by decide)
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i
    · exact hP 0 (by decide)
    · exact hP 1 (by decide)
    · exact hP 2 (by decide)
    · exact hP 3 (by decide)
    · exact h4
    · exact h3
  · fin_cases j
    · exact hQ 0 (by decide)
    · exact hQ 1 (by decide)
    · exact hQ 2 (by decide)
    · exact h2
    · exact h1

end Attach

/-! ## Existence of a velocity satisfying two bar equations

The uniqueness statement `eq_zero_of_barb` above is the kernel side of a `2 × 2` system.
Here is the constructive side: two bar equations at a vertex, taken against two
noncollinear anchors, always admit a solution.  Concretely, if `barb x y u = 0` then `u`
is a multiple of `perpv x y = (x.1 - y.1, -(x.2 - y.2))`, and `barb x z (perpv x y) =
area y z x` is exactly the determinant, so the scale is forced. -/

section Solve

/-- The vector killed by the bar form at `x` against the anchor `y`. -/
def perpv (x y : F × F) : F × F := (x.1 - y.1, -(x.2 - y.2))

lemma barb_add (x y d e : F × F) : barb x y (d + e) = barb x y d + barb x y e := by
  simp only [barb, Prod.fst_add, Prod.snd_add]; ring

lemma barb_perpv_self (x y : F × F) : barb x y (perpv x y) = 0 := by
  simp only [barb, perpv]; ring

lemma barb_perpv (x y z : F × F) : barb x z (perpv x y) = area y z x := by
  simp only [barb, perpv, area]; ring

/-- Two bar equations at `x`, against noncollinear anchors `y`, `z`, have a solution. -/
theorem exists_vel_of_bar_pair {x y z w w' : F × F} (ha : area y z x ≠ 0) :
    ∃ v : F × F, bar x y v w = 0 ∧ bar x z v w' = 0 := by
  set a : F := -(barb x z (w - w')) / area y z x with ha'
  have haa : a * area y z x = -(barb x z (w - w')) := by
    rw [ha']; exact div_mul_cancel₀ _ ha
  refine ⟨w + a • perpv x y, ?_, ?_⟩
  · rw [bar_eq_barb, show w + a • perpv x y - w = a • perpv x y by
      ext <;> simp]
    rw [barb_smul, barb_perpv_self, mul_zero]
  · rw [bar_eq_barb]
    have hsplit : w + a • perpv x y - w' = (w - w') + a • perpv x y := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [hsplit, barb_add, barb_smul, barb_perpv, haa, add_neg_cancel]

end Solve

/-! ## The one-line case

If all eleven points lie on one affine line then the bar equation only tests the
component of the velocity *perpendicular* to the line: `bar x y v w = μ · sl u (v - w)`
where `x - y = μ • u` and `sl u d = u.2 * d.1 + u.1 * d.2`.  The complement of the
tree is connected, so agreeing on complement edges forces the whole velocity
projection to agree, and then *all* bar equations hold. -/

section OneLine

variable (p : Fin 6 → F × F) (q : Fin 5 → F × F)

/-- Coordinate of `x` on the line through `a` and `b`, measured in units of the
first-coordinate difference (which is assumed nonzero). -/
def lineCoord (a b x : F × F) : F := (x.1 - a.1) / (b.1 - a.1)

lemma sub_eq_lineCoord_mul {a b x : F × F} (ha : b.1 - a.1 ≠ 0) (h : area a b x = 0) :
    x.1 - a.1 = lineCoord a b x * (b.1 - a.1) ∧
      x.2 - a.2 = lineCoord a b x * (b.2 - a.2) := by
  have key : (b.1 - a.1) * (x.2 - a.2) = (b.2 - a.2) * (x.1 - a.1) := by
    have h' := h
    simp only [area] at h'
    exact sub_eq_zero.mp h'
  constructor
  · simp only [lineCoord]
    field_simp
  · simp only [lineCoord]
    rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm (x.2 - a.2) (b.1 - a.1)]
    exact key.trans (mul_comm _ _)

/-- The linear functional whose vanishing is the bar equation along a fixed
line direction `u`: it is `d ↦ u.2 * d.1 + u.1 * d.2`. -/
def sl (u d : F × F) : F := u.2 * d.1 + u.1 * d.2

lemma sl_sub (u d e : F × F) : sl u (d - e) = sl u d - sl u e := by
  simp only [sl, Prod.fst_sub, Prod.snd_sub]; ring

lemma bar_eq_sl_mul {u x y v w : F × F} {μ : F}
    (h1 : x.1 - y.1 = μ * u.1) (h2 : x.2 - y.2 = μ * u.2) :
    bar x y v w = μ * sl u (v - w) := by
  simp only [bar, sl, Prod.fst_sub, Prod.snd_sub]
  rw [h1, h2]; ring

/-- If all eleven points lie on the line through `p 0` and `p 1`, then the
complement equations imply all bar equations. -/
theorem eqOnComplement_of_onLine
    (hp : OnLine p) (hq : ∀ j : Fin 5, area (p 0) (p 1) (q j) = 0)
    (h01 : (p 0).1 ≠ (p 1).1) (hsep : ∀ (i : Fin 6) (j : Fin 5), (p i).1 ≠ (q j).1) :
    eqOnComplement p q := by
  intro H U hH i j
  have hu1 : (p 1 - p 0).1 = (p 1).1 - (p 0).1 := by simp
  have hu2 : (p 1 - p 0).2 = (p 1).2 - (p 0).2 := by simp
  have hne : (p 1).1 - (p 0).1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  -- express every point as `p 0 + μ • (p 1 - p 0)`
  have hbase : ∀ x : F × F, area (p 0) (p 1) x = 0 →
      x.1 - (p 0).1 = lineCoord (p 0) (p 1) x * (p 1 - p 0).1 ∧
        x.2 - (p 0).2 = lineCoord (p 0) (p 1) x * (p 1 - p 0).2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := sub_eq_lineCoord_mul (a := p 0) (b := p 1) (x := x) hne hx
    exact ⟨by rw [hu1]; exact h1, by rw [hu2]; exact h2⟩
  have hp' : ∀ i : Fin 6, ∃ μ : F, (p i).1 - (p 0).1 = μ * (p 1 - p 0).1 ∧
      (p i).2 - (p 0).2 = μ * (p 1 - p 0).2 := fun i => ⟨_, hbase (p i) (hp i)⟩
  have hq' : ∀ j : Fin 5, ∃ μ : F, (q j).1 - (p 0).1 = μ * (p 1 - p 0).1 ∧
      (q j).2 - (p 0).2 = μ * (p 1 - p 0).2 := fun j => ⟨_, hbase (q j) (hq j)⟩
  choose mp hmp1 hmp2 using hp'
  choose mq hmq1 hmq2 using hq'
  -- difference form of the bar equation along the line
  have key : ∀ (i : Fin 6) (j : Fin 5),
      bar (p i) (q j) (H i) (U j) = (mp i - mq j) * sl (p 1 - p 0) (H i - U j) := by
    intro i j
    refine bar_eq_sl_mul (u := p 1 - p 0) (μ := mp i - mq j) ?_ ?_
    · rw [sub_mul, ← hmp1 i, ← hmq1 j]; ring
    · rw [sub_mul, ← hmp2 i, ← hmq2 j]; ring
  -- a complement edge equates the two velocity projections
  have edge : ∀ (i : Fin 6) (j : Fin 5), (i, j) ∉ tree →
      sl (p 1 - p 0) (H i) = sl (p 1 - p 0) (U j) := by
    intro i j hmem
    have hbar := hH (i, j) hmem
    rw [key i j] at hbar
    have hne' : mp i - mq j ≠ 0 := by
      intro h0
      have hcoord : (p i).1 - (q j).1 = (mp i - mq j) * (p 1 - p 0).1 := by
        rw [sub_mul, ← hmp1 i, ← hmq1 j]; ring
      have hzero : (p i).1 - (q j).1 = 0 := by rw [hcoord, h0, zero_mul]
      exact hsep i j (sub_eq_zero.mp hzero)
    rcases mul_eq_zero.mp hbar with h0 | h0
    · exact absurd h0 hne'
    · rw [sl_sub, sub_eq_zero] at h0
      exact h0
  -- the complement of the tree is connected: all projections agree
  have hLeftAll : ∀ i : Fin 6, sl (p 1 - p 0) (H i) = sl (p 1 - p 0) (U 0) := by
    intro i
    fin_cases i
    · exact edge 0 0 (by decide)
    · exact edge 1 0 (by decide)
    · exact edge 2 0 (by decide)
    · exact edge 3 0 (by decide)
    · calc sl (p 1 - p 0) (H 4) = sl (p 1 - p 0) (U 3) := edge 4 3 (by decide)
        _ = sl (p 1 - p 0) (H 3) := (edge 3 3 (by decide)).symm
        _ = sl (p 1 - p 0) (U 0) := edge 3 0 (by decide)
    · exact edge 5 0 (by decide)
  have hRightAll : ∀ j : Fin 5, sl (p 1 - p 0) (H 0) = sl (p 1 - p 0) (U j) := by
    intro j
    fin_cases j
    · exact edge 0 0 (by decide)
    · exact edge 0 1 (by decide)
    · exact edge 0 2 (by decide)
    · calc sl (p 1 - p 0) (H 0) = sl (p 1 - p 0) (U 0) := edge 0 0 (by decide)
        _ = sl (p 1 - p 0) (H 2) := (edge 2 0 (by decide)).symm
        _ = sl (p 1 - p 0) (U 3) := edge 2 3 (by decide)
    · exact edge 0 4 (by decide)
  have hAll : ∀ (i : Fin 6) (j : Fin 5),
      sl (p 1 - p 0) (H i) = sl (p 1 - p 0) (U j) := by
    intro i j
    calc sl (p 1 - p 0) (H i) = sl (p 1 - p 0) (U 0) := hLeftAll i
      _ = sl (p 1 - p 0) (H 0) := (edge 0 0 (by decide)).symm
      _ = sl (p 1 - p 0) (U j) := hRightAll j
  rw [key i j, sl_sub, hAll i j, sub_self, mul_zero]


/-- The one-line disjunct of `CoreData` implies the theorem. -/
theorem eqOnComplement_of_coreData_onLine (h : CoreData p q)
    (hline : OnLine p ∧ ∀ j : Fin 5, area (p 0) (p 1) (q j) = 0) :
    eqOnComplement p q := by
  obtain ⟨hinj, -, hsep, -⟩ := h
  exact eqOnComplement_of_onLine p q hline.1 hline.2
    (fun hc => absurd (hinj hc) (by decide)) hsep

end OneLine

/-! ## Lifts into `F³` and the full-affine-span extension

The blueprint's full-span argument writes the bar equation as a bilinear form of
*lifted* vectors: with `x̂ = (x.1, x.2, 1)` and `h(x, v) = (v.2, v.1, -(x.1 * v.2 + x.2 * v.1))`
one has `bar x y v w = ŷ ⬝ h(x, v) + x̂ ⬝ h(y, w)` and `x̂ ⬝ h(x, v) = 0`.  A motion on
the whole grid is then produced by a single `3 × 3` matrix `M`: velocities at the
left are read off `M *ᵥ x̂`, velocities at the right off `-Mᵀ *ᵥ ŷ`, and all bar
equations hold automatically.  The geometry enters only through (i) existence of
such an `M` matching the core motion and (ii) the vanishing of the quadratic form
`x̂ ⬝ (M *ᵥ x̂)` at every vertex (`QuadClosure`). -/

section Lift

open Matrix

/-- The affine lift `x ↦ (x.1, x.2, 1)`. -/
def pos (x : F × F) : Fin 3 → F := ![x.1, x.2, 1]

/-- The velocity lift: the velocity `v` at `x` becomes `(v.2, v.1, -(x.1 * v.2 + x.2 * v.1))`. -/
def vlift (x v : F × F) : Fin 3 → F := ![v.2, v.1, -(x.1 * v.2 + x.2 * v.1)]

@[simp] lemma pos_fst (x : F × F) : pos x 0 = x.1 := rfl
@[simp] lemma pos_snd (x : F × F) : pos x 1 = x.2 := rfl
@[simp] lemma pos_one (x : F × F) : pos x 2 = 1 := rfl
@[simp] lemma vlift_fst (x v : F × F) : vlift x v 0 = v.2 := rfl
@[simp] lemma vlift_snd (x v : F × F) : vlift x v 1 = v.1 := rfl
@[simp] lemma vlift_one (x v : F × F) : vlift x v 2 = -(x.1 * v.2 + x.2 * v.1) := rfl

lemma dot_pos_vlift (x v : F × F) : pos x ⬝ᵥ vlift x v = 0 := by
  simp [pos, vlift, dotProduct, Fin.sum_univ_three]

lemma bar_eq_dot (x y v w : F × F) :
    bar x y v w = -(pos y ⬝ᵥ vlift x v + pos x ⬝ᵥ vlift y w) := by
  simp [pos, vlift, bar, dotProduct, Fin.sum_univ_three]
  ring

/-- The velocity encoded by a vector `g` whose lift is `g` itself. -/
def velOf (g : Fin 3 → F) : F × F := (g 1, g 0)

lemma vlift_velOf {x : F × F} {g : Fin 3 → F} (h : pos x ⬝ᵥ g = 0) :
    vlift x (velOf g) = g := by
  have h' : x.1 * g 0 + x.2 * g 1 + g 2 = 0 := by
    simpa [pos, dotProduct, Fin.sum_univ_three] using h
  have hg2 : g 2 = -(x.1 * g 0 + x.2 * g 1) := by linear_combination h'
  funext k
  fin_cases k <;> simp [vlift, velOf, hg2]

/-- A vector orthogonal to the three lifts of a noncollinear triple vanishes. -/
lemma eq_zero_of_dot_pos {x₀ x₁ x₂ : F × F} (ha : area x₀ x₁ x₂ ≠ 0) {z : Fin 3 → F}
    (h₀ : z ⬝ᵥ pos x₀ = 0) (h₁ : z ⬝ᵥ pos x₁ = 0) (h₂ : z ⬝ᵥ pos x₂ = 0) : z = 0 := by
  have e₀ : z 0 * x₀.1 + z 1 * x₀.2 + z 2 = 0 := by
    simpa [pos, dotProduct, Fin.sum_univ_three] using h₀
  have e₁ : z 0 * x₁.1 + z 1 * x₁.2 + z 2 = 0 := by
    simpa [pos, dotProduct, Fin.sum_univ_three] using h₁
  have e₂ : z 0 * x₂.1 + z 1 * x₂.2 + z 2 = 0 := by
    simpa [pos, dotProduct, Fin.sum_univ_three] using h₂
  have k₁ : z 0 * (x₁.1 - x₀.1) + z 1 * (x₁.2 - x₀.2) = 0 := by
    linear_combination e₁ - e₀
  have k₂ : z 0 * (x₂.1 - x₀.1) + z 1 * (x₂.2 - x₀.2) = 0 := by
    linear_combination e₂ - e₀
  have hz0 : z 0 = 0 := by
    have : z 0 * area x₀ x₁ x₂ = 0 := by
      simp only [area]
      linear_combination (x₂.2 - x₀.2) * k₁ - (x₁.2 - x₀.2) * k₂
    exact (mul_eq_zero.mp this).resolve_right ha
  have hz1 : z 1 = 0 := by
    have : z 1 * area x₀ x₁ x₂ = 0 := by
      simp only [area]
      linear_combination (x₁.1 - x₀.1) * k₂ - (x₂.1 - x₀.1) * k₁
    exact (mul_eq_zero.mp this).resolve_right ha
  have hz2 : z 2 = 0 := by linear_combination e₀ - x₀.1 * hz0 - x₀.2 * hz1
  funext k
  fin_cases k
  · exact hz0
  · exact hz1
  · exact hz2

end Lift


/-! ## The bilinear-form identities and the matrix extension lemma -/

section Matrix

open Matrix

variable (p : Fin 6 → F × F) (q : Fin 5 → F × F)

/-- Transpose identity for the dot product: `a ⬝ (M *ᵥ b) = (Mᵀ *ᵥ a) ⬝ b`. -/
lemma dot_mulVec (A : Matrix (Fin 3) (Fin 3) F) (a b : Fin 3 → F) :
    a ⬝ᵥ (A *ᵥ b) = (Aᵀ *ᵥ a) ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

lemma dot_transpose_self (M : Matrix (Fin 3) (Fin 3) F) (a : Fin 3 → F)
    (h : a ⬝ᵥ (M *ᵥ a) = 0) : a ⬝ᵥ (-(Mᵀ *ᵥ a)) = 0 := by
  have h' : a ⬝ᵥ (Mᵀ *ᵥ a) = 0 := by
    rw [dot_mulVec (A := Mᵀ), Matrix.transpose_transpose, dotProduct_comm]
    exact h
  simpa using h'

/-- Coefficients of the quadratic form `x̂ ⬝ (M *ᵥ x̂)` written in the `quad` basis. -/
def quadCoeff (M : Matrix (Fin 3) (Fin 3) F) : Fin 6 → F :=
  ![M 2 2, M 0 2 + M 2 0, M 1 2 + M 2 1, M 0 0, M 0 1 + M 1 0, M 1 1]

lemma quad_quadCoeff (M : Matrix (Fin 3) (Fin 3) F) (x : F × F) :
    quad (quadCoeff M) x = pos x ⬝ᵥ (M *ᵥ pos x) := by
  simp [quad, quadCoeff, pos, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

lemma vlift_inj {x v v' : F × F} (h : vlift x v = vlift x v') : v = v' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [vlift_fst, vlift_snd] at h0 h1
  exact Prod.ext h1 h0

/-- A matrix `M` that reproduces the core motion on the left (`M *ᵥ x̂ = h(x, H i)`) and on
the right (`Mᵀ *ᵥ ŷ = -h(y, U j)`), whose quadratic form `x̂ ⬝ (M *ᵥ x̂)` vanishes at every
vertex, produces a full-grid motion extending the core motion. -/
theorem exists_motion_of_matrix (M : Matrix (Fin 3) (Fin 3) F)
    (H : Fin 6 → F × F) (U : Fin 5 → F × F)
    (hP : ∀ i : Fin 6, i.val < 4 → M *ᵥ pos (p i) = vlift (p i) (H i))
    (hQ : ∀ j : Fin 5, j.val < 3 → Mᵀ *ᵥ pos (q j) = -(vlift (q j) (U j)))
    (hquadp : ∀ i : Fin 6, pos (p i) ⬝ᵥ (M *ᵥ pos (p i)) = 0)
    (hquadq : ∀ j : Fin 5, pos (q j) ⬝ᵥ (M *ᵥ pos (q j)) = 0) :
    ∃ Vp : Fin 6 → F × F, ∃ Vq : Fin 5 → F × F,
      (∀ e : Edges, bar (p e.1) (q e.2) (Vp e.1) (Vq e.2) = 0) ∧
      (∀ i : Fin 6, i.val < 4 → Vp i = H i) ∧ (∀ j : Fin 5, j.val < 3 → Vq j = U j) := by
  refine ⟨fun i => velOf (M *ᵥ pos (p i)), fun j => velOf (-(Mᵀ *ᵥ pos (q j))), ?_, ?_, ?_⟩
  · intro e
    have hself : pos (q e.2) ⬝ᵥ (-(Mᵀ *ᵥ pos (q e.2))) = 0 :=
      dot_transpose_self M (pos (q e.2)) (hquadq e.2)
    have hp : vlift (p e.1) (velOf (M *ᵥ pos (p e.1))) = M *ᵥ pos (p e.1) :=
      vlift_velOf (hquadp e.1)
    have hq : vlift (q e.2) (velOf (-(Mᵀ *ᵥ pos (q e.2)))) = -(Mᵀ *ᵥ pos (q e.2)) :=
      vlift_velOf hself
    rw [bar_eq_dot, hp, hq, neg_eq_zero, dot_mulVec, dotProduct_neg,
      dotProduct_comm (pos (p e.1)) (Mᵀ *ᵥ pos (q e.2))]
    ring
  · intro i hi
    refine vlift_inj (x := p i) ?_
    rw [vlift_velOf (hquadp i), hP i hi]
  · intro j hj
    have hself : pos (q j) ⬝ᵥ (-(Mᵀ *ᵥ pos (q j))) = 0 :=
      dot_transpose_self M (pos (q j)) (hquadq j)
    refine vlift_inj (x := q j) ?_
    rw [vlift_velOf hself, hQ j hj, neg_neg]

/-- `QuadClosure` upgrades vanishing of the quadratic form of `M` on the core to vanishing
at all eleven vertices. -/
lemma quad_vanish_of_quadClosure (hqc : QuadClosure p q) (M : Matrix (Fin 3) (Fin 3) F)
    (hp : ∀ i : Fin 6, i.val < 4 → pos (p i) ⬝ᵥ (M *ᵥ pos (p i)) = 0)
    (hq : ∀ j : Fin 5, j.val < 3 → pos (q j) ⬝ᵥ (M *ᵥ pos (q j)) = 0) :
    (∀ i : Fin 6, pos (p i) ⬝ᵥ (M *ᵥ pos (p i)) = 0) ∧
      ∀ j : Fin 5, pos (q j) ⬝ᵥ (M *ᵥ pos (q j)) = 0 := by
  have h := hqc (quadCoeff M)
    (fun i hi => by rw [quad_quadCoeff]; exact hp i hi)
    (fun j hj => by rw [quad_quadCoeff]; exact hq j hj)
  exact ⟨fun i => by rw [← quad_quadCoeff]; exact h.1 i,
    fun j => by rw [← quad_quadCoeff]; exact h.2 j⟩

/-- **Reduction of the full-span case** to the existence of the extension matrix `M`.
Together with `exists_motion_of_matrix` and `attach_agree` this proves the noncollinear
disjuncts of `CoreData` as soon as the matrix is produced from the core equations
(the remaining construction step, `M := Wp * P⁻¹` in the blueprint). -/
theorem eqOnComplement_of_span_of_matrix
    (hnc1 : ∀ (i i' : Fin 6) (j : Fin 5), i ≠ i' → area (p i) (p i') (q j) ≠ 0)
    (hnc2 : ∀ (j j' : Fin 5) (i : Fin 6), j ≠ j' → area (q j) (q j') (p i) ≠ 0)
    (hM : ∀ (H : Fin 6 → F × F) (U : Fin 5 → F × F),
      (∀ e : Edges, e ∉ tree → bar (p e.1) (q e.2) (H e.1) (U e.2) = 0) →
      ∃ M : Matrix (Fin 3) (Fin 3) F,
        (∀ i : Fin 6, i.val < 4 → M *ᵥ pos (p i) = vlift (p i) (H i)) ∧
        (∀ j : Fin 5, j.val < 3 → Mᵀ *ᵥ pos (q j) = -(vlift (q j) (U j))) ∧
        (∀ i : Fin 6, pos (p i) ⬝ᵥ (M *ᵥ pos (p i)) = 0) ∧
        (∀ j : Fin 5, pos (q j) ⬝ᵥ (M *ᵥ pos (q j)) = 0)) :
    eqOnComplement p q := by
  intro H U hH
  obtain ⟨M, hP, hQ, hqp, hqq⟩ := hM H U hH
  obtain ⟨Vp, Vq, hV, hVP, hVQ⟩ := exists_motion_of_matrix p q M H U hP hQ hqp hqq
  obtain ⟨h1, h2⟩ := attach_agree p q Vp Vq H U (fun e _ => hV e) hH hVP hVQ
    (hnc1 0 1 4 (by decide)) (hnc1 2 3 3 (by decide))
    (hnc2 0 1 5 (by decide)) (hnc2 2 3 4 (by decide))
  intro i j
  rw [← h1 i, ← h2 j]
  exact hV (i, j)

end Matrix

/-! ## The extension matrix from a spanning right triple

The blueprint's construction: since the three right lifts `q̂₀, q̂₁, q̂₂` form a basis of
`F³` when `area q0 q1 q2 ≠ 0`, the transpose of the wanted matrix is *defined* by
`Mᵀ q̂ⱼ = -u(qⱼ)`.  Then the core bar equations force `M p̂ᵢ = h(pᵢ)` on the whole left
core (both sides satisfy the same invertible `3 × 3` system), and the self products
`x̂ ⬝ M x̂` vanish on the core *automatically* (`p̂ ⬝ h(p) = 0` and `q̂ ⬝ u(q) = 0`).
Only the `QuadClosure` step is needed to globalise the self products. -/

section RightBasis

open Matrix

/-- Column `j` of a matrix as a matrix-vector product. -/
lemma mulVec_single_col (f : Fin 3 → Fin 3 → F) (j : Fin 3) :
    (Matrix.of f) *ᵥ Pi.single j 1 = fun k => f k j := by
  funext k
  simp [Matrix.mulVec]

/-- The determinant of the matrix of lifted columns is the area of the triangle. -/
lemma det_pos_cols (r : Fin 3 → F × F) :
    (Matrix.of fun (k j : Fin 3) => pos (r j) k).det = area (r 0) (r 1) (r 2) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, pos_fst, pos_snd, pos_one]
  simp only [area]
  ring

/-- The extension matrix determined by a noncollinear right triple. -/
lemma exists_matrix_of_right_basis (r : Fin 3 → F × F) (w : Fin 3 → F × F)
    (hb : area (r 0) (r 1) (r 2) ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) F,
      (∀ j : Fin 3, Mᵀ *ᵥ pos (r j) = -(vlift (r j) (w j))) ∧
      (∀ x h : F × F, (∀ j : Fin 3, bar x (r j) h (w j) = 0) →
        M *ᵥ pos x = vlift x h ∧ pos x ⬝ᵥ (M *ᵥ pos x) = 0) := by
  set Q : Matrix (Fin 3) (Fin 3) F := Matrix.of fun (k j : Fin 3) => pos (r j) k with hQ
  set Wm : Matrix (Fin 3) (Fin 3) F := Matrix.of fun (k j : Fin 3) => (-(vlift (r j) (w j))) k
    with hW
  have hdet : Q.det ≠ 0 := by rw [hQ, det_pos_cols]; exact hb
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet
  have hMQ : (Wm * Q⁻¹) * Q = Wm := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hunit, Matrix.mul_one]
  have hQsingle : ∀ j : Fin 3, Q *ᵥ Pi.single j 1 = pos (r j) := by
    intro j; rw [hQ, mulVec_single_col]
  have hWsingle : ∀ j : Fin 3, Wm *ᵥ Pi.single j 1 = -(vlift (r j) (w j)) := by
    intro j; rw [hW, mulVec_single_col]
  have hNj : ∀ j : Fin 3, ((Wm * Q⁻¹)ᵀ)ᵀ *ᵥ pos (r j) = -(vlift (r j) (w j)) := by
    intro j
    show (Wm * Q⁻¹) *ᵥ pos (r j) = -(vlift (r j) (w j))
    calc (Wm * Q⁻¹) *ᵥ pos (r j)
        = (Wm * Q⁻¹) *ᵥ (Q *ᵥ Pi.single j 1) := by rw [hQsingle]
      _ = ((Wm * Q⁻¹) * Q) *ᵥ Pi.single j 1 := by rw [Matrix.mulVec_mulVec]
      _ = Wm *ᵥ Pi.single j 1 := by rw [hMQ]
      _ = -(vlift (r j) (w j)) := hWsingle j
  refine ⟨(Wm * Q⁻¹)ᵀ, hNj, ?_⟩
  intro x h hbars
  have hcore : ∀ j : Fin 3, pos (r j) ⬝ᵥ vlift x h = -((pos x) ⬝ᵥ vlift (r j) (w j)) := by
    intro j
    have hb' := hbars j
    rw [bar_eq_dot] at hb'
    linear_combination -hb'
  have hz : ∀ j : Fin 3, (((Wm * Q⁻¹)ᵀ) *ᵥ pos x - vlift x h) ⬝ᵥ pos (r j) = 0 := by
    intro j
    have h1 : (((Wm * Q⁻¹)ᵀ) *ᵥ pos x) ⬝ᵥ pos (r j)
        = -((pos x) ⬝ᵥ vlift (r j) (w j)) := by
      rw [dotProduct_comm, dot_mulVec, hNj j, neg_dotProduct, dotProduct_comm]
    have h2 : (vlift x h) ⬝ᵥ pos (r j) = -((pos x) ⬝ᵥ vlift (r j) (w j)) := by
      rw [dotProduct_comm]; exact hcore j
    rw [sub_dotProduct, h1, h2, sub_self]
  have hzero : ((Wm * Q⁻¹)ᵀ) *ᵥ pos x - vlift x h = 0 :=
    eq_zero_of_dot_pos hb (hz 0) (hz 1) (hz 2)
  have hM : ((Wm * Q⁻¹)ᵀ) *ᵥ pos x = vlift x h := sub_eq_zero.mp hzero
  exact ⟨hM, by rw [hM, dot_pos_vlift]⟩

end RightBasis

/-- Core edges are not tree edges. -/
lemma not_mem_tree_core {i : Fin 6} {j : Fin 5} (hi : i.val < 4) (hj : j.val < 3) :
    (i, j) ∉ tree := by
  fin_cases i <;> fin_cases j <;> simp_all [tree]

section Span

open Matrix

variable (p : Fin 6 → F × F) (q : Fin 5 → F × F)

/-- The full-affine-span case: the right triple `q 0, q 1, q 2` is noncollinear (so the
three right lifts form a basis) and core quadratics globalise (`QuadClosure`). -/
theorem eqOnComplement_of_span_of_quadClosure
    (hb : area (q 0) (q 1) (q 2) ≠ 0) (hqc : QuadClosure p q)
    (hnc1 : ∀ (i i' : Fin 6) (j : Fin 5), i ≠ i' → area (p i) (p i') (q j) ≠ 0)
    (hnc2 : ∀ (j j' : Fin 5) (i : Fin 6), j ≠ j' → area (q j) (q j') (p i) ≠ 0) :
    eqOnComplement p q := by
  classical
  refine eqOnComplement_of_span_of_matrix p q hnc1 hnc2 ?_
  intro H U hH
  have hb' : area (![q 0, q 1, q 2] 0) (![q 0, q 1, q 2] 1) (![q 0, q 1, q 2] 2) ≠ 0 := hb
  obtain ⟨M, hNj, hrest⟩ :=
    exists_matrix_of_right_basis (![q 0, q 1, q 2] : Fin 3 → F × F)
      (![U 0, U 1, U 2] : Fin 3 → F × F) hb'
  have hH0 : bar (p 0) (q 0) (H 0) (U 0) = 0 := hH (0, 0) (by decide)
  have hH' : ∀ (i : Fin 6) (hi : i.val < 4) (j : Fin 3),
      bar (p i) (![q 0, q 1, q 2] j) (H i) (![U 0, U 1, U 2] j) = 0 := by
    intro i hi j
    fin_cases j
    · exact hH (i, 0) (not_mem_tree_core hi (by decide))
    · exact hH (i, 1) (not_mem_tree_core hi (by decide))
    · exact hH (i, 2) (not_mem_tree_core hi (by decide))
  have hP4 : ∀ i : Fin 6, i.val < 4 → M *ᵥ pos (p i) = vlift (p i) (H i) := by
    intro i hi
    exact (hrest (p i) (H i) (fun j => hH' i hi j)).1
  have hqp4 : ∀ i : Fin 6, i.val < 4 → pos (p i) ⬝ᵥ (M *ᵥ pos (p i)) = 0 := by
    intro i hi
    exact (hrest (p i) (H i) (fun j => hH' i hi j)).2
  have hQ3 : ∀ j : Fin 5, j.val < 3 → Mᵀ *ᵥ pos (q j) = -(vlift (q j) (U j)) := by
    intro j hj
    fin_cases j
    · exact hNj 0
    · exact hNj 1
    · exact hNj 2
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  have hqq3' : ∀ j : Fin 3,
      pos (![q 0, q 1, q 2] j) ⬝ᵥ (M *ᵥ pos (![q 0, q 1, q 2] j)) = 0 := by
    intro j
    rw [dot_mulVec, hNj j, neg_dotProduct, dotProduct_comm, dot_pos_vlift, neg_zero]
  have hqq3 : ∀ j : Fin 5, j.val < 3 → pos (q j) ⬝ᵥ (M *ᵥ pos (q j)) = 0 := by
    intro j hj
    fin_cases j
    · exact hqq3' 0
    · exact hqq3' 1
    · exact hqq3' 2
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  obtain ⟨hqp, hqq⟩ := quad_vanish_of_quadClosure p q hqc M hqp4 hqq3
  exact ⟨M, hP4, hQ3, hqp, hqq⟩

end Span

/-! ## Affine interpolation on a line

A point `x` with `area a b x = 0` and `a.1 ≠ b.1` is an affine combination of `a` and
`b`, hence its lift is an affine combination of the lifts.  For a *pair* of vector
families interpolated on the same line, the dot product is a quadratic polynomial in
the parameter; vanishing at `0`, `1` and a third parameter `t₂ ∉ {0, 1}` forces it to
vanish identically.  This is what globalises the self products on the collinear side. -/

section Interp

lemma pos_lineCoord {a b x : F × F} (hab : a.1 ≠ b.1) (h : area a b x = 0) :
    pos x = (1 - lineCoord a b x) • pos a + lineCoord a b x • pos b := by
  have hba : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  obtain ⟨h1, h2⟩ := sub_eq_lineCoord_mul (a := a) (b := b) (x := x) hba h
  funext k
  fin_cases k
  · show x.1 = (1 - lineCoord a b x) * a.1 + lineCoord a b x * b.1
    linear_combination h1
  · show x.2 = (1 - lineCoord a b x) * a.2 + lineCoord a b x * b.2
    linear_combination h2
  · show (1 : F) = (1 - lineCoord a b x) * 1 + lineCoord a b x * 1
    ring

lemma pos_affine_of_line {a b x : F × F} (hab : a.1 ≠ b.1) (h : area a b x = 0) :
    ∃ t : F, pos x = (1 - t) • pos a + t • pos b :=
  ⟨lineCoord a b x, pos_lineCoord hab h⟩

/-- The parameter of a point distinct from the base point is nonzero. -/
lemma lineCoord_ne_zero {a b x : F × F} (hba : b.1 - a.1 ≠ 0) (hax : x.1 ≠ a.1) :
    lineCoord a b x ≠ 0 := by
  intro h
  rw [lineCoord, div_eq_zero_iff] at h
  rcases h with h | h
  · exact hax (sub_eq_zero.mp h)
  · exact hba h

/-- The parameter of a point distinct from the second base point is not one. -/
lemma lineCoord_ne_one {a b x : F × F} (hba : b.1 - a.1 ≠ 0) (hbx : x.1 ≠ b.1) :
    lineCoord a b x ≠ 1 := by
  intro h
  have h' := (div_eq_one_iff_eq hba).mp h
  exact hbx (sub_eq_zero.mp (by linear_combination h'))

/-- The dot product of two affine interpolations is the expected quadratic polynomial. -/
lemma dot_interp (a b : F × F) (u₀ u₁ : Fin 3 → F) (t : F) :
    ((1 - t) • pos a + t • pos b) ⬝ᵥ ((1 - t) • u₀ + t • u₁)
      = (1 - t) ^ 2 * (pos a ⬝ᵥ u₀)
        + (1 - t) * t * (pos a ⬝ᵥ u₁ + pos b ⬝ᵥ u₀)
        + t ^ 2 * (pos b ⬝ᵥ u₁) := by
  simp [dotProduct, pos, Fin.sum_univ_three]
  ring

/-- A quadratic self-product vanishing at `0`, `1` and a third parameter vanishes
identically. -/
lemma interp_self_eq_zero {a b : F × F} {u₀ u₁ : Fin 3 → F} {t₂ : F}
    (ht0 : t₂ ≠ 0) (ht1 : t₂ ≠ 1)
    (h0 : pos a ⬝ᵥ u₀ = 0) (h1 : pos b ⬝ᵥ u₁ = 0)
    (h2 : ((1 - t₂) • pos a + t₂ • pos b) ⬝ᵥ ((1 - t₂) • u₀ + t₂ • u₁) = 0) :
    ∀ t : F, ((1 - t) • pos a + t • pos b) ⬝ᵥ ((1 - t) • u₀ + t • u₁) = 0 := by
  have key : ∀ t : F, ((1 - t) • pos a + t • pos b) ⬝ᵥ ((1 - t) • u₀ + t • u₁)
      = t * (1 - t) * (pos a ⬝ᵥ u₁ + pos b ⬝ᵥ u₀) := by
    intro t
    rw [dot_interp, h0, h1]; ring
  have hB : pos a ⬝ᵥ u₁ + pos b ⬝ᵥ u₀ = 0 := by
    have h := key t₂
    rw [h2] at h
    rcases mul_eq_zero.mp h.symm with hz | hz
    · exact absurd hz (mul_ne_zero ht0 (sub_ne_zero.mpr (Ne.symm ht1)))
    · exact hz
  intro t
  rw [key t, hB, mul_zero]

end Interp

/-! ## The two-distinct-lines case

When `p` lies on one line and `q` on another (the two lines distinct in the
first coordinate, so that both admit affine parametrisations), the motion is
built from the four base vertices alone.  The left velocities are solved at
`p i` against the anchors `q 0`, `q 1` with the *original* velocities
`U 0`, `U 1`, and symmetrically the right velocities at `q j` against
`p 0`, `p 1` with `H 0`, `H 1`.  Uniqueness (`eq_of_bar_pair`) identifies the
new velocities with the original ones on the core, and the four base bar
equations are all non-tree edges, so the double sum telescopes to zero. -/

section TwoLines

variable (p : Fin 6 → F × F) (q : Fin 5 → F × F)

/-- The bar equation, read in lifts, on the left velocity. -/
lemma dot_pos_eq_of_bar {x y v w : F × F} (h : bar x y v w = 0) :
    pos y ⬝ᵥ vlift x v = -(pos x ⬝ᵥ vlift y w) := by
  have h' := h
  rw [bar_eq_dot] at h'
  linear_combination -h'

/-- **The two-lines case**: both sides collinear, but on two distinct lines. -/
theorem eqOnComplement_of_twoLines
    (hp : OnLine p) (hq : OnLine q)
    (hnc1 : ∀ (i i' : Fin 6) (j : Fin 5), i ≠ i' → area (p i) (p i') (q j) ≠ 0)
    (hnc2 : ∀ (j j' : Fin 5) (i : Fin 6), j ≠ j' → area (q j) (q j') (p i) ≠ 0)
    (hinjp : Function.Injective fun i => (p i).1)
    (hinjq : Function.Injective fun j => (q j).1) :
    eqOnComplement p q := by
  classical
  have hp01 : (p 0).1 ≠ (p 1).1 := fun hc => absurd (hinjp hc) (by decide)
  have hq01 : (q 0).1 ≠ (q 1).1 := fun hc => absurd (hinjq hc) (by decide)
  intro H U hH
  -- left velocities, solved against `q 0`, `q 1`
  choose V hV0 hV1 using fun i : Fin 6 =>
    exists_vel_of_bar_pair (x := p i) (y := q 0) (z := q 1) (w := U 0) (w' := U 1)
      (hnc2 0 1 i (by decide))
  -- right velocities, solved against `p 0`, `p 1`
  choose W hW0 hW1 using fun j : Fin 5 =>
    exists_vel_of_bar_pair (x := q j) (y := p 0) (z := p 1) (w := H 0) (w' := H 1)
      (hnc1 0 1 j (by decide))
  -- the new velocities agree with the original ones on the core
  have hVP : ∀ i : Fin 6, i.val < 4 → V i = H i := by
    intro i hi
    exact eq_of_bar_pair (x := p i) (y := q 0) (z := q 1) (hnc2 0 1 i (by decide))
      (hV0 i) (hV1 i) (hH (i, 0) (not_mem_tree_core hi (by decide)))
      (hH (i, 1) (not_mem_tree_core hi (by decide)))
  have hWQ : ∀ j : Fin 5, j.val < 3 → W j = U j := by
    intro j hj
    exact eq_of_bar_pair (x := q j) (y := p 0) (z := p 1) (hnc1 0 1 j (by decide))
      (hW0 j) (hW1 j)
      (by rw [bar_comm]; exact hH (0, j) (not_mem_tree_core (i := 0) (by decide) hj))
      (by rw [bar_comm]; exact hH (1, j) (not_mem_tree_core (i := 1) (by decide) hj))
  -- affine parameters on both lines
  have hparp : ∀ i : Fin 6, ∃ t : F, pos (p i) = (1 - t) • pos (p 0) + t • pos (p 1) :=
    fun i => pos_affine_of_line hp01 (hp i)
  have hparq : ∀ j : Fin 5, ∃ s : F, pos (q j) = (1 - s) • pos (q 0) + s • pos (q 1) :=
    fun j => pos_affine_of_line hq01 (hq j)
  -- the double-sum computation
  have key : ∀ (i : Fin 6) (j : Fin 5) (t s : F),
      pos (p i) = (1 - t) • pos (p 0) + t • pos (p 1) →
      pos (q j) = (1 - s) • pos (q 0) + s • pos (q 1) →
      bar (p i) (q j) (V i) (W j) = 0 := by
    intro i j t s hpt hqs
    set Qv : Fin 3 → F := (1 - s) • vlift (q 0) (U 0) + s • vlift (q 1) (U 1) with hQv
    set Pv : Fin 3 → F := (1 - t) • vlift (p 0) (H 0) + t • vlift (p 1) (H 1) with hPv
    -- `pos (q j) ⬝ z = - pos (p i) ⬝ Qv`
    have k1 : pos (q j) ⬝ᵥ vlift (p i) (V i) = -(pos (p i) ⬝ᵥ Qv) := by
      have e0 := dot_pos_eq_of_bar (hV0 i)
      have e1 := dot_pos_eq_of_bar (hV1 i)
      calc pos (q j) ⬝ᵥ vlift (p i) (V i)
          = ((1 - s) • pos (q 0) + s • pos (q 1)) ⬝ᵥ vlift (p i) (V i) := by rw [hqs]
        _ = (1 - s) * (pos (q 0) ⬝ᵥ vlift (p i) (V i))
              + s * (pos (q 1) ⬝ᵥ vlift (p i) (V i)) := by
            simp [smul_eq_mul]
        _ = (1 - s) * (-(pos (p i) ⬝ᵥ vlift (q 0) (U 0)))
              + s * (-(pos (p i) ⬝ᵥ vlift (q 1) (U 1))) := by rw [e0, e1]
        _ = -(pos (p i) ⬝ᵥ Qv) := by
            simp only [hQv, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    -- `pos (p i) ⬝ ζ = - pos (q j) ⬝ Pv`
    have k2 : pos (p i) ⬝ᵥ vlift (q j) (W j) = -(pos (q j) ⬝ᵥ Pv) := by
      have e0 := dot_pos_eq_of_bar (hW0 j)
      have e1 := dot_pos_eq_of_bar (hW1 j)
      calc pos (p i) ⬝ᵥ vlift (q j) (W j)
          = ((1 - t) • pos (p 0) + t • pos (p 1)) ⬝ᵥ vlift (q j) (W j) := by rw [hpt]
        _ = (1 - t) * (pos (p 0) ⬝ᵥ vlift (q j) (W j))
              + t * (pos (p 1) ⬝ᵥ vlift (q j) (W j)) := by
            simp [smul_eq_mul]
        _ = (1 - t) * (-(pos (q j) ⬝ᵥ vlift (p 0) (H 0)))
              + t * (-(pos (q j) ⬝ᵥ vlift (p 1) (H 1))) := by rw [e0, e1]
        _ = -(pos (q j) ⬝ᵥ Pv) := by
            simp only [hPv, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    -- the two interpolations agree
    have k3 : pos (p i) ⬝ᵥ Qv = -(pos (q j) ⬝ᵥ Pv) := by
      have h0 : pos (p 0) ⬝ᵥ Qv = -(pos (q j) ⬝ᵥ vlift (p 0) (H 0)) := by
        have f0 : pos (q 0) ⬝ᵥ vlift (p 0) (H 0) = -(pos (p 0) ⬝ᵥ vlift (q 0) (U 0)) :=
          dot_pos_eq_of_bar (hH (0, 0) (by decide))
        have f1 : pos (q 1) ⬝ᵥ vlift (p 0) (H 0) = -(pos (p 0) ⬝ᵥ vlift (q 1) (U 1)) :=
          dot_pos_eq_of_bar (hH (0, 1) (by decide))
        calc pos (p 0) ⬝ᵥ Qv
            = (1 - s) * (pos (p 0) ⬝ᵥ vlift (q 0) (U 0))
                + s * (pos (p 0) ⬝ᵥ vlift (q 1) (U 1)) := by
              simp only [hQv, dotProduct_add, dotProduct_smul, smul_eq_mul]
          _ = (1 - s) * (-(pos (q 0) ⬝ᵥ vlift (p 0) (H 0)))
                + s * (-(pos (q 1) ⬝ᵥ vlift (p 0) (H 0))) := by
              linear_combination (1 - s) * f0 + s * f1
          _ = -(pos (q j) ⬝ᵥ vlift (p 0) (H 0)) := by
              rw [hqs]
              simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      have h1 : pos (p 1) ⬝ᵥ Qv = -(pos (q j) ⬝ᵥ vlift (p 1) (H 1)) := by
        have f0 : pos (q 0) ⬝ᵥ vlift (p 1) (H 1) = -(pos (p 1) ⬝ᵥ vlift (q 0) (U 0)) :=
          dot_pos_eq_of_bar (hH (1, 0) (by decide))
        have f1 : pos (q 1) ⬝ᵥ vlift (p 1) (H 1) = -(pos (p 1) ⬝ᵥ vlift (q 1) (U 1)) :=
          dot_pos_eq_of_bar (hH (1, 1) (by decide))
        calc pos (p 1) ⬝ᵥ Qv
            = (1 - s) * (pos (p 1) ⬝ᵥ vlift (q 0) (U 0))
                + s * (pos (p 1) ⬝ᵥ vlift (q 1) (U 1)) := by
              simp only [hQv, dotProduct_add, dotProduct_smul, smul_eq_mul]
          _ = (1 - s) * (-(pos (q 0) ⬝ᵥ vlift (p 1) (H 1)))
                + s * (-(pos (q 1) ⬝ᵥ vlift (p 1) (H 1))) := by
              linear_combination (1 - s) * f0 + s * f1
          _ = -(pos (q j) ⬝ᵥ vlift (p 1) (H 1)) := by
              rw [hqs]
              simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      calc pos (p i) ⬝ᵥ Qv
          = ((1 - t) • pos (p 0) + t • pos (p 1)) ⬝ᵥ Qv := by rw [hpt]
        _ = (1 - t) * (pos (p 0) ⬝ᵥ Qv) + t * (pos (p 1) ⬝ᵥ Qv) := by
            simp [smul_eq_mul]
        _ = (1 - t) * (-(pos (q j) ⬝ᵥ vlift (p 0) (H 0)))
              + t * (-(pos (q j) ⬝ᵥ vlift (p 1) (H 1))) := by rw [h0, h1]
        _ = -(pos (q j) ⬝ᵥ Pv) := by
            simp only [hPv, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    rw [bar_eq_dot]
    linear_combination -k1 - k2 + k3
  -- the new motion satisfies every bar equation
  obtain ⟨h1, h2⟩ := attach_agree p q V W H U
    (fun e _ => by
      obtain ⟨t, ht⟩ := hparp e.1
      obtain ⟨s, hs⟩ := hparq e.2
      exact key e.1 e.2 t s ht hs) hH hVP hWQ
    (hnc1 0 1 4 (by decide)) (hnc1 2 3 3 (by decide))
    (hnc2 0 1 5 (by decide)) (hnc2 2 3 4 (by decide))
  intro i j
  rw [← h1 i, ← h2 j]
  obtain ⟨t, ht⟩ := hparp i
  obtain ⟨s, hs⟩ := hparq j
  exact key i j t s ht hs

end TwoLines

/-! ## One collinear side, one spanning side

If `q` spans an affine plane (`area (q 0) (q 1) (q 2) ≠ 0`) while `p` sits on a line,
the right triple `q̂₀, q̂₁, q̂₂` is a basis of `F³`, so the extension matrix `M` of
`exists_matrix_of_right_basis` is available; the left velocities are `M *ᵥ p̂ᵢ`, whose
lifts are affine along the `p`-line.  The self products on the `p`-line are globalised
by `interp_self_eq_zero` (they hold on the core `p 0, p 1, p 2`, whose parameters are
`0`, `1` and a third value).  The right velocities are then solved against the two base
points `p 0`, `p 1`, which is legitimate by `hnc1`; uniqueness recovers the original
`U` on the core, and the bar equations at the base points propagate along the line. -/

section LineLeft

open Matrix

variable (p : Fin 6 → F × F) (q : Fin 5 → F × F)

/-- A matrix acts on affine combinations of lifted points. -/
lemma mulVec_affine (M : Matrix (Fin 3) (Fin 3) F) (s : F) (u v : Fin 3 → F) :
    M *ᵥ ((1 - s) • u + s • v) = (1 - s) • (M *ᵥ u) + s • (M *ᵥ v) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- **One line and one spanning triple** (`OnLine p`, `area (q 0) (q 1) (q 2) ≠ 0`). -/
theorem eqOnComplement_of_line_left
    (hp : OnLine p) (hbq : area (q 0) (q 1) (q 2) ≠ 0)
    (hnc1 : ∀ (i i' : Fin 6) (j : Fin 5), i ≠ i' → area (p i) (p i') (q j) ≠ 0)
    (hnc2 : ∀ (j j' : Fin 5) (i : Fin 6), j ≠ j' → area (q j) (q j') (p i) ≠ 0)
    (hinjp : Function.Injective fun i => (p i).1) :
    eqOnComplement p q := by
  classical
  have hp01 : (p 0).1 ≠ (p 1).1 := fun hc => absurd (hinjp hc) (by decide)
  have hba : (p 1).1 - (p 0).1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp01)
  intro H U hH
  -- the extension matrix from the spanning right triple
  obtain ⟨M, -, hrest⟩ := exists_matrix_of_right_basis (![q 0, q 1, q 2] : Fin 3 → F × F)
    (![U 0, U 1, U 2] : Fin 3 → F × F) (by simpa using hbq)
  -- the core data
  have hcore : ∀ i : Fin 6, i.val < 4 → M *ᵥ pos (p i) = vlift (p i) (H i) ∧
      pos (p i) ⬝ᵥ (M *ᵥ pos (p i)) = 0 := by
    intro i hi
    refine hrest (p i) (H i) (fun l => ?_)
    fin_cases l
    · exact hH (i, 0) (not_mem_tree_core hi (by decide))
    · exact hH (i, 1) (not_mem_tree_core hi (by decide))
    · exact hH (i, 2) (not_mem_tree_core hi (by decide))
  -- the affine parameters on the `p` line
  have hparp : ∀ i : Fin 6, pos (p i) = (1 - lineCoord (p 0) (p 1) (p i)) • pos (p 0)
      + lineCoord (p 0) (p 1) (p i) • pos (p 1) := fun i => pos_lineCoord hp01 (hp i)
  have ht2 : lineCoord (p 0) (p 1) (p 2) ≠ 0 :=
    lineCoord_ne_zero hba (fun hc => absurd (hinjp hc) (by decide))
  have ht2' : lineCoord (p 0) (p 1) (p 2) ≠ 1 :=
    lineCoord_ne_one hba (fun hc => absurd (hinjp hc) (by decide))
  -- the self products hold along the whole `p` line
  have hqp : ∀ i : Fin 6, pos (p i) ⬝ᵥ (M *ᵥ pos (p i)) = 0 := by
    have h := interp_self_eq_zero (a := p 0) (b := p 1) (u₀ := M *ᵥ pos (p 0))
      (u₁ := M *ᵥ pos (p 1)) (t₂ := lineCoord (p 0) (p 1) (p 2)) ht2 ht2'
      (hcore 0 (by decide)).2 (hcore 1 (by decide)).2 ?_
    · intro i
      rw [hparp i, mulVec_affine]
      exact h _
    · rw [← mulVec_affine, ← hparp 2]
      exact (hcore 2 (by decide)).2
  -- the left velocities
  have hVlift : ∀ i : Fin 6,
      vlift (p i) (velOf (M *ᵥ pos (p i))) = M *ᵥ pos (p i) := fun i => vlift_velOf (hqp i)
  -- the right velocities, solved against the two base points
  choose W hW0 hW1 using fun j : Fin 5 =>
    exists_vel_of_bar_pair (x := q j) (y := p 0) (z := p 1)
      (w := velOf (M *ᵥ pos (p 0))) (w' := velOf (M *ᵥ pos (p 1)))
      (hnc1 0 1 j (by decide))
  -- every bar equation holds: affine in the left index along the `p` line
  have hbar : ∀ (i : Fin 6) (j : Fin 5),
      bar (p i) (q j) (velOf (M *ᵥ pos (p i))) (W j) = 0 := by
    intro i j
    have h0 : bar (p 0) (q j) (velOf (M *ᵥ pos (p 0))) (W j) = 0 := by
      rw [bar_comm]; exact hW0 j
    have h1 : bar (p 1) (q j) (velOf (M *ᵥ pos (p 1))) (W j) = 0 := by
      rw [bar_comm]; exact hW1 j
    have e0 := dot_pos_eq_of_bar h0
    have e1 := dot_pos_eq_of_bar h1
    have hv : vlift (p i) (velOf (M *ᵥ pos (p i)))
        = (1 - lineCoord (p 0) (p 1) (p i)) • vlift (p 0) (velOf (M *ᵥ pos (p 0)))
          + lineCoord (p 0) (p 1) (p i) • vlift (p 1) (velOf (M *ᵥ pos (p 1))) := by
      rw [hVlift i, hVlift 0, hVlift 1, ← mulVec_affine, hparp i]
    rw [bar_eq_dot, hv, hparp i]
    simp only [dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination -((1 - lineCoord (p 0) (p 1) (p i)) * e0
      + lineCoord (p 0) (p 1) (p i) * e1)
  -- agreement with the original motion on the core
  have hVP : ∀ i : Fin 6, i.val < 4 → velOf (M *ᵥ pos (p i)) = H i := by
    intro i hi
    exact vlift_inj (x := p i) (by rw [hVlift i, (hcore i hi).1])
  have hWQ : ∀ j : Fin 5, j.val < 3 → W j = U j := by
    intro j hj
    refine eq_of_bar_pair (x := q j) (y := p 0) (z := p 1) (hnc1 0 1 j (by decide))
      (hW0 j) (hW1 j) ?_ ?_
    · rw [hVP 0 (by decide)]
      exact (bar_comm (q j) (p 0) (U j) (H 0)).trans
        (hH (0, j) (not_mem_tree_core (i := 0) (by decide) hj))
    · rw [hVP 1 (by decide)]
      exact (bar_comm (q j) (p 1) (U j) (H 1)).trans
        (hH (1, j) (not_mem_tree_core (i := 1) (by decide) hj))
  obtain ⟨h1, h2⟩ := attach_agree p q (fun i => velOf (M *ᵥ pos (p i))) W H U
    (fun e _ => hbar e.1 e.2) hH hVP hWQ
    (hnc1 0 1 4 (by decide)) (hnc1 2 3 3 (by decide))
    (hnc2 0 1 5 (by decide)) (hnc2 2 3 4 (by decide))
  intro i j
  rw [← h1 i, ← h2 j]
  exact hbar i j

end LineLeft

/-! ## One spanning side, one collinear side

The mirror image of the previous case: `area (p 0) (p 1) (p 2) ≠ 0` while `q` sits on a
line.  The extension matrix now comes from the *left* basis `p̂₀, p̂₁, p̂₂` with the
velocities `H 0, H 1, H 2`; the right lifts `M *ᵥ pos (q j) = vlift (q j) (U j)` hold on
the core and are globalised along the `q`-line by `interp_self_eq_zero`.  The left
velocities are then solved at `p i` against the two anchors `q 0`, `q 1`. -/

section LineRight

open Matrix

variable (p : Fin 6 → F × F) (q : Fin 5 → F × F)

/-- **One spanning triple and one line** (`area (p 0) (p 1) (p 2) ≠ 0`, `OnLine q`). -/
theorem eqOnComplement_of_line_right
    (hq : OnLine q) (hbp : area (p 0) (p 1) (p 2) ≠ 0)
    (hnc1 : ∀ (i i' : Fin 6) (j : Fin 5), i ≠ i' → area (p i) (p i') (q j) ≠ 0)
    (hnc2 : ∀ (j j' : Fin 5) (i : Fin 6), j ≠ j' → area (q j) (q j') (p i) ≠ 0)
    (hinjq : Function.Injective fun j => (q j).1) :
    eqOnComplement p q := by
  classical
  have hq01 : (q 0).1 ≠ (q 1).1 := fun hc => absurd (hinjq hc) (by decide)
  have hbaq : (q 1).1 - (q 0).1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hq01)
  intro H U hH
  -- the extension matrix determined by the spanning left triple
  obtain ⟨M, -, hrest⟩ := exists_matrix_of_right_basis (![p 0, p 1, p 2] : Fin 3 → F × F)
    (![H 0, H 1, H 2] : Fin 3 → F × F) (by simpa using hbp)
  -- the right lifts hold on the core
  have hcore : ∀ j : Fin 5, j.val < 3 →
      M *ᵥ pos (q j) = vlift (q j) (U j) ∧ pos (q j) ⬝ᵥ (M *ᵥ pos (q j)) = 0 := by
    intro j hj
    refine hrest (q j) (U j) (fun l => ?_)
    fin_cases l
    · rw [bar_comm]; exact hH (0, j) (not_mem_tree_core (i := 0) (by decide) hj)
    · rw [bar_comm]; exact hH (1, j) (not_mem_tree_core (i := 1) (by decide) hj)
    · rw [bar_comm]; exact hH (2, j) (not_mem_tree_core (i := 2) (by decide) hj)
  -- the affine parameters on the `q` line
  have hparq : ∀ j : Fin 5, pos (q j) = (1 - lineCoord (q 0) (q 1) (q j)) • pos (q 0)
      + lineCoord (q 0) (q 1) (q j) • pos (q 1) := fun j => pos_lineCoord hq01 (hq j)
  have ht : lineCoord (q 0) (q 1) (q 2) ≠ 0 :=
    lineCoord_ne_zero hbaq (fun hc => absurd (hinjq hc) (by decide))
  have ht' : lineCoord (q 0) (q 1) (q 2) ≠ 1 :=
    lineCoord_ne_one hbaq (fun hc => absurd (hinjq hc) (by decide))
  -- the self products hold along the whole `q` line
  have hqq : ∀ j : Fin 5, pos (q j) ⬝ᵥ (M *ᵥ pos (q j)) = 0 := by
    have h := interp_self_eq_zero (a := q 0) (b := q 1) (u₀ := M *ᵥ pos (q 0))
      (u₁ := M *ᵥ pos (q 1)) (t₂ := lineCoord (q 0) (q 1) (q 2)) ht ht'
      (hcore 0 (by decide)).2 (hcore 1 (by decide)).2 ?_
    · intro j
      rw [hparq j, mulVec_affine]
      exact h _
    · rw [← mulVec_affine, ← hparq 2]
      exact (hcore 2 (by decide)).2
  -- the right velocities
  have hWU : ∀ j : Fin 5, j.val < 3 → velOf (M *ᵥ pos (q j)) = U j := by
    intro j hj
    refine vlift_inj (x := q j) ?_
    rw [vlift_velOf (hqq j), (hcore j hj).1]
  -- the left velocities, solved against the two anchors `q 0`, `q 1`
  choose V hV0 hV1 using fun i : Fin 6 =>
    exists_vel_of_bar_pair (x := p i) (y := q 0) (z := q 1)
      (w := velOf (M *ᵥ pos (q 0))) (w' := velOf (M *ᵥ pos (q 1)))
      (hnc2 0 1 i (by decide))
  -- every bar equation holds: affine in the right index along the `q` line
  have hbar : ∀ (i : Fin 6) (j : Fin 5),
      bar (p i) (q j) (V i) (velOf (M *ᵥ pos (q j))) = 0 := by
    intro i j
    have e0 := dot_pos_eq_of_bar (hV0 i)
    have e1 := dot_pos_eq_of_bar (hV1 i)
    have hw : vlift (q j) (velOf (M *ᵥ pos (q j)))
        = (1 - lineCoord (q 0) (q 1) (q j)) • vlift (q 0) (velOf (M *ᵥ pos (q 0)))
          + lineCoord (q 0) (q 1) (q j) • vlift (q 1) (velOf (M *ᵥ pos (q 1))) := by
      rw [vlift_velOf (hqq j), vlift_velOf (hqq 0), vlift_velOf (hqq 1), ← mulVec_affine,
        hparq j]
    rw [bar_eq_dot, hw, hparq j]
    simp only [dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination -((1 - lineCoord (q 0) (q 1) (q j)) * e0
      + lineCoord (q 0) (q 1) (q j) * e1)
  -- agreement with the original motion on the core left vertices
  have hVP : ∀ i : Fin 6, i.val < 4 → V i = H i := by
    intro i hi
    refine eq_of_bar_pair (x := p i) (y := q 0) (z := q 1) (hnc2 0 1 i (by decide))
      (hV0 i) (hV1 i) ?_ ?_
    · rw [hWU 0 (by decide)]
      exact hH (i, 0) (not_mem_tree_core hi (by decide))
    · rw [hWU 1 (by decide)]
      exact hH (i, 1) (not_mem_tree_core hi (by decide))
  obtain ⟨h1, h2⟩ := attach_agree p q V (fun j => velOf (M *ᵥ pos (q j))) H U
    (fun e _ => hbar e.1 e.2) hH hVP hWU
    (hnc1 0 1 4 (by decide)) (hnc1 2 3 3 (by decide))
    (hnc2 0 1 5 (by decide)) (hnc2 2 3 4 (by decide))
  intro i j
  rw [← h1 i, ← h2 j]
  exact hbar i j

end LineRight

/-! ## Assembly of the target theorem

`CoreData` splits into five disjuncts.  Two of them are discharged here in full: the
common-line case (`eqOnComplement_of_coreData_onLine`) and the full-affine-span case
(`eqOnComplement_of_span_of_quadClosure`).  The three remaining disjuncts are the
degenerate ones in which one side is collinear while the two sides are *not* on a
common line; they enter the statement below as explicit hypotheses, so that the
target theorem `eqOnComplement_of_coreData` follows as soon as those three cases
are supplied. -/

section Assemble

variable (p : Fin 6 → F × F) (q : Fin 5 → F × F)

/-- **The target theorem modulo the three degenerate `OnLine` cases.** -/
theorem eqOnComplement_of_coreData_of_degenerate (h : CoreData p q)
    (h_collinear : OnLine p → OnLine q → eqOnComplement p q)
    (h_left : OnLine p → area (q 0) (q 1) (q 2) ≠ 0 → eqOnComplement p q)
    (h_right : area (p 0) (p 1) (p 2) ≠ 0 → OnLine q → eqOnComplement p q) :
    eqOnComplement p q := by
  have hcopy := h
  obtain ⟨-, -, -, hcases⟩ := h
  rcases hcases with hline | ⟨hnc1, hnc2, hl | hb | hc | hd⟩
  · exact eqOnComplement_of_coreData_onLine p q hcopy hline
  · exact h_collinear hl.1 hl.2
  · exact h_left hb.1 hb.2
  · exact h_right hc.1 hc.2
  · exact eqOnComplement_of_span_of_quadClosure p q hd.2.1 hd.2.2 hnc1 hnc2

end Assemble

/-! ## The target theorem

`CoreData` splits into five disjuncts, and all five are now discharged: the common-line
case (`eqOnComplement_of_coreData_onLine`), the two-distinct-lines case
(`eqOnComplement_of_twoLines`), the two mixed cases `OnLine p` + spanning `q`
(`eqOnComplement_of_line_left`) and spanning `p` + `OnLine q`
(`eqOnComplement_of_line_right`), and the full-span case
(`eqOnComplement_of_span_of_quadClosure`, via `QuadClosure`). -/

section Target

variable (p : Fin 6 → F × F) (q : Fin 5 → F × F)

/-- **Every motion of the ten-core grid extends to the whole grid.** -/
theorem eqOnComplement_of_coreData (h : CoreData p q) : eqOnComplement p q := by
  have hcopy := h
  obtain ⟨hinjp, hinjq, -, hcases⟩ := h
  rcases hcases with hline | ⟨hnc1, hnc2, hl | hb | hc | hd⟩
  · exact eqOnComplement_of_coreData_onLine p q hcopy hline
  · exact eqOnComplement_of_twoLines p q hl.1 hl.2 hnc1 hnc2 hinjp hinjq
  · exact eqOnComplement_of_line_left p q hb.1 hb.2 hnc1 hnc2 hinjp
  · exact eqOnComplement_of_line_right p q hc.2 hc.1 hnc1 hnc2 hinjq
  · exact eqOnComplement_of_span_of_quadClosure p q hd.2.1 hd.2.2 hnc1 hnc2

end Target

end GridRefinement.JointThirty


