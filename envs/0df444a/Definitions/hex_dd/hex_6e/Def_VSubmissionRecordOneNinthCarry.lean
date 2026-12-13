-- Prove2me | Definitions.hex_dd.hex_6e.Def_VSubmissionRecordOneNinthCarry
-- name    : VSubmissionRecordOneNinthCarry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:49:26.28433+00:00
-- url     : https://prove2.me/theorems/dd6e292a-675e-58d5-aa77-55994e266c9c
-- title:
--   Van der Waerden module Submission.Record.OneNinthCarry
-- statement:
--   Module `Submission.Record.OneNinthCarry` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_11.hex_6c.Def_VSubmissionRecordProgressionCarry
import Definitions.hex_90.hex_9a.Def_VSubmissionRecordOneNinthHeavyReturn
import Definitions.hex_46.hex_43.Def_VSubmissionRecordCoordinatePivot
import Definitions.hex_f4.hex_68.Def_VSubmissionRecordFlipCover
import Definitions.hex_17.hex_70.Def_VSubmissionRecordAffineFloorCounting
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

/-- If two natural return gaps give integral multiples of the same real
quantity, their gcd does as well. This is the Bézout step needed to pass from
return-gap collinearity to the primitive return displacement. -/
theorem nat_gcd_mul_isInt_of_mul_isInt {x : ℝ} {m n : ℕ}
    (hm : ∃ u : ℤ, (m : ℝ) * x = u)
    (hn : ∃ v : ℤ, (n : ℝ) * x = v) :
    ∃ w : ℤ, (Nat.gcd m n : ℝ) * x = w := by
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hn
  refine ⟨Nat.gcdA m n * u + Nat.gcdB m n * v, ?_⟩
  have hbez : (Nat.gcd m n : ℝ) =
      (m : ℝ) * (Nat.gcdA m n : ℝ) + (n : ℝ) * (Nat.gcdB m n : ℝ) := by
    exact_mod_cast (Nat.gcd_eq_gcd_ab m n)
  calc
    (Nat.gcd m n : ℝ) * x =
        ((m : ℝ) * (Nat.gcdA m n : ℝ) +
          (n : ℝ) * (Nat.gcdB m n : ℝ)) * x := by rw [hbez]
    _ = (Nat.gcdA m n : ℝ) * ((m : ℝ) * x) +
        (Nat.gcdB m n : ℝ) * ((n : ℝ) * x) := by ring
    _ = (Nat.gcdA m n : ℝ) * (u : ℝ) +
        (Nat.gcdB m n : ℝ) * (v : ℝ) := by rw [hu, hv]
    _ = (Nat.gcdA m n * u + Nat.gcdB m n * v : ℤ) := by push_cast; ring

/-- If every member of a finite family of natural return gaps gives an
integer multiple of the same real quantity, then their finite gcd does too.
This lets the global box-return gcd control one shared lattice displacement,
without reducing the family to a pair of gaps. -/
theorem finset_gcd_mul_isInt_of_mul_isInt {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (gap : ι → ℕ) (x : ℝ)
    (hS : ∀ i ∈ S, ∃ z : ℤ, (gap i : ℝ) * x = z) :
    ∃ z : ℤ, ((S.gcd gap : ℕ) : ℝ) * x = z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      simp
  | @insert i S hi ih =>
      have hi' := hS i (Finset.mem_insert_self i S)
      have hS' : ∀ j ∈ S, ∃ z : ℤ, (gap j : ℝ) * x = z := by
        intro j hj
        exact hS j (Finset.mem_insert_of_mem hj)
      have htail := ih hS'
      obtain ⟨z₁, hz₁⟩ := hi'
      obtain ⟨z₂, hz₂⟩ := htail
      have hpair := nat_gcd_mul_isInt_of_mul_isInt (m := gap i) (n := S.gcd gap)
        ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
      simpa [Finset.gcd_insert, hi, gcd_eq_nat_gcd] using hpair

/-- A convex combination of two centered representatives in one adaptive
mesh cell remains in that same half-open cell. This is the convexity step
needed to turn primitive lattice returns into actual box returns. -/
theorem AdaptiveMesh.meshLabel_eq_of_convex_combination (mesh : AdaptiveMesh)
    {x y z t : ℝ} (hxy : mesh.meshLabel x = mesh.meshLabel y)
    (hxL : -(1 / 2 : ℝ) ≤ x) (hxU : x < 1 / 2)
    (hyL : -(1 / 2 : ℝ) ≤ y) (hyU : y < 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : z = (1 - t) * x + t * y) :
    mesh.meshLabel z = mesh.meshLabel x := by
  let label := mesh.meshLabel x
  have hx := (mesh.meshLabel_eq_iff x label).mp rfl
  have hy := (mesh.meshLabel_eq_iff y label).mp (by simpa [label] using hxy.symm)
  have hx' : mesh.left label ≤ x ∧ x < mesh.right label := by
    change mesh.left label ≤ centered x ∧ centered x < mesh.right label at hx
    rw [centered_eq_of_mem hxL hxU] at hx
    exact hx
  have hy' : mesh.left label ≤ y ∧ y < mesh.right label := by
    change mesh.left label ≤ centered y ∧ centered y < mesh.right label at hy
    rw [centered_eq_of_mem hyL hyU] at hy
    exact hy
  have hcoeff : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hL : mesh.left label ≤ z := by
    rw [hz]
    have h₁ := mul_nonneg hcoeff (sub_nonneg.mpr hx'.1)
    have h₂ := mul_nonneg ht0 (sub_nonneg.mpr hy'.1)
    nlinarith [h₁, h₂]
  have hU : z < mesh.right label := by
    by_cases htzero : t = 0
    · subst t
      simpa [hz] using hx'.2
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
      rw [hz]
      have h₁ := mul_nonneg hcoeff (le_of_lt (sub_pos.mpr hx'.2))
      have h₂ := mul_pos htpos (sub_pos.mpr hy'.2)
      nlinarith [h₁, h₂]
  have hzL : -(1 / 2 : ℝ) ≤ z := by
    rw [hz]
    have h₁ := mul_nonneg hcoeff (by linarith : 0 ≤ x + 1 / 2)
    have h₂ := mul_nonneg ht0 (by linarith : 0 ≤ y + 1 / 2)
    nlinarith [h₁, h₂]
  have hzU : z < 1 / 2 := by
    by_cases htzero : t = 0
    · subst t
      simpa [hz] using hxU
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
      rw [hz]
      have h₁ := mul_nonneg hcoeff (by linarith : 0 ≤ 1 / 2 - x)
      have h₂ := mul_pos htpos (by linarith : 0 < 1 / 2 - y)
      nlinarith [h₁, h₂]
  apply (mesh.meshLabel_eq_iff z label).mpr
  constructor
  · rw [centered_eq_of_mem hzL hzU]
    exact hL
  · rw [centered_eq_of_mem hzL hzU]
    exact hU

/-- Splitting a progression index into an initial segment and a later
increment agrees with the cyclic additive-progression representation. -/
theorem cyclic_progression_index_add {q D : ℕ} (a d : CyclicGroup q D)
    (i h : ℕ) :
    a + (↑(i + h) : CyclicGroup q D) * d =
      (a + (↑i : CyclicGroup q D) * d) + h • d := by
  simp only [Nat.cast_add, add_mul, nsmul_eq_mul]
  abel

/-- Distinct centered representatives cannot differ by a nonzero integer. -/
theorem eq_of_centered_range_of_int_difference {x y : ℝ} {z : ℤ}
    (hxL : -(1 / 2 : ℝ) ≤ x) (hxU : x < 1 / 2)
    (hyL : -(1 / 2 : ℝ) ≤ y) (hyU : y < 1 / 2)
    (hxy : x - y = z) : x = y := by
  have heq : x = y + z := by linarith
  have hc : centered x = centered y := by
    rw [heq, centered_add_int]
  rw [centered_eq_of_mem hxL hxU, centered_eq_of_mem hyL hyU] at hc
  exact hc

/-- Integer lattice alignment at a positive step `h` gives a decomposition
of the slope discrepancy into an integral translate and a residue fraction.
The bounded-residue refinement is handled separately when choosing the
canonical representative. -/
theorem real_slope_discrepancy_int_decomposition {h : ℕ} (hh : 0 < h)
    {x y : ℝ} {z : ℤ} (hz : (h : ℝ) * (x - y) = z) :
    ∃ r : ℤ, ∃ n : ℤ, 0 ≤ r ∧ r < (h : ℤ) ∧
      x = y + ((r : ℝ) / (h : ℝ) + n) := by
  let r := z % (h : ℤ)
  let n := z / (h : ℤ)
  have hdiv : r + (h : ℤ) * n = z := by
    dsimp [r, n]
    exact Int.emod_add_mul_ediv z (h : ℤ)
  have hreal : (r : ℝ) + (h : ℝ) * (n : ℝ) = (z : ℝ) := by
    exact_mod_cast hdiv
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hh))
  have hrlt : r < (h : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hh)
  refine ⟨r, n, hr0, hrlt, ?_⟩
  have hnonzero : (h : ℝ) ≠ 0 := by positivity
  have heq : (h : ℝ) * (x - y) = (r : ℝ) + (h : ℝ) * (n : ℝ) := by
    rw [hz]
    exact hreal.symm
  have hfrac : (r : ℝ) / (h : ℝ) + (n : ℝ) = x - y := by
    apply (mul_left_cancel₀ hnonzero)
    field_simp [hnonzero]
    nlinarith [heq]
  calc
    x = y + (x - y) := by ring
    _ = y + ((r : ℝ) / (h : ℝ) + (n : ℝ)) := by rw [hfrac]

/-- Coordinatewise form of the positive-step lattice decomposition, with one
bounded residue vector and one integer translate vector. -/
theorem real_vector_slope_discrepancy_int_decomposition {h D : ℕ}
    (hh : 0 < h) (x y : Fin D → ℝ)
    (hz : ∀ c, ∃ z : ℤ, (h : ℝ) * (x c - y c) = z) :
    ∃ r n : Fin D → ℤ, ∀ c, 0 ≤ r c ∧ r c < (h : ℤ) ∧
      x c = y c + ((r c : ℝ) / (h : ℝ) + (n c : ℝ)) := by
  classical
  choose z hz' using hz
  choose r n hr using fun c => real_slope_discrepancy_int_decomposition hh (hz' c)
  exact ⟨r, n, hr⟩

/-- An affine lift on a return set turns every return gap into an integral
multiple of the discrepancy between its affine slope and the progression
slope. -/
theorem affine_return_gap_discrepancy_isInt {S : Set ℕ}
    (f : ℕ → ℝ) (origin A B step : ℝ)
    (hcongr : ∀ n, ∃ z : ℤ, f n - origin - (n : ℝ) * step = z)
    (haffine : ∀ n ∈ S, f n = A + (n : ℝ) * B)
    {i j : ℕ} (hij : i ≤ j) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ z : ℤ, ((j - i : ℕ) : ℝ) * (B - step) = z := by
  obtain ⟨zi, hzi⟩ := hcongr i
  obtain ⟨zj, hzj⟩ := hcongr j
  refine ⟨zj - zi, ?_⟩
  have hdiff : f j - f i - ((j : ℝ) - (i : ℝ)) * step = (zj - zi : ℤ) := by
    calc
      _ = (f j - origin - (j : ℝ) * step) -
          (f i - origin - (i : ℝ) * step) := by ring
      _ = _ := by rw [hzj, hzi]; push_cast; ring
  have hline : ((j : ℝ) - (i : ℝ)) * (B - step) = (zj - zi : ℤ) := by
    calc
      _ = f j - f i - ((j : ℝ) - (i : ℝ)) * step := by
        rw [haffine j hj, haffine i hi]
        ring
      _ = _ := hdiff
  rw [Nat.cast_sub hij]
  exact hline

/-- Every common second-box fiber on the original progression has one affine
representative lift. This exposes the common-box geometry for the complete
progression fiber, rather than only for a chosen heavy-return subprogression. -/
theorem secondBox_fiber_affine (mesh : AdaptiveMesh) {q D dilation k : ℕ}
    (hq : 0 < q) (a d : CyclicGroup q D) (box : Fin D → mesh.Label)
    (hsmall : 2 * (k : ℝ) * mesh.H < 1) :
    ∃ A B : Fin D → ℝ, ∀ j ∈
      (Finset.range k).filter (fun j : ℕ =>
        secondBox mesh q D dilation (a + (j : CyclicGroup q D) * d) = box),
      ∀ i, yRep q D dilation (a + (j : CyclicGroup q D) * d) i =
        A i + (j : ℝ) * B i := by
  classical
  let J := (Finset.range k).filter (fun j : ℕ =>
    secondBox mesh q D dilation (a + (j : CyclicGroup q D) * d) = box)
  let z : ℕ → Fin D → ℝ := fun j =>
    yRep q D dilation (a + (j : CyclicGroup q D) * d)
  have hJ : ∀ j ∈ J, j < k := fun j hj =>
    Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hbox : ∀ i ∈ J, ∀ j ∈ J, ∀ c,
      |z j c - z i c| ≤ 2 * mesh.H := by
    intro i hi j hj c
    have hi' : secondBox mesh q D dilation (a + (i : CyclicGroup q D) * d) = box :=
      (Finset.mem_filter.mp hi).2
    have hj' : secondBox mesh q D dilation (a + (j : CyclicGroup q D) * d) = box :=
      (Finset.mem_filter.mp hj).2
    exact secondBox_same_distance mesh q D dilation (hj'.trans hi'.symm) c
  have hint : ∀ i ∈ J, ∀ j ∈ J, ∀ l ∈ J, i < j → j < l → ∀ c,
      ∃ m : ℤ, ((l : ℝ) - j) * (z j c - z i c) -
        ((j : ℝ) - i) * (z l c - z j c) = (m : ℝ) := by
    intro i hi j hj l hl hij hjl c
    apply triple_integral_of_integer_errors
      (A := yRep q D dilation a c) (B := yRep q D dilation d c)
    intro n
    simpa only [z, nsmul_eq_mul] using yRep_ap_congr hq dilation a d n c
  obtain ⟨A, B, hA⟩ := exists_affine_of_small_box_vector J z hJ
    mesh.H_pos.le hsmall hbox hint
  exact ⟨A, B, fun j hj i => hA j hj i⟩

/-- Displacements between any two pairs of positions in one second-box fiber
are proportional to their index gaps. This is the common-return collinearity
needed before taking a gcd of all equal-box gaps. -/
theorem secondBox_fiber_displacements_proportional (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (box : Fin D → mesh.Label) (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < k) (hi₂ : i₂ < k)
    (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (hbox₁ : secondBox mesh q D dilation (a + (i₁ : CyclicGroup q D) * d) = box)
    (hbox₂ : secondBox mesh q D dilation (a + (i₂ : CyclicGroup q D) * d) = box)
    (hbox₃ : secondBox mesh q D dilation (a + (j₁ : CyclicGroup q D) * d) = box)
    (hbox₄ : secondBox mesh q D dilation (a + (j₂ : CyclicGroup q D) * d) = box) :
    ∀ c : Fin D,
      ((j₂ : ℝ) - j₁) *
        (yRep q D dilation (a + (i₂ : CyclicGroup q D) * d) c -
          yRep q D dilation (a + (i₁ : CyclicGroup q D) * d) c) =
      ((i₂ : ℝ) - i₁) *
        (yRep q D dilation (a + (j₂ : CyclicGroup q D) * d) c -
          yRep q D dilation (a + (j₁ : CyclicGroup q D) * d) c) := by
  obtain ⟨A, B, hA⟩ := secondBox_fiber_affine mesh hq a d box hsmall
  have hmem (n : ℕ) (hn : n < k)
      (hbn : secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box) :
      n ∈ (Finset.range k).filter (fun m : ℕ =>
        secondBox mesh q D dilation (a + (m : CyclicGroup q D) * d) = box) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hbn⟩
  intro c
  have hi₁' := hA i₁ (hmem i₁ hi₁ hbox₁) c
  have hi₂' := hA i₂ (hmem i₂ hi₂ hbox₂) c
  have hj₁' := hA j₁ (hmem j₁ hj₁ hbox₃) c
  have hj₂' := hA j₂ (hmem j₂ hj₂ hbox₄) c
  rw [hi₁', hi₂', hj₁', hj₂']
  ring

/-- Return displacements from different second-box fibers are collinear
with their index gaps. Each displacement differs from its index gap times
the progression slope by an integer; the cross-multiple is therefore an
integer, and the uniform small-box bound forces it to vanish. This is the
cross-fiber input needed for a gcd over all equal-box returns. -/
theorem secondBox_crossFiber_return_displacements_proportional
    (mesh : AdaptiveMesh) {q D dilation k : ℕ} (hq : 0 < q)
    (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {i₁ i₂ j₁ j₂ : ℕ} (_hi₁ : i₁ < k) (hi₂ : i₂ < k)
    (_hj₁ : j₁ < k) (hj₂ : j₂ < k) (hgap₁ : i₁ < i₂)
    (hgap₂ : j₁ < j₂)
    (hbox₁ : secondBox mesh q D dilation
      (a + (i₁ : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (i₂ : CyclicGroup q D) * d))
    (hbox₂ : secondBox mesh q D dilation
      (a + (j₁ : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (j₂ : CyclicGroup q D) * d)) :
    ∀ c : Fin D,
      ((j₂ - j₁ : ℕ) : ℝ) *
        (yRep q D dilation (a + (i₂ : CyclicGroup q D) * d) c -
          yRep q D dilation (a + (i₁ : CyclicGroup q D) * d) c) =
      ((i₂ - i₁ : ℕ) : ℝ) *
        (yRep q D dilation (a + (j₂ : CyclicGroup q D) * d) c -
          yRep q D dilation (a + (j₁ : CyclicGroup q D) * d) c) := by
  intro c
  let f : ℕ → ℝ := fun n => yRep q D dilation (a + n • d) c
  obtain ⟨z₁, hz₁⟩ := yRep_ap_congr hq dilation a d i₁ c
  obtain ⟨z₂, hz₂⟩ := yRep_ap_congr hq dilation a d i₂ c
  obtain ⟨z₃, hz₃⟩ := yRep_ap_congr hq dilation a d j₁ c
  obtain ⟨z₄, hz₄⟩ := yRep_ap_congr hq dilation a d j₂ c
  have hinter : ((j₂ - j₁ : ℕ) : ℝ) * (f i₂ - f i₁) -
      ((i₂ - i₁ : ℕ) : ℝ) * (f j₂ - f j₁) =
      (((j₂ - j₁ : ℕ) : ℤ) * (z₂ - z₁) -
        ((i₂ - i₁ : ℕ) : ℤ) * (z₄ - z₃) : ℤ) := by
    have he₁ : f i₁ - yRep q D dilation a c -
        (i₁ : ℝ) * yRep q D dilation d c = z₁ := by
      simpa [f] using hz₁
    have he₂ : f i₂ - yRep q D dilation a c -
        (i₂ : ℝ) * yRep q D dilation d c = z₂ := by
      simpa [f] using hz₂
    have he₃ : f j₁ - yRep q D dilation a c -
        (j₁ : ℝ) * yRep q D dilation d c = z₃ := by
      simpa [f] using hz₃
    have he₄ : f j₂ - yRep q D dilation a c -
        (j₂ : ℝ) * yRep q D dilation d c = z₄ := by
      simpa [f] using hz₄
    have hdiff₁ : f i₂ - f i₁ - ((i₂ - i₁ : ℕ) : ℝ) *
        yRep q D dilation d c = (z₂ - z₁ : ℤ) := by
      calc
        _ = (f i₂ - yRep q D dilation a c - (i₂ : ℝ) *
              yRep q D dilation d c) -
            (f i₁ - yRep q D dilation a c - (i₁ : ℝ) *
              yRep q D dilation d c) := by
          rw [Nat.cast_sub (Nat.le_of_lt hgap₁)]
          ring
        _ = _ := by rw [he₂, he₁]; push_cast; ring
    have hdiff₂ : f j₂ - f j₁ - ((j₂ - j₁ : ℕ) : ℝ) *
        yRep q D dilation d c = (z₄ - z₃ : ℤ) := by
      calc
        _ = (f j₂ - yRep q D dilation a c - (j₂ : ℝ) *
              yRep q D dilation d c) -
            (f j₁ - yRep q D dilation a c - (j₁ : ℝ) *
              yRep q D dilation d c) := by
          rw [Nat.cast_sub (Nat.le_of_lt hgap₂)]
          ring
        _ = _ := by rw [he₄, he₃]; push_cast; ring
    calc
      _ = ((j₂ - j₁ : ℕ) : ℝ) *
            ((f i₂ - f i₁) - ((i₂ - i₁ : ℕ) : ℝ) * yRep q D dilation d c) -
          ((i₂ - i₁ : ℕ) : ℝ) *
            ((f j₂ - f j₁) - ((j₂ - j₁ : ℕ) : ℝ) * yRep q D dilation d c) := by ring
      _ = _ := by rw [hdiff₁, hdiff₂]; push_cast; ring
  have hdisp₁ : |f i₂ - f i₁| ≤ 2 * mesh.H := by
    have hb := secondBox_same_distance mesh q D dilation hbox₁.symm c
    simpa [f, abs_sub_comm] using hb
  have hdisp₂ : |f j₂ - f j₁| ≤ 2 * mesh.H := by
    have hb := secondBox_same_distance mesh q D dilation hbox₂.symm c
    simpa [f, abs_sub_comm] using hb
  have hgap₁R : 0 ≤ ((i₂ - i₁ : ℕ) : ℝ) := by positivity
  have hgap₂R : 0 ≤ ((j₂ - j₁ : ℕ) : ℝ) := by positivity
  have hgap₁k : ((i₂ - i₁ : ℕ) : ℝ) ≤ k := by
    exact_mod_cast (show i₂ - i₁ ≤ k by omega)
  have hgap₂k : ((j₂ - j₁ : ℕ) : ℝ) ≤ k := by
    exact_mod_cast (show j₂ - j₁ ≤ k by omega)
  have hbound : |((j₂ - j₁ : ℕ) : ℝ) * (f i₂ - f i₁) -
      ((i₂ - i₁ : ℕ) : ℝ) * (f j₂ - f j₁)| < 1 := by
    calc
      _ ≤ |((j₂ - j₁ : ℕ) : ℝ) * (f i₂ - f i₁)| +
          |((i₂ - i₁ : ℕ) : ℝ) * (f j₂ - f j₁)| := abs_sub _ _
      _ = ((j₂ - j₁ : ℕ) : ℝ) * |f i₂ - f i₁| +
          ((i₂ - i₁ : ℕ) : ℝ) * |f j₂ - f j₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hgap₂R, abs_of_nonneg hgap₁R]
      _ ≤ ((j₂ - j₁ : ℕ) : ℝ) * (2 * mesh.H) +
          ((i₂ - i₁ : ℕ) : ℝ) * (2 * mesh.H) :=
        add_le_add (mul_le_mul_of_nonneg_left hdisp₁ hgap₂R)
          (mul_le_mul_of_nonneg_left hdisp₂ hgap₁R)
      _ ≤ 4 * (k : ℝ) * mesh.H := by
        have hH := mesh.H_pos.le
        nlinarith
      _ < 1 := hsmall
  rw [hinter] at hbound
  have hzsmall : |((((j₂ - j₁ : ℕ) : ℤ) * (z₂ - z₁) -
      ((i₂ - i₁ : ℕ) : ℤ) * (z₄ - z₃) : ℤ) : ℝ)| < 1 := by
    exact hbound
  have hzzero := integer_eq_zero_of_abs_lt_one hzsmall
  have hcross : ((j₂ - j₁ : ℕ) : ℝ) * (f i₂ - f i₁) -
      ((i₂ - i₁ : ℕ) : ℝ) * (f j₂ - f j₁) = 0 := by
    rw [hinter, hzzero]
    simp
  have hcrossEq := sub_eq_zero.mp hcross
  simpa only [Nat.cast_sub (Nat.le_of_lt hgap₁),
    Nat.cast_sub (Nat.le_of_lt hgap₂), f, nsmul_eq_mul] using hcrossEq

/-- Any finite nonempty family of equal-box return pairs, even from
 different box fibers, shares one real affine displacement slope. This is
the geometric part of the global gcd-return construction. -/
theorem secondBox_return_family_common_slope
    (mesh : AdaptiveMesh) {q D dilation k : ℕ} (hq : 0 < q)
    (a d : CyclicGroup q D) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 < p.2 ∧ p.2 < k ∧
      secondBox mesh q D dilation (a + (p.1 : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (p.2 : CyclicGroup q D) * d))
    (hne : S.Nonempty) :
    ∃ B : Fin D → ℝ, ∀ p ∈ S, ∀ c : Fin D,
      yRep q D dilation (a + (p.2 : CyclicGroup q D) * d) c -
        yRep q D dilation (a + (p.1 : CyclicGroup q D) * d) c =
          ((p.2 - p.1 : ℕ) : ℝ) * B c := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  let B : Fin D → ℝ := fun c =>
    (yRep q D dilation (a + (p₀.2 : CyclicGroup q D) * d) c -
      yRep q D dilation (a + (p₀.1 : CyclicGroup q D) * d) c) /
      ((p₀.2 - p₀.1 : ℕ) : ℝ)
  refine ⟨B, ?_⟩
  intro p hp c
  have hbase := hS p₀ hp₀
  have hpair := hS p hp
  have hprop := secondBox_crossFiber_return_displacements_proportional mesh hq a d
    hsmall (by omega) hbase.2.1 (by omega) hpair.2.1 hbase.1 hpair.1
    hbase.2.2 hpair.2.2 c
  have hden : ((p₀.2 - p₀.1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.sub_pos_of_lt hbase.1))
  dsimp [B]
  field_simp [hden]
  nlinarith [hprop]

/-- For a finite family of same-progression second-box return pairs, the
common affine slope is lattice-aligned at the gcd of *all* return gaps. This
is the arithmetic bridge needed before constructing a primitive digit-rank
path from a box-only return family. -/
theorem secondBox_return_family_finset_gcd_integral (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {S : Finset (ℕ × ℕ)}
    (hS : ∀ p ∈ S, p.1 < p.2 ∧ p.2 < k ∧
      secondBox mesh q D dilation (a + (p.1 : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (p.2 : CyclicGroup q D) * d))
    (hne : S.Nonempty) :
    ∃ B : Fin D → ℝ,
      (∀ p ∈ S, ∀ c : Fin D,
        yRep q D dilation (a + (p.2 : CyclicGroup q D) * d) c -
          yRep q D dilation (a + (p.1 : CyclicGroup q D) * d) c =
            ((p.2 - p.1 : ℕ) : ℝ) * B c) ∧
      ∀ c, ∃ z : ℤ, ((S.gcd (fun p : ℕ × ℕ => p.2 - p.1) : ℕ) : ℝ) *
        (B c - yRep q D dilation d c) = z := by
  obtain ⟨B, hB⟩ := secondBox_return_family_common_slope
    mesh hq a d hsmall S hS hne
  refine ⟨B, hB, ?_⟩
  intro c
  let gap : ℕ × ℕ → ℕ := fun p => p.2 - p.1
  have hgapInt (p : ℕ × ℕ) (hp : p ∈ S) :
      ∃ z : ℤ, (gap p : ℝ) * (B c - yRep q D dilation d c) = z := by
    have hpS := hS p hp
    let f : ℕ → ℝ := fun n => yRep q D dilation (a + n • d) c
    have hcongr : ∀ n, ∃ z : ℤ,
        f n - yRep q D dilation a c - (n : ℝ) * yRep q D dilation d c = z := by
      intro n
      simpa only [f, nsmul_eq_mul] using yRep_ap_congr hq dilation a d n c
    let A := f p.1 - (p.1 : ℝ) * B c
    let T : Set ℕ := {p.1, p.2}
    have hline : ∀ n ∈ T, f n = A + (n : ℝ) * B c := by
      intro n hn
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with hni | hnj
      · subst n
        dsimp [A]
        ring
      · subst n
        have hslope := hB p hp c
        have hslope' : f p.2 - f p.1 =
            ((p.2 : ℝ) - (p.1 : ℝ)) * B c := by
          simpa only [f, nsmul_eq_mul, Nat.cast_sub (Nat.le_of_lt hpS.1)] using hslope
        dsimp [A]
        nlinarith [hslope']
    have h := affine_return_gap_discrepancy_isInt f
      (yRep q D dilation a c) A (B c) (yRep q D dilation d c)
      hcongr hline (Nat.le_of_lt hpS.1) (by simp [T]) (by simp [T])
    simpa [gap] using h
  have hall : ∀ p ∈ S, ∃ z : ℤ,
      (gap p : ℝ) * (B c - yRep q D dilation d c) = z := by
    intro p hp
    exact hgapInt p hp
  simpa [gap] using finset_gcd_mul_isInt_of_mul_isInt S gap
    (B c - yRep q D dilation d c) hall

/-- Two return pairs from possibly different second-box fibers still give
integral gcd alignment for their shared displacement slope. -/
theorem secondBox_crossFiber_twoReturn_gcd_integral (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {S : Finset (ℕ × ℕ)}
    (hS : ∀ p ∈ S, p.1 < p.2 ∧ p.2 < k ∧
      secondBox mesh q D dilation (a + (p.1 : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (p.2 : CyclicGroup q D) * d))
    (hne : S.Nonempty) {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) :
    ∃ B : Fin D → ℝ, ∀ c,
      ∃ z : ℤ, (Nat.gcd (p₁.2 - p₁.1) (p₂.2 - p₂.1) : ℝ) *
        (B c - yRep q D dilation d c) = z := by
  obtain ⟨B, hB⟩ := secondBox_return_family_common_slope
    mesh hq a d hsmall S hS hne
  refine ⟨B, ?_⟩
  intro c
  let f : ℕ → ℝ := fun n => yRep q D dilation (a + n • d) c
  have hcongr : ∀ n, ∃ z : ℤ,
      f n - yRep q D dilation a c - (n : ℝ) * yRep q D dilation d c = z := by
    intro n
    simpa only [f, nsmul_eq_mul] using yRep_ap_congr hq dilation a d n c
  have hgapInt (p : ℕ × ℕ) (hp : p ∈ S) :
      ∃ z : ℤ, ((p.2 - p.1 : ℕ) : ℝ) * (B c - yRep q D dilation d c) = z := by
    have hpS := hS p hp
    let A := f p.1 - (p.1 : ℝ) * B c
    let T : Set ℕ := {p.1, p.2}
    have hline : ∀ n ∈ T, f n = A + (n : ℝ) * B c := by
      intro n hn
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with hni | hnj
      · subst n
        dsimp [A]
        ring
      · subst n
        have hslope := hB p hp c
        simp only [← nsmul_eq_mul] at hslope
        have hslope' : f p.2 - f p.1 =
            ((p.2 : ℝ) - (p.1 : ℝ)) * B c := by
          simpa only [f, nsmul_eq_mul, Nat.cast_sub (Nat.le_of_lt hpS.1)] using hslope
        dsimp [A]
        nlinarith [hslope']
    exact affine_return_gap_discrepancy_isInt f
      (yRep q D dilation a c) A (B c) (yRep q D dilation d c)
      hcongr hline (Nat.le_of_lt hpS.1)
      (by simp [T]) (by simp [T])
  have h₁ := hgapInt p₁ hp₁
  have h₂ := hgapInt p₂ hp₂
  exact nat_gcd_mul_isInt_of_mul_isInt h₁ h₂

/-- For any two equal-box return gaps in the full progression, the gcd of
those gaps times the common-fiber affine slope differs from the original
progression slope by an integer in each coordinate. This is the Bézout and
lattice-alignment input for a primitive common return. -/
theorem secondBox_fiber_twoReturn_gcd_integral (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (box : Fin D → mesh.Label) (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < k) (hi₂ : i₂ < k)
    (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (hle₁ : i₁ ≤ i₂) (hle₂ : j₁ ≤ j₂)
    (hbox₁ : secondBox mesh q D dilation (a + (i₁ : CyclicGroup q D) * d) = box)
    (hbox₂ : secondBox mesh q D dilation (a + (i₂ : CyclicGroup q D) * d) = box)
    (hbox₃ : secondBox mesh q D dilation (a + (j₁ : CyclicGroup q D) * d) = box)
    (hbox₄ : secondBox mesh q D dilation (a + (j₂ : CyclicGroup q D) * d) = box) :
    ∃ B : Fin D → ℝ, ∀ c,
      ∃ z : ℤ, (Nat.gcd (i₂ - i₁) (j₂ - j₁) : ℝ) *
        (B c - yRep q D dilation d c) = z := by
  obtain ⟨A, B, hA⟩ := secondBox_fiber_affine mesh hq a d box hsmall
  refine ⟨B, ?_⟩
  intro c
  let J := (Finset.range k).filter (fun n : ℕ =>
    secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box)
  have hmem (n : ℕ) (hn : n < k)
      (hbn : secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box) :
      n ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hbn⟩
  let f : ℕ → ℝ := fun n => yRep q D dilation (a + n • d) c
  have hcongr : ∀ n, ∃ z : ℤ,
      f n - yRep q D dilation a c - (n : ℝ) * yRep q D dilation d c = z := by
    intro n
    simpa only [f, nsmul_eq_mul] using yRep_ap_congr hq dilation a d n c
  have haffine : ∀ n ∈ (J : Set ℕ), f n = A c + (n : ℝ) * B c := by
    intro n hn
    simpa only [f, nsmul_eq_mul] using hA n hn c
  have h₁ := affine_return_gap_discrepancy_isInt f
    (yRep q D dilation a c) (A c) (B c) (yRep q D dilation d c)
    hcongr haffine hle₁
    (hmem i₁ hi₁ hbox₁) (hmem i₂ hi₂ hbox₂)
  have h₂ := affine_return_gap_discrepancy_isInt f
    (yRep q D dilation a c) (A c) (B c) (yRep q D dilation d c)
    hcongr haffine hle₂
    (hmem j₁ hj₁ hbox₃) (hmem j₂ hj₂ hbox₄)
  exact nat_gcd_mul_isInt_of_mul_isInt h₁ h₂

/-- With two positive equal-box return gaps, the common-fiber affine slope
has a coordinatewise bounded residue decomposition relative to the original
progression slope, at the gcd of those gaps. -/
theorem secondBox_fiber_twoReturn_gcd_residue_decomposition
    (mesh : AdaptiveMesh) {q D dilation k : ℕ} (hq : 0 < q)
    (a d : CyclicGroup q D) (box : Fin D → mesh.Label)
    (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < k) (hi₂ : i₂ < k)
    (hj₁ : j₁ < k) (hj₂ : j₂ < k) (hstrict₁ : i₁ < i₂)
    (hle₂ : j₁ ≤ j₂)
    (hbox₁ : secondBox mesh q D dilation (a + (i₁ : CyclicGroup q D) * d) = box)
    (hbox₂ : secondBox mesh q D dilation (a + (i₂ : CyclicGroup q D) * d) = box)
    (hbox₃ : secondBox mesh q D dilation (a + (j₁ : CyclicGroup q D) * d) = box)
    (hbox₄ : secondBox mesh q D dilation (a + (j₂ : CyclicGroup q D) * d) = box) :
    ∃ B : Fin D → ℝ, ∃ r n : Fin D → ℤ, ∀ c,
      0 ≤ r c ∧ r c < (Nat.gcd (i₂ - i₁) (j₂ - j₁) : ℤ) ∧
      B c = yRep q D dilation d c +
        ((r c : ℝ) / (Nat.gcd (i₂ - i₁) (j₂ - j₁) : ℝ) + (n c : ℝ)) := by
  have hle₁ : i₁ ≤ i₂ := Nat.le_of_lt hstrict₁
  have hgap : 0 < Nat.gcd (i₂ - i₁) (j₂ - j₁) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨B, hB⟩ := secondBox_fiber_twoReturn_gcd_integral mesh hq a d box hsmall
    hi₁ hi₂ hj₁ hj₂ hle₁ hle₂ hbox₁ hbox₂ hbox₃ hbox₄
  obtain ⟨r, n, hr⟩ := real_vector_slope_discrepancy_int_decomposition hgap B
    (yRep q D dilation d) hB
  exact ⟨B, r, n, hr⟩

/-- The gcd of two positive equal-box return gaps is itself a return.
The affine fiber slope gives a lattice-aligned displacement at the gcd;
convexity of the mesh cell then identifies its label with the intermediate
progression point. -/
theorem secondBox_twoReturn_gcd_is_return (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (box : Fin D → mesh.Label) (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < k) (hi₂ : i₂ < k)
    (hj₁ : j₁ < k) (hj₂ : j₂ < k) (hstrict : i₁ < i₂)
    (hle₂ : j₁ ≤ j₂)
    (hbox₁ : secondBox mesh q D dilation (a + (i₁ : CyclicGroup q D) * d) = box)
    (hbox₂ : secondBox mesh q D dilation (a + (i₂ : CyclicGroup q D) * d) = box)
    (hbox₃ : secondBox mesh q D dilation (a + (j₁ : CyclicGroup q D) * d) = box)
    (hbox₄ : secondBox mesh q D dilation (a + (j₂ : CyclicGroup q D) * d) = box) :
    secondBox mesh q D dilation
      (a + (↑(i₁ + Nat.gcd (i₂ - i₁) (j₂ - j₁)) : CyclicGroup q D) * d) = box := by
  let gap := i₂ - i₁
  let h := Nat.gcd gap (j₂ - j₁)
  have hgapPos : 0 < gap := by dsimp [gap]; omega
  have hh : 0 < h := Nat.gcd_pos_of_pos_left _ hgapPos
  have hdiv : h ∣ gap := by exact Nat.gcd_dvd_left _ _
  obtain ⟨s, hs⟩ := hdiv
  have hsNe : s ≠ 0 := by
    intro hs0
    subst s
    simp at hs
    omega
  have hsPos : 0 < s := Nat.pos_of_ne_zero hsNe
  have hs1 : 1 ≤ s := hsPos
  have hle : h ≤ gap := by
    rw [hs]
    calc
      h = h * 1 := by simp
      _ ≤ h * s := Nat.mul_le_mul_left h hs1
  have hnew : i₁ + h < k := by omega
  obtain ⟨A, B, hA⟩ := secondBox_fiber_affine mesh hq a d box hsmall
  let J := (Finset.range k).filter (fun n : ℕ =>
    secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box)
  have hmem (n : ℕ) (hn : n < k)
      (hbn : secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box) : n ∈ J :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hbn⟩
  have haffine (n : ℕ) (hn : n < k)
      (hbn : secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box) (c : Fin D) :
      yRep q D dilation (a + (n : CyclicGroup q D) * d) c = A c + (n : ℝ) * B c := by
    exact hA n (hmem n hn hbn) c
  have hstepInt : ∀ c : Fin D, ∃ z : ℤ,
      (h : ℝ) * (B c - yRep q D dilation d c) = z := by
    intro c
    let f : ℕ → ℝ := fun n => yRep q D dilation (a + n • d) c
    have hcongr : ∀ n, ∃ z : ℤ,
        f n - yRep q D dilation a c - (n : ℝ) * yRep q D dilation d c = z := by
      intro n
      simpa only [f, nsmul_eq_mul] using yRep_ap_congr hq dilation a d n c
    have haff : ∀ n ∈ (J : Set ℕ), f n = A c + (n : ℝ) * B c := by
      intro n hn
      have hn' : secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box :=
        (Finset.mem_filter.mp hn).2
      have hnr : n < k := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      simpa only [f, nsmul_eq_mul] using haffine n hnr hn' c
    have h₁ := affine_return_gap_discrepancy_isInt f
      (yRep q D dilation a c) (A c) (B c) (yRep q D dilation d c)
      hcongr haff hstrict.le (hmem i₁ hi₁ hbox₁) (hmem i₂ hi₂ hbox₂)
    have h₂ := affine_return_gap_discrepancy_isInt f
      (yRep q D dilation a c) (A c) (B c) (yRep q D dilation d c)
      hcongr haff hle₂ (hmem j₁ hj₁ hbox₃) (hmem j₂ hj₂ hbox₄)
    exact nat_gcd_mul_isInt_of_mul_isInt h₁ h₂
  apply funext
  intro c
  have hy1 := haffine i₁ hi₁ hbox₁ c
  have hy2 := haffine i₂ hi₂ hbox₂ c
  have hyDiff : yRep q D dilation (a + (i₂ : CyclicGroup q D) * d) c -
      yRep q D dilation (a + (i₁ : CyclicGroup q D) * d) c =
      (gap : ℝ) * B c := by
    rw [hy1, hy2]
    dsimp [gap]
    rw [Nat.cast_sub (Nat.le_of_lt hstrict)]
    ring
  let t : ℝ := (h : ℝ) / (gap : ℝ)
  have hgapR : (gap : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hgapPos)
  have htMul : t * (gap : ℝ) = (h : ℝ) := by
    dsimp [t]
    field_simp
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one₀ (by positivity : (0 : ℝ) < (gap : ℝ))]
    exact_mod_cast hle
  let y1 := yRep q D dilation (a + (i₁ : CyclicGroup q D) * d) c
  let y2 := yRep q D dilation (a + (i₂ : CyclicGroup q D) * d) c
  let ynew := yRep q D dilation
    (a + (↑(i₁ + h) : CyclicGroup q D) * d) c
  let candidate := (1 - t) * y1 + t * y2
  have hyDiff' : y2 - y1 = (gap : ℝ) * B c := by
    dsimp [y1, y2]
    exact hyDiff
  have hcandidate : candidate = y1 + (h : ℝ) * B c := by
    calc
      candidate = y1 + t * (y2 - y1) := by dsimp [candidate]; ring
      _ = y1 + t * ((gap : ℝ) * B c) := by rw [hyDiff']
      _ = y1 + (h : ℝ) * B c := by rw [← htMul]; ring
  obtain ⟨zold, hzold⟩ := yRep_ap_congr hq dilation a d i₁ c
  obtain ⟨znew, hznew⟩ := yRep_ap_congr hq dilation a d (i₁ + h) c
  have hzold' : y1 - yRep q D dilation a c - (i₁ : ℝ) *
      yRep q D dilation d c = (zold : ℝ) := by
    simpa only [nsmul_eq_mul] using hzold
  have hznew' : ynew - yRep q D dilation a c -
      ((i₁ : ℝ) + (h : ℝ)) * yRep q D dilation d c = (znew : ℝ) := by
    simpa only [ynew, nsmul_eq_mul, Nat.cast_add] using hznew
  have hnewCongr : ynew - y1 - (h : ℝ) * yRep q D dilation d c =
      (znew - zold : ℤ) := by
    push_cast
    linarith [hzold', hznew']
  obtain ⟨zstep, hzstep⟩ := hstepInt c
  have hshift : ynew - candidate = (znew - zold - zstep : ℤ) := by
    rw [hcandidate]
    push_cast
    linarith [hnewCongr, hzstep]
  have htrans : ynew = candidate + (znew - zold - zstep : ℤ) := by linarith [hshift]
  have hy1Mem := yRep_mem q D dilation
    (a + (i₁ : CyclicGroup q D) * d) c
  have hy2Mem := yRep_mem q D dilation
    (a + (i₂ : CyclicGroup q D) * d) c
  have hsame : mesh.meshLabel y1 = mesh.meshLabel y2 := by
    dsimp [y1, y2]
    exact (congrFun hbox₁ c).trans (congrFun hbox₂ c).symm
  have hconv := mesh.meshLabel_eq_of_convex_combination hsame
    hy1Mem.1 hy1Mem.2 hy2Mem.1 hy2Mem.2 ht0 ht1 rfl
  have hlabel : mesh.meshLabel ynew = mesh.meshLabel candidate := by
    rw [htrans, mesh.meshLabel_add_int]
  simpa [secondBox, ynew] using
    hlabel.trans (hconv.trans (congrFun hbox₁ c))

/-- The gcd of two equal-label return gaps is itself a return to the label
of the first pair, even when the second pair returns to a different label.
The cross-fiber common slope supplies the lattice alignment; convexity is
applied only to the endpoints of the first return. -/
theorem secondBox_crossFiber_twoReturn_gcd_is_return (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₂ : i₂ < k) (hj₂ : j₂ < k)
    (hstrict₁ : i₁ < i₂) (hstrict₂ : j₁ < j₂)
    (box₁ box₂ : Fin D → mesh.Label)
    (hbox₁ : secondBox mesh q D dilation (a + (i₁ : CyclicGroup q D) * d) = box₁)
    (hbox₂ : secondBox mesh q D dilation (a + (i₂ : CyclicGroup q D) * d) = box₁)
    (hbox₃ : secondBox mesh q D dilation (a + (j₁ : CyclicGroup q D) * d) = box₂)
    (hbox₄ : secondBox mesh q D dilation (a + (j₂ : CyclicGroup q D) * d) = box₂) :
    secondBox mesh q D dilation
      (a + (↑(i₁ + Nat.gcd (i₂ - i₁) (j₂ - j₁)) : CyclicGroup q D) * d) = box₁ := by
  let pairs : Finset (ℕ × ℕ) := {(i₁, i₂), (j₁, j₂)}
  have hpairs : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < k ∧
      secondBox mesh q D dilation (a + (p.1 : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (p.2 : CyclicGroup q D) * d) := by
    intro p hp
    simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · cases hp
      exact ⟨hstrict₁, hi₂, hbox₁.trans hbox₂.symm⟩
    · cases hp
      exact ⟨hstrict₂, hj₂, hbox₃.trans hbox₄.symm⟩
  have hne : pairs.Nonempty := ⟨(i₁, i₂), by simp [pairs]⟩
  have hgapPos : 0 < i₂ - i₁ := by omega
  let gap := i₂ - i₁
  let h := Nat.gcd gap (j₂ - j₁)
  have hh : 0 < h := Nat.gcd_pos_of_pos_left _ hgapPos
  have hdiv : h ∣ gap := by exact Nat.gcd_dvd_left _ _
  obtain ⟨s, hs⟩ := hdiv
  have hsNe : s ≠ 0 := by
    intro hs0
    subst s
    simp at hs
    omega
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hsNe
  have hle : h ≤ gap := by
    rw [hs]
    calc
      h = h * 1 := by simp
      _ ≤ h * s := Nat.mul_le_mul_left h hs1
  have hnew : i₁ + h < k := by omega
  obtain ⟨B, hB⟩ := secondBox_return_family_common_slope
    mesh hq a d hsmall pairs hpairs hne
  have hcongr (c : Fin D) (n : ℕ) : ∃ z : ℤ,
      yRep q D dilation (a + n • d) c - yRep q D dilation a c -
        (n : ℝ) * yRep q D dilation d c = z := by
    simpa only [nsmul_eq_mul] using yRep_ap_congr hq dilation a d n c
  have hgapInt (p : ℕ × ℕ) (hp : p ∈ pairs) (c : Fin D) :
      ∃ z : ℤ, ((p.2 - p.1 : ℕ) : ℝ) *
        (B c - yRep q D dilation d c) = z := by
    have hpS := hpairs p hp
    let f : ℕ → ℝ := fun n => yRep q D dilation (a + n • d) c
    let A := f p.1 - (p.1 : ℝ) * B c
    let T : Set ℕ := {p.1, p.2}
    have hline : ∀ n ∈ T, f n = A + (n : ℝ) * B c := by
      intro n hn
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with hni | hnj
      · subst n
        dsimp [A]
        ring
      · subst n
        have hslope := hB p hp c
        simp only [← nsmul_eq_mul] at hslope
        have hslope' : f p.2 - f p.1 =
            ((p.2 : ℝ) - (p.1 : ℝ)) * B c := by
          simpa only [f, nsmul_eq_mul, Nat.cast_sub (Nat.le_of_lt hpS.1)] using hslope
        dsimp [A]
        nlinarith [hslope']
    exact affine_return_gap_discrepancy_isInt
      (fun n => yRep q D dilation (a + n • d) c)
      (yRep q D dilation a c) A (B c) (yRep q D dilation d c)
      (hcongr c) hline (Nat.le_of_lt hpS.1)
      (by simp [T]) (by simp [T])
  have h₁ := hgapInt (i₁, i₂) (by simp [pairs])
  have h₂ := hgapInt (j₁, j₂) (by simp [pairs])
  have hstepInt : ∀ c : Fin D, ∃ z : ℤ,
      (h : ℝ) * (B c - yRep q D dilation d c) = z := by
    intro c
    exact nat_gcd_mul_isInt_of_mul_isInt (h₁ c) (h₂ c)
  have hB_pair : ∀ c : Fin D,
      yRep q D dilation (a + (i₂ : CyclicGroup q D) * d) c -
        yRep q D dilation (a + (i₁ : CyclicGroup q D) * d) c =
          (gap : ℝ) * B c := by
    intro c
    have hslope := hB (i₁, i₂) (by simp [pairs]) c
    simpa [gap] using hslope
  apply funext
  intro c
  let t : ℝ := (h : ℝ) / (gap : ℝ)
  have hgapR : (gap : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hgapPos)
  have htMul : t * (gap : ℝ) = (h : ℝ) := by
    dsimp [t]
    field_simp
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one₀ (by positivity : (0 : ℝ) < (gap : ℝ))]
    exact_mod_cast hle
  let y1 := yRep q D dilation (a + (i₁ : CyclicGroup q D) * d) c
  let y2 := yRep q D dilation (a + (i₂ : CyclicGroup q D) * d) c
  let ynew := yRep q D dilation
    (a + (↑(i₁ + h) : CyclicGroup q D) * d) c
  let candidate := (1 - t) * y1 + t * y2
  have hyDiff' : y2 - y1 = (gap : ℝ) * B c := by
    dsimp [y1, y2]
    exact hB_pair c
  have hcandidate : candidate = y1 + (h : ℝ) * B c := by
    calc
      candidate = y1 + t * (y2 - y1) := by dsimp [candidate]; ring
      _ = y1 + t * ((gap : ℝ) * B c) := by rw [hyDiff']
      _ = y1 + (h : ℝ) * B c := by rw [← htMul]; ring
  obtain ⟨zold, hzold⟩ := yRep_ap_congr hq dilation a d i₁ c
  obtain ⟨znew, hznew⟩ := yRep_ap_congr hq dilation a d (i₁ + h) c
  have hzold' : y1 - yRep q D dilation a c - (i₁ : ℝ) *
      yRep q D dilation d c = (zold : ℝ) := by
    simpa only [nsmul_eq_mul] using hzold
  have hznew' : ynew - yRep q D dilation a c -
      ((i₁ : ℝ) + (h : ℝ)) * yRep q D dilation d c = (znew : ℝ) := by
    simpa only [ynew, nsmul_eq_mul, Nat.cast_add] using hznew
  have hnewCongr : ynew - y1 - (h : ℝ) * yRep q D dilation d c =
      (znew - zold : ℤ) := by
    push_cast
    linarith [hzold', hznew']
  obtain ⟨zstep, hzstep⟩ := hstepInt c
  have hshift : ynew - candidate = (znew - zold - zstep : ℤ) := by
    rw [hcandidate]
    push_cast
    linarith [hnewCongr, hzstep]
  have htrans : ynew = candidate + (znew - zold - zstep : ℤ) := by
    linarith [hshift]
  have hy1Mem := yRep_mem q D dilation
    (a + (i₁ : CyclicGroup q D) * d) c
  have hy2Mem := yRep_mem q D dilation
    (a + (i₂ : CyclicGroup q D) * d) c
  have hsame : mesh.meshLabel y1 = mesh.meshLabel y2 := by
    dsimp [y1, y2]
    exact (congrFun hbox₁ c).trans (congrFun hbox₂ c).symm
  have hconv := mesh.meshLabel_eq_of_convex_combination hsame
    hy1Mem.1 hy1Mem.2 hy2Mem.1 hy2Mem.2 ht0 ht1 rfl
  have hlabel : mesh.meshLabel ynew = mesh.meshLabel candidate := by
    rw [htrans, mesh.meshLabel_add_int]
  simpa [secondBox, ynew] using
    hlabel.trans (hconv.trans (congrFun hbox₁ c))

/-- Any finite family of positive same-box return pairs, with possibly
different labels from pair to pair, has its gap gcd realized at the start of a
chosen seed pair. -/
theorem secondBox_return_family_finset_gcd_return (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1) {S : Finset (ℕ × ℕ)}
    (hS : ∀ p ∈ S, p.1 < p.2 ∧ p.2 < k ∧
      secondBox mesh q D dilation (a + (p.1 : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (p.2 : CyclicGroup q D) * d))
    {seed : ℕ × ℕ} (hseed : seed ∈ S) :
    secondBox mesh q D dilation
      (a + (↑(seed.1 + S.gcd (fun p : ℕ × ℕ => p.2 - p.1)) : CyclicGroup q D) * d) =
        secondBox mesh q D dilation (a + (seed.1 : CyclicGroup q D) * d) := by
  classical
  let gap : ℕ × ℕ → ℕ := fun p => p.2 - p.1
  have hseedS := hS seed hseed
  have haux : ∀ U : Finset (ℕ × ℕ), U ⊆ S.erase seed →
      ∃ g : ℕ, g = (insert seed U).gcd gap ∧ 0 < g ∧ seed.1 + g < k ∧
        secondBox mesh q D dilation
          (a + (↑(seed.1 + g) : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (seed.1 : CyclicGroup q D) * d) := by
    intro U hU
    induction U using Finset.induction_on with
    | empty =>
        refine ⟨seed.2 - seed.1, ?_, by omega, by omega, ?_⟩
        · simp [gap, Finset.gcd_singleton]
        · have hidx : seed.1 + (seed.2 - seed.1) = seed.2 := by omega
          rw [hidx]
          exact hseedS.2.2.symm
    | @insert p U hpNot ih =>
        have hpU : insert p U ⊆ S.erase seed := hU
        have hpErase : p ∈ S.erase seed := hpU (Finset.mem_insert_self p U)
        rcases Finset.mem_erase.mp hpErase with ⟨hpNeSeed, hpS⟩
        have hpData := hS p hpS
        obtain ⟨g, hgEq, hgPos, hgK, hgbox⟩ := ih (by
          intro x hx
          exact hpU (Finset.mem_insert_of_mem hx))
        let g' := Nat.gcd g (p.2 - p.1)
        have hg'Pos : 0 < g' := by
          dsimp [g']
          exact Nat.gcd_pos_of_pos_left _ hgPos
        have hg'Le : g' ≤ g := by
          apply Nat.le_of_dvd (by omega : 0 < g)
          exact Nat.gcd_dvd_left _ _
        have hg'K : seed.1 + g' < k := by omega
        have hret := secondBox_crossFiber_twoReturn_gcd_is_return mesh hq a d hsmall
          hgK hpData.2.1 (by omega) hpData.1
          (box₁ := secondBox mesh q D dilation
            (a + (seed.1 : CyclicGroup q D) * d))
          (box₂ := secondBox mesh q D dilation
            (a + (p.1 : CyclicGroup q D) * d))
          rfl (by simpa using hgbox) rfl hpData.2.2.symm
        have hnewEq : (insert seed (insert p U)).gcd gap = g' := by
          dsimp [g']
          simp only [Finset.gcd_insert, gap]
          rw [hgEq]
          calc
            _ = Nat.gcd (Nat.gcd (gap seed) (gap p)) (U.gcd gap) :=
              (Nat.gcd_assoc _ _ _).symm
            _ = Nat.gcd (Nat.gcd (gap p) (gap seed)) (U.gcd gap) := by
              rw [Nat.gcd_comm (gap seed) (gap p)]
            _ = Nat.gcd (gap p) (Nat.gcd (gap seed) (U.gcd gap)) :=
              Nat.gcd_assoc _ _ _
            _ = Nat.gcd (Nat.gcd (gap seed) (U.gcd gap)) (gap p) :=
              Nat.gcd_comm _ _
            _ = Nat.gcd ((insert seed U).gcd gap) (gap p) := by
              simp [Finset.gcd_insert, gap]
              rfl
        refine ⟨g', hnewEq.symm, hg'Pos, hg'K, ?_⟩
        simpa [g', Nat.add_sub_cancel_left] using hret
  have hsplit : insert seed (S.erase seed) = S := Finset.insert_erase hseed
  obtain ⟨g, hgEq, hgPos, hgK, hgbox⟩ := haux (S.erase seed) (by
    intro p hp
    exact hp)
  have hgEq' : g = S.gcd gap := by
    rw [← hsplit]
    exact hgEq
  rw [hgEq'] at hgbox
  simpa [gap] using hgbox

/-- The gcd over all ordered equal-label pairs is exactly the gcd over the
finite set of positive equal-label pairs. This normalization lets the global
collision modulus be passed to the geometric finite-return theorem. -/
theorem equalLabelPairGcd_eq_positivePairGcd {Box : Type*} [DecidableEq Box]
    {k : ℕ} (box : Fin k → Box) :
    (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p : Fin k × Fin k =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0) =
    (Finset.image (fun p : Fin k × Fin k => (p.1.val, p.2.val))
      ((Finset.univ : Finset (Fin k × Fin k)).filter fun p : Fin k × Fin k =>
        p.1.val < p.2.val ∧ box p.1 = box p.2)).gcd
        (fun p : ℕ × ℕ => p.2 - p.1) := by
  classical
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hq' := Finset.mem_filter.mp hq
    have hmember : (q.1, q.2) ∈ (Finset.univ : Finset (Fin k × Fin k)) :=
      Finset.mem_univ _
    have hcond : q.1.val ≤ q.2.val ∧ box q.1 = box q.2 :=
      ⟨le_of_lt hq'.2.1, hq'.2.2⟩
    have hdiv :
        (Finset.univ : Finset (Fin k × Fin k)).gcd (fun r : Fin k × Fin k =>
          if r.1.val ≤ r.2.val ∧ box r.1 = box r.2
          then r.2.val - r.1.val else 0) ∣ q.2.val - q.1.val := by
      have hh :
          (Finset.univ : Finset (Fin k × Fin k)).gcd (fun r : Fin k × Fin k =>
            if r.1.val ≤ r.2.val ∧ box r.1 = box r.2
            then r.2.val - r.1.val else 0) ∣
          (if q.1.val ≤ q.2.val ∧ box q.1 = box q.2
            then q.2.val - q.1.val else 0) := by
        exact Finset.gcd_dvd (Finset.mem_univ (q.1, q.2))
      simpa [hcond] using hh
    simpa [hcond] using hdiv
  · apply Finset.dvd_gcd
    intro p hp
    by_cases hcond : p.1.val ≤ p.2.val ∧ box p.1 = box p.2
    · by_cases hEq : p.1.val = p.2.val
      · simp [hEq]
      · have hlt : p.1.val < p.2.val := lt_of_le_of_ne hcond.1 hEq
        have hmem : p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
            (fun q : Fin k × Fin k => q.1.val < q.2.val ∧ box q.1 = box q.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hcond.2⟩
        have himage : (p.1.val, p.2.val) ∈
            Finset.image (fun q : Fin k × Fin k => (q.1.val, q.2.val))
              ((Finset.univ : Finset (Fin k × Fin k)).filter
                (fun q : Fin k × Fin k => q.1.val < q.2.val ∧ box q.1 = box q.2)) :=
          Finset.mem_image.mpr ⟨p, hmem, rfl⟩
        have hdiv :
            (Finset.image (fun q : Fin k × Fin k => (q.1.val, q.2.val))
              ((Finset.univ : Finset (Fin k × Fin k)).filter
                (fun q : Fin k × Fin k => q.1.val < q.2.val ∧ box q.1 = box q.2))).gcd
              (fun q : ℕ × ℕ => q.2 - q.1) ∣ p.2.val - p.1.val := by
          exact Finset.gcd_dvd himage
        simpa [hcond, hlt.le] using hdiv
    · have hcond' : ¬ (p.1 ≤ p.2 ∧ box p.1 = box p.2) := by
        intro hh
        apply hcond
        exact ⟨Fin.le_iff_val_le_val.mp hh.1, hh.2⟩
      simp [hcond']

/-- The global gcd of every equal-second-box index gap is itself a realized
return, based at the first point of any chosen positive equal-box pair. This
connects the collision modulus used by residue classes to the geometric return
structure. -/
theorem secondBox_global_gap_gcd_is_return (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {seed : Fin k × Fin k} (hseed : seed.1.val < seed.2.val)
    (hseedBox : secondBox mesh q D dilation
      (a + (seed.1.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d)) :
    let box : Fin k → Fin D → mesh.Label := fun i =>
      secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
    let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0)
    secondBox mesh q D dilation
      (a + (↑(seed.1.val + g) : CyclicGroup q D) * d) =
        secondBox mesh q D dilation (a + (seed.1.val : CyclicGroup q D) * d) := by
  classical
  let box : Fin k → Fin D → mesh.Label := fun i =>
    secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
  let S := (Finset.univ : Finset (Fin k × Fin k)).filter fun p =>
    p.1.val < p.2.val ∧ box p.1 = box p.2
  let T := Finset.image (fun p : Fin k × Fin k => (p.1.val, p.2.val)) S
  let gap : ℕ × ℕ → ℕ := fun p => p.2 - p.1
  let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
    if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
    then p.2.val - p.1.val else 0)
  have hseedS : (seed.1.val, seed.2.val) ∈ T := by
    apply Finset.mem_image.mpr
    refine ⟨seed, ?_, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, box]
    exact ⟨Fin.lt_def.mpr hseed, hseedBox⟩
  have hS : ∀ p ∈ T, p.1 < p.2 ∧ p.2 < k ∧
      secondBox mesh q D dilation (a + (p.1 : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (p.2 : CyclicGroup q D) * d) := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    have hr' := (Finset.mem_filter.mp hr).2
    exact ⟨hr'.1, by exact r.2.isLt, by simpa [box] using hr'.2⟩
  have hG : g = T.gcd gap := by
    dsimp [g, T, S, gap, box]
    exact equalLabelPairGcd_eq_positivePairGcd (fun i : Fin k =>
      secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d))
  have hret := secondBox_return_family_finset_gcd_return mesh hq a d hsmall
    hS hseedS
  change secondBox mesh q D dilation
      (a + (↑(seed.1.val + g) : CyclicGroup q D) * d) =
    secondBox mesh q D dilation (a + (seed.1.val : CyclicGroup q D) * d)
  rw [hG]
  simpa [gap] using hret

/-- If any two distinct positions share a second-box label, the global
same-label gap gcd is positive: it divides the positive gap of that pair. -/
theorem secondBox_global_gap_gcd_pos (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (a d : CyclicGroup q D)
    {i j : Fin k} (hij : i.val < j.val)
    (hbox : secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (j.val : CyclicGroup q D) * d)) :
    0 < (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p : Fin k × Fin k =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0) := by
  have hdvd : (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p : Fin k × Fin k =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0) ∣ j.val - i.val := by
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)) := Finset.mem_univ _
    simpa [hij.le, hbox] using (Finset.gcd_dvd
      (s := (Finset.univ : Finset (Fin k × Fin k)))
      (f := fun p : Fin k × Fin k =>
        if p.1.val ≤ p.2.val ∧
            secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
              secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
        then p.2.val - p.1.val else 0) hmem)
  exact Nat.pos_of_dvd_of_pos hdvd (by omega)

/-- A literal perturbation-key collision identifies a repeated second-box
label, so its pair is an anchor for the globally realized collision modulus. -/
theorem secondBox_global_gap_gcd_le (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (a d : CyclicGroup q D)
    {i j : Fin k} (hij : i.val < j.val)
    (hbox : secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (j.val : CyclicGroup q D) * d)) :
    (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p : Fin k × Fin k =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0) ≤ j.val - i.val := by
  have hdiv : (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p : Fin k × Fin k =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0) ∣ j.val - i.val := by
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)) := Finset.mem_univ _
    simpa [hij.le, hbox] using (Finset.gcd_dvd
      (s := (Finset.univ : Finset (Fin k × Fin k)))
      (f := fun p : Fin k × Fin k =>
        if p.1.val ≤ p.2.val ∧
            secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
              secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
        then p.2.val - p.1.val else 0) hmem)
  exact Nat.le_of_dvd (by omega) hdiv

/-- A literal perturbation-key collision bounds the positive global return
modulus by the index gap of that collision. This makes the modulus an O(k)
integer parameter for subsequent certificate counting. -/
theorem perturbationKey_collision_global_gap_gcd_le {mesh : AdaptiveMesh}
    {q D dilation k : ℕ} (a d : CyclicGroup q D)
    {key : (Fin D → mesh.Label) × ℤ} {i j : Fin k}
    (hij : i.val < j.val)
    (hi : perturbationKey mesh q D dilation
      (a + (i.val : CyclicGroup q D) * d) = key)
    (hj : perturbationKey mesh q D dilation
      (a + (j.val : CyclicGroup q D) * d) = key) :
    (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p : Fin k × Fin k =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0) ≤ j.val - i.val := by
  have hbox : secondBox mesh q D dilation
      (a + (i.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (j.val : CyclicGroup q D) * d) := by
    have hpair := congrArg Prod.fst (hi.trans hj.symm)
    simpa [perturbationKey, yGeometricKey, geometricKey] using hpair
  exact secondBox_global_gap_gcd_le mesh a d hij hbox

theorem perturbationKey_collision_global_gap_gcd_return {mesh : AdaptiveMesh}
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {key : (Fin D → mesh.Label) × ℤ} {i j : Fin k}
    (hij : i.val < j.val)
    (hi : perturbationKey mesh q D dilation
      (a + (i.val : CyclicGroup q D) * d) = key)
    (hj : perturbationKey mesh q D dilation
      (a + (j.val : CyclicGroup q D) * d) = key) :
    let box : Fin k → Fin D → mesh.Label := fun n =>
      secondBox mesh q D dilation (a + (n.val : CyclicGroup q D) * d)
    let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0)
    secondBox mesh q D dilation
      (a + (↑(i.val + g) : CyclicGroup q D) * d) =
        secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d) := by
  have hbox : secondBox mesh q D dilation
      (a + (i.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (j.val : CyclicGroup q D) * d) := by
    have hpair := congrArg Prod.fst (hi.trans hj.symm)
    simpa [perturbationKey, yGeometricKey, geometricKey] using hpair
  simpa using secondBox_global_gap_gcd_is_return mesh hq a d hsmall
    (seed := (i, j)) hij hbox

/-- A repeated literal perturbation key yields a positive global collision
modulus as well as the realized return. -/
theorem perturbationKey_collision_global_gap_gcd_pos {mesh : AdaptiveMesh}
    {q D dilation k : ℕ} (a d : CyclicGroup q D)
    {key : (Fin D → mesh.Label) × ℤ} {i j : Fin k}
    (hij : i.val < j.val)
    (hi : perturbationKey mesh q D dilation
      (a + (i.val : CyclicGroup q D) * d) = key)
    (hj : perturbationKey mesh q D dilation
      (a + (j.val : CyclicGroup q D) * d) = key) :
    0 < (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p : Fin k × Fin k =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0) := by
  have hbox : secondBox mesh q D dilation
      (a + (i.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (j.val : CyclicGroup q D) * d) := by
    have hpair := congrArg Prod.fst (hi.trans hj.symm)
    simpa [perturbationKey, yGeometricKey, geometricKey] using hpair
  exact secondBox_global_gap_gcd_pos mesh a d hij hbox

/-- For a finite set of return indices containing an anchor, the gcd of all
forward pairwise gaps is the gcd of the gaps from that anchor. -/
theorem pairGapGcd_eq_anchorGapGcd {S : Finset ℕ} {i₀ : ℕ}
    (hi₀ : i₀ ∈ S) (hanchor : ∀ n ∈ S, i₀ ≤ n) :
    (S.product S).gcd (fun p : ℕ × ℕ =>
      if p.1 ≤ p.2 then p.2 - p.1 else 0) =
      S.gcd (fun n : ℕ => n - i₀) := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro n hn
    have hmem : (i₀, n) ∈ S.product S :=
      Finset.mem_product.mpr ⟨hi₀, hn⟩
    have hpair : (S.product S).gcd (fun p : ℕ × ℕ =>
        if p.1 ≤ p.2 then p.2 - p.1 else 0) ∣ n - i₀ := by
      have hdiv : (S.product S).gcd (fun p : ℕ × ℕ =>
          if p.1 ≤ p.2 then p.2 - p.1 else 0) ∣
          (if i₀ ≤ n then n - i₀ else 0) := Finset.gcd_dvd hmem
      simpa [hanchor n hn] using hdiv
    exact hpair
  · apply Finset.dvd_gcd
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    by_cases hle : p.1 ≤ p.2
    · have h₁ : S.gcd (fun n : ℕ => n - i₀) ∣ p.1 - i₀ :=
        Finset.gcd_dvd hp₁
      have h₂ : S.gcd (fun n : ℕ => n - i₀) ∣ p.2 - i₀ :=
        Finset.gcd_dvd hp₂
      have hi₁ : i₀ ≤ p.1 := hanchor p.1 hp₁
      have hi₂ : i₀ ≤ p.2 := hanchor p.2 hp₂
      have hdiff : p.2 - p.1 = (p.2 - i₀) - (p.1 - i₀) := by omega
      have hgap : S.gcd (fun n : ℕ => n - i₀) ∣ p.2 - p.1 := by
        rw [hdiff]
        exact Nat.dvd_sub h₂ h₁
      simpa [hle] using hgap
    · simp [hle]

/-- Every index in a finite family of common-box returns is congruent to
its anchor modulo the gcd of the return gaps. This divisibility is the
arithmetic companion to `secondBox_fiber_finset_gcd_return`. -/
theorem secondBox_fiber_finset_gcd_dvd_gap {i₀ : ℕ} (S : Finset ℕ)
    {n : ℕ} (hn : n ∈ S) :
    S.gcd (fun m : ℕ => m - i₀) ∣ n - i₀ := by
  exact Finset.gcd_dvd hn

/-- Any finite nontrivial family of common-box return positions has its
finite gcd return as well. Iterate the two-gap gcd lemma, preserving the
return property at each insertion. -/
theorem secondBox_fiber_finset_gcd_return (mesh : AdaptiveMesh)
    {q D dilation k i₀ seed : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (box : Fin D → mesh.Label) (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    (hi₀ : i₀ < k) (hseed : i₀ < seed) (hseedK : seed < k)
    (hbase : secondBox mesh q D dilation (a + (i₀ : CyclicGroup q D) * d) = box)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, i₀ ≤ n ∧ n < k ∧
      secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box)
    (hseedS : seed ∈ S) :
    secondBox mesh q D dilation
      (a + (↑(i₀ + S.gcd (fun n : ℕ => n - i₀)) : CyclicGroup q D) * d) = box := by
  classical
  let gap : ℕ → ℕ := fun n => n - i₀
  have hseedBox := (hS seed hseedS).2.2
  have haux : ∀ U : Finset ℕ, U ⊆ S.erase seed →
      ∃ g : ℕ, g = (insert seed U).gcd gap ∧ 0 < g ∧ i₀ + g < k ∧
        secondBox mesh q D dilation
          (a + (↑(i₀ + g) : CyclicGroup q D) * d) = box := by
    intro U hU
    induction U using Finset.induction_on with
    | empty =>
        have hg : gap seed = seed - i₀ := rfl
        refine ⟨seed - i₀, ?_, by omega, by omega, ?_⟩
        · simp [gap, Finset.gcd_singleton]
        · have hidx : i₀ + (seed - i₀) = seed := Nat.add_sub_of_le (Nat.le_of_lt hseed)
          rw [hidx]
          exact hseedBox
    | @insert n U hnNot ih =>
        have hnU : insert n U ⊆ S.erase seed := hU
        have hnErase : n ∈ S.erase seed := hnU (Finset.mem_insert_self n U)
        rcases Finset.mem_erase.mp hnErase with ⟨hnNeSeed, hnS⟩
        have hnBase := hS n hnS
        obtain ⟨g, hgEq, hgPos, hgK, hgbox⟩ := ih (by
          intro m hm
          exact hnU (Finset.mem_insert_of_mem hm))
        by_cases hni : n = i₀
        · subst n
          have hnewEq : (insert seed (insert i₀ U)).gcd gap = g := by
            have hcomm : insert i₀ (insert seed U) = insert seed (insert i₀ U) := by
              ext x
              simp; tauto
            rw [← hcomm]
            simp [Finset.gcd_insert, gap, hgEq]
          refine ⟨g, hnewEq.symm, hgPos, hgK, ?_⟩
          simpa using hgbox
        · have hstrict : i₀ < n := by omega
          let g' := Nat.gcd g (n - i₀)
          have hg'pos : 0 < g' := by
            dsimp [g']
            exact Nat.gcd_pos_of_pos_left _ hgPos
          have hg'le : g' ≤ g := by
            apply Nat.le_of_dvd (by omega : 0 < g)
            exact Nat.gcd_dvd_left _ _
          have hg'K : i₀ + g' < k := by omega
          have hret := secondBox_twoReturn_gcd_is_return mesh hq a d box hsmall
            hi₀ hgK hi₀ hnBase.2.1 (by omega) hnBase.1
            hbase hgbox hbase hnBase.2.2
          have hnewEq : (insert seed (insert n U)).gcd gap = g' := by
            dsimp [g']
            simp only [Finset.gcd_insert, gap]
            rw [hgEq]
            calc
              _ = Nat.gcd (Nat.gcd (seed - i₀) (n - i₀))
                  (U.gcd fun m : ℕ => m - i₀) := (Nat.gcd_assoc _ _ _).symm
              _ = Nat.gcd (Nat.gcd (n - i₀) (seed - i₀))
                  (U.gcd fun m : ℕ => m - i₀) := by rw [Nat.gcd_comm (seed - i₀) (n - i₀)]
              _ = Nat.gcd (n - i₀)
                  (Nat.gcd (seed - i₀) (U.gcd fun m : ℕ => m - i₀)) := Nat.gcd_assoc _ _ _
              _ = Nat.gcd (Nat.gcd (seed - i₀)
                    (U.gcd fun m : ℕ => m - i₀)) (n - i₀) := Nat.gcd_comm _ _
              _ = Nat.gcd ((insert seed U).gcd gap) (n - i₀) := by
                simp [Finset.gcd_insert, gap]
                rfl
          refine ⟨g', hnewEq.symm, hg'pos, hg'K, ?_⟩
          simpa [g', Nat.add_sub_cancel_left] using hret
  have hSsplit : insert seed (S.erase seed) = S := Finset.insert_erase hseedS
  obtain ⟨g, hgEq, hgPos, hgK, hgbox⟩ := haux (S.erase seed) (by intro n hn; exact hn)
  have hgEq' : g = S.gcd gap := by
    rw [← hSsplit]
    exact hgEq
  rw [hgEq'] at hgbox
  simpa [gap] using hgbox

/-- Package the realized finite gcd return with the residue alignment it
induces on every member of the common-box fiber. -/
theorem secondBox_fiber_finset_gcd_return_and_congruence (mesh : AdaptiveMesh)
    {q D dilation k i₀ seed : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (box : Fin D → mesh.Label) (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    (hi₀ : i₀ < k) (hseed : i₀ < seed) (hseedK : seed < k)
    (hbase : secondBox mesh q D dilation (a + (i₀ : CyclicGroup q D) * d) = box)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, i₀ ≤ n ∧ n < k ∧
      secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box)
    (hseedS : seed ∈ S) :
    secondBox mesh q D dilation
        (a + (↑(i₀ + S.gcd (fun n : ℕ => n - i₀)) : CyclicGroup q D) * d) = box ∧
      ∀ n ∈ S, S.gcd (fun m : ℕ => m - i₀) ∣ n - i₀ := by
  exact ⟨secondBox_fiber_finset_gcd_return mesh hq a d box hsmall hi₀ hseed
    hseedK hbase S hS hseedS, fun n hn => secondBox_fiber_finset_gcd_dvd_gap S hn⟩

/-- The gcd of every forward equal-box gap in a finite progression fiber
is itself a realized box return. This is the form matching the return-gap
geometry used by the collision certificates. -/
theorem secondBox_fiber_pairGapGcd_return (mesh : AdaptiveMesh)
    {q D dilation k i₀ seed : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (box : Fin D → mesh.Label) (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    (hi₀ : i₀ < k) (hseed : i₀ < seed) (hseedK : seed < k)
    (hbase : secondBox mesh q D dilation (a + (i₀ : CyclicGroup q D) * d) = box)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, i₀ ≤ n ∧ n < k ∧
      secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box)
    (hseedS : seed ∈ S) (hi₀S : i₀ ∈ S) :
    secondBox mesh q D dilation
      (a + (↑(i₀ + (S.product S).gcd (fun p : ℕ × ℕ =>
        if p.1 ≤ p.2 then p.2 - p.1 else 0)) : CyclicGroup q D) * d) = box := by
  rw [pairGapGcd_eq_anchorGapGcd hi₀S (fun n hn => (hS n hn).1)]
  exact secondBox_fiber_finset_gcd_return mesh hq a d box hsmall hi₀
    hseed hseedK hbase S hS hseedS

/-- A finite common-box fiber's anchored gcd return has an integral slope
alignment with the original progression. Pair it with any seed return; the
seed gap is divisible by the fiber gcd, so their gcd is the fiber gcd itself.
This extends the two-return residue decomposition from selected return pairs
to the gcd of a whole finite fiber. -/
theorem secondBox_fiber_finset_gcd_residue_decomposition
    (mesh : AdaptiveMesh) {q D dilation k i₀ seed : ℕ} (hq : 0 < q)
    (a d : CyclicGroup q D) (box : Fin D → mesh.Label)
    (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    (hi₀ : i₀ < k) (hseed : i₀ < seed) (hseedK : seed < k)
    (hbase : secondBox mesh q D dilation
      (a + (i₀ : CyclicGroup q D) * d) = box)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, i₀ ≤ n ∧ n < k ∧
      secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = box)
    (hseedS : seed ∈ S) :
    ∃ B : Fin D → ℝ, ∃ r n : Fin D → ℤ, ∀ c,
      0 ≤ r c ∧ r c < (Nat.gcd (S.gcd (fun m : ℕ => m - i₀)) (seed - i₀) : ℤ) ∧
      B c = yRep q D dilation d c +
        ((r c : ℝ) / (Nat.gcd (S.gcd (fun m : ℕ => m - i₀)) (seed - i₀) : ℝ) + (n c : ℝ)) := by
  let g := S.gcd (fun m : ℕ => m - i₀)
  have hreturn := secondBox_fiber_finset_gcd_return mesh hq a d box hsmall
    hi₀ hseed hseedK hbase S hS hseedS
  have hgpos : 0 < g := by
    dsimp [g]
    exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hseedS) (by omega)
  have hgdiv : g ∣ seed - i₀ := by
    dsimp [g]
    exact Finset.gcd_dvd hseedS
  have hgsmall : i₀ + g < k := by
    have hgle : g ≤ seed - i₀ := Nat.le_of_dvd (by omega) hgdiv
    omega
  have hreturnbox : secondBox mesh q D dilation
      (a + (↑(i₀ + g) : CyclicGroup q D) * d) = box := by
    simpa [g] using hreturn
  have hseedbox := (hS seed hseedS).2.2
  have hdecomp := secondBox_fiber_twoReturn_gcd_residue_decomposition mesh hq a d
    box hsmall hi₀ hgsmall hi₀ hseedK (by omega) (Nat.le_of_lt hseed)
    hbase hreturnbox hbase hseedbox
  obtain ⟨B, r, n, hr⟩ := hdecomp
  exact ⟨B, r, n, by simpa [g] using hr⟩

/-- The global equal-box pair-gap gcd divides the anchored return-gap gcd
inside each box fiber, provided the anchor is its first occurrence. -/
theorem globalBoxGapGcd_dvd_fiberGapGcd {Box : Type*} [DecidableEq Box]
    {k : ℕ} (box : Fin k → Box) (b : Box) (i₀ : Fin k)
    (hbase : box i₀ = b)
    (hfirst : ∀ n : Fin k, box n = b → i₀.val ≤ n.val) :
    (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0) ∣
      (Finset.univ.filter fun n : Fin k => box n = b).gcd
        (fun n => n.val - i₀.val) := by
  apply Finset.dvd_gcd
  intro n hn
  have hbox : box n = b := (Finset.mem_filter.mp hn).2
  have hpair : (i₀, n) ∈ (Finset.univ : Finset (Fin k × Fin k)) :=
    Finset.mem_univ _
  have hdiv : (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0) ∣ n.val - i₀.val := by
    have h : (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
        if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
        then p.2.val - p.1.val else 0) ∣
        (if i₀.val ≤ n.val ∧ box i₀ = box n
         then n.val - i₀.val else 0) := Finset.gcd_dvd hpair
    simpa [hfirst n hbox, hbase, hbox] using h
  exact hdiv

/-- Every occurrence in a box fiber is congruent to its first occurrence
modulo the global equal-box gap gcd. The proof factors through the local
anchored gap gcd, which is the one realized by the common-box geometry. -/
theorem globalBoxGapGcd_dvd_fiber_index_gap {Box : Type*} [DecidableEq Box]
    {k : ℕ} (box : Fin k → Box) (b : Box) (i₀ n : Fin k)
    (hbase : box i₀ = b)
    (hfirst : ∀ m : Fin k, box m = b → i₀.val ≤ m.val)
    (hn : box n = b) :
    (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0) ∣ n.val - i₀.val := by
  have hmem : n ∈ Finset.univ.filter (fun m : Fin k => box m = b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  exact (globalBoxGapGcd_dvd_fiberGapGcd box b i₀ hbase hfirst).trans
    (Finset.gcd_dvd hmem)

/-- The integer component of an actual perturbation key is the unit band of
its squared scaled representative. -/
theorem perturbationKey_norm_band {mesh : AdaptiveMesh}
    {q D dilation : ℕ} (n : CyclicGroup q D) (key : (Fin D → mesh.Label) × ℤ)
    (hkey : perturbationKey mesh q D dilation n = key) :
    (key.2 : ℝ) ≤ normSq (scaledYRep q D dilation n) ∧
      normSq (scaledYRep q D dilation n) < (key.2 : ℝ) + 1 := by
  apply geometricKey_band (secondBox mesh q D dilation) (scaledYRep q D dilation)
  simpa [perturbationKey, yGeometricKey] using hkey

/-- Two progression positions with the same actual key have squared scaled
representatives in a common half-open unit band. -/
theorem perturbationKey_same_band_difference_lt_one {mesh : AdaptiveMesh}
    {q D dilation : ℕ} {n n' : CyclicGroup q D}
    {key : (Fin D → mesh.Label) × ℤ}
    (hn : perturbationKey mesh q D dilation n = key)
    (hn' : perturbationKey mesh q D dilation n' = key) :
    |normSq (scaledYRep q D dilation n) -
      normSq (scaledYRep q D dilation n')| < 1 := by
  obtain ⟨hlo, hhi⟩ := perturbationKey_norm_band n key hn
  obtain ⟨hlo', hhi'⟩ := perturbationKey_norm_band n' key hn'
  rw [abs_lt]
  constructor <;> linarith

/-- Along an actual heavy-return class, the scaled squared norm is exactly a
quadratic polynomial in the return-class index. This is the actual geometric
specialization of the affine carry-path expansion; its three coefficients are
the base norm, the cross term, and the squared-step term. -/
theorem OneNinthOuterChoice.heavyReturn_returnClass_normSq_quadratic
    {k : ℕ} (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) :
    ∃ w : Fin s.D → ℝ, ∀ z : ℕ, z < k →
      normSq (scaledYRep s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + z • (h • d))) =
      normSq (scaledYRep s.q s.D (oneNinthSourceDilation k) (a + j • d)) +
        (s.q : ℝ) ^ 2 * ∑ i,
          (2 * (z : ℝ) * yRep s.q s.D (oneNinthSourceDilation k)
            (a + j • d) i * w i + (z : ℝ) ^ 2 * w i ^ 2) := by
  obtain ⟨w, hw⟩ := OneNinthOuterChoice.heavyReturn_returnClass_affine s R hk
  refine ⟨w, ?_⟩
  intro z hz
  have hpoint := hw z hz
  have hscaled : scaledYRep s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z • (h • d)) = fun i =>
        (s.q : ℝ) * (yRep s.q s.D (oneNinthSourceDilation k)
          (a + j • d) i + (z : ℝ) * w i) := by
    funext i
    simp only [scaledYRep]
    rw [congrFun hpoint i]
  have hnorm : normSq (scaledYRep s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z • (h • d))) =
      (s.q : ℝ) ^ 2 * ∑ i,
        (yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i +
          (z : ℝ) * w i) ^ 2 := by
    rw [hscaled]
    simp only [normSq]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hbase : normSq (scaledYRep s.q s.D (oneNinthSourceDilation k)
      (a + j • d)) = (s.q : ℝ) ^ 2 * ∑ i,
        (yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i) ^ 2 := by
    simp only [normSq, scaledYRep]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hexpand : ∑ i,
      (yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i +
        (z : ℝ) * w i) ^ 2 =
      (∑ i, (yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i) ^ 2) +
        ∑ i, (2 * (z : ℝ) * yRep s.q s.D (oneNinthSourceDilation k)
          (a + j • d) i * w i + (z : ℝ) ^ 2 * w i ^ 2) := by
    calc
      _ = ∑ i, ((yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i) ^ 2 +
          (2 * (z : ℝ) * yRep s.q s.D (oneNinthSourceDilation k)
            (a + j • d) i * w i + (z : ℝ) ^ 2 * w i ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_add_distrib]
  rw [hnorm, hbase, hexpand]
  ring

/-- Algebraic anchored quadratic identity for the affine carry path. It is the
scalar expansion underlying the repeated-key vertex equation (R4); geometry
must still supply the equal-band constraints used to bound `zeta`. -/
theorem carry_quadratic_identity {D : ℕ} (q s sigma : ℝ)
    (A beta : Fin D → ℝ) :
    q ^ 2 * (∑ i, (A i + s * beta i) ^ 2) =
      q ^ 2 * (∑ i, A i ^ 2) +
        s * (s - sigma) * (q ^ 2 * ∑ i, beta i ^ 2) +
        s * (q ^ 2 * (2 * ∑ i, A i * beta i + sigma * ∑ i, beta i ^ 2)) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, (q ^ 2 * A i ^ 2 +
          2 * s * q ^ 2 * (A i * beta i) +
          s ^ 2 * q ^ 2 * beta i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, q ^ 2 * A i ^ 2) +
        (∑ i, 2 * s * q ^ 2 * (A i * beta i)) +
        (∑ i, s ^ 2 * q ^ 2 * beta i ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

/-- Pair-difference form of the anchored quadratic identity, used when two
positions share a key and hence have band indices differing by less than one. -/
theorem carry_quadratic_pair_difference {D : ℕ} (q x y : ℝ)
    (A beta : Fin D → ℝ) :
    q ^ 2 * (∑ i, (A i + y * beta i) ^ 2) -
      q ^ 2 * (∑ i, (A i + x * beta i) ^ 2) =
      (y - x) * (q ^ 2 * (2 * ∑ i, A i * beta i +
        (x + y) * ∑ i, beta i ^ 2)) := by
  rw [carry_quadratic_identity q y (x + y) A beta,
    carry_quadratic_identity q x (x + y) A beta]
  ring

/-- A repeated pair at distance `d` bounds the normalized quadratic vertex
parameter by `1/d`; the actual key geometry still has to provide the band
hypothesis and a positive separation. -/
theorem carry_quadratic_vertex_bound {D : ℕ} (q x y : ℝ)
    (A beta : Fin D → ℝ) (hxy : x < y)
    (hband : |q ^ 2 * (∑ i, (A i + y * beta i) ^ 2) -
      q ^ 2 * (∑ i, (A i + x * beta i) ^ 2)| < 1) :
    |q ^ 2 * (2 * ∑ i, A i * beta i +
      (x + y) * ∑ i, beta i ^ 2)| < 1 / (y - x) := by
  have hpos : 0 < y - x := by linarith
  rw [carry_quadratic_pair_difference] at hband
  rw [abs_mul, abs_of_pos hpos] at hband
  have hprod : |q ^ 2 * (2 * ∑ i, A i * beta i +
      (x + y) * ∑ i, beta i ^ 2)| * (y - x) < 1 := by
    simpa [abs_mul, abs_of_nonneg (sq_nonneg q), mul_comm,
      mul_left_comm, mul_assoc] using hband
  exact (lt_div_iff₀ hpos).2 hprod

/-- On an affine carry line, a repeated unit-band key pair determines the
quadratic at every position from the base value and one bounded linear error.
This is the anchored identity used to count all keys in a collision class,
including singleton positions. -/
theorem carry_quadratic_anchored_pair_identity {D : ℕ} (q x y t : ℝ)
    (A beta : Fin D → ℝ) (hxy : x < y)
    (hband : |q ^ 2 * (∑ i, (A i + y * beta i) ^ 2) -
      q ^ 2 * (∑ i, (A i + x * beta i) ^ 2)| < 1) :
    let eta := q ^ 2 * (2 * ∑ i, A i * beta i +
      (x + y) * ∑ i, beta i ^ 2)
    |eta| < 1 / (y - x) ∧
      q ^ 2 * (∑ i, (A i + t * beta i) ^ 2) =
        q ^ 2 * (∑ i, A i ^ 2) +
          t * (t - x - y) * (q ^ 2 * ∑ i, beta i ^ 2) + t * eta := by
  dsimp
  have hbound := carry_quadratic_vertex_bound q x y A beta hxy hband
  refine ⟨hbound, ?_⟩
  convert carry_quadratic_identity q t (x + y) A beta using 1
  ring

/-- Equal actual perturbation keys constrain the vertex parameter whenever
both scaled representatives lie on the same affine carry line. This composes
the literal-key unit-band fact with the quadratic vertex calculation; the
remaining geometric task is to establish these affine identities for the
relevant collision-class positions. -/
theorem perturbationKey_affine_vertex_bound {mesh : AdaptiveMesh}
    {q D dilation : ℕ} {n n' : CyclicGroup q D}
    {key : (Fin D → mesh.Label) × ℤ} (A beta : Fin D → ℝ) (x y : ℝ)
    (hxy : x < y)
    (hn : perturbationKey mesh q D dilation n = key)
    (hn' : perturbationKey mesh q D dilation n' = key)
    (haffine : scaledYRep q D dilation n =
      fun i => (q : ℝ) * (A i + x * beta i))
    (haffine' : scaledYRep q D dilation n' =
      fun i => (q : ℝ) * (A i + y * beta i)) :
    |(q : ℝ) ^ 2 * (2 * ∑ i, A i * beta i +
      (x + y) * ∑ i, beta i ^ 2)| < 1 / (y - x) := by
  have hband := perturbationKey_same_band_difference_lt_one hn hn'
  have hx : normSq (scaledYRep q D dilation n) =
      (q : ℝ) ^ 2 * ∑ i, (A i + x * beta i) ^ 2 := by
    rw [haffine]
    simp only [normSq]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hy : normSq (scaledYRep q D dilation n') =
      (q : ℝ) ^ 2 * ∑ i, (A i + y * beta i) ^ 2 := by
    rw [haffine']
    simp only [normSq]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hx, hy] at hband
  have hband' : |(q : ℝ) ^ 2 * ∑ i, (A i + y * beta i) ^ 2 -
      (q : ℝ) ^ 2 * ∑ i, (A i + x * beta i) ^ 2| < 1 := by
    simpa [abs_sub_comm] using hband
  exact carry_quadratic_vertex_bound (q : ℝ) x y A beta hxy hband'

/-- Two equal perturbation keys anywhere in the original progression fiber
inherit a common affine lift from their full second-box fiber, so their
quadratic vertex satisfies the same reciprocal-separation bound as on a
heavy-return class. -/
theorem perturbationKey_fiber_vertex_bound {mesh : AdaptiveMesh}
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    {key : (Fin D → mesh.Label) × ℤ} {x y : ℕ}
    (hx : x < k) (hy : y < k) (hxy : x < y)
    (hxkey : perturbationKey mesh q D dilation
      (a + (x : CyclicGroup q D) * d) = key)
    (hykey : perturbationKey mesh q D dilation
      (a + (y : CyclicGroup q D) * d) = key) :
    ∃ A B : Fin D → ℝ,
      |(q : ℝ) ^ 2 * (2 * ∑ i, A i * B i +
        ((x : ℝ) + y) * ∑ i, B i ^ 2)| < 1 / ((y : ℝ) - x) := by
  obtain ⟨A, B, hA⟩ := secondBox_fiber_affine mesh hq a d key.1 hsmall
  have hxbox : x ∈ (Finset.range k).filter (fun n : ℕ =>
      secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = key.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, congrArg Prod.fst hxkey⟩
  have hybox : y ∈ (Finset.range k).filter (fun n : ℕ =>
      secondBox mesh q D dilation (a + (n : CyclicGroup q D) * d) = key.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, congrArg Prod.fst hykey⟩
  have hAx := hA x hxbox
  have hAy := hA y hybox
  have hline : scaledYRep q D dilation (a + (x : CyclicGroup q D) * d) =
      fun i => (q : ℝ) * (A i + (x : ℝ) * B i) := by
    funext i
    change (q : ℝ) * yRep q D dilation (a + (x : CyclicGroup q D) * d) i = _
    rw [hAx i]
  have hline' : scaledYRep q D dilation (a + (y : CyclicGroup q D) * d) =
      fun i => (q : ℝ) * (A i + (y : ℝ) * B i) := by
    funext i
    change (q : ℝ) * yRep q D dilation (a + (y : CyclicGroup q D) * d) i = _
    rw [hAy i]
  exact ⟨A, B, perturbationKey_affine_vertex_bound A B (x : ℝ) (y : ℝ)
    (by exact_mod_cast hxy) hxkey hykey hline hline'⟩

/-- On the actual affine return class, two equal perturbation keys constrain
its quadratic vertex parameter. This combines the checked return-class lift
with the actual unit-band geometry of perturbation keys. -/
theorem OneNinthOuterChoice.heavyReturn_sameKey_vertex_bound {k : ℕ}
    (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) {z z' : ℕ} (hz : z < k) (hz' : z' < k) (hzz' : z < z')
    {key : (Fin s.D → s.mesh.Label) × ℤ}
    (hkey : perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z • (h • d)) = key)
    (hkey' : perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z' • (h • d)) = key) :
    ∃ step : Fin s.D → ℝ,
      |(s.q : ℝ) ^ 2 * (2 * ∑ i, (yRep s.q s.D (oneNinthSourceDilation k)
          (a + j • d) i) * step i +
          ((z : ℝ) + z') * ∑ i, (step i) ^ 2)| < 1 / ((z' : ℝ) - z) := by
  obtain ⟨step, hstep⟩ :=
    OneNinthOuterChoice.heavyReturn_returnClass_affine s R hk
  let A : Fin s.D → ℝ := fun i =>
    yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i
  refine ⟨step, ?_⟩
  have haffine (n : ℕ) (hn : n < k) :
      scaledYRep s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + n • (h • d)) =
        fun i => (s.q : ℝ) * (A i + (n : ℝ) * step i) := by
    funext i
    change (s.q : ℝ) * yRep s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + n • (h • d)) i =
      (s.q : ℝ) * (A i + (n : ℝ) * step i)
    rw [congrFun (hstep n hn) i]
  have hbound := perturbationKey_affine_vertex_bound
    (mesh := s.mesh) (q := s.q) (D := s.D)
    (dilation := oneNinthSourceDilation k)
    (n := (a + j • d) + z • (h • d))
    (n' := (a + j • d) + z' • (h • d))
    (key := key) A step (z : ℝ) (z' : ℝ)
    (by exact_mod_cast hzz') hkey hkey'
    (haffine z hz) (haffine z' hz')
  simpa [A] using hbound

/-- The anchored quadratic identity is available on an actual heavy-return
class: a repeated perturbation key controls every other position of the class,
not just the vertex parameter. -/
theorem OneNinthOuterChoice.heavyReturn_sameKey_anchored_identity {k : ℕ}
    (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) {z z' : ℕ} (hz : z < k) (hz' : z' < k)
    (hzz' : z < z')
    {key : (Fin s.D → s.mesh.Label) × ℤ}
    (hkey : perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z • (h • d)) = key)
    (hkey' : perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z' • (h • d)) = key) :
    ∃ step : Fin s.D → ℝ, ∃ eta : ℝ,
      |eta| < 1 / ((z' : ℝ) - z) ∧
      |eta| ≤ 1 ∧
      ∀ w, w < k →
        normSq (scaledYRep s.q s.D (oneNinthSourceDilation k)
          ((a + j • d) + w • (h • d))) =
          normSq (scaledYRep s.q s.D (oneNinthSourceDilation k) (a + j • d)) +
            (w : ℝ) * ((w : ℝ) - z - z') *
              ((s.q : ℝ) ^ 2 * ∑ i, (step i) ^ 2) + (w : ℝ) * eta := by
  obtain ⟨step, hstep⟩ :=
    OneNinthOuterChoice.heavyReturn_returnClass_affine s R hk
  let A : Fin s.D → ℝ := fun i =>
    yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i
  have haffine (n : ℕ) (hn : n < k) :
      scaledYRep s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + n • (h • d)) =
        fun i => (s.q : ℝ) * (A i + (n : ℝ) * step i) := by
    funext i
    change (s.q : ℝ) * yRep s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + n • (h • d)) i =
      (s.q : ℝ) * (A i + (n : ℝ) * step i)
    rw [congrFun (hstep n hn) i]
  have hband := perturbationKey_same_band_difference_lt_one hkey hkey'
  have hn (n : ℕ) (hnk : n < k) :
      normSq (scaledYRep s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + n • (h • d))) =
        (s.q : ℝ) ^ 2 * ∑ i, (A i + (n : ℝ) * step i) ^ 2 := by
    rw [haffine n hnk]
    simp only [normSq]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hn z hz, hn z' hz'] at hband
  have hband' : |(s.q : ℝ) ^ 2 * ∑ i, (A i + (z' : ℝ) * step i) ^ 2 -
      (s.q : ℝ) ^ 2 * ∑ i, (A i + (z : ℝ) * step i) ^ 2| < 1 := by
    simpa [abs_sub_comm] using hband
  let eta := (s.q : ℝ) ^ 2 * (2 * ∑ i, A i * step i +
    ((z : ℝ) + z') * ∑ i, step i ^ 2)
  have hanch := carry_quadratic_anchored_pair_identity
    (s.q : ℝ) (z : ℝ) (z' : ℝ) (0 : ℝ) A step
    (by exact_mod_cast hzz') hband'
  dsimp [eta] at hanch
  rcases hanch with ⟨heta, _⟩
  have hbase : normSq (scaledYRep s.q s.D (oneNinthSourceDilation k)
      (a + j • d)) = (s.q : ℝ) ^ 2 * ∑ i, A i ^ 2 := by
    simpa [A] using hn 0 (by omega)
  have hgapNat : z + 1 ≤ z' := by omega
  have hzcast : (z : ℝ) + 1 ≤ (z' : ℝ) := by exact_mod_cast hgapNat
  have hgap : (1 : ℝ) ≤ (z' : ℝ) - z := by linarith
  have hunit' : |eta| < 1 := by
    calc
      |eta| < 1 / ((z' : ℝ) - z) := heta
      _ ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < (z' : ℝ) - z)).2 hgap
  have hunit : |eta| ≤ 1 := le_of_lt hunit'
  refine ⟨step, eta, heta, hunit, ?_⟩
  intro w hw
  have hanch := carry_quadratic_anchored_pair_identity
    (s.q : ℝ) (z : ℝ) (z' : ℝ) (w : ℝ) A step
    (by exact_mod_cast hzz') hband'
  dsimp [eta] at hanch
  rcases hanch with ⟨_, hformula⟩
  rw [hn w hw, hbase]
  exact hformula

/-- On a heavy return class, an actual perturbation key occurs at most twice.
The return-class affine lift lets the same geometric packing argument used for
ordinary progression keys apply even when the return gap does not divide the
dilation. -/
theorem OneNinthOuterChoice.heavyReturn_returnClass_key_fiber_card_le_two
    {k : ℕ} (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) (hscale : fixedScale k < k)
    (hinj : Function.Injective (fun z : Fin k =>
      (a + j • d) + (z.val : CyclicGroup s.q s.D) * (h • d)))
    (key : (Fin s.D → s.mesh.Label) × ℤ) :
    (Finset.univ.filter fun z : Fin k =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + (z.val : CyclicGroup s.q s.D) * (h • d)) = key).card ≤ 2 := by
  classical
  let S := Finset.univ.filter fun z : Fin k =>
    perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + (z.val : CyclicGroup s.q s.D) * (h • d)) = key
  let position : Fin k → CyclicGroup s.q s.D := fun z =>
    (a + j • d) + (z.val : CyclicGroup s.q s.D) * (h • d)
  let box : Fin k → (Fin s.D → s.mesh.Label) := fun z =>
    secondBox s.mesh s.q s.D (oneNinthSourceDilation k) (position z)
  let point : Fin k → Vec s.D := fun z =>
    scaledYRep s.q s.D (oneNinthSourceDilation k) (position z)
  have hq : 0 < s.q := by have hs := s.two_le; omega
  have hunit := s.runCode_dilation_coprime hscale
  have hkey : ∀ z ∈ S, geometricKey box point z = key := by
    intro z hz
    have hzkey := (Finset.mem_filter.mp hz).2
    change geometricKey (secondBox s.mesh s.q s.D (oneNinthSourceDilation k))
      (scaledYRep s.q s.D (oneNinthSourceDilation k)) (position z) = key
    exact hzkey
  have hsep : (S : Set (Fin k)).Pairwise fun z z' =>
      1 ≤ distSq (point z) (point z') := by
    intro z hz z' hz' hne
    have hposNe :
        ((a + j • d) + (z.val : CyclicGroup s.q s.D) * (h • d)) ≠
        ((a + j • d) + (z'.val : CyclicGroup s.q s.D) * (h • d)) := by
      intro heq
      exact hne (hinj heq)
    have hsep' := yRep_squared_separation hq hunit hposNe
    change 1 ≤ distSq (scaledYRep s.q s.D (oneNinthSourceDilation k)
      (position z)) (scaledYRep s.q s.D (oneNinthSourceDilation k) (position z'))
    simpa [position, distSq, scaledYRep, oneNinthSourceDilation] using hsep'
  obtain ⟨B, hB⟩ := OneNinthOuterChoice.heavyReturn_returnClass_affine s R hk
  apply same_geometricKey_card_le_two S (fun z => (z.val : ℝ)) box point key
    hkey hsep
    (fun i => (s.q : ℝ) * yRep s.q s.D (oneNinthSourceDilation k)
      (a + j • d) i)
    (fun i => (s.q : ℝ) * B i)
  intro z hz
  funext i
  change (s.q : ℝ) * yRep s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + (z.val : CyclicGroup s.q s.D) * (h • d)) i =
    (s.q : ℝ) * yRep s.q s.D (oneNinthSourceDilation k)
      (a + j • d) i + (z.val : ℝ) * ((s.q : ℝ) * B i)
  have hmul : (z.val : CyclicGroup s.q s.D) * (h • d) = z.val • (h • d) := by
    simp [nsmul_eq_mul]
  rw [hmul, hB z.val z.isLt]
  ring

/-- The return-class key-fiber bound applies automatically to every nonzero
original progression direction: the heavy-return gap is positive and smaller
than the base prime, so multiplying the direction by that gap preserves
nonzeroness and the return progression is injective for `k` terms. -/
theorem OneNinthOuterChoice.heavyReturn_returnClass_key_fiber_card_le_two_of_direction_ne
    {k : ℕ} (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) (hscale : fixedScale k < k) (hd : d ≠ 0)
    (key : (Fin s.D → s.mesh.Label) × ℤ) :
    (Finset.univ.filter fun z : Fin k =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + (z.val : CyclicGroup s.q s.D) * (h • d)) = key).card ≤ 2 := by
  have hgapPos : 0 < h := R.gap_pos
  have hgapLe : h ≤ k := by
    have hh := R.gap_le
    omega
  have hgapPrime : h < s.P := by
    have hP := s.prime_lower
    omega
  have hcop : Nat.Coprime h ((s.P ^ s.e) ^ s.D) :=
    ((Nat.coprime_of_lt_prime (Nat.ne_of_gt hgapPos) hgapPrime s.prime).symm.pow_right s.e).pow_right s.D
  have hcopQ : Nat.Coprime h (s.q ^ s.D) := by
    rw [s.q_eq_pow]
    exact hcop
  have hu : IsUnit (h : ZMod (s.q ^ s.D)) :=
    (ZMod.isUnit_iff_coprime h (s.q ^ s.D)).mpr hcopQ
  have hmulNe : (h : CyclicGroup s.q s.D) * d ≠ 0 := by
    intro hz
    apply hd
    exact hu.mul_left_cancel (by simpa using hz)
  have hstepNe : h • d ≠ 0 := by
    simpa [nsmul_eq_mul] using hmulNe
  have hprimeBound := s.prime_lower
  have hkp : k ≤ s.P := by omega
  have hinj := prime_power_ap_injective_pow s.prime hkp
    (a + j • d) (h • d) hstepNe
  exact OneNinthOuterChoice.heavyReturn_returnClass_key_fiber_card_le_two
    s R hk hscale hinj key

/-- Every nonzero progression with an actual heavy return contains a full
length-`k` affine subprogression on its return class. The return gap is a unit
modulo the group order, so the new direction remains nonzero. -/
theorem OneNinthOuterChoice.heavyReturn_returnClass_mem_affineProgressions
    {k : ℕ} (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) (hd : d ≠ 0) :
    ((a + j • d), h • d) ∈ CyclicColoring.affineProgressions s.q s.D
      (oneNinthSourceDilation k) k := by
  have hNz : NeZero (s.q ^ s.D) := ⟨by rw [s.q_eq_pow]; exact s.qD_nonzero⟩
  have hgapPos : 0 < h := R.gap_pos
  have hgapLe : h ≤ k := by
    have hh := R.gap_le
    omega
  have hgapPrime : h < s.P := by
    have hP := s.prime_lower
    omega
  have hcop : Nat.Coprime h ((s.P ^ s.e) ^ s.D) :=
    ((Nat.coprime_of_lt_prime (Nat.ne_of_gt hgapPos) hgapPrime s.prime).symm.pow_right s.e).pow_right s.D
  have hcopQ : Nat.Coprime h (s.q ^ s.D) := by
    rw [s.q_eq_pow]
    exact hcop
  have hu : IsUnit (h : ZMod (s.q ^ s.D)) :=
    (ZMod.isUnit_iff_coprime h (s.q ^ s.D)).mpr hcopQ
  have hmulNe : (h : CyclicGroup s.q s.D) * d ≠ 0 := by
    intro hz
    apply hd
    exact hu.mul_left_cancel (by simpa using hz)
  have hstepNe : h • d ≠ 0 := by
    simpa [nsmul_eq_mul] using hmulNe
  have hB := OneNinthOuterChoice.heavyReturn_returnClass_affine s R hk
  have hmem := @CyclicColoring.mem_affineProgressions s.q s.D
    (oneNinthSourceDilation k) k hNz (a + j • d, h • d)
  apply hmem.2
  refine ⟨hstepNe, ?_⟩
  obtain ⟨B, hB⟩ := hB
  refine ⟨(fun i => yRep s.q s.D (oneNinthSourceDilation k)
      (a + j • d) i), B, ?_⟩
  intro z
  have hmul : (z.val : CyclicGroup s.q s.D) * (h • d) = z.val • (h • d) := by
    simp [nsmul_eq_mul]
  rw [hmul]
  exact hB z.val z.isLt

/-- A heavy return's dilated endpoint displacement is strictly smaller than
one inverse return-length. This is the small per-coordinate rounding error
used when converting the real return path into integer carries. -/
theorem OneNinthOuterChoice.actual_return_dilated_x_displacement_lt_inverse_gap
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (i : Fin s.D) :
    |(oneNinthSourceDilation k : ℝ) *
        (xRep s.q s.D (a + (j + h) • d) i -
          xRep s.q s.D (a + j • d) i)| < 1 / (h : ℝ) := by
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hMle : (M : ℝ) ≤ (k : ℝ) / 2 := by
    have hc : 2 * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMscale
    linarith
  have hhle : (h : ℝ) ≤ k := by
    have hhbound := R.gap_le
    have hhcast : (h : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hhbound
    linarith
  have hhpos : (0 : ℝ) < h := by exact_mod_cast R.gap_pos
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkSq : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hkpos
  have hrate := R.y_rate i
  rw [hH] at hrate
  rw [← R.dilation_eq i]
  calc
    |yRep s.q s.D (oneNinthSourceDilation k)
        (a + (j + h) • d) i -
      yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i|
        ≤ 4 * (M : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ) := hrate
    _ ≤ 2 / (k : ℝ) ^ 2 := by
      have hMbound : 4 * (M : ℝ) ≤ 2 * (k : ℝ) := by linarith
      have hnonneg : 0 ≤ 1 / (k : ℝ) ^ 2 / (k : ℝ) := by positivity
      calc
        4 * (M : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ) =
            (4 * (M : ℝ)) * (1 / (k : ℝ) ^ 2 / (k : ℝ)) := by ring
        _ ≤ (2 * (k : ℝ)) * (1 / (k : ℝ) ^ 2 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hMbound hnonneg
        _ = 2 / (k : ℝ) ^ 2 := by field_simp
    _ < 1 / (k : ℝ) := by
      apply (div_lt_div_iff₀ hkSq (by positivity : (0 : ℝ) < (k : ℝ))).2
      nlinarith [hkR]
    _ ≤ 1 / (h : ℝ) := one_div_le_one_div_of_le hhpos hhle

/-- Weighted actual-return dilations inherit the inverse-gap bound from the
coordinatewise rounding estimate. In particular, coefficients with total
absolute mass below `h` produce a weighted displacement strictly below one. -/
theorem OneNinthOuterChoice.actual_return_weighted_dilated_x_displacement_bound
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (v : Fin s.D → ℝ) :
    |∑ i : Fin s.D, v i *
        ((oneNinthSourceDilation k : ℝ) *
          (xRep s.q s.D (a + (j + h) • d) i -
            xRep s.q s.D (a + j • d) i))| ≤
      (∑ i : Fin s.D, |v i|) / (h : ℝ) := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast R.gap_pos
  calc
    _ ≤ ∑ i : Fin s.D, |v i *
        ((oneNinthSourceDilation k : ℝ) *
          (xRep s.q s.D (a + (j + h) • d) i -
            xRep s.q s.D (a + j • d) i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin s.D, |v i| * (1 / (h : ℝ)) := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]
      have hdisp :=
        (OneNinthOuterChoice.actual_return_dilated_x_displacement_lt_inverse_gap
          s hMscale hk3 R i).le
      have habs :
          |(oneNinthSourceDilation k : ℝ) *
            (xRep s.q s.D (a + (j + h) • d) i -
              xRep s.q s.D (a + j • d) i)| ≤ 1 / (h : ℝ) := hdisp
      exact mul_le_mul_of_nonneg_left habs (abs_nonneg (v i))
    _ = (∑ i : Fin s.D, |v i|) / (h : ℝ) := by
      rw [← Finset.sum_mul]
      ring

/-- The return-rate estimate gives a sharper coordinate error of order
`k⁻²`, before using the cruder inverse-gap rounding bound. -/
theorem OneNinthOuterChoice.actual_return_weighted_dilated_x_displacement_kSq_bound
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (v : Fin s.D → ℝ) :
    |∑ i : Fin s.D, v i *
        ((oneNinthSourceDilation k : ℝ) *
          (xRep s.q s.D (a + (j + h) • d) i -
            xRep s.q s.D (a + j • d) i))| ≤
      (∑ i : Fin s.D, |v i|) * (2 / (k : ℝ) ^ 2) := by
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hMbound : 4 * (M : ℝ) ≤ 2 * (k : ℝ) := by
    have hc : 2 * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMscale
    linarith
  calc
    _ ≤ ∑ i : Fin s.D, |v i *
        ((oneNinthSourceDilation k : ℝ) *
          (xRep s.q s.D (a + (j + h) • d) i -
            xRep s.q s.D (a + j • d) i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin s.D, |v i| * (2 / (k : ℝ) ^ 2) := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]
      have hrate := R.y_rate i
      rw [hH] at hrate
      have hdisp :
          |(oneNinthSourceDilation k : ℝ) *
            (xRep s.q s.D (a + (j + h) • d) i -
              xRep s.q s.D (a + j • d) i)| ≤ 2 / (k : ℝ) ^ 2 := by
        rw [← R.dilation_eq i]
        calc
          |yRep s.q s.D (oneNinthSourceDilation k)
              (a + (j + h) • d) i -
            yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i|
              ≤ 4 * (M : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ) := hrate
          _ ≤ 2 / (k : ℝ) ^ 2 := by
            have hnonneg : 0 ≤ 1 / (k : ℝ) ^ 2 / (k : ℝ) := by positivity
            calc
              _ = (4 * (M : ℝ)) * (1 / (k : ℝ) ^ 2 / (k : ℝ)) := by ring
              _ ≤ (2 * (k : ℝ)) * (1 / (k : ℝ) ^ 2 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hMbound hnonneg
              _ = 2 / (k : ℝ) ^ 2 := by field_simp
      exact mul_le_mul_of_nonneg_left hdisp (abs_nonneg (v i))
    _ = (∑ i : Fin s.D, |v i|) * (2 / (k : ℝ) ^ 2) := by
      rw [← Finset.sum_mul]

/-- For actual basis forms with coefficients bounded by the return length,
the weighted dilated displacement is below one once the ambient dimension is
less than half the progression length. -/
theorem OneNinthOuterChoice.actual_return_bounded_form_displacement_lt_one
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (v : Fin s.D → ℝ)
    (hv : ∀ i, |v i| ≤ (h : ℝ))
    (hD : 2 * s.D < k) :
    |∑ i : Fin s.D, v i *
        ((oneNinthSourceDilation k : ℝ) *
          (xRep s.q s.D (a + (j + h) • d) i -
            xRep s.q s.D (a + j • d) i))| < 1 := by
  have hbound := OneNinthOuterChoice.actual_return_weighted_dilated_x_displacement_kSq_bound
    s hMscale hk3 R v
  have hh_le_k : (h : ℝ) ≤ (k : ℝ) := by
    have hh := R.gap_le
    have hhR : (h : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hh
    have hMR : 2 * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMscale
    linarith
  have hsum : (∑ i : Fin s.D, |v i|) ≤ (s.D : ℝ) * (h : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin s.D, (h : ℝ) := Finset.sum_le_sum fun i hi => hv i
      _ = (s.D : ℝ) * (h : ℝ) := by simp
  have hDreal : 2 * (s.D : ℝ) < (k : ℝ) := by exact_mod_cast hD
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsmall : ((s.D : ℝ) * (h : ℝ)) * (2 / (k : ℝ) ^ 2) < 1 := by
    have hMul : (s.D : ℝ) * (h : ℝ) ≤ (s.D : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hh_le_k (by positivity)
    calc
      _ ≤ ((s.D : ℝ) * (k : ℝ)) * (2 / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hMul (by positivity)
      _ = 2 * (s.D : ℝ) / (k : ℝ) := by field_simp
      _ < 1 := (div_lt_one hkpos).2 hDreal
  calc
    _ ≤ (∑ i : Fin s.D, |v i|) * (2 / (k : ℝ) ^ 2) := hbound
    _ ≤ ((s.D : ℝ) * (h : ℝ)) * (2 / (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ < 1 := hsmall

/-- The common small-mass case of the weighted return bound. -/
theorem OneNinthOuterChoice.actual_return_weighted_dilated_x_displacement_lt_one
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (v : Fin s.D → ℝ)
    (hv : (∑ i : Fin s.D, |v i|) < (h : ℝ)) :
    |∑ i : Fin s.D, v i *
        ((oneNinthSourceDilation k : ℝ) *
          (xRep s.q s.D (a + (j + h) • d) i -
            xRep s.q s.D (a + j • d) i))| < 1 := by
  have hbound := OneNinthOuterChoice.actual_return_weighted_dilated_x_displacement_bound
    s hMscale hk3 R v
  have hhpos : (0 : ℝ) < h := by exact_mod_cast R.gap_pos
  calc
    _ ≤ (∑ i : Fin s.D, |v i|) / (h : ℝ) := hbound
    _ < 1 := (div_lt_one hhpos).2 hv

theorem OneNinthOuterChoice.actual_return_carries_bounded {k : ℕ}
    (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h) :
    ∃ t : Fin s.D → ℤ,
      (∀ i, 0 ≤ t i ∧ t i < h) ∧
      ∀ n, n < h → ∀ i : Fin s.D,
        ∃ m : ℤ, -(1 : ℤ) ≤ m ∧ m ≤ (h : ℤ) - 1 ∧
          yRep s.q s.D (oneNinthSourceDilation k) (a + n • d) i =
            yRep s.q s.D (oneNinthSourceDilation k) a i +
              (n : ℝ) / h * ((t i : ℝ) +
                (oneNinthSourceDilation k : ℝ) *
                  (xRep s.q s.D (a + (j + h) • d) i -
                    xRep s.q s.D (a + j • d) i)) - m := by
  obtain ⟨pathResidue, hpathRange, _hprimitive, _xpath, ypath⟩ :=
    R.primitive_return_path (by have hq := s.two_le; omega)
  let t : Fin s.D → ℤ := fun i =>
    (oneNinthSourceDilation k : ℤ) * pathResidue i % (h : ℤ)
  have htRange : ∀ i, 0 ≤ t i ∧ t i < h := by
    intro i
    have hhZ : 0 < (h : ℤ) := by exact_mod_cast R.gap_pos
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hhZ⟩
  refine ⟨t, htRange, ?_⟩
  intro n hn i
  let u : ℝ := xRep s.q s.D (a + (j + h) • d) i -
    xRep s.q s.D (a + j • d) i
  let L : ℤ := (oneNinthSourceDilation k : ℤ) * pathResidue i
  let residual : ℝ := (oneNinthSourceDilation k : ℝ) * u
  have hresidual : |residual| < 1 / (h : ℝ) := by
    simpa [residual, u] using
      OneNinthOuterChoice.actual_return_dilated_x_displacement_lt_inverse_gap
        s hMscale hk3 R i
  have hpath : ∃ z : ℤ,
      yRep s.q s.D (oneNinthSourceDilation k) (a + n • d) i -
          yRep s.q s.D (oneNinthSourceDilation k) a i -
            (n : ℝ) / h * ((L : ℝ) + residual) = z := by
    obtain ⟨z, hz⟩ := ypath n i
    refine ⟨z, ?_⟩
    dsimp [L, residual, u]
    push_cast at hz ⊢
    convert hz using 1
    ring
  have hA : -(1 / 2 : ℝ) ≤ yRep s.q s.D (oneNinthSourceDilation k) a i ∧
      yRep s.q s.D (oneNinthSourceDilation k) a i < 1 / 2 :=
    yRep_mem s.q s.D (oneNinthSourceDilation k) a i
  have hY : -(1 / 2 : ℝ) ≤ yRep s.q s.D (oneNinthSourceDilation k) (a + n • d) i ∧
      yRep s.q s.D (oneNinthSourceDilation k) (a + n • d) i < 1 / 2 :=
    yRep_mem s.q s.D (oneNinthSourceDilation k) (a + n • d) i
  obtain ⟨t', m, ht0, hth, hmod, hmlo, hmhi, hcarry⟩ :=
    progression_carry_of_rational_path R.gap_pos hn L residual
      (yRep s.q s.D (oneNinthSourceDilation k) a i)
      (yRep s.q s.D (oneNinthSourceDilation k) (a + n • d) i)
      hpath hresidual hA hY
  have htEq : t' = t i := by simpa [t, L] using hmod
  rw [htEq] at hcarry
  exact ⟨m, hmlo, hmhi, hcarry⟩

/-- Package all coordinatewise carry choices for a heavy return into two
finite vector-valued words. This is the bounded integer-code input needed by
the subsequent rank-fiber counting argument. -/
theorem OneNinthOuterChoice.actual_return_carry_vectors {k : ℕ}
    (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h) :
    ∃ t : Fin s.D → ℤ, ∃ m : Fin h → Fin s.D → ℤ,
      (∀ i, 0 ≤ t i ∧ t i < h) ∧
      (∀ n i, -(1 : ℤ) ≤ m n i ∧ m n i ≤ (h : ℤ) - 1) ∧
      (∀ n : Fin h, ∀ i : Fin s.D,
        yRep s.q s.D (oneNinthSourceDilation k) (a + n.val • d) i =
          yRep s.q s.D (oneNinthSourceDilation k) a i +
            (n.val : ℝ) / h * ((t i : ℝ) +
              (oneNinthSourceDilation k : ℝ) *
                (xRep s.q s.D (a + (j + h) • d) i -
                  xRep s.q s.D (a + j • d) i)) - m n i) := by
  classical
  obtain ⟨t, ht, hm⟩ :=
    OneNinthOuterChoice.actual_return_carries_bounded s hMscale hk3 R
  have hM : ∀ n : Fin h, ∀ i : Fin s.D,
      ∃ m : ℤ, -(1 : ℤ) ≤ m ∧ m ≤ (h : ℤ) - 1 ∧
        yRep s.q s.D (oneNinthSourceDilation k) (a + n.val • d) i =
          yRep s.q s.D (oneNinthSourceDilation k) a i +
            (n.val : ℝ) / h * ((t i : ℝ) +
              (oneNinthSourceDilation k : ℝ) *
                (xRep s.q s.D (a + (j + h) • d) i -
                  xRep s.q s.D (a + j • d) i)) - m := by
    intro n i
    exact hm n.val n.isLt i
  choose m hmlo hmhi hcarry using hM
  refine ⟨t, m, ht, ?_, hcarry⟩
  intro n i
  exact ⟨hmlo n i, hmhi n i⟩

/-- Differences of the class-start carries, anchored at start zero, are
bounded by the return length. These are the integer vectors whose rational
span is the carry-rank parameter in the rich certificate count. -/
theorem OneNinthOuterChoice.actual_return_anchored_carries {k : ℕ}
    (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h) :
    ∃ t : Fin s.D → ℤ, ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      (∀ i, 0 ≤ t i ∧ t i < h) ∧
      (∀ n i, -(1 : ℤ) ≤ m n i ∧ m n i ≤ (h : ℤ) - 1) ∧
      (∀ n : Fin h, ∀ i : Fin s.D,
        yRep s.q s.D (oneNinthSourceDilation k) (a + n.val • d) i =
          yRep s.q s.D (oneNinthSourceDilation k) a i +
            (n.val : ℝ) / h * ((t i : ℝ) +
              (oneNinthSourceDilation k : ℝ) *
                (xRep s.q s.D (a + (j + h) • d) i -
                  xRep s.q s.D (a + j • d) i)) - m n i) := by
  obtain ⟨t, m, ht, hb, heq⟩ :=
    OneNinthOuterChoice.actual_return_carry_vectors s hMscale hk3 R
  refine ⟨t, m, ?_, ht, hb, heq⟩
  intro n i
  have hni := hb n i
  have hzero := hb ⟨0, by have hh := R.gap_pos; omega⟩ i
  omega

/-- Difference form of the actual return carry code. Subtracting the
coordinate equation at the first return position removes the base point and
exposes the bounded integer vector that controls variation along the return
class. This is an input to the still-open rank-dependent rich-event count. -/
theorem OneNinthOuterChoice.actual_return_anchored_carry_difference
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h) :
    ∃ t : Fin s.D → ℤ, ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      ∀ n : Fin h, ∀ i : Fin s.D,
        yRep s.q s.D (oneNinthSourceDilation k) (a + n.val • d) i -
            yRep s.q s.D (oneNinthSourceDilation k) a i =
          (n.val : ℝ) / h * ((t i : ℝ) +
            (oneNinthSourceDilation k : ℝ) *
              (xRep s.q s.D (a + (j + h) • d) i -
                xRep s.q s.D (a + j • d) i)) -
            ((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℝ) := by
  obtain ⟨t, m, hbound, hcarry⟩ :=
    OneNinthOuterChoice.actual_return_anchored_carries s hMscale hk3 R
  refine ⟨t, m, hbound, ?_⟩
  intro n i
  have hcarryEq := hcarry.2.2
  have hzero := hcarryEq ⟨0, by have hh := R.gap_pos; omega⟩ i
  have hn := hcarryEq n i
  simp only [Nat.cast_zero, zero_div, zero_mul, zero_nsmul,
    add_zero] at hzero
  have hmzero : (m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℝ) = 0 := by
    linarith
  rw [hn]
  push_cast
  rw [hmzero]
  ring

/-- Integer coefficient vectors bounded by the return gap have a uniformly
bounded projection onto every anchored carry difference. This is the finite
`D h²` remainder range needed when the digit-basis projections are separated
from the real carry functional in a rich-event certificate. -/
theorem OneNinthOuterChoice.actual_return_integer_weighted_carry_correction_bound
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (u : Fin s.D → ℤ) (hu : ∀ i, |u i| ≤ (h : ℤ)) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      ∀ n : Fin h,
        |∑ i : Fin s.D, (u i : ℝ) *
          ((m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i : ℤ) : ℝ)| ≤
            (s.D : ℝ) * h * h := by
  obtain ⟨_, m, hbound, _, _, _⟩ :=
    OneNinthOuterChoice.actual_return_anchored_carries s hMscale hk3 R
  refine ⟨m, hbound, ?_⟩
  intro n
  let delta : Fin s.D → ℤ := fun i =>
    m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i
  have hdelta : ∀ i, |delta i| ≤ (h : ℤ) := by
    intro i
    have hb := hbound n i
    rw [abs_le]
    exact hb
  have hdot := DigitRank.integer_dot_product_abs_le u delta hu hdelta
  have hcast : (∑ i : Fin s.D, (u i : ℝ) * (delta i : ℝ)) =
      ((∑ i : Fin s.D, u i * delta i : ℤ) : ℝ) := by
    simp [Int.cast_sum, Int.cast_mul]
  rw [hcast]
  exact_mod_cast hdot

/-- The joint values of any `r` integer basis forms, each bounded by the
actual return gap, on all anchored carry differences have at most
`(2 D h² + 1)^r` possibilities. This is the outcome-counting form of the
carry remainder bound, with no injectivity assumption on the projections. -/
theorem OneNinthOuterChoice.actual_return_bounded_carry_projection_outcomes
    {k r : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (forms : Fin r → Fin s.D → ℤ)
    (hforms : ∀ t i, |forms t i| ≤ (h : ℤ)) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      Set.ncard (Set.range (fun n t => ∑ i : Fin s.D, forms t i *
        (m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i))) ≤
          (2 * s.D * h * h + 1) ^ r := by
  obtain ⟨_, m, hbound, _, _, _⟩ :=
    OneNinthOuterChoice.actual_return_anchored_carries s hMscale hk3 R
  refine ⟨m, hbound, ?_⟩
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i
  have hdelta : ∀ n i, |delta n i| ≤ (h : ℤ) := by
    intro n i
    have hb := hbound n i
    rw [abs_le]
    exact hb
  simpa [delta] using DigitRank.bounded_integer_projection_outcomes_ncard_le
    forms hforms delta hdelta

/-- The distinct anchored carry differences on an actual heavy-return class
are controlled by their rational rank, not the ambient dimension. The
coordinates and range bound come from the geometric carry construction;
`CoordinatePivot` supplies the rank-sensitive integer-point estimate. -/
theorem OneNinthOuterChoice.actual_return_carry_difference_rank_count
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      Set.ncard (Set.range (fun n : Fin h => fun i : Fin s.D =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i)) ≤
        (2 * h + 1) ^ Module.finrank ℚ (Submodule.span ℚ
          (Set.range fun n : Fin h => fun i : Fin s.D =>
            ((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ))) := by
  obtain ⟨_, m, hbound, _, _⟩ :=
    OneNinthOuterChoice.actual_return_anchored_carries s hMscale hk3 R
  refine ⟨m, hbound, ?_⟩
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  have hcount := DigitRank.ncard_integer_range_le_span_rank (B := h) delta
    (fun n i => hbound n i)
  simpa [delta] using hcount

/-- The same actual return carry count is bounded by its source-style digit
rank, up to the single possible lost initial coordinate. -/
theorem OneNinthOuterChoice.actual_return_carry_difference_digitRank_count
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D =>
          ((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ))
      Set.ncard (Set.range (fun n : Fin h => fun i : Fin s.D =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i)) ≤
        (2 * h + 1) ^ (DigitRank.digitRank V + 1) := by
  obtain ⟨m, hbound, hcount⟩ :=
    OneNinthOuterChoice.actual_return_carry_difference_rank_count s hMscale hk3 R
  refine ⟨m, hbound, ?_⟩
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) :=
    Submodule.span ℚ (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hdim := DigitRank.finrank_le_digitRank_add_one hDpos V
  have hpower : (2 * h + 1) ^ Module.finrank ℚ V ≤
      (2 * h + 1) ^ (DigitRank.digitRank V + 1) :=
    Nat.pow_le_pow_right (by omega) hdim
  change Set.ncard (Set.range delta) ≤ (2 * h + 1) ^ (DigitRank.digitRank V + 1)
  calc
    _ ≤ (2 * h + 1) ^ Module.finrank ℚ V := by
      simpa [delta, V] using hcount
    _ ≤ (2 * h + 1) ^ (DigitRank.digitRank V + 1) := hpower

/-- The balanced representatives of successive base-q quotients of an
integer are one recursively encoded digit word. This is the concrete digit
expansion bridge for the profile's centered cyclic coordinates. -/
theorem centeredDigit_has_coord_expansion {q a : ℕ} (hq : 0 < q)
    (hqOdd : Odd q) :
    ∃ d : ℕ → ℤ,
      (∀ j, -(q / 2 : ℤ) ≤ d j ∧ d j ≤ (q / 2 : ℤ)) ∧
      ∀ n, DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) n =
        centeredDigit q a n := by
  let d : ℕ → ℤ := fun j => Classical.choose (centeredDigit_recurrence hq a j)
  have hd : ∀ j, (q : ℝ) * centeredDigit q a (j + 1) -
      centeredDigit q a j = (d j : ℝ) := by
    intro j
    exact Classical.choose_spec (centeredDigit_recurrence hq a j)
  have hbounded : ∀ j, -(q / 2 : ℤ) ≤ d j ∧ d j ≤ (q / 2 : ℤ) := by
    rcases hqOdd with ⟨m, hm⟩
    have hhalf : q / 2 = m := by omega
    have hqR : (q : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    intro j
    have hprev := centered_mem ((a : ℝ) / (q : ℝ) ^ j)
    have hnext := centered_mem ((a : ℝ) / (q : ℝ) ^ (j + 1))
    have hprev' : -(1 / 2 : ℝ) ≤ centeredDigit q a j ∧
        centeredDigit q a j < 1 / 2 := by simpa [centeredDigit] using hprev
    have hnext' : -(1 / 2 : ℝ) ≤ centeredDigit q a (j + 1) ∧
        centeredDigit q a (j + 1) < 1 / 2 := by simpa [centeredDigit] using hnext
    have hlowR : -((m : ℝ) + 1) < (d j : ℝ) := by
      have h := hd j
      nlinarith [hprev'.2, hnext'.1, hqR]
    have hhighR : (d j : ℝ) < (m : ℝ) + 1 := by
      have h := hd j
      nlinarith [hprev'.1, hnext'.2, hqR]
    have hlowI : -((m : ℤ) + 1) < d j := by exact_mod_cast hlowR
    have hhighI : d j < (m : ℤ) + 1 := by exact_mod_cast hhighR
    have hmid : -(m : ℤ) ≤ d j ∧ d j ≤ (m : ℤ) := by omega
    have hqhalf : (q / 2 : ℤ) = m := by omega
    rw [hqhalf]
    exact hmid
  refine ⟨d, hbounded, ?_⟩
  intro n
  induction n with
  | zero => simp [DigitRank.coord, centeredDigit_zero]
  | succ n ih =>
      rw [DigitRank.coord, ih]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
      have hmul := hd n
      apply (div_eq_iff hqR).2
      linarith

/-- Every actual cyclic representative coordinate is the corresponding
prefix of the same balanced digit word; no arbitrary digit sequence is
assumed. -/
theorem yRep_has_coord_expansion {q D dilation : ℕ}
    (hq : 0 < q) (hqOdd : Odd q) (n : CyclicGroup q D) :
    ∃ d : ℕ → ℤ,
      (∀ j, -(q / 2 : ℤ) ≤ d j ∧ d j ≤ (q / 2 : ℤ)) ∧
      ∀ i : Fin D,
        yRep q D dilation n i =
          DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val + 1) := by
  let a : ℕ := ((dilation : CyclicGroup q D) * n).val
  obtain ⟨d, hbound, hd⟩ := centeredDigit_has_coord_expansion
    (q := q) (a := a) hq hqOdd
  refine ⟨d, hbound, ?_⟩
  intro i
  have h := hd (i.val + 1)
  simpa [a, yRep, centeredDigit] using h.symm

/-- The two leading balanced digits of each actual cyclic representative
satisfy the corresponding pointwise coordinate identity, including the
initial-coordinate truncation. -/
theorem yRep_two_digit_expansion {q D dilation : ℕ}
    (hq : 0 < q) (hqOdd : Odd q) (n : CyclicGroup q D) :
    ∃ d : ℕ → ℤ,
      (∀ j, -(q / 2 : ℤ) ≤ d j ∧ d j ≤ (q / 2 : ℤ)) ∧
      ∀ i : Fin D,
        (q : ℝ)^2 * yRep q D dilation n i = (q : ℝ) * d i.val +
          if i.val = 0 then 0 else
            (d (i.val - 1) : ℝ) +
              DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val - 1) := by
  obtain ⟨d, hbound, hexp⟩ := yRep_has_coord_expansion hq hqOdd n
  refine ⟨d, hbound, ?_⟩
  intro i
  rw [hexp i]
  exact DigitRank.coord_two_digit_expansion (q : ℝ)
    (fun j => (d j : ℝ)) i.val (by exact_mod_cast (Nat.ne_of_gt hq))

/-- Pairing the actual representative's two leading digits with an
arbitrary coefficient vector gives the exact two-form decomposition. -/
theorem yRep_weighted_two_digit_identity {q D dilation : ℕ}
    (hq : 0 < q) (hqOdd : Odd q) (n : CyclicGroup q D)
    (v : Fin D → ℝ) :
    ∃ d : ℕ → ℤ,
      (∀ j, -(q / 2 : ℤ) ≤ d j ∧ d j ≤ (q / 2 : ℤ)) ∧
      (q : ℝ)^2 * (∑ i : Fin D, v i * yRep q D dilation n i) =
        ∑ i : Fin D, ((q : ℝ) * (v i * (d i.val : ℝ)) +
          v i * (if i.val = 0 then 0 else
            (d (i.val - 1) : ℝ) +
              DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val - 1))) := by
  obtain ⟨d, hbound, hcoord⟩ := yRep_two_digit_expansion hq hqOdd n
  refine ⟨d, hbound, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (q : ℝ)^2 * (v i * yRep q D dilation n i) =
        v i * ((q : ℝ)^2 * yRep q D dilation n i) := by ring
    _ = (q : ℝ) * (v i * (d i.val : ℝ)) +
        v i * (if i.val = 0 then 0 else
          (d (i.val - 1) : ℝ) +
            DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val - 1)) := by
      rw [hcoord i]
      ring

/-- Balanced base-`q` digits generate coordinate tails of absolute value at
most one. This bounds the residual after the two leading digit terms in the
weighted representative identity. -/
theorem coord_abs_le_one_of_balanced_digits {q : ℕ} (hq : 2 ≤ q)
    (d : ℕ → ℤ)
    (hd : ∀ j, -(q / 2 : ℤ) ≤ d j ∧ d j ≤ (q / 2 : ℤ)) :
    ∀ n, |DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) n| ≤ 1 := by
  intro n
  induction n with
  | zero => simp [DigitRank.coord]
  | succ n ih =>
      rw [DigitRank.coord]
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
      have hhalf : 2 * (q / 2 : ℤ) ≤ (q : ℤ) := by omega
      have htwice : -(q : ℤ) ≤ 2 * d n ∧ 2 * d n ≤ (q : ℤ) := by
        have hb := hd n
        omega
      have htwiceR : -(q : ℝ) ≤ 2 * (d n : ℝ) ∧
          2 * (d n : ℝ) ≤ (q : ℝ) := by exact_mod_cast htwice
      have hd' : |(d n : ℝ)| ≤ (q : ℝ) / 2 := by
        rw [abs_le]
        constructor <;> nlinarith [htwiceR.1, htwiceR.2]
      have hnum : |(d n : ℝ) + DigitRank.coord (q : ℝ)
          (fun j => (d j : ℝ)) n| ≤ (q : ℝ) / 2 + 1 := by
        calc
          _ ≤ |(d n : ℝ)| + |DigitRank.coord (q : ℝ)
              (fun j => (d j : ℝ)) n| := abs_add_le _ _
          _ ≤ (q : ℝ) / 2 + 1 := add_le_add hd' ih
      rw [abs_div, abs_of_pos hqpos]
      calc
        _ ≤ ((q : ℝ) / 2 + 1) / q := div_le_div_of_nonneg_right hnum (le_of_lt hqpos)
        _ ≤ 1 := by rw [div_le_one hqpos]; linarith

/-- The non-leading digit contribution in the weighted two-digit identity
is bounded by the `ℓ¹` size of its coefficient vector. -/
theorem yRep_weighted_two_digit_remainder_abs_le {q D : ℕ}
    (hq : 2 ≤ q) (d : ℕ → ℤ)
    (hd : ∀ j, -(q / 2 : ℤ) ≤ d j ∧ d j ≤ (q / 2 : ℤ))
    (v : Fin D → ℝ) :
    |∑ i : Fin D, v i * (if i.val = 0 then 0 else
      DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val - 1))| ≤
      ∑ i : Fin D, |v i| := by
  calc
    _ ≤ ∑ i : Fin D, |v i * (if i.val = 0 then 0 else
          DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val - 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin D, |v i| := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]
      by_cases hzero : i.val = 0
      · simp [hzero]
      · have hcoord := coord_abs_le_one_of_balanced_digits hq d hd (i.val - 1)
        simp only [hzero, ↓reduceIte]
        exact mul_le_of_le_one_right (abs_nonneg _) hcoord

/-- The same tail bound in the source convention, where the first two
coordinates are omitted and digit tails begin at index `i-2`. -/
theorem source_coord_tail_abs_le {q D : ℕ} (hq : 2 ≤ q) (d : ℕ → ℤ)
    (hd : ∀ j, -(q / 2 : ℤ) ≤ d j ∧ d j ≤ (q / 2 : ℤ))
    (v : Fin D → ℝ) :
    |∑ i : Fin D, v i * (if i.val < 2 then 0 else
      DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val - 2))| ≤
      ∑ i : Fin D, |v i| := by
  calc
    _ ≤ ∑ i : Fin D, |v i * (if i.val < 2 then 0 else
          DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val - 2))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin D, |v i| := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]
      by_cases hlt : i.val < 2
      · simp [hlt]
      · have hcoord := coord_abs_le_one_of_balanced_digits hq d hd (i.val - 2)
        simp only [hlt, ↓reduceIte]
        exact mul_le_of_le_one_right (abs_nonneg _) hcoord

/-- Reindexing the representative coordinates to the source's `Y₀=0,
Yᵢ=yRep(i-1)` convention gives the source's two shifted digit forms. The
first two coordinates are handled explicitly, so no initial digit is lost
silently. -/
theorem yRep_source_two_digit_identity {q D dilation : ℕ}
    (hq : 0 < q) (hqOdd : Odd q) (n : CyclicGroup q D)
    (v : Fin D → ℝ) :
    ∃ d : ℕ → ℤ,
      (∀ j, -(q / 2 : ℤ) ≤ d j ∧ d j ≤ (q / 2 : ℤ)) ∧
      (q : ℝ)^2 * (∑ i : Fin D, v i *
        (if i.val = 0 then 0 else
          yRep q D dilation n ⟨i.val - 1, by have hi := i.isLt; omega⟩)) =
        ∑ i : Fin D, v i *
          (if i.val = 0 then 0 else
            (q : ℝ) * (d (i.val - 1) : ℝ) +
              if i.val = 1 then 0 else
                (d (i.val - 2) : ℝ) +
                  DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val - 2)) := by
  obtain ⟨d, hbound, hcoord⟩ := yRep_two_digit_expansion
    (q := q) (D := D) (dilation := dilation) hq hqOdd n
  refine ⟨d, hbound, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · have hpos : 0 < i.val := by omega
    by_cases hi1 : i.val = 1
    · have hiEq : i = ⟨1, by omega⟩ := Fin.ext hi1
      have h := hcoord (⟨0, by omega⟩ : Fin D)
      simp at h
      rw [hiEq]
      simp
      linear_combination (v ⟨1, by omega⟩) * h
    · have h := hcoord ⟨i.val - 1, by omega⟩
      have hprev : i.val - 1 ≠ 0 := by omega
      simp [hprev] at h
      have htwo : (i.val - 1) - 1 = i.val - 2 := by omega
      simp [hi0, hi1]
      calc
        _ = v i * ((q : ℝ)^2 *
            yRep q D dilation n ⟨i.val - 1, by omega⟩) := by ring
        _ = v i * ((q : ℝ) * (d (i.val - 1) : ℝ) +
            ((d (i.val - 2) : ℝ) +
              DigitRank.coord (q : ℝ) (fun j => (d j : ℝ)) (i.val - 2))) := by
          rw [h, htwo]

/-- The actual construction modulus is odd because it is a positive power
of its odd source prime. -/
theorem OneNinthPrimeScale.q_odd {k : ℕ} (s : OneNinthPrimeScale k) :
    Odd s.q := by
  rw [s.q_eq_pow]
  have hPodd : Odd s.P := (Nat.Prime.odd_iff s.prime).2 (by
    have hk := s.k_lower
    have hP := s.prime_lower
    omega)
  exact (Nat.odd_pow_iff s.exponent_pos.ne').2 hPodd

/-- The digit expansion applies directly to every actual one-ninth cyclic
representative, with no additional parity premise. -/
theorem oneNinth_yRep_has_coord_expansion {k : ℕ}
    (s : OneNinthPrimeScale k) (n : CyclicGroup s.q s.D) :
    ∃ d : ℕ → ℤ,
      (∀ j, -(s.q / 2 : ℤ) ≤ d j ∧ d j ≤ (s.q / 2 : ℤ)) ∧
      ∀ i : Fin s.D,
        yRep s.q s.D (oneNinthSourceDilation k) n i =
          DigitRank.coord (s.q : ℝ) (fun j => (d j : ℝ)) (i.val + 1) := by
  obtain ⟨d, hbound, hexp⟩ := yRep_has_coord_expansion (q := s.q) (D := s.D)
    (dilation := oneNinthSourceDilation k)
    (by have h := s.two_le; omega) s.q_odd n
  refine ⟨d, ?_, hexp⟩
  simpa using hbound

/-- The endpoint displacement of an actual heavy return is the centered
representative of the return-step group element. Consequently its balanced
base-q digits are small, with the exact `2Hq+2H` scale required by the
source's second-projection estimate. -/
theorem OneNinthOuterChoice.actual_return_small_digit_expansion
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk64 : 64 ≤ k) :
    ∃ digits : ℕ → ℤ,
      (∀ l, l < s.D → |(digits l : ℝ)| ≤
        2 * ((s.q : ℝ) + 1) / (k : ℝ)^2) ∧
      ∀ i : Fin s.D,
        yRep s.q s.D (oneNinthSourceDilation k) (h • d) i =
          DigitRank.coord (s.q : ℝ) (fun l => (digits l : ℝ)) (i.val + 1) := by
  have hq : 0 < s.q := by have hs := s.two_le; omega
  have hkR : (64 : ℝ) ≤ k := by exact_mod_cast hk64
  have hkpos : (0 : ℝ) < k := by linarith
  have hH : s.mesh.H = 1 / (k : ℝ)^2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hM : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
    have hnat : k / 2 * 2 ≤ k := Nat.div_mul_le_self k 2
    have hreal : ((k / 2 : ℕ) : ℝ) * 2 ≤ (k : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hdelta : ∀ i : Fin s.D,
      |yRep s.q s.D (oneNinthSourceDilation k) (a + (j + h) • d) i -
        yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i| ≤
          2 / (k : ℝ)^2 := by
    intro i
    have hrate := R.y_rate i
    rw [hH] at hrate
    have hbound : 4 * ((k / 2 : ℕ) : ℝ) *
        (1 / (k : ℝ)^2) / (k : ℝ) ≤ 2 / (k : ℝ)^2 := by
      have hfactor : 0 ≤ (1 / (k : ℝ)^2) / (k : ℝ) := by positivity
      calc
        4 * ((k / 2 : ℕ) : ℝ) * (1 / (k : ℝ)^2) / (k : ℝ) =
            (4 * ((k / 2 : ℕ) : ℝ)) * ((1 / (k : ℝ)^2) / (k : ℝ)) := by ring
        _ ≤ (2 * (k : ℝ)) * ((1 / (k : ℝ)^2) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hfactor
        _ = 2 / (k : ℝ)^2 := by field_simp
    exact hrate.trans hbound
  have hindex : ∀ i : Fin s.D,
      a + (j + h) • d = (a + j • d) + h • d := by
    intro i
    rw [add_nsmul]
    simp [add_assoc]
  have hreturn : ∀ i : Fin s.D,
      yRep s.q s.D (oneNinthSourceDilation k) (h • d) i =
        yRep s.q s.D (oneNinthSourceDilation k) (a + (j + h) • d) i -
          yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i := by
    intro i
    obtain ⟨z, hz⟩ := yRep_add_congr hq (oneNinthSourceDilation k)
      (a + j • d) (h • d) i
    rw [← hindex i] at hz
    have hsmall : |(yRep s.q s.D (oneNinthSourceDilation k)
        (a + (j + h) • d) i -
        yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i) -
        yRep s.q s.D (oneNinthSourceDilation k) (h • d) i| < 1 := by
      have hy := yRep_mem s.q s.D (oneNinthSourceDilation k) (h • d) i
      have hle : |yRep s.q s.D (oneNinthSourceDilation k)
          (a + (j + h) • d) i -
          yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i| ≤
            2 / (k : ℝ)^2 := hdelta i
      have htiny : 2 / (k : ℝ)^2 < 1 / 2 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hkpos)]
        nlinarith [hkR]
      have hle' := abs_le.mp hle
      rw [abs_lt]
      constructor <;> nlinarith [hy.1, hy.2, hle'.1, hle'.2, htiny]
    have hz' : (yRep s.q s.D (oneNinthSourceDilation k)
        (a + (j + h) • d) i -
        yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i) -
        yRep s.q s.D (oneNinthSourceDilation k) (h • d) i = (z : ℝ) := by
      linarith
    have hzsmall : |(z : ℝ)| < 1 := by rw [← hz']; exact hsmall
    have hz0 : z = 0 := integer_eq_zero_of_abs_lt_one hzsmall
    rw [hz0] at hz'
    have hzero :
        (yRep s.q s.D (oneNinthSourceDilation k)
          (a + (j + h) • d) i -
          yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i) -
          yRep s.q s.D (oneNinthSourceDilation k) (h • d) i = 0 := by
      simpa using hz'
    exact (sub_eq_zero.mp hzero).symm
  obtain ⟨digits, hdigit, hexp⟩ :=
    oneNinth_yRep_has_coord_expansion s (h • d)
  refine ⟨digits, ?_, hexp⟩
  intro l hl
  have hcoord : ∀ i : Fin s.D,
      |yRep s.q s.D (oneNinthSourceDilation k) (h • d) i| ≤
        2 / (k : ℝ)^2 := by
    intro i
    rw [hreturn i]
    exact hdelta i
  have hqR : (0 : ℝ) < s.q := by exact_mod_cast hq
  let i : Fin s.D := ⟨l, hl⟩
  have hstep := DigitRank.coord_step (s.q : ℝ)
    (fun n => (digits n : ℝ)) l (by positivity)
  have hcur := hexp i
  have hprev : |DigitRank.coord (s.q : ℝ)
      (fun n => (digits n : ℝ)) l| ≤ 2 / (k : ℝ)^2 := by
    by_cases hzero : l = 0
    · simp [hzero, DigitRank.coord]
      positivity
    · have hlt : l - 1 < s.D := by omega
      have hprevcoord := hexp ⟨l - 1, hlt⟩
      have hprevbound := hcoord ⟨l - 1, hlt⟩
      have hval : l - 1 + 1 = l := by omega
      rw [hprevcoord, hval] at hprevbound
      exact hprevbound
  have hcurbound : |DigitRank.coord (s.q : ℝ)
      (fun n => (digits n : ℝ)) (l + 1)| ≤ 2 / (k : ℝ)^2 := by
    have hc := hcoord i
    rw [hcur] at hc
    simpa [i] using hc
  have hdigit_eq : (digits l : ℝ) =
      (s.q : ℝ) * DigitRank.coord (s.q : ℝ)
        (fun n => (digits n : ℝ)) (l + 1) -
        DigitRank.coord (s.q : ℝ) (fun n => (digits n : ℝ)) l := by
    linarith [hstep]
  rw [hdigit_eq]
  calc
    _ ≤ |(s.q : ℝ) * DigitRank.coord (s.q : ℝ)
        (fun n => (digits n : ℝ)) (l + 1)| +
        |DigitRank.coord (s.q : ℝ) (fun n => (digits n : ℝ)) l| := abs_sub _ _
    _ ≤ (s.q : ℝ) * (2 / (k : ℝ)^2) + 2 / (k : ℝ)^2 := by
      rw [abs_mul, abs_of_pos hqR]
      exact add_le_add (mul_le_mul_of_nonneg_left hcurbound (le_of_lt hqR)) hprev
    _ = 2 * ((s.q : ℝ) + 1) / (k : ℝ)^2 := by ring

/-- The actual return-step digit word satisfies the source `q/8` second
projection bound for every integer coefficient form bounded by the return
gap. This instantiates the generic estimate with the concrete cyclic return
vector, rather than assuming an abstract balanced digit sequence. -/
theorem OneNinthOuterChoice.actual_return_small_digit_projection_lt_q_eighth
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk64 : 64 ≤ k) (hdim : 32 * s.D < k)
    (forms : Fin s.D → ℤ) (hforms : ∀ i, |forms i| ≤ (h : ℤ)) :
    ∃ digits : Fin s.D → ℤ,
      (∀ i, |(digits i : ℝ)| ≤ 2 * ((s.q : ℝ) + 1) / (k : ℝ)^2) ∧
      |∑ i : Fin s.D, (forms i : ℝ) * (digits i : ℝ)| < (s.q : ℝ) / 8 := by
  obtain ⟨digits, hdigits, _hexp⟩ :=
    OneNinthOuterChoice.actual_return_small_digit_expansion s R hk64
  let digitsFin : Fin s.D → ℤ := fun i => digits i.val
  have hdigitsFin : ∀ i, |(digitsFin i : ℝ)| ≤
      2 * ((s.q : ℝ) + 1) / (k : ℝ)^2 := by
    intro i
    exact hdigits i.val i.isLt
  have hhalf : 2 * (k / 2) ≤ k := by
    have hnat : (k / 2) * 2 ≤ k := Nat.div_mul_le_self k 2
    omega
  have hgap : h ≤ k := by
    have hreturn := R.gap_le
    omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hqNat := s.two_le
  have hqpos : (0 : ℝ) < s.q := by exact_mod_cast (show 0 < s.q by omega)
  have hqone : (1 : ℝ) ≤ s.q := by exact_mod_cast (show 1 ≤ s.q by omega)
  have hgapR : (h : ℝ) ≤ k := by exact_mod_cast hgap
  have hdimR : 32 * (s.D : ℝ) < k := by exact_mod_cast hdim
  let B : ℝ := 2 * ((s.q : ℝ) + 1) / (k : ℝ)^2
  have hsum : |∑ i : Fin s.D, (forms i : ℝ) * (digitsFin i : ℝ)| ≤
      (s.D : ℝ) * (h : ℝ) * B := by
    calc
      _ ≤ ∑ i : Fin s.D, |(forms i : ℝ) * (digitsFin i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin s.D, (h : ℝ) * B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        have hform : |(forms i : ℝ)| ≤ (h : ℝ) := by exact_mod_cast hforms i
        exact mul_le_mul hform (hdigitsFin i) (abs_nonneg _) (by positivity)
      _ = (s.D : ℝ) * (h : ℝ) * B := by simp [mul_assoc, B]
  have hcoarse : (s.D : ℝ) * (h : ℝ) * B ≤
      2 * (s.D : ℝ) * ((s.q : ℝ) + 1) / k := by
    have hfrac : (h : ℝ) / k ≤ 1 := by
      rw [div_le_iff₀ hkpos]
      nlinarith [hgapR]
    have hfactor : (s.D : ℝ) * ((s.q : ℝ) + 1) / k * (2 * (h : ℝ) / k) =
        (s.D : ℝ) * (h : ℝ) * B := by
      dsimp [B]
      field_simp [ne_of_gt hkpos]
    rw [← hfactor]
    calc
      (s.D : ℝ) * ((s.q : ℝ) + 1) / k * (2 * (h : ℝ) / k) ≤
          (s.D : ℝ) * ((s.q : ℝ) + 1) / k * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          2 * (h : ℝ) / k = 2 * ((h : ℝ) / k) := by ring
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hfrac (by norm_num)
          _ = 2 := by ring
      _ = 2 * (s.D : ℝ) * ((s.q : ℝ) + 1) / k := by ring
  have hratio : 2 * (s.D : ℝ) * ((s.q : ℝ) + 1) / k ≤
      4 * (s.D : ℝ) * s.q / k := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hkpos)
    nlinarith [hqone]
  have hstrict : 4 * (s.D : ℝ) * s.q / k < (s.q : ℝ) / 8 := by
    rw [div_lt_iff₀ hkpos]
    have hmul := mul_lt_mul_of_pos_right hdimR hqpos
    nlinarith [hmul]
  have hproj := lt_of_le_of_lt (hsum.trans hcoarse |>.trans hratio) hstrict
  exact ⟨digitsFin, hdigitsFin, hproj⟩

/-- One actual balanced return-digit vector simultaneously obeys the `q/8`
second-projection bound for an entire finite family of bounded forms. This
keeps the digit data fixed while passing to the independent-form projection
code. -/
theorem OneNinthOuterChoice.actual_return_family_small_digit_projection_lt_q_eighth
    {k r : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk64 : 64 ≤ k) (hdim : 32 * s.D < k)
    (forms : Fin r → Fin s.D → ℤ)
    (hforms : ∀ t i, |forms t i| ≤ (h : ℤ)) :
    ∃ digits : Fin s.D → ℤ,
      (∀ i, |(digits i : ℝ)| ≤ 2 * ((s.q : ℝ) + 1) / (k : ℝ)^2) ∧
      ∀ t, |∑ i : Fin s.D, (forms t i : ℝ) * (digits i : ℝ)| <
        (s.q : ℝ) / 8 := by
  obtain ⟨digits, hdigits, _hexp⟩ :=
    OneNinthOuterChoice.actual_return_small_digit_expansion s R hk64
  let digitsFin : Fin s.D → ℤ := fun i => digits i.val
  have hdigitsFin : ∀ i, |(digitsFin i : ℝ)| ≤
      2 * ((s.q : ℝ) + 1) / (k : ℝ)^2 := by
    intro i
    exact hdigits i.val i.isLt
  have hgap : h ≤ k := by
    have hreturn := R.gap_le
    omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hqpos : (0 : ℝ) < s.q := by
    exact_mod_cast (show 0 < s.q by have hs := s.two_le; omega)
  have hgapR : (h : ℝ) ≤ k := by exact_mod_cast hgap
  have hdimR : 32 * (s.D : ℝ) < k := by exact_mod_cast hdim
  have hqone : (1 : ℝ) ≤ s.q := by
    exact_mod_cast (show 1 ≤ s.q by have hs := s.two_le; omega)
  refine ⟨digitsFin, hdigitsFin, ?_⟩
  intro t
  have hsum : |∑ i : Fin s.D, (forms t i : ℝ) * (digitsFin i : ℝ)| ≤
      (s.D : ℝ) * (h : ℝ) * (2 * ((s.q : ℝ) + 1) / (k : ℝ)^2) := by
    calc
      _ ≤ ∑ i : Fin s.D, |(forms t i : ℝ) * (digitsFin i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin s.D,
          (h : ℝ) * (2 * ((s.q : ℝ) + 1) / (k : ℝ)^2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        have hform : |(forms t i : ℝ)| ≤ (h : ℝ) := by
          exact_mod_cast hforms t i
        exact mul_le_mul hform (hdigitsFin i) (abs_nonneg _) (by positivity)
      _ = _ := by simp [mul_assoc]
  have hfrac : (h : ℝ) / k ≤ 1 := by
    rw [div_le_iff₀ hkpos]
    linarith [hgapR]
  have hcoarse : (s.D : ℝ) * (h : ℝ) *
      (2 * ((s.q : ℝ) + 1) / k^2) ≤
      2 * (s.D : ℝ) * ((s.q : ℝ) + 1) / k := by
    have hfactor : (s.D : ℝ) * ((s.q : ℝ) + 1) / k *
        (2 * (h : ℝ) / k) = (s.D : ℝ) * (h : ℝ) *
          (2 * ((s.q : ℝ) + 1) / k^2) := by
      field_simp [ne_of_gt hkpos]
    rw [← hfactor]
    calc
      _ ≤ (s.D : ℝ) * ((s.q : ℝ) + 1) / k * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          2 * (h : ℝ) / k = 2 * ((h : ℝ) / k) := by ring
          _ ≤ 2 := by linarith [hfrac]
      _ = _ := by ring
  have hratio : 2 * (s.D : ℝ) * ((s.q : ℝ) + 1) / k ≤
      4 * (s.D : ℝ) * s.q / k := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hkpos)
    nlinarith [hqone]
  have hstrict : 4 * (s.D : ℝ) * s.q / k < (s.q : ℝ) / 8 := by
    rw [div_lt_iff₀ hkpos]
    have hmul := mul_lt_mul_of_pos_right hdimR hqpos
    nlinarith [hmul]
  exact (hsum.trans hcoarse |>.trans hratio).trans_lt hstrict

/-- An actual heavy return supplies a bounded integer basis of its shifted
carry space, and the very same basis forms have the q/8 projection bound on
one fixed actual return-digit vector. This instantiates the independent
projection forms at the geometric return rather than leaving them abstract. -/
theorem OneNinthOuterChoice.actual_return_shifted_basis_small_digit_projection
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk64 : 64 ≤ k) (hdim : 32 * s.D < k) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ forms : Fin (DigitRank.digitRank V) → Fin s.D → ℤ,
        Submodule.span ℚ (Set.range fun r => fun i => (forms r i : ℚ)) =
          DigitRank.shiftedCarrySpace V ∧
        (∀ r i, |forms r i| ≤ (h : ℤ)) ∧
        ∃ digits : Fin s.D → ℤ,
          (∀ i, |(digits i : ℝ)| ≤ 2 * ((s.q : ℝ) + 1) / (k : ℝ)^2) ∧
          ∀ r, |∑ i, (forms r i : ℝ) * (digits i : ℝ)| < (s.q : ℝ) / 8 := by
  obtain ⟨m, hbound, _⟩ :=
    OneNinthOuterChoice.actual_return_carry_difference_digitRank_count s
      (by omega : 2 * (k / 2) ≤ k)
      (by have hs := s.k_lower; omega : 3 ≤ k) R
  let delta : Fin h → Fin s.D → ℤ := fun n i =>
    m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
  let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
  have hdelta : ∀ n i, |delta n i| ≤ (h : ℤ) := by
    intro n i
    rw [abs_le]
    exact hbound n i
  obtain ⟨T, hTcard, hTspan, hTbasis⟩ :=
    DigitRank.exists_bounded_shifted_collision_basis delta hdelta
  let I : Type := {u : Fin s.D → ℚ // u ∈ T}
  let formsI : I → Fin s.D → ℤ := fun u => Classical.choose (hTbasis u.1 u.2)
  have hformsI : ∀ u i, (formsI u i : ℚ) = u.1 i := by
    intro u i
    exact (Classical.choose_spec (hTbasis u.1 u.2)).1 i
  have hboundI : ∀ u i, |formsI u i| ≤ (h : ℤ) := by
    intro u i
    exact (Classical.choose_spec (hTbasis u.1 u.2)).2 i
  have hcard : Fintype.card I = DigitRank.digitRank V := by
    simp [I, hTcard, V, delta]
  let e : I ≃ Fin (DigitRank.digitRank V) :=
    (Fintype.equivFin I).trans (Equiv.cast (congrArg Fin hcard))
  let forms : Fin (DigitRank.digitRank V) → Fin s.D → ℤ := fun r => formsI (e.symm r)
  have hformsSpan : Submodule.span ℚ
      (Set.range fun r => fun i => (forms r i : ℚ)) =
        DigitRank.shiftedCarrySpace V := by
    rw [← hTspan]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨r, rfl⟩
      apply Submodule.subset_span
      change (fun i => (formsI (e.symm r) i : ℚ)) ∈ (T : Set (Fin s.D → ℚ))
      have heq : (fun i => (formsI (e.symm r) i : ℚ)) = (e.symm r).1 :=
        funext fun i => hformsI (e.symm r) i
      exact heq ▸ (e.symm r).2
    · apply Submodule.span_le.mpr
      rintro u hu
      apply Submodule.subset_span
      refine ⟨e ⟨u, hu⟩, ?_⟩
      simpa [forms] using (funext fun i => hformsI ⟨u, hu⟩ i)
  have hforms : ∀ r i, |forms r i| ≤ (h : ℤ) := by
    intro r i
    exact hboundI (e.symm r) i
  obtain ⟨digits, hdigits, hproj⟩ :=
    OneNinthOuterChoice.actual_return_family_small_digit_projection_lt_q_eighth
      s R hk64 hdim forms hforms
  refine ⟨m, hbound, ?_⟩
  dsimp [delta, V]
  exact ⟨forms, hformsSpan, hforms, digits, hdigits, hproj⟩

/-- At a return gap longer than one, the actual affine step is exactly the
first return-point displacement plus its integer carry. This is the step-side
bridge needed before applying the source two-digit expansion to return data. -/
theorem OneNinthOuterChoice.actual_return_unit_step_carry_identity
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (hh : 1 < h) :
    ∃ t : Fin s.D → ℤ, ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hpos := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hpos := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      (∀ i : Fin s.D,
        ((t i : ℝ) + (oneNinthSourceDilation k : ℝ) *
          (xRep s.q s.D (a + (j + h) • d) i -
            xRep s.q s.D (a + j • d) i)) / h =
          yRep s.q s.D (oneNinthSourceDilation k) (a + d) i -
            yRep s.q s.D (oneNinthSourceDilation k) a i +
              (m ⟨1, by omega⟩ i : ℝ)) := by
  obtain ⟨t, m, hbound, _, _, hcarry⟩ :=
    OneNinthOuterChoice.actual_return_anchored_carries s hMscale hk3 R
  refine ⟨t, m, hbound, ?_⟩
  intro i
  have hrel := hcarry ⟨1, by omega⟩ i
  have hstep := congrArg (fun x : ℝ => x) hrel
  have hindex : a + (1 : ℕ) • d = a + d := by simp
  rw [hindex] at hstep
  simp only [Nat.cast_one] at hstep
  let slope : ℝ := (t i : ℝ) + (oneNinthSourceDilation k : ℝ) *
    (xRep s.q s.D (a + (j + h) • d) i -
      xRep s.q s.D (a + j • d) i)
  have hmul : (1 / (h : ℝ)) * slope = slope / h := by ring
  change yRep s.q s.D (oneNinthSourceDilation k) (a + d) i =
    yRep s.q s.D (oneNinthSourceDilation k) a i + (1 / (h : ℝ)) * slope -
      (m ⟨1, by omega⟩ i : ℝ) at hstep
  change slope / h =
    yRep s.q s.D (oneNinthSourceDilation k) (a + d) i -
      yRep s.q s.D (oneNinthSourceDilation k) a i +
        (m ⟨1, by omega⟩ i : ℝ)
  rw [← hmul]
  linarith

/-- The actual unit-step return projection is encoded by the two balanced
representative digit words at its endpoints, with the integer carry as the
only correction. This is the step-side two-leading-digit identity for actual
heavy returns; it does not yet count the possible outcomes. -/
theorem OneNinthOuterChoice.actual_return_step_weighted_digit_projection
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (hh : 1 < h) (v : Fin s.D → ℝ) :
    ∃ t : Fin s.D → ℤ, ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      ∃ d₀ d₁ : ℕ → ℤ,
        (∀ l, -(s.q / 2 : ℤ) ≤ d₀ l ∧ d₀ l ≤ (s.q / 2 : ℤ)) ∧
        (∀ l, -(s.q / 2 : ℤ) ≤ d₁ l ∧ d₁ l ≤ (s.q / 2 : ℤ)) ∧
        (s.q : ℝ)^2 * (∑ i : Fin s.D, v i *
          (((t i : ℝ) + (oneNinthSourceDilation k : ℝ) *
            (xRep s.q s.D (a + (j + h) • d) i -
              xRep s.q s.D (a + j • d) i)) / h)) =
          (∑ i : Fin s.D, ((s.q : ℝ) * (v i * (d₁ i.val : ℝ)) +
            v i * (if i.val = 0 then 0 else
              (d₁ (i.val - 1) : ℝ) +
                DigitRank.coord (s.q : ℝ) (fun l => (d₁ l : ℝ)) (i.val - 1)))) -
          (∑ i : Fin s.D, ((s.q : ℝ) * (v i * (d₀ i.val : ℝ)) +
            v i * (if i.val = 0 then 0 else
              (d₀ (i.val - 1) : ℝ) +
                DigitRank.coord (s.q : ℝ) (fun l => (d₀ l : ℝ)) (i.val - 1)))) +
          (s.q : ℝ)^2 * (∑ i : Fin s.D, v i *
            (m ⟨1, by omega⟩ i : ℝ)) := by
  obtain ⟨t, m, hbound, hstep⟩ :=
    OneNinthOuterChoice.actual_return_unit_step_carry_identity s hMscale hk3 R hh
  obtain ⟨d₀, hd₀, hproj₀⟩ := yRep_weighted_two_digit_identity
    (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
    (by have hq := s.two_le; omega) s.q_odd a v
  obtain ⟨d₁, hd₁, hproj₁⟩ := yRep_weighted_two_digit_identity
    (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
    (by have hq := s.two_le; omega) s.q_odd (a + d) v
  refine ⟨t, m, hbound, d₀, d₁, hd₀, hd₁, ?_⟩
  let step : Fin s.D → ℝ := fun i =>
    ((t i : ℝ) + (oneNinthSourceDilation k : ℝ) *
      (xRep s.q s.D (a + (j + h) • d) i -
        xRep s.q s.D (a + j • d) i)) / h
  have hgeom : ∑ i : Fin s.D, v i * step i =
      (∑ i : Fin s.D, v i * yRep s.q s.D (oneNinthSourceDilation k) (a + d) i) -
      (∑ i : Fin s.D, v i * yRep s.q s.D (oneNinthSourceDilation k) a i) +
      (∑ i : Fin s.D, v i * (m ⟨1, by omega⟩ i : ℝ)) := by
    calc
      _ = ∑ i : Fin s.D, (v i * yRep s.q s.D (oneNinthSourceDilation k) (a + d) i -
          v i * yRep s.q s.D (oneNinthSourceDilation k) a i +
          v i * (m ⟨1, by omega⟩ i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [step]
        rw [hstep i]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  calc
    _ = (s.q : ℝ)^2 * ((∑ i : Fin s.D,
          v i * yRep s.q s.D (oneNinthSourceDilation k) (a + d) i) -
        (∑ i : Fin s.D, v i * yRep s.q s.D (oneNinthSourceDilation k) a i) +
        (∑ i : Fin s.D, v i * (m ⟨1, by omega⟩ i : ℝ))) := by
      rw [← hgeom]
    _ = ((s.q : ℝ)^2 * ∑ i : Fin s.D,
          v i * yRep s.q s.D (oneNinthSourceDilation k) (a + d) i) -
        ((s.q : ℝ)^2 * ∑ i : Fin s.D,
          v i * yRep s.q s.D (oneNinthSourceDilation k) a i) +
        (s.q : ℝ)^2 * (∑ i : Fin s.D,
          v i * (m ⟨1, by omega⟩ i : ℝ)) := by ring
    _ = _ := by rw [hproj₁, hproj₀]

/-- For every position in an actual heavy-return class, the weighted
geometric return slope is encoded by the difference of the two endpoint
two-leading-digit projections, with the anchored integer carry difference as
the only correction. Unlike the unit-step specialization, this also covers
zero and terminal positions without a separate gap-size hypothesis. -/
theorem OneNinthOuterChoice.actual_return_weighted_digit_projection
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (v : Fin s.D → ℝ) :
    ∃ t : Fin s.D → ℤ, ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      ∀ n : Fin h, ∃ d₀ dₙ : ℕ → ℤ,
        (∀ l, -(s.q / 2 : ℤ) ≤ d₀ l ∧ d₀ l ≤ (s.q / 2 : ℤ)) ∧
        (∀ l, -(s.q / 2 : ℤ) ≤ dₙ l ∧ dₙ l ≤ (s.q / 2 : ℤ)) ∧
        (s.q : ℝ)^2 * (∑ i : Fin s.D, v i *
          ((n.val : ℝ) / h * ((t i : ℝ) +
            (oneNinthSourceDilation k : ℝ) *
              (xRep s.q s.D (a + (j + h) • d) i -
                xRep s.q s.D (a + j • d) i)))) =
          (∑ i : Fin s.D, ((s.q : ℝ) * (v i * (dₙ i.val : ℝ)) +
            v i * (if i.val = 0 then 0 else
              (dₙ (i.val - 1) : ℝ) +
                DigitRank.coord (s.q : ℝ) (fun l => (dₙ l : ℝ)) (i.val - 1)))) -
          (∑ i : Fin s.D, ((s.q : ℝ) * (v i * (d₀ i.val : ℝ)) +
            v i * (if i.val = 0 then 0 else
              (d₀ (i.val - 1) : ℝ) +
                DigitRank.coord (s.q : ℝ) (fun l => (d₀ l : ℝ)) (i.val - 1)))) +
          (s.q : ℝ)^2 * (∑ i : Fin s.D, v i *
            ((m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i : ℤ) : ℝ)) := by
  obtain ⟨t, m, hbound, hcarry⟩ :=
    OneNinthOuterChoice.actual_return_anchored_carry_difference s hMscale hk3 R
  refine ⟨t, m, hbound, ?_⟩
  intro n
  obtain ⟨d₀, hd₀, hproj₀⟩ := yRep_weighted_two_digit_identity
    (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
    (by have hq := s.two_le; omega) s.q_odd a v
  obtain ⟨dₙ, hdₙ, hprojₙ⟩ := yRep_weighted_two_digit_identity
    (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
    (by have hq := s.two_le; omega) s.q_odd (a + n.val • d) v
  refine ⟨d₀, dₙ, hd₀, hdₙ, ?_⟩
  let slope : Fin s.D → ℝ := fun i => (t i : ℝ) +
    (oneNinthSourceDilation k : ℝ) *
      (xRep s.q s.D (a + (j + h) • d) i - xRep s.q s.D (a + j • d) i)
  have hgeom : ∑ i : Fin s.D, v i * ((n.val : ℝ) / h * slope i) =
      (∑ i : Fin s.D, v i * yRep s.q s.D (oneNinthSourceDilation k)
        (a + n.val • d) i) -
      (∑ i : Fin s.D, v i * yRep s.q s.D (oneNinthSourceDilation k) a i) +
      (∑ i : Fin s.D, v i * ((m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i : ℤ) : ℝ)) := by
    calc
      _ = ∑ i : Fin s.D, (v i * yRep s.q s.D (oneNinthSourceDilation k)
            (a + n.val • d) i -
          v i * yRep s.q s.D (oneNinthSourceDilation k) a i +
          v i * ((m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i : ℤ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hn := hcarry n i
        dsimp [slope]
        rw [← mul_sub, hn]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  calc
    _ = (s.q : ℝ)^2 * ((∑ i : Fin s.D, v i *
          yRep s.q s.D (oneNinthSourceDilation k) (a + n.val • d) i) -
        (∑ i : Fin s.D, v i *
          yRep s.q s.D (oneNinthSourceDilation k) a i) +
        (∑ i : Fin s.D, v i *
          ((m n i - m ⟨0, by have hp := R.gap_pos; omega⟩ i : ℤ) : ℝ))) := by
      rw [← hgeom]
    _ = _ := by
      rw [← hprojₙ, ← hproj₀]
      ring

/-- Start-side projection digits are available for each actual return carry
vector: the geometric carry witness and its anchored integer differences are
paired with the exact source-indexed two-form expansion at the progression
start. -/
theorem OneNinthOuterChoice.actual_return_start_digit_projection
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h) :
    ∃ t : Fin s.D → ℤ, ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      (∀ n : Fin h, ∀ i : Fin s.D,
        yRep s.q s.D (oneNinthSourceDilation k) (a + n.val • d) i =
          yRep s.q s.D (oneNinthSourceDilation k) a i +
            (n.val : ℝ) / h * ((t i : ℝ) +
              (oneNinthSourceDilation k : ℝ) *
                (xRep s.q s.D (a + (j + h) • d) i -
                  xRep s.q s.D (a + j • d) i)) - m n i) ∧
      ∀ n : Fin h, ∃ digits : ℕ → ℤ,
        (∀ l, -(s.q / 2 : ℤ) ≤ digits l ∧ digits l ≤ (s.q / 2 : ℤ)) ∧
        (s.q : ℝ)^2 * (∑ i : Fin s.D,
          ((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℝ) *
            (if i.val = 0 then 0 else
              yRep s.q s.D (oneNinthSourceDilation k) a
                ⟨i.val - 1, by have hi := i.isLt; omega⟩)) =
          ∑ i : Fin s.D,
            ((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℝ) *
              (if i.val = 0 then 0 else
                (s.q : ℝ) * (digits (i.val - 1) : ℝ) +
                  if i.val = 1 then 0 else
                    (digits (i.val - 2) : ℝ) +
                      DigitRank.coord (s.q : ℝ)
                        (fun l => (digits l : ℝ)) (i.val - 2)) := by
  obtain ⟨t, m, hbound, ht, hb, hcarry⟩ :=
    OneNinthOuterChoice.actual_return_anchored_carries s hMscale hk3 R
  refine ⟨t, m, hbound, hcarry, ?_⟩
  intro n
  exact yRep_source_two_digit_identity
    (q := s.q) (D := s.D) (dilation := oneNinthSourceDilation k)
    (by have hs := s.two_le; omega) s.q_odd a
    (fun i => ((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℝ))

/-- In an actual heavy return, the source-indexed two-leading-digit
expansion leaves a tail of size at most `D*h` when paired with any anchored
carry difference. This is the bounded-error term in the ranked start-point
certificate. -/
theorem OneNinthOuterChoice.actual_return_start_digit_tail_bound
    {k : ℕ} (s : OneNinthPrimeScale k)
    {M : ℕ} (hMscale : 2 * M ≤ k) (hk3 : 3 ≤ k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      ∀ n : Fin h, ∃ digits : ℕ → ℤ,
        (∀ l, -(s.q / 2 : ℤ) ≤ digits l ∧ digits l ≤ (s.q / 2 : ℤ)) ∧
        |∑ i : Fin s.D,
          ((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℝ) *
            (if i.val < 2 then 0 else
              DigitRank.coord (s.q : ℝ) (fun l => (digits l : ℝ)) (i.val - 2))| ≤
          (s.D : ℝ) * h := by
  obtain ⟨t, m, hbound, hrest⟩ :=
    OneNinthOuterChoice.actual_return_start_digit_projection s hMscale hk3 R
  rcases hrest with ⟨_, hdigits⟩
  refine ⟨m, hbound, ?_⟩
  intro n
  obtain ⟨digits, hdigits, _⟩ := hdigits n
  refine ⟨digits, hdigits, ?_⟩
  calc
    _ ≤ ∑ i : Fin s.D,
        |((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℝ) *
          (if i.val < 2 then 0 else
            DigitRank.coord (s.q : ℝ) (fun l => (digits l : ℝ)) (i.val - 2))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin s.D, (h : ℝ) := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]
      have hdelta := hbound n i
      have hdeltaReal :
          |((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℝ)| ≤ h := by
        rw [abs_le]
        constructor
        · exact_mod_cast hdelta.1
        · exact_mod_cast hdelta.2
      have htail := coord_abs_le_one_of_balanced_digits
        (by have hs := s.two_le; omega) digits hdigits (i.val - 2)
      by_cases hzero : i.val < 2
      · simp [hzero]
      · simp only [hzero, ↓reduceIte]
        calc
          |((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℝ)| *
              |DigitRank.coord (s.q : ℝ) (fun l => (digits l : ℝ)) (i.val - 2)| ≤
              |((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left htail (abs_nonneg _)
          _ ≤ h := by simpa using hdeltaReal
    _ = (s.D : ℝ) * h := by simp

/-- Actual integer forms whose coefficients are bounded by the heavy-return
 gap have dilated endpoint error below one once the ambient dimension is
 smaller than half the progression length. -/
theorem oneNinth_actual_heavyReturn_integer_form_dilated_error_lt_one
    {k h m : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (forms : Fin m → Fin s.D → ℤ)
    (hforms : ∀ r i, |forms r i| ≤ (h : ℤ))
    (hD : 2 * s.D < k) (r : Fin m) :
    |∑ i : Fin s.D, (forms r i : ℝ) *
        ((oneNinthSourceDilation k : ℝ) *
          (xRep s.q s.D (a + (j + h) • d) i -
            xRep s.q s.D (a + j • d) i))| < 1 := by
  have hformsReal : ∀ i, |(forms r i : ℝ)| ≤ (h : ℝ) := by
    intro i
    exact_mod_cast hforms r i
  exact OneNinthOuterChoice.actual_return_bounded_form_displacement_lt_one
    s (by omega) (by have hs := s.k_lower; omega) R
    (fun i => (forms r i : ℝ)) hformsReal hD

/-- The two-leading-digit identity for the actual one-ninth representatives. -/
theorem oneNinth_yRep_two_digit_expansion {k : ℕ}
    (s : OneNinthPrimeScale k) (n : CyclicGroup s.q s.D) :
    ∃ d : ℕ → ℤ,
      (∀ j, -(s.q / 2 : ℤ) ≤ d j ∧ d j ≤ (s.q / 2 : ℤ)) ∧
      ∀ i : Fin s.D,
        (s.q : ℝ)^2 * yRep s.q s.D (oneNinthSourceDilation k) n i =
          (s.q : ℝ) * d i.val + if i.val = 0 then 0 else
            (d (i.val - 1) : ℝ) +
              DigitRank.coord (s.q : ℝ) (fun j => (d j : ℝ)) (i.val - 1) := by
  exact yRep_two_digit_expansion (by have h := s.two_le; omega) s.q_odd n

/-- Package the actual-return shifted basis with both source-side ingredients:
one fixed balanced digit vector has small projections on every basis form, and
all balanced start-digit projection codes have the digit-rank bound. This is
still a counting input, not yet the rich-event certificate/probability bound. -/
theorem OneNinthOuterChoice.actual_heavyReturn_basis_projection_package
    {k : ℕ} (s : OneNinthPrimeScale k)
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {hU : 0 < oneNinthSourceUniformCount s} {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk64 : 64 ≤ k) (hdim : 32 * s.D < k) :
    ∃ m : Fin h → Fin s.D → ℤ,
      (∀ n i, -(h : ℤ) ≤ m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ∧
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i ≤ (h : ℤ)) ∧
      let delta : Fin h → Fin s.D → ℤ := fun n i =>
        m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i
      let V : Submodule ℚ (Fin s.D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin h => fun i : Fin s.D => (delta n i : ℚ))
      ∃ forms : Fin (DigitRank.digitRank V) → Fin s.D → ℤ,
        Submodule.span ℚ (Set.range fun r => fun i => (forms r i : ℚ)) =
          DigitRank.shiftedCarrySpace V ∧
        LinearIndependent ℚ (fun r i => (forms r i : ℚ)) ∧
        (∃ J : Finset (Fin s.D), J.card = DigitRank.digitRank V ∧
          ∀ x y : Fin (DigitRank.digitRank V) → ℚ,
            (∀ i ∈ J, ∑ r, x r * (forms r i : ℚ) =
              ∑ r, y r * (forms r i : ℚ)) → x = y) ∧
        (∀ r i, |forms r i| ≤ (h : ℤ)) ∧
        ∃ digits : Fin s.D → ℤ,
          (∀ i, |(digits i : ℝ)| ≤ 2 * ((s.q : ℝ) + 1) / (k : ℝ)^2) ∧
          (∀ r, |∑ i, (forms r i : ℝ) * (digits i : ℝ)| < (s.q : ℝ) / 8) ∧
          Set.ncard (Set.range (fun y : {y : Fin s.D → ℤ //
            ∀ i, |y i| ≤ (s.q / 2 : ℤ)} =>
              fun r => ∑ i, forms r i * y.1 i)) ≤
            (2 * s.D * h * (s.q / 2) + 1) ^ DigitRank.digitRank V := by
  obtain ⟨m, hbound, hdata⟩ :=
    OneNinthOuterChoice.actual_return_shifted_basis_small_digit_projection
      s R hk64 hdim
  refine ⟨m, hbound, ?_⟩
  dsimp
  rcases hdata with ⟨forms, hspan, hforms, digits, hdigits, hproj⟩
  have hLI : LinearIndependent ℚ (fun r i => (forms r i : ℚ)) := by
    apply (linearIndependent_iff_card_eq_finrank_span).2
    simp only [Set.finrank]
    rw [hspan]
    change Fintype.card (Fin (DigitRank.digitRank _)) = DigitRank.digitRank _
    exact Fintype.card_fin _
  have hpivot := DigitRank.coordinate_pivot_injective
    (fun r i => (forms r i : ℚ)) hLI
  have hcode := DigitRank.digit_projection_code_ncard_le
    (D := s.D) (h := h) (q := s.q / 2)
    (m := DigitRank.digitRank
      (Submodule.span ℚ (Set.range fun n : Fin h => fun i : Fin s.D =>
        (((m n i - m ⟨0, by have hh := R.gap_pos; omega⟩ i : ℤ) : ℚ)))))
    forms hforms
  exact ⟨forms, hspan, hLI, hpivot, hforms, digits, hdigits, hproj, hcode⟩

/-- A finite family of repeated second-box labels yields a bounded carry path
on its global gap gcd, without assuming a repeated *full* label. This is the
box-only carry input needed for rich progressions whose centered
representatives are not affine. -/
theorem secondBox_return_family_finset_carries (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {S : Finset (ℕ × ℕ)}
    (hS : ∀ p ∈ S, p.1 < p.2 ∧ p.2 < k ∧
      secondBox mesh q D dilation (a + (p.1 : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (p.2 : CyclicGroup q D) * d))
    {seed : ℕ × ℕ} (hseed : seed ∈ S) :
    let h := S.gcd (fun p : ℕ × ℕ => p.2 - p.1)
    ∃ t : Fin D → ℤ, ∃ beta : Fin D → ℝ, ∃ m : Fin h → Fin D → ℤ,
      (∀ i, 0 ≤ t i ∧ t i < h) ∧
      (∀ i, |beta i| < 1 / (h : ℝ)) ∧
      (∀ n i, -(1 : ℤ) ≤ m n i ∧ m n i ≤ (h : ℤ) - 1) ∧
      ∀ n i, yRep q D dilation
          ((a + (seed.1 : CyclicGroup q D) * d) + n.val • d) i =
        yRep q D dilation (a + (seed.1 : CyclicGroup q D) * d) i +
          ((n.val : ℝ) / h) * ((t i : ℝ) + beta i) - m n i := by
  classical
  dsimp
  let gap : ℕ × ℕ → ℕ := fun p => p.2 - p.1
  let h := S.gcd gap
  have hseedS := hS seed hseed
  have hreturn := secondBox_return_family_finset_gcd_return mesh hq a d hsmall
    hS hseed
  have hpos : 0 < h := by
    have hdiv : h ∣ seed.2 - seed.1 := Finset.gcd_dvd hseed
    exact Nat.pos_of_dvd_of_pos hdiv (by omega)
  have hleK : h ≤ k := by
    have hdiv : h ∣ seed.2 - seed.1 := Finset.gcd_dvd hseed
    have hle : h ≤ seed.2 - seed.1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have hretK : seed.1 + h < k := by
    have hdiv : h ∣ seed.2 - seed.1 := Finset.gcd_dvd hseed
    have hle : h ≤ seed.2 - seed.1 := Nat.le_of_dvd (by omega) hdiv
    omega
  let pstar : ℕ × ℕ := (seed.1, seed.1 + h)
  have hstarGap : gap pstar = h := by
    dsimp [gap, pstar]
    omega
  have hstarS : ∀ p ∈ insert pstar S, p.1 < p.2 ∧ p.2 < k ∧
      secondBox mesh q D dilation (a + (p.1 : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (p.2 : CyclicGroup q D) * d) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · refine ⟨by dsimp [pstar]; omega, hretK, ?_⟩
      simpa [pstar] using hreturn.symm
    · exact hS p hp
  have hstarMem : pstar ∈ insert pstar S := Finset.mem_insert_self _ _
  have hGcd : (insert pstar S).gcd gap = h := by
    simp [h, gap, pstar, Finset.gcd_insert, hstarGap]
  obtain ⟨B, hB, hInt⟩ := secondBox_return_family_finset_gcd_integral
    mesh hq a d hsmall hstarS ⟨pstar, hstarMem⟩
  have hInt' (i : Fin D) :
      ∃ z : ℤ, (h : ℝ) * (B i - yRep q D dilation d i) = z := by
    simpa [hGcd, h, gap, hstarGap, gcd_eq_nat_gcd] using hInt i
  let z : Fin D → ℤ := fun i => Classical.choose (hInt' i)
  have hz (i : Fin D) :
      (h : ℝ) * (B i - yRep q D dilation d i) = (z i : ℝ) :=
    Classical.choose_spec (hInt' i)
  let L : Fin D → ℤ := fun i => -z i
  let beta : Fin D → ℝ := fun i => (h : ℝ) * B i
  have hstarSlope := hB pstar hstarMem
  have hstarBox := hstarS pstar hstarMem
  let f : ℕ → Fin D → ℝ := fun r => yRep q D dilation (a + r • d)
  have hdisp (i : Fin D) :
      f pstar.2 i - f pstar.1 i = (h : ℝ) * B i := by
    have hs := hstarSlope i
    have hgapNat : pstar.2 - pstar.1 = h := by
      simpa [gap] using hstarGap
    have hgapCast : ((pstar.2 - pstar.1 : ℕ) : ℝ) = (h : ℝ) := by
      exact_mod_cast hgapNat
    simpa [f, nsmul_eq_mul, hgapCast] using hs
  have hdispBound (i : Fin D) : |beta i| ≤ 2 * mesh.H := by
    have hb := secondBox_same_distance mesh q D dilation hstarBox.2.2.symm i
    have hb' : |f pstar.2 i - f pstar.1 i| ≤ 2 * mesh.H := by
      simpa [f, nsmul_eq_mul, abs_sub_comm] using hb
    change |(h : ℝ) * B i| ≤ 2 * mesh.H
    rw [← hdisp i]
    exact hb'
  have hsmallFrac : 2 * mesh.H < 1 / (h : ℝ) := by
    have hkNat : 0 < k := by have := hseedS; omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkNat
    have hhR : (0 : ℝ) < h := by exact_mod_cast hpos
    have hhkR : (h : ℝ) ≤ k := by exact_mod_cast hleK
    have hbase : 2 * mesh.H < 1 / (2 * (k : ℝ)) := by
      apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).2
      nlinarith [hsmall]
    have hrecip : 1 / (2 * (k : ℝ)) ≤ 1 / (h : ℝ) :=
      one_div_le_one_div_of_le hhR (by nlinarith)
    exact hbase.trans_le hrecip
  have hbetaSmall (i : Fin D) : |beta i| < 1 / (h : ℝ) :=
    (hdispBound i).trans_lt hsmallFrac
  have hLbeta (i : Fin D) : (L i : ℝ) + beta i =
      (h : ℝ) * yRep q D dilation d i := by
    dsimp [L, beta]
    push_cast
    nlinarith [hz i]
  let t : Fin D → ℤ := fun i => L i % (h : ℤ)
  let abase : CyclicGroup q D := a + (seed.1 : CyclicGroup q D) * d
  have ht (i : Fin D) : 0 ≤ t i ∧ t i < h := by
    have hhZ : 0 < (h : ℤ) := by exact_mod_cast hpos
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hhZ⟩
  have hcarry : ∀ n : Fin h, ∀ i : Fin D,
      ∃ m : ℤ, (-(1 : ℤ) ≤ m ∧ m ≤ (h : ℤ) - 1) ∧
        yRep q D dilation (abase + n.val • d) i =
          yRep q D dilation abase i +
            ((n.val : ℝ) / h) * ((t i : ℝ) + beta i) - m := by
    intro n i
    obtain ⟨w, hw⟩ := yRep_ap_congr hq dilation abase d n.val i
    have hw' : yRep q D dilation (abase + n.val • d) i -
        yRep q D dilation abase i - (n.val : ℝ) * yRep q D dilation d i = w := by
      simpa only [nsmul_eq_mul] using hw
    have hpath : ∃ w : ℤ,
        yRep q D dilation (abase + n.val • d) i -
          yRep q D dilation abase i - ((n.val : ℝ) / h) * ((L i : ℝ) + beta i) = w := by
      refine ⟨w, ?_⟩
      calc
        _ = yRep q D dilation (abase + n.val • d) i -
            yRep q D dilation abase i - (n.val : ℝ) * yRep q D dilation d i := by
          rw [hLbeta i]
          have hhR : (h : ℝ) ≠ 0 := by positivity
          field_simp
        _ = w := hw'
    have hA : -(1 / 2 : ℝ) ≤ yRep q D dilation abase i ∧
        yRep q D dilation abase i < 1 / 2 := yRep_mem q D dilation abase i
    have hY : -(1 / 2 : ℝ) ≤ yRep q D dilation (abase + n.val • d) i ∧
        yRep q D dilation (abase + n.val • d) i < 1 / 2 :=
      yRep_mem q D dilation (abase + n.val • d) i
    obtain ⟨t', m, hm0, hmh, hmod, hmlo, hmhi, hformula⟩ :=
      progression_carry_of_rational_path hpos n.isLt (L i) (beta i)
        (yRep q D dilation abase i)
        (yRep q D dilation (abase + n.val • d) i)
        hpath (hbetaSmall i) hA hY
    have htEq : t' = t i := by simpa [t] using hmod
    refine ⟨m, ⟨hmlo, hmhi⟩, ?_⟩
    simpa [htEq] using hformula
  choose m hm using hcarry
  refine ⟨t, beta, m, ?_, ?_, ?_, ?_⟩
  · exact ht
  · exact hbetaSmall
  · intro n i
    exact (hm n i).1
  · intro n i
    exact (hm n i).2

/-- A repeated second-box label supplies a carry path on the global
same-label gap gcd, not merely an endpoint return. The modulus is exactly the
one used by the collision residue classes in `FlipCover`. -/
theorem secondBox_global_gap_gcd_carries (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {seed : Fin k × Fin k} (hseed : seed.1.val < seed.2.val)
    (hseedBox : secondBox mesh q D dilation
      (a + (seed.1.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d)) :
    let box : Fin k → Fin D → mesh.Label := fun i =>
      secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
    let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0)
    ∃ t : Fin D → ℤ, ∃ beta : Fin D → ℝ, ∃ m : Fin g → Fin D → ℤ,
      (∀ i, 0 ≤ t i ∧ t i < g) ∧
      (∀ i, |beta i| < 1 / (g : ℝ)) ∧
      (∀ n i, -(1 : ℤ) ≤ m n i ∧ m n i ≤ (g : ℤ) - 1) ∧
      ∀ n i, yRep q D dilation
          ((a + (seed.1.val : CyclicGroup q D) * d) + n.val • d) i =
        yRep q D dilation (a + (seed.1.val : CyclicGroup q D) * d) i +
          (n.val : ℝ) / g * ((t i : ℝ) + beta i) - m n i := by
  classical
  let box : Fin k → Fin D → mesh.Label := fun i =>
    secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
  let S := (Finset.univ : Finset (Fin k × Fin k)).filter fun p =>
    p.1.val < p.2.val ∧ box p.1 = box p.2
  let T := Finset.image (fun p : Fin k × Fin k => (p.1.val, p.2.val)) S
  let gap : ℕ × ℕ → ℕ := fun p => p.2 - p.1
  let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
    if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
    then p.2.val - p.1.val else 0)
  have hseedT : (seed.1.val, seed.2.val) ∈ T := by
    apply Finset.mem_image.mpr
    refine ⟨seed, ?_, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, box]
    exact ⟨Fin.lt_def.mpr hseed, hseedBox⟩
  have hST : ∀ p ∈ T, p.1 < p.2 ∧ p.2 < k ∧
      secondBox mesh q D dilation (a + (p.1 : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (p.2 : CyclicGroup q D) * d) := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    have hr' := (Finset.mem_filter.mp hr).2
    exact ⟨hr'.1, r.2.isLt, by simpa [box] using hr'.2⟩
  have hg : g = T.gcd gap := by
    dsimp [g, T, S, gap, box]
    exact equalLabelPairGcd_eq_positivePairGcd (fun i : Fin k =>
      secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d))
  obtain ⟨t, beta, m, ht, hbeta, hm, hformula⟩ :=
    secondBox_return_family_finset_carries mesh hq a d hsmall hST hseedT
  have hG : T.gcd gap =
      (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
        if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
        then p.2.val - p.1.val else 0) := by
    dsimp [g] at hg
    exact hg.symm
  dsimp only
  rw [← hG]
  refine ⟨t, beta, m, ?_, ?_, ?_, ?_⟩
  · simpa [hg] using ht
  · simpa [hg] using hbeta
  · simpa [hg] using hm
  · simpa [hg] using hformula

/-- The anchored carry differences from a repeated-box family have an
exact rank-sensitive range bound. This packages the geometric carries in
the form consumed by the rich-progression rank estimate. -/
theorem secondBox_global_gap_gcd_carry_rank_count (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {seed : Fin k × Fin k} (hseed : seed.1.val < seed.2.val)
    (hseedBox : secondBox mesh q D dilation
      (a + (seed.1.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d)) :
    let box : Fin k → Fin D → mesh.Label := fun i =>
      secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
    let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0)
    ∃ m : Fin g → Fin D → ℤ,
      (∀ n i, -(g : ℤ) ≤ m n i - m ⟨0, by
        have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
        omega⟩ i ∧
        m n i - m ⟨0, by
          have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
          omega⟩ i ≤ (g : ℤ)) ∧
      let V : Submodule ℚ (Fin D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin g => fun i : Fin D =>
          (((m n i - m ⟨0, by
            have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
            omega⟩ i : ℤ) : ℚ)))
      Set.ncard (Set.range (fun n : Fin g => fun i : Fin D =>
        m n i - m ⟨0, by
          have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
          omega⟩ i)) ≤ (2 * g + 1) ^ Module.finrank ℚ V := by
  classical
  dsimp only
  obtain ⟨t, beta, m, ht, hbeta, hm, hformula⟩ :=
    secondBox_global_gap_gcd_carries mesh hq a d hsmall hseed hseedBox
  have hgpos : 0 < (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0) :=
    secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
  let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0)
  let zero : Fin g := ⟨0, hgpos⟩
  let delta : Fin g → Fin D → ℤ := fun n i => m n i - m zero i
  have hbound : ∀ n i, -(g : ℤ) ≤ delta n i ∧ delta n i ≤ (g : ℤ) := by
    intro n i
    have hn := hm n i
    have hz := hm zero i
    dsimp [g] at hn hz
    dsimp [delta]
    constructor <;> omega
  let V : Submodule ℚ (Fin D → ℚ) :=
    Submodule.span ℚ (Set.range fun n : Fin g => fun i : Fin D => (delta n i : ℚ))
  have hcount := DigitRank.ncard_integer_range_le_span_rank (B := g) delta hbound
  refine ⟨m, ?_, ?_⟩
  · intro n i
    exact hbound n i
  · change Set.ncard (Set.range delta) ≤ (2 * g + 1) ^ Module.finrank ℚ V
    simpa [delta, V] using hcount

/-- Repeated-box carry paths also provide a bounded integer basis for the
shifted carry space. This is the finite-dimensional input needed for the
rank-sensitive projection-code count on a non-full-label return family. -/
theorem secondBox_global_gap_gcd_carry_basis (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {seed : Fin k × Fin k} (hseed : seed.1.val < seed.2.val)
    (hseedBox : secondBox mesh q D dilation
      (a + (seed.1.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d)) :
    let box : Fin k → Fin D → mesh.Label := fun i =>
      secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
    let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0)
    ∃ m : Fin g → Fin D → ℤ,
      (∀ n i, -(g : ℤ) ≤ m n i - m ⟨0, by
        have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
        omega⟩ i ∧
        m n i - m ⟨0, by
          have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
          omega⟩ i ≤ (g : ℤ)) ∧
      ∃ T : Finset (Fin D → ℚ),
        T.card = DigitRank.digitRank (Submodule.span ℚ
          (Set.range fun n : Fin g => fun i : Fin D =>
            (((m n i - m ⟨0, by
              have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
              omega⟩ i : ℤ) : ℚ)))) ∧
        Submodule.span ℚ (T : Set (Fin D → ℚ)) =
          DigitRank.shiftedCarrySpace (Submodule.span ℚ
            (Set.range fun n : Fin g => fun i : Fin D =>
              (((m n i - m ⟨0, by
                have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
                omega⟩ i : ℤ) : ℚ)))) ∧
        ∀ u ∈ T, ∃ z : Fin D → ℤ,
          (∀ i, (z i : ℚ) = u i) ∧ ∀ i, |z i| ≤ (g : ℤ) := by
  classical
  dsimp only
  obtain ⟨t, beta, m, ht, hbeta, hm, hformula⟩ :=
    secondBox_global_gap_gcd_carries mesh hq a d hsmall hseed hseedBox
  have hgpos : 0 < (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0) :=
    secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
  let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0)
  let zero : Fin g := ⟨0, hgpos⟩
  let delta : Fin g → Fin D → ℤ := fun n i => m n i - m zero i
  have hbound : ∀ n i, -(g : ℤ) ≤ delta n i ∧ delta n i ≤ (g : ℤ) := by
    intro n i
    have hn := hm n i
    have hz := hm zero i
    dsimp [g] at hn hz
    dsimp [delta]
    constructor <;> omega
  have hdelta : ∀ n i, |delta n i| ≤ (g : ℤ) := by
    intro n i
    rw [abs_le]
    exact hbound n i
  let V : Submodule ℚ (Fin D → ℚ) :=
    Submodule.span ℚ (Set.range fun n : Fin g => fun i : Fin D => (delta n i : ℚ))
  obtain ⟨T, hcard, hspan, hbasis⟩ :=
    DigitRank.exists_bounded_shifted_collision_basis delta hdelta
  refine ⟨m, ?_, T, ?_, ?_, ?_⟩
  · intro n i
    exact hbound n i
  · simpa [DigitRank.digitRank, delta] using hcard
  · simpa [delta] using hspan
  · simpa [delta, V, g] using hbasis


/-- The shifted carry vectors of an arbitrary repeated-box family admit a
projection code whose number of values is controlled by the digit rank of the
actual carry-difference space. This instantiates the shifted-space code count
using the bounded basis extracted from the box-only return family. -/
theorem secondBox_global_gap_gcd_shifted_carry_projection_count (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {seed : Fin k × Fin k} (hseed : seed.1.val < seed.2.val)
    (hseedBox : secondBox mesh q D dilation
      (a + (seed.1.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d)) :
    let box : Fin k → Fin D → mesh.Label := fun i =>
      secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
    let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0)
    ∃ m : Fin g → Fin D → ℤ,
      (∀ n i, -(g : ℤ) ≤ m n i - m ⟨0, by
        have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
        omega⟩ i ∧
        m n i - m ⟨0, by
          have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
          omega⟩ i ≤ (g : ℤ)) ∧
      let delta : Fin g → Fin D → ℤ := fun n i =>
        m n i - m ⟨0, by
          have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
          omega⟩ i
      let V : Submodule ℚ (Fin D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin g => fun i : Fin D => (delta n i : ℚ))
      Set.ncard (Set.range (fun n => DigitRank.shiftOneInt D (delta n))) ≤
        (2 * D * g * g + 1) ^ DigitRank.digitRank V := by
  classical
  dsimp only
  obtain ⟨m, hbound, T, hcard, hspan, hbasis⟩ :=
    secondBox_global_gap_gcd_carry_basis mesh hq a d hsmall hseed hseedBox
  have hgpos : 0 < (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0) :=
    secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
  let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0)
  let zero : Fin g := ⟨0, hgpos⟩
  let delta : Fin g → Fin D → ℤ := fun n i => m n i - m zero i
  let V : Submodule ℚ (Fin D → ℚ) :=
    Submodule.span ℚ (Set.range fun n : Fin g => fun i : Fin D => (delta n i : ℚ))
  have hdelta : ∀ n i, |delta n i| ≤ (g : ℤ) := by
    intro n i
    rw [abs_le]
    have hn := hbound n i
    have hz := hbound zero i
    dsimp [delta, g] at hn hz ⊢
    omega
  let I : Type := {u : Fin D → ℚ // u ∈ T}
  let forms : I → Fin D → ℤ := fun u => Classical.choose (hbasis u.1 u.2)
  have hforms : ∀ u i, |forms u i| ≤ (g : ℤ) := by
    intro u i
    exact (Classical.choose_spec (hbasis u.1 u.2)).2 i
  have hforms_span : ∀ v ∈ (T : Set (Fin D → ℚ)),
      ∃ u : I, (fun i => (forms u i : ℚ)) = v := by
    intro v hv
    let u : I := ⟨v, hv⟩
    refine ⟨u, ?_⟩
    funext i
    exact (Classical.choose_spec (hbasis v hv)).1 i
  have hdelta_shift : ∀ n i,
      |DigitRank.shiftOneInt D (delta n) i| ≤ (g : ℤ) := by
    intro n i
    exact DigitRank.shiftOneInt_abs_le (delta n) (hdelta n) i
  have hdelta_span : ∀ n,
      (fun i => (DigitRank.shiftOneInt D (delta n) i : ℚ)) ∈
        Submodule.span ℚ (T : Set (Fin D → ℚ)) := by
    intro n
    rw [hspan]
    have hmem : (fun i => (delta n i : ℚ)) ∈ V :=
      Submodule.subset_span ⟨n, rfl⟩
    have hshift : DigitRank.shiftOne D (fun i => (delta n i : ℚ)) ∈
        DigitRank.shiftedCarrySpace V := by
      apply Submodule.mem_sup_left
      exact ⟨fun i => (delta n i : ℚ), hmem, rfl⟩
    rw [DigitRank.shiftOne_cast_int] at hshift
    exact hshift
  have hcount := DigitRank.bounded_span_projection_code_ncard_le_of_fintype
    (T : Set (Fin D → ℚ)) forms hforms hforms_span
    (fun n => DigitRank.shiftOneInt D (delta n)) hdelta_shift hdelta_span
  refine ⟨m, ?_, ?_⟩
  · intro n i
    exact hbound n i
  · change Set.ncard (Set.range (fun n => DigitRank.shiftOneInt D (delta n))) ≤
      (2 * D * g * g + 1) ^ DigitRank.digitRank V
    simpa [I, V, DigitRank.digitRank, hcard] using hcount

/-- The paired first and second shifted-carry vectors of a repeated-box
return family are controlled by the same digit rank, up to the single
anchoring coordinate. -/
theorem secondBox_global_gap_gcd_paired_shift_projection_count (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (hD : 0 < D)
    (a d : CyclicGroup q D) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {seed : Fin k × Fin k} (hseed : seed.1.val < seed.2.val)
    (hseedBox : secondBox mesh q D dilation
      (a + (seed.1.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d)) :
    let box : Fin k → Fin D → mesh.Label := fun i =>
      secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
    let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
      then p.2.val - p.1.val else 0)
    ∃ m : Fin g → Fin D → ℤ,
      (∀ n i, -(g : ℤ) ≤ m n i - m ⟨0, by
        have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
        omega⟩ i ∧
        m n i - m ⟨0, by
          have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
          omega⟩ i ≤ (g : ℤ)) ∧
      let delta : Fin g → Fin D → ℤ := fun n i =>
        m n i - m ⟨0, by
          have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
          omega⟩ i
      let V : Submodule ℚ (Fin D → ℚ) := Submodule.span ℚ
        (Set.range fun n : Fin g => fun i : Fin D => (delta n i : ℚ))
      Set.ncard (Set.range fun n =>
        (DigitRank.shiftOneInt D (delta n), DigitRank.shiftTwoInt D (delta n))) ≤
        (2 * g + 1) ^ (DigitRank.digitRank V + 1) := by
  obtain ⟨m, hbound, hcount⟩ :=
    secondBox_global_gap_gcd_carry_rank_count mesh hq a d hsmall hseed hseedBox
  let box : Fin k → Fin D → mesh.Label := fun i =>
    secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
  let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
    if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
    then p.2.val - p.1.val else 0)
  let zero : Fin g := ⟨0, secondBox_global_gap_gcd_pos mesh a d hseed hseedBox⟩
  let delta : Fin g → Fin D → ℤ := fun n i => m n i - m zero i
  let V : Submodule ℚ (Fin D → ℚ) :=
    Submodule.span ℚ (Set.range fun n : Fin g => fun i : Fin D => (delta n i : ℚ))
  let pair : (Fin D → ℤ) → (Fin D → ℤ) × (Fin D → ℤ) := fun z =>
    (DigitRank.shiftOneInt D z, DigitRank.shiftTwoInt D z)
  have himage : Set.range (fun n => pair (delta n)) = pair '' Set.range delta := by
    ext z
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨delta n, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
  have hcount' : Set.ncard (Set.range delta) ≤ (2 * g + 1) ^ Module.finrank ℚ V := by
    simpa [delta, V, g] using hcount
  have hdim : Module.finrank ℚ V ≤ DigitRank.digitRank V + 1 :=
    DigitRank.finrank_le_digitRank_add_one hD V
  have hpow : (2 * g + 1) ^ Module.finrank ℚ V ≤
      (2 * g + 1) ^ (DigitRank.digitRank V + 1) :=
    Nat.pow_le_pow_right (by omega) hdim
  refine ⟨m, ?_, ?_⟩
  · intro n i
    exact hbound n i
  · change Set.ncard (Set.range (fun n => pair (delta n))) ≤
      (2 * g + 1) ^ (DigitRank.digitRank V + 1)
    rw [himage]
    exact (Set.ncard_image_le).trans (hcount'.trans hpow)

/-- Weighted sums of the repeated-box carry path retain the exact integer
correction. This is the scalar bridge from the geometric carry formula to
weighted digit-projection counts; it does not assume full-label returns. -/
theorem secondBox_global_gap_gcd_weighted_carry_identity (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {seed : Fin k × Fin k} (hseed : seed.1.val < seed.2.val)
    (hseedBox : secondBox mesh q D dilation
      (a + (seed.1.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d))
    (v : Fin D → ℝ) :
    let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0)
    ∃ t : Fin D → ℤ, ∃ beta : Fin D → ℝ, ∃ m : Fin g → Fin D → ℤ,
      (∀ i, 0 ≤ t i ∧ t i < g) ∧
      (∀ i, |beta i| < 1 / (g : ℝ)) ∧
      (∀ n i, -(1 : ℤ) ≤ m n i ∧ m n i ≤ (g : ℤ) - 1) ∧
      ∀ n : Fin g,
        ∑ i : Fin D, v i * ((n.val : ℝ) / g * ((t i : ℝ) + beta i)) =
          (∑ i : Fin D, v i * yRep q D dilation
            ((a + (seed.1.val : CyclicGroup q D) * d) + n.val • d) i) -
          (∑ i : Fin D, v i * yRep q D dilation
            (a + (seed.1.val : CyclicGroup q D) * d) i) +
          (∑ i : Fin D, v i * (m n i : ℝ)) := by
  classical
  dsimp only
  obtain ⟨t, beta, m, ht, hbeta, hm, hcarry⟩ :=
    secondBox_global_gap_gcd_carries mesh hq a d hsmall hseed hseedBox
  refine ⟨t, beta, m, ht, hbeta, hm, ?_⟩
  intro n
  calc
    _ = ∑ i : Fin D,
        (v i * yRep q D dilation
            ((a + (seed.1.val : CyclicGroup q D) * d) + n.val • d) i -
          v i * yRep q D dilation (a + (seed.1.val : CyclicGroup q D) * d) i +
          v i * (m n i : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn := hcarry n i
      rw [hn]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The box-only weighted carry identity combines with the centered
representative's two-leading-digit expansion. It gives the exact digit
projection equation used by a ranked rich-event count without requiring a
repeated full label. -/
theorem secondBox_global_gap_gcd_weighted_digit_projection (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (hqOdd : Odd q)
    (a d : CyclicGroup q D) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {seed : Fin k × Fin k} (hseed : seed.1.val < seed.2.val)
    (hseedBox : secondBox mesh q D dilation
      (a + (seed.1.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d))
    (v : Fin D → ℝ) :
    let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧
          secondBox mesh q D dilation (a + (p.1.val : CyclicGroup q D) * d) =
            secondBox mesh q D dilation (a + (p.2.val : CyclicGroup q D) * d)
      then p.2.val - p.1.val else 0)
    ∃ t : Fin D → ℤ, ∃ beta : Fin D → ℝ, ∃ m : Fin g → Fin D → ℤ,
      (∀ i, 0 ≤ t i ∧ t i < g) ∧
      (∀ i, |beta i| < 1 / (g : ℝ)) ∧
      (∀ n i, -(1 : ℤ) ≤ m n i ∧ m n i ≤ (g : ℤ) - 1) ∧
      ∀ n : Fin g, ∃ d₀ dₙ : ℕ → ℤ,
        (∀ l, -(q / 2 : ℤ) ≤ d₀ l ∧ d₀ l ≤ (q / 2 : ℤ)) ∧
        (∀ l, -(q / 2 : ℤ) ≤ dₙ l ∧ dₙ l ≤ (q / 2 : ℤ)) ∧
        (q : ℝ)^2 * (∑ i : Fin D, v i *
          ((n.val : ℝ) / g * ((t i : ℝ) + beta i))) =
          (∑ i : Fin D, ((q : ℝ) * (v i * (dₙ i.val : ℝ)) +
            v i * (if i.val = 0 then 0 else
              (dₙ (i.val - 1) : ℝ) +
                DigitRank.coord (q : ℝ) (fun l => (dₙ l : ℝ)) (i.val - 1)))) -
          (∑ i : Fin D, ((q : ℝ) * (v i * (d₀ i.val : ℝ)) +
            v i * (if i.val = 0 then 0 else
              (d₀ (i.val - 1) : ℝ) +
                DigitRank.coord (q : ℝ) (fun l => (d₀ l : ℝ)) (i.val - 1)))) +
          (q : ℝ)^2 * (∑ i : Fin D, v i * (m n i : ℝ)) := by
  classical
  dsimp only
  obtain ⟨t, beta, m, ht, hbeta, hm, hweighted⟩ :=
    secondBox_global_gap_gcd_weighted_carry_identity mesh hq a d hsmall
      hseed hseedBox v
  refine ⟨t, beta, m, ht, hbeta, hm, ?_⟩
  intro n
  obtain ⟨d₀, hd₀, hproj₀⟩ := yRep_weighted_two_digit_identity
    (q := q) (D := D) (dilation := dilation) hq hqOdd
    (a + (seed.1.val : CyclicGroup q D) * d) v
  obtain ⟨dₙ, hdₙ, hprojₙ⟩ := yRep_weighted_two_digit_identity
    (q := q) (D := D) (dilation := dilation) hq hqOdd
    ((a + (seed.1.val : CyclicGroup q D) * d) + n.val • d) v
  refine ⟨d₀, dₙ, hd₀, hdₙ, ?_⟩
  calc
    _ = (q : ℝ)^2 * ((∑ i : Fin D, v i * yRep q D dilation
          ((a + (seed.1.val : CyclicGroup q D) * d) + n.val • d) i) -
        (∑ i : Fin D, v i * yRep q D dilation
          (a + (seed.1.val : CyclicGroup q D) * d) i) +
        (∑ i : Fin D, v i * (m n i : ℝ))) := by
      exact congrArg (fun x : ℝ => (q : ℝ)^2 * x) (hweighted n)
    _ = _ := by rw [← hprojₙ, ← hproj₀]; ring


/-- Any exact full-label return is in particular a return of the second-system
mesh box. This connects the heavy-label return witnesses used by the progression
argument to the box-only carry geometry below. -/
theorem IsHeavyLabelReturn.secondBox_eq_of_return
    (mesh : AdaptiveMesh) {q D dilation Ucount k M : ℕ}
    {hU : 0 < Ucount} {a d : CyclicGroup q D}
    {beta : FullLabel D (Fin Ucount) mesh.Label} {j h : ℕ}
    (R : IsHeavyLabelReturn mesh q D dilation Ucount k M hU a d beta j h) :
    secondBox mesh q D dilation (a + j • d) =
      secondBox mesh q D dilation (a + (j + h) • d) := by
  have hlabels := R.start_label.trans R.end_label.symm
  change (fun i => mesh.meshLabel (yRep q D dilation (a + j • d) i)) =
    (fun i => mesh.meshLabel (yRep q D dilation (a + (j + h) • d) i))
  simpa [literalFullLabel, nsmul_eq_mul] using congrArg Prod.snd hlabels

/-- A heavy full-label return provides a valid repeated-box seed pair for the
finite global-gcd carry construction. -/
theorem IsHeavyLabelReturn.exists_secondBox_return_seed
    (mesh : AdaptiveMesh) {q D dilation Ucount k M : ℕ}
    {hU : 0 < Ucount} {a d : CyclicGroup q D}
    {beta : FullLabel D (Fin Ucount) mesh.Label} {j h : ℕ}
    (R : IsHeavyLabelReturn mesh q D dilation Ucount k M hU a d beta j h) :
    ∃ seed : Fin k × Fin k, seed.1.val < seed.2.val ∧
      secondBox mesh q D dilation (a + (seed.1.val : CyclicGroup q D) * d) =
        secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d) := by
  refine ⟨(⟨j, R.start_lt⟩, ⟨j + h, R.end_lt⟩), ?_, ?_⟩
  · simp
    have hh := R.gap_pos
    omega
  · simpa [nsmul_eq_mul] using R.secondBox_eq_of_return mesh

/-- A heavy return supplies a concrete seed to the paired global projection
bound. Its geometric hypotheses remain explicit so the dependent count theorem
can be applied without expanding them into local lets. -/
theorem IsHeavyLabelReturn.exists_global_paired_shift_projection_count
    (mesh : AdaptiveMesh) {q D dilation Ucount k M : ℕ}
    (hq : 0 < q) (hD : 0 < D) {hU : 0 < Ucount}
    {a d : CyclicGroup q D} {beta : FullLabel D (Fin Ucount) mesh.Label}
    {j h : ℕ} (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (R : IsHeavyLabelReturn mesh q D dilation Ucount k M hU a d beta j h) :
    ∃ seed : Fin k × Fin k,
      ∃ hseed : seed.1.val < seed.2.val,
      ∃ hseedBox : secondBox mesh q D dilation
        (a + (seed.1.val : CyclicGroup q D) * d) =
        secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d),
        (let box : Fin k → Fin D → mesh.Label := fun i =>
          secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d)
         let g := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
          if p.1.val ≤ p.2.val ∧ box p.1 = box p.2
          then p.2.val - p.1.val else 0)
         ∃ m : Fin g → Fin D → ℤ,
          (∀ n i, -(g : ℤ) ≤ m n i - m ⟨0, by
            have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
            omega⟩ i ∧
            m n i - m ⟨0, by
              have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
              omega⟩ i ≤ (g : ℤ)) ∧
          let delta : Fin g → Fin D → ℤ := fun n i =>
            m n i - m ⟨0, by
              have hp := secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
              omega⟩ i
          let V : Submodule ℚ (Fin D → ℚ) := Submodule.span ℚ
            (Set.range fun n : Fin g => fun i : Fin D => (delta n i : ℚ))
          Set.ncard (Set.range fun n =>
            (DigitRank.shiftOneInt D (delta n), DigitRank.shiftTwoInt D (delta n))) ≤
            (2 * g + 1) ^ (DigitRank.digitRank V + 1)) := by
  obtain ⟨seed, hseed, hseedBox⟩ := R.exists_secondBox_return_seed mesh
  refine ⟨seed, hseed, hseedBox, ?_⟩
  exact secondBox_global_gap_gcd_paired_shift_projection_count
    mesh hq hD a d hsmall hseed hseedBox

/-- A repeated second-box return supplies an actual carry-difference space,
which in turn supplies the rank parameter for the one-ninth rich-flip split.
This is the source-side bridge from box-only returns to the finite rich-event
cover (the separate probability/counting estimate is still required). -/
theorem secondBox_return_ranked_rich_split
    (mesh : AdaptiveMesh) {q D dilation k : ℕ}
    (hq : 0 < q) (hD : 0 < D)
    (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    {seed : Fin k × Fin k} (hseed : seed.1.val < seed.2.val)
    (hseedBox : secondBox mesh q D dilation
      (a + (seed.1.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (seed.2.val : CyclicGroup q D) * d))
    {Key Band : Type*} [Fintype Key] [DecidableEq Key] [DecidableEq Band]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (rawKey : Fin k → (Fin D → mesh.Label) × Band)
    (hraw : ∀ i j, (σ i).2 = (σ j).2 → rawKey i = rawKey j)
    (hrawBox : ∀ i, (rawKey i).1 =
      secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d))
    (hmult : ∀ x, (Finset.univ.filter fun j => (σ j).2 = x).card ≤ 2)
    (hrich : (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    ∃ V : Submodule ℚ (Fin D → ℚ),
      DigitRank.digitRank V ≤ D ∧
      (Finset.univ : Finset (Fin k × Fin k)).gcd (fun x =>
        if x.1.val ≤ x.2.val ∧ (rawKey x.1).1 = (rawKey x.2).1
        then x.2.val - x.1.val else 0) =
      (Finset.univ : Finset (Fin k × Fin k)).gcd (fun x =>
        if x.1.val ≤ x.2.val ∧
            secondBox mesh q D dilation (a + (x.1.val : CyclicGroup q D) * d) =
              secondBox mesh q D dilation (a + (x.2.val : CyclicGroup q D) * d)
        then x.2.val - x.1.val else 0) ∧
      let κ : ℚ := (DigitRank.digitRank V : ℚ) / (D : ℚ)
      let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
        (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
      (∃ S : Finset Key,
        S ⊆ collisionOppositeKeys σ b
          (collisionPositionKeys σ (residueCollisionPositions
            (h := Finset.univ.gcd (fun q : Fin k × Fin k =>
              if q.1.val ≤ q.2.val ∧ (rawKey q.1).1 = (rawKey q.2).1
              then q.2.val - q.1.val else 0)) (fun j => (σ j).2))) ∧
        S.card = Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ)) ∧
        FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
          (SparsePerturbation.targetEvent σ b) ≤
            p ^ Nat.ceil (((θ : ℚ) : ℝ) * (k : ℝ))) ∨
      Nat.ceil (((fcG : ℝ) - ((θ : ℚ) : ℝ)) * (k : ℝ)) ≤
        (SparsePerturbation.oppositeKeys σ b).card := by
  obtain ⟨_t, _beta, m, _ht, _hbeta, _hm, _hformula⟩ :=
    secondBox_global_gap_gcd_carries mesh hq a d hsmall hseed hseedBox
  let g : ℕ := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun x =>
    if x.1.val ≤ x.2.val ∧
        secondBox mesh q D dilation (a + (x.1.val : CyclicGroup q D) * d) =
          secondBox mesh q D dilation (a + (x.2.val : CyclicGroup q D) * d)
    then x.2.val - x.1.val else 0)
  have hgpos : 0 < g := by
    dsimp [g]
    exact secondBox_global_gap_gcd_pos mesh a d hseed hseedBox
  let delta : Fin g → Fin D → ℤ := fun n i =>
    m n i - m ⟨0, by omega⟩ i
  let V : Submodule ℚ (Fin D → ℚ) := Submodule.span ℚ
    (Set.range fun n : Fin g => fun i : Fin D => (delta n i : ℚ))
  have hR : DigitRank.digitRank V ≤ D :=
    (DigitRank.digitRank_upper_bounds V).2
  have hmargin := fixed_rich_rank_margin hD hR
  let κ : ℚ := (DigitRank.digitRank V : ℚ) / (D : ℚ)
  let θ : ℚ := (κ * (fcCq : ℚ) + (fcGq : ℚ) * (fcBq : ℚ) -
    (2 - κ) * (fcCq : ℚ)) / (2 * (fcBq : ℚ))
  have hθ0 : 0 ≤ ((θ : ℚ) : ℝ) := by
    dsimp [θ, κ]
    exact_mod_cast hmargin.2.1.le
  have hθγQ : θ ≤ (fcGq : ℚ) := by
    dsimp [θ, κ]
    exact hmargin.2.2.1.le
  have hθγ : ((θ : ℚ) : ℝ) ≤ fcG := by
    have hcast : ((θ : ℚ) : ℝ) ≤ ((fcGq : ℚ) : ℝ) := by
      exact_mod_cast hθγQ
    exact hcast
  refine ⟨V, hR, ?_, ?_⟩
  · change (Finset.univ : Finset (Fin k × Fin k)).gcd (fun x =>
      if x.1.val ≤ x.2.val ∧ (rawKey x.1).1 = (rawKey x.2).1
      then x.2.val - x.1.val else 0) = g
    unfold g
    congr 1
    funext x
    simp only [hrawBox]
  · have hsplit := rich_flip_certificate_or_box_return_gcd_of_richness
      p hp hp1 σ b rawKey hraw hmult (fcG : ℝ) ((θ : ℚ) : ℝ)
      hθ0 hθγ hrich
    simpa [κ, θ] using hsplit


/-- A fixed real word perturbed by a common parameter with bounded
nonnegative integer slopes has only polynomially many floor words. The bound
is independent of the magnitudes of the fixed offsets. -/
theorem exists_bounded_slope_floor_word_family_local {k K : ℕ}
    (base : Fin k → ℝ) (slope : Fin k → ℕ)
    (hslope : ∀ j, slope j ≤ K) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ eta : ℝ, |eta| ≤ 1 →
        (fun j => Int.floor (base j + (slope j : ℝ) * eta)) ∈ W) ∧
      W.card ≤ 9 * (k * (2 * (K + 1)) + 1) ^ 4 := by
  classical
  let residual : Fin k → ℝ := fun j => base j - (Int.floor (base j) : ℝ)
  let f : Fin k → AffineForm 1 := fun j =>
    ⟨fun _ => (slope j : ℝ), residual j⟩
  let domain : Set (Fin 1 → ℝ) := fun x => -1 ≤ x ⟨0, by omega⟩ ∧
    x ⟨0, by omega⟩ ≤ 1
  have hres0 (j : Fin k) : 0 ≤ residual j := by
    dsimp [residual]
    exact sub_nonneg.mpr (Int.floor_le (base j))
  have hres1 (j : Fin k) : residual j ≤ 1 := by
    dsimp [residual]
    have h := Int.lt_floor_add_one (base j)
    exact (sub_le_iff_le_add).2 (by linarith)
  have hbound : ∀ x ∈ domain, ∀ j,
      -((K + 1 : ℕ) : ℝ) ≤ (f j).eval x ∧
      (f j).eval x ≤ ((K + 1 : ℕ) : ℝ) := by
    intro x hx j
    have hslope' : 0 ≤ (slope j : ℝ) ∧ (slope j : ℝ) ≤ (K : ℝ) := by
      exact ⟨by positivity, by exact_mod_cast hslope j⟩
    have heval : (f j).eval x = residual j + (slope j : ℝ) * x ⟨0, by omega⟩ := by
      simp [f, AffineForm.eval]
      ring
    rw [heval]
    push_cast
    constructor
    · have hmul : -(K : ℝ) ≤ (slope j : ℝ) * x ⟨0, by omega⟩ := by
        calc
          -(K : ℝ) ≤ -((slope j : ℝ)) := by linarith [hslope'.2]
          _ ≤ (slope j : ℝ) * x ⟨0, by omega⟩ := by nlinarith [hx.1, hslope'.1]
      have hK : -((K : ℝ) + 1) ≤ -(K : ℝ) := by linarith
      have hsum : -(K : ℝ) ≤ residual j +
          (slope j : ℝ) * x ⟨0, by omega⟩ := by linarith [hres0 j, hmul]
      exact hK.trans hsum
    · have hmul : (slope j : ℝ) * x ⟨0, by omega⟩ ≤ (K : ℝ) := by
        calc
          (slope j : ℝ) * x ⟨0, by omega⟩ ≤ (slope j : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hx.2 hslope'.1
          _ ≤ (K : ℝ) := by simpa using hslope'.2
      have hsum : residual j + (slope j : ℝ) * x ⟨0, by omega⟩ ≤
          (K : ℝ) + 1 := by nlinarith [hres1 j, hmul]
      exact hsum
  obtain ⟨W₀, hcover, hcard⟩ :=
    exists_affineFloorWord_family_signed f domain hbound
  let W := W₀.image fun w j => w j + Int.floor (base j)
  refine ⟨W, ?_, ?_⟩
  · intro eta heta
    let x : Fin 1 → ℝ := fun _ => eta
    have hx : x ∈ domain := by
      constructor
      · simpa [x] using (abs_le.mp heta).1
      · simpa [x] using (abs_le.mp heta).2
    have hword := hcover x hx
    apply Finset.mem_image.mpr
    refine ⟨(fun j => Int.floor ((f j).eval x)), hword, ?_⟩
    funext j
    have heval : (f j).eval x = residual j + (slope j : ℝ) * eta := by
      simp [f, AffineForm.eval, x]
      ring
    change Int.floor ((f j).eval x) + Int.floor (base j) = _
    rw [heval]
    have hbase : base j = residual j + (Int.floor (base j) : ℝ) := by
      change base j = base j - (Int.floor (base j) : ℝ) + (Int.floor (base j) : ℝ)
      ring
    have harg : base j + (slope j : ℝ) * eta =
        (residual j + (slope j : ℝ) * eta) + (Int.floor (base j) : ℝ) := by
      calc
        _ = (residual j + (Int.floor (base j) : ℝ)) + (slope j : ℝ) * eta :=
          congrArg (fun y : ℝ => y + (slope j : ℝ) * eta) hbase
        _ = _ := by ring
    have hfloor : Int.floor (base j + (slope j : ℝ) * eta) =
        Int.floor (residual j + (slope j : ℝ) * eta) + Int.floor (base j) := by
      rw [harg, Int.floor_add_intCast]
    rw [hfloor]
  · calc
      W.card ≤ W₀.card := Finset.card_image_le
      _ ≤ 9 * (k * (2 * (K + 1)) + 1) ^ 4 := by
        simpa using hcard

/-- The actual heavy-return anchored identity puts every band word in one
small family: the repeated-key pair supplies a single `eta` valid throughout
the return class, and the bounded-slope count removes dependence on the base
norm and quadratic coefficient. -/
theorem OneNinthOuterChoice.heavyReturn_anchored_bandWord_family {k : ℕ}
    (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) {z z' : ℕ} (hz : z < k) (hz' : z' < k)
    (hzz' : z < z')
    {key : (Fin s.D → s.mesh.Label) × ℤ}
    (hkey : perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z • (h • d)) = key)
    (hkey' : perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z' • (h • d)) = key) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ w : ℕ, w < k →
        (fun t : Fin k => Int.floor (normSq (scaledYRep s.q s.D
          (oneNinthSourceDilation k) ((a + j • d) + t.val • (h • d))))) ∈ W) ∧
      W.card ≤ 9 * (k * (2 * (k + 1)) + 1) ^ 4 := by
  obtain ⟨step, eta, _heta, hunit, hformula⟩ :=
    OneNinthOuterChoice.heavyReturn_sameKey_anchored_identity
      s R hk hz hz' hzz' hkey hkey'
  let theta := normSq (scaledYRep s.q s.D (oneNinthSourceDilation k) (a + j • d))
  let u := (s.q : ℝ) ^ 2 * ∑ i, (step i) ^ 2
  let sigma := z + z'
  let base : Fin k → ℝ := fun t => theta + (t.val : ℝ) *
    ((t.val : ℝ) - (sigma : ℝ)) * u
  let slope : Fin k → ℕ := fun t => t.val
  have hslope : ∀ t : Fin k, slope t ≤ k := fun t => t.isLt.le
  obtain ⟨W, hW, hcard⟩ :=
    exists_bounded_slope_floor_word_family_local base slope hslope
  refine ⟨W, ?_, hcard⟩
  intro w hw
  have hword := hW eta hunit
  have heq : (fun t : Fin k => Int.floor (normSq (scaledYRep s.q s.D
      (oneNinthSourceDilation k) ((a + j • d) + t.val • (h • d))))) =
      (fun t : Fin k => Int.floor (base t + (slope t : ℝ) * eta)) := by
    funext t
    rw [hformula t.val t.isLt]
    simp [base, slope, theta, u, sigma]
    ring_nf
  rw [heq]
  exact hword

/-- Prefix form of the anchored return-class band count. It charges the
floor-word family to the actual class occupancy `L`, not the ambient
progression length `k`, which is the scale needed to multiply over residue
classes. -/
theorem OneNinthOuterChoice.heavyReturn_anchored_bandWord_prefix_family
    {k L : ℕ} (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) (hL : L ≤ k) {z z' : ℕ}
    (hz : z < k) (hz' : z' < k) (hzz' : z < z')
    {key : (Fin s.D → s.mesh.Label) × ℤ}
    (hkey : perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z • (h • d)) = key)
    (hkey' : perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
      ((a + j • d) + z' • (h • d)) = key) :
    ∃ W : Finset (Fin L → ℤ),
      (fun t : Fin L => Int.floor (normSq (scaledYRep s.q s.D
        (oneNinthSourceDilation k)
        ((a + j • d) + t.val • (h • d))))) ∈ W ∧
      W.card ≤ 9 * (L * (2 * (L + 1)) + 1) ^ 4 := by
  obtain ⟨step, eta, _heta, hunit, hformula⟩ :=
    OneNinthOuterChoice.heavyReturn_sameKey_anchored_identity
      s R hk hz hz' hzz' hkey hkey'
  let theta := normSq (scaledYRep s.q s.D (oneNinthSourceDilation k) (a + j • d))
  let u := (s.q : ℝ) ^ 2 * ∑ i, (step i) ^ 2
  let sigma := z + z'
  let base : Fin L → ℝ := fun t => theta + (t.val : ℝ) *
    ((t.val : ℝ) - (sigma : ℝ)) * u
  let slope : Fin L → ℕ := fun t => t.val
  have hslope : ∀ t : Fin L, slope t ≤ L := fun t => t.isLt.le
  obtain ⟨W, hW, hcard⟩ :=
    exists_bounded_slope_floor_word_family_local base slope hslope
  refine ⟨W, ?_, hcard⟩
  have hword := hW eta hunit
  have heq : (fun t : Fin L => Int.floor (normSq (scaledYRep s.q s.D
      (oneNinthSourceDilation k) ((a + j • d) + t.val • (h • d))))) =
      (fun t : Fin L => Int.floor (base t + (slope t : ℝ) * eta)) := by
    funext t
    rw [hformula t.val (Nat.lt_of_lt_of_le t.isLt hL)]
    simp [base, slope, theta, u, sigma]
    ring_nf
  rw [heq]
  exact hword

/-- The collision-class norm expansion exposes the common quadratic and
carry parameters together with the single class error term. It is the algebraic
identity underlying the start-free rank certificate. -/
theorem collisionClass_baseNorm_expansion {D : ℕ}
    (q c sigma : ℝ) (Y T beta delta : Fin D → ℝ) :
    q ^ 2 * ∑ i, (Y i + c * (T i + beta i) - delta i) ^ 2 =
      q ^ 2 * ∑ i,
        ((Y i) ^ 2 + 2 * c * Y i * T i -
          (c ^ 2 + c * sigma) * (beta i) ^ 2 - 2 * Y i * delta i +
          c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i +
          c * (2 * (Y i + c * T i - delta i) * beta i +
            (2 * c + sigma) * (beta i) ^ 2)) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring


/-- Split the collision-class norm expansion into a shared base term and
one class-specific error. This is the scalar form of the start-free identity
used by the anchored arrangement count. -/
theorem collisionClass_baseNorm_error_split {D : ℕ}
    (q c sigma : ℝ) (Y T beta delta : Fin D → ℝ) :
    q ^ 2 * ∑ i, (Y i + c * (T i + beta i) - delta i) ^ 2 =
      q ^ 2 * ∑ i,
        ((Y i) ^ 2 + 2 * c * Y i * T i -
          (c ^ 2 + c * sigma) * (beta i) ^ 2 - 2 * Y i * delta i +
          c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i) +
        c * (q ^ 2 * ∑ i,
          (2 * (Y i + c * T i - delta i) * beta i +
            (2 * c + sigma) * (beta i) ^ 2)) := by
  rw [Finset.mul_sum]
  calc
    ∑ i, q ^ 2 * (Y i + c * (T i + beta i) - delta i) ^ 2 =
        ∑ i, (q ^ 2 * ((Y i) ^ 2 + 2 * c * Y i * T i -
          (c ^ 2 + c * sigma) * (beta i) ^ 2 - 2 * Y i * delta i +
          c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i) +
          c * (q ^ 2 * (2 * (Y i + c * T i - delta i) * beta i +
            (2 * c + sigma) * (beta i) ^ 2))) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = q ^ 2 * ∑ i,
          ((Y i) ^ 2 + 2 * c * Y i * T i -
            (c ^ 2 + c * sigma) * (beta i) ^ 2 - 2 * Y i * delta i +
            c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i) +
          c * (q ^ 2 * ∑ i,
            (2 * (Y i + c * T i - delta i) * beta i +
              (2 * c + sigma) * (beta i) ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]

/-- The class-specific error in the norm split is exactly the vertex
parameter `zeta = q^2 (2 <Y_class, beta> + sigma |beta|^2)` when
`Y_class = Y + c (T + beta) - delta`. This is the algebraic elimination
needed to turn the split into the rank-certificate parameterization. -/
theorem collisionClass_baseNorm_zeta {D : ℕ}
    (q c sigma : ℝ) (Y T beta delta : Fin D → ℝ) :
    let Yclass : Fin D → ℝ := fun i => Y i + c * (T i + beta i) - delta i
    q ^ 2 * ∑ i, (Yclass i) ^ 2 =
      q ^ 2 * ∑ i,
        ((Y i) ^ 2 + 2 * c * Y i * T i -
          (c ^ 2 + c * sigma) * (beta i) ^ 2 - 2 * Y i * delta i +
          c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i) +
        c * (q ^ 2 * ∑ i,
          (2 * Yclass i * beta i + sigma * (beta i) ^ 2)) := by
  dsimp
  rw [collisionClass_baseNorm_error_split]
  have herror :
      q ^ 2 * ∑ i, (2 * (Y i + c * T i - delta i) * beta i +
          (2 * c + sigma) * (beta i) ^ 2) =
        q ^ 2 * ∑ i,
          (2 * (Y i + c * (T i + beta i) - delta i) * beta i +
            sigma * (beta i) ^ 2) := by
    apply congrArg (fun x : ℝ => q ^ 2 * x)
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [herror]

/-- Once the carry difference is expressed in a fixed basis, the only
base-point-dependent cross term in the class norm is a linear combination of
the basis projections. This is the explicit parameter form used by the
rank-sensitive certificate count. -/
theorem collisionClass_baseNorm_basis_projection {D r : ℕ}
    (q : ℝ) (Y delta : Fin D → ℝ) (g : Fin r → ℝ)
    (v : Fin r → Fin D → ℝ)
    (hdelta : ∀ i, delta i = ∑ l, g l * v l i) :
    q ^ 2 * ∑ i, Y i * delta i =
      ∑ l, g l * (q ^ 2 * ∑ i, Y i * v l i) := by
  have hinner : ∑ i, Y i * delta i =
      ∑ i, ∑ l, g l * (Y i * v l i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdelta i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  calc
    q ^ 2 * ∑ i, Y i * delta i =
        q ^ 2 * ∑ i, ∑ l, g l * (Y i * v l i) := by rw [hinner]
    _ = q ^ 2 * ∑ l, ∑ i, g l * (Y i * v l i) := by
          rw [Finset.sum_comm]
    _ = ∑ l, g l * (q ^ 2 * ∑ i, Y i * v l i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          calc
            q ^ 2 * ∑ i, g l * (Y i * v l i) =
                ∑ i, q ^ 2 * (g l * (Y i * v l i)) := by rw [Finset.mul_sum]
            _ = ∑ i, (q ^ 2 * g l) * (Y i * v l i) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
            _ = (q ^ 2 * g l) * ∑ i, Y i * v l i := by
                  rw [← Finset.mul_sum]
            _ = g l * (q ^ 2 * ∑ i, Y i * v l i) := by ring

/-- Full start-free norm parameterization for one collision class: after
expanding the carry difference in a basis, all dependence on the base point
is through the finite list of basis projections. The remaining scalar is the
class vertex parameter `zeta`. -/
theorem collisionClass_baseNorm_rank_parameterization {D r : ℕ}
    (q c sigma : ℝ) (Y T beta delta : Fin D → ℝ)
    (g : Fin r → ℝ) (v : Fin r → Fin D → ℝ)
    (hdelta : ∀ i, delta i = ∑ l, g l * v l i) :
    let Yclass : Fin D → ℝ := fun i => Y i + c * (T i + beta i) - delta i
    q ^ 2 * ∑ i, (Yclass i) ^ 2 =
      q ^ 2 * ∑ i,
        ((Y i) ^ 2 + 2 * c * Y i * T i -
          (c ^ 2 + c * sigma) * (beta i) ^ 2 +
          c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i) -
        2 * ∑ l, g l * (q ^ 2 * ∑ i, Y i * v l i) +
        c * (q ^ 2 * ∑ i,
          (2 * (Y i + c * (T i + beta i) - delta i) * beta i +
            sigma * (beta i) ^ 2)) := by
  dsimp
  let A : Fin D → ℝ := fun i =>
    (Y i) ^ 2 + 2 * c * Y i * T i -
      (c ^ 2 + c * sigma) * (beta i) ^ 2 - 2 * Y i * delta i +
      c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i
  let A0 : Fin D → ℝ := fun i =>
    (Y i) ^ 2 + 2 * c * Y i * T i -
      (c ^ 2 + c * sigma) * (beta i) ^ 2 +
      c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i
  have hnorm := collisionClass_baseNorm_zeta q c sigma Y T beta delta
  have hproj := collisionClass_baseNorm_basis_projection q Y delta g v hdelta
  have hbase : q ^ 2 * ∑ i, A i =
      q ^ 2 * ∑ i, A0 i -
        2 * ∑ l, g l * (q ^ 2 * ∑ i, Y i * v l i) := by
    have hsum : q ^ 2 * ∑ i, A i =
        q ^ 2 * ∑ i, A0 i - 2 * (q ^ 2 * ∑ i, Y i * delta i) := by
      calc
        q ^ 2 * ∑ i, A i =
            q ^ 2 * ∑ i, (A0 i - 2 * Y i * delta i) := by
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              simp [A, A0]
              ring
        _ = q ^ 2 * ∑ i, A0 i - 2 * (q ^ 2 * ∑ i, Y i * delta i) := by
              rw [Finset.sum_sub_distrib]
              have hdouble : ∑ i, 2 * Y i * delta i =
                  2 * ∑ i, Y i * delta i := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                ring
              rw [hdouble]
              ring
    rw [hsum, hproj]
  calc
    q ^ 2 * ∑ i, (Y i + c * (T i + beta i) - delta i) ^ 2 =
        q ^ 2 * ∑ i, A i +
          c * (q ^ 2 * ∑ i,
            (2 * (Y i + c * (T i + beta i) - delta i) * beta i +
              sigma * (beta i) ^ 2)) := by
          simpa [A] using hnorm
    _ = q ^ 2 * ∑ i, A0 i -
          2 * ∑ l, g l * (q ^ 2 * ∑ i, Y i * v l i) +
          c * (q ^ 2 * ∑ i,
            (2 * (Y i + c * (T i + beta i) - delta i) * beta i +
              sigma * (beta i) ^ 2)) := by rw [hbase]
    _ = _ := by rfl

/-- The elementary polynomial estimate used to aggregate local class
codes. -/
theorem anchored_class_choice_factor_le_pow16_local (n : ℕ) (hn : 1 ≤ n) :
    4 * n ^ 2 + 10 * n + 1 ≤ 16 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num
      · have hn' : 1 ≤ n := by omega
        have hpoly : 4 * (n + 1) ^ 2 + 10 * (n + 1) + 1 ≤
            16 * (4 * n ^ 2 + 10 * n + 1) := by nlinarith
        calc
          _ ≤ 16 * (4 * n ^ 2 + 10 * n + 1) := hpoly
          _ ≤ 16 * 16 ^ n := Nat.mul_le_mul_left 16 (ih hn')
          _ = 16 ^ (n + 1) := by rw [pow_succ]; ring

/-- Multiplying the class-length anchored floor-word counts over disjoint
nonempty classes costs only `exp(O(k))`: the product is at most `16^(5k)`
whenever the class lengths sum to at most the progression length. -/
theorem product_anchored_bandWord_factors_le {k h : ℕ}
    (S : Finset (Fin h)) (L : Fin h → ℕ)
    (hpos : ∀ a ∈ S, 1 ≤ L a)
    (hsum : (∑ a ∈ S, L a) ≤ k) :
    (∏ a ∈ S, 9 * (L a * (2 * (L a + 1)) + 1) ^ 4) ≤ 16 ^ (5 * k) := by
  have hfactor (a : Fin h) (ha : a ∈ S) :
      9 * (L a * (2 * (L a + 1)) + 1) ^ 4 ≤ 16 ^ (5 * L a) := by
    have hn := hpos a ha
    have hpoly : L a * (2 * (L a + 1)) + 1 ≤
        2 * L a * (2 * L a + 5) + 1 := by nlinarith
    have hchoice : 2 * L a * (2 * L a + 5) + 1 ≤ 16 ^ (L a) := by
      have hpoly' : 2 * L a * (2 * L a + 5) + 1 =
          4 * (L a) ^ 2 + 10 * L a + 1 := by ring
      rw [hpoly']
      exact anchored_class_choice_factor_le_pow16_local (L a) hn
    have hnine : 9 ≤ 16 ^ (L a) := by
      calc
        9 ≤ 16 := by norm_num
        _ = 16 ^ 1 := by norm_num
        _ ≤ 16 ^ (L a) := Nat.pow_le_pow_right (by omega) hn
    calc
      _ ≤ 16 ^ (L a) * (16 ^ (L a)) ^ 4 := by
        apply Nat.mul_le_mul hnine
        exact Nat.pow_le_pow_left (hpoly.trans hchoice) 4
      _ = 16 ^ (5 * L a) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  have hprod :
      (∏ a ∈ S, 9 * (L a * (2 * (L a + 1)) + 1) ^ 4) ≤
        ∏ a ∈ S, 16 ^ (5 * L a) := by
    apply Finset.prod_le_prod
    · intro a _
      positivity
    · intro a ha
      exact hfactor a ha
  have hpow : (∏ a ∈ S, 16 ^ (5 * L a)) =
      16 ^ (∑ a ∈ S, 5 * L a) := by
    exact Finset.prod_pow_eq_pow_sum S (fun a => 5 * L a) 16
  calc
    _ ≤ 16 ^ (∑ a ∈ S, 5 * L a) := hprod.trans_eq hpow
    _ = 16 ^ (5 * (∑ a ∈ S, L a)) := by
      congr 1
      rw [← Finset.mul_sum]
    _ ≤ 16 ^ (5 * k) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 5 hsum)

/-- For fixed discrete box data, a dependent tuple of class band words
produces one set of literal box-band keys. Thus equal joint codes give equal
key sets, and any family of such key sets covered by `C` is bounded by the
joint code count. -/
theorem card_classKeysets_le_of_bandWordCodes
    {Box : Type*} [Fintype Box] [DecidableEq Box]
    {h : ℕ} (S : Finset (Fin h)) (L : Fin h → ℕ)
    (C : Finset (∀ a, a ∈ S → Fin (L a) → ℤ))
    (boxes : ∀ a, a ∈ S → Fin (L a) → Box)
    (P : Finset (Finset (Box × ℤ)))
    (hcover : ∀ K ∈ P, ∃ code ∈ C,
      K = S.attach.biUnion (fun a =>
        (Finset.univ : Finset (Fin (L a.val))).image (fun t =>
          (boxes a.val a.property t, code a.val a.property t)))) :
    P.card ≤ C.card := by
  classical
  let keyset : (∀ a, a ∈ S → Fin (L a) → ℤ) → Finset (Box × ℤ) :=
    fun code => S.attach.biUnion (fun a =>
      (Finset.univ : Finset (Fin (L a.val))).image (fun t =>
        (boxes a.val a.property t, code a.val a.property t)))
  have hsubset : P ⊆ C.image keyset := by
    intro K hK
    obtain ⟨code, hcode, hEq⟩ := hcover K hK
    exact Finset.mem_image.mpr ⟨code, hcode, hEq.symm⟩
  exact (Finset.card_le_card hsubset).trans Finset.card_image_le

/-- Package one local band-word family per selected collision class into a
single dependent-product code. Its cardinality has the same `16^(5k)` bound
as the product of the local families. This is the global tuple form needed
before matching these codes to the actual progression key data. -/
theorem exists_product_anchored_bandWord_code {k h : ℕ}
    (S : Finset (Fin h)) (L : Fin h → ℕ)
    (hpos : ∀ a ∈ S, 1 ≤ L a)
    (hsum : (∑ a ∈ S, L a) ≤ k)
    (W : ∀ a, Finset (Fin (L a) → ℤ))
    (hcard : ∀ a ∈ S,
      (W a).card ≤ 9 * (L a * (2 * (L a + 1)) + 1) ^ 4) :
    ∃ C : Finset (∀ a, a ∈ S → Fin (L a) → ℤ),
      (∀ code ∈ C, ∀ a (ha : a ∈ S), code a ha ∈ W a) ∧
      C.card ≤ 16 ^ (5 * k) := by
  classical
  refine ⟨S.pi W, ?_, ?_⟩
  · intro code hcode a ha
    exact (Finset.mem_pi.mp hcode) a ha
  · calc
      (S.pi W).card = ∏ a ∈ S, (W a).card := by simp
      _ ≤ ∏ a ∈ S, 9 * (L a * (2 * (L a + 1)) + 1) ^ 4 := by
        apply Finset.prod_le_prod
        · intro a _
          positivity
        · intro a ha
          exact hcard a ha
      _ ≤ 16 ^ (5 * k) := product_anchored_bandWord_factors_le S L hpos hsum

/-- Bound literal key sets by the product of class-local band-word
families once their fixed box words and joint band-word codes cover them.
This is the finite combinatorial conclusion needed for a fixed discrete
progression descriptor. -/
theorem card_classKeysets_le_of_localBandWordFamilies
    {Box : Type*} [Fintype Box] [DecidableEq Box]
    {k h : ℕ} (S : Finset (Fin h)) (L : Fin h → ℕ)
    (hpos : ∀ a ∈ S, 1 ≤ L a)
    (hsum : (∑ a ∈ S, L a) ≤ k)
    (W : ∀ a, Finset (Fin (L a) → ℤ))
    (hcard : ∀ a ∈ S,
      (W a).card ≤ 9 * (L a * (2 * (L a + 1)) + 1) ^ 4)
    (boxes : ∀ a, a ∈ S → Fin (L a) → Box)
    (P : Finset (Finset (Box × ℤ)))
    (hcover : ∀ K ∈ P, ∃ code : ∀ a, a ∈ S → Fin (L a) → ℤ,
      (∀ a (ha : a ∈ S), code a ha ∈ W a) ∧
      K = S.attach.biUnion (fun a =>
        (Finset.univ : Finset (Fin (L a.val))).image (fun t =>
          (boxes a.val a.property t, code a.val a.property t)))) :
    P.card ≤ 16 ^ (5 * k) := by
  classical
  let C : Finset (∀ a, a ∈ S → Fin (L a) → ℤ) := S.pi W
  have hCcard : C.card ≤ 16 ^ (5 * k) := by
    calc
      C.card = ∏ a ∈ S, (W a).card := by simp [C]
      _ ≤ ∏ a ∈ S, 9 * (L a * (2 * (L a + 1)) + 1) ^ 4 := by
        apply Finset.prod_le_prod
        · intro a _
          positivity
        · intro a ha
          exact hcard a ha
      _ ≤ 16 ^ (5 * k) := product_anchored_bandWord_factors_le S L hpos hsum
  have hcodecover : ∀ K ∈ P, ∃ code ∈ C,
      K = S.attach.biUnion (fun a =>
        (Finset.univ : Finset (Fin (L a.val))).image (fun t =>
          (boxes a.val a.property t, code a.val a.property t))) := by
    intro K hK
    obtain ⟨code, hcode, hKcode⟩ := hcover K hK
    refine ⟨code, ?_, hKcode⟩
    exact Finset.mem_pi.mpr hcode
  exact (card_classKeysets_le_of_bandWordCodes S L C boxes P hcodecover).trans hCcard

/-- The actual centered representative of a sufficiently small box return
is the displacement of its two endpoints, not just congruent to it. -/
theorem yRep_step_eq_of_secondBox_return (mesh : AdaptiveMesh)
    {q D dilation : ℕ} (hq : 0 < q) (n e : CyclicGroup q D)
    (hbox : secondBox mesh q D dilation (n + e) = secondBox mesh q D dilation n)
    (i : Fin D) :
    yRep q D dilation (n + e) i - yRep q D dilation n i = yRep q D dilation e i := by
  have hd := secondBox_same_distance mesh q D dilation hbox i
  have hsmall : |yRep q D dilation (n + e) i - yRep q D dilation n i| < 1 / 2 := by
    linarith [mesh.H_le]
  obtain ⟨z, hz⟩ := yRep_add_congr hq dilation n e i
  exact eq_of_centered_range_of_int_difference (abs_lt.mp hsmall).1.le (abs_lt.mp hsmall).2
    (yRep_mem q D dilation e i).1 (yRep_mem q D dilation e i).2 (z := z) (by linarith)

/-- Lemma A, R1–R2: the global equal-box gap gcd gives one small centered
step. A repeat in any residue class then forces the *whole* class onto an
affine line, including points outside the fiber of the repeated label. -/
theorem secondBox_global_gap_gcd_collision_affine (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1) (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    {i j : Fin k} (hij : i.val < j.val)
    (hbox : secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d) =
      secondBox mesh q D dilation (a + (j.val : CyclicGroup q D) * d)) :
    let box : Fin k → Fin D → mesh.Label := fun n =>
      secondBox mesh q D dilation (a + (n.val : CyclicGroup q D) * d)
    let h := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0)
    let beta := yRep q D dilation (h • d)
    0 < h ∧ h < k ∧ (∀ c, |beta c| ≤ 2 * mesh.H) ∧
      ∀ r u v : ℕ, u < v → v < k →
        secondBox mesh q D dilation ((a + r • d) + u • (h • d)) =
          secondBox mesh q D dilation ((a + r • d) + v • (h • d)) →
        ∀ n < k, yRep q D dilation ((a + r • d) + n • (h • d)) =
          fun c => yRep q D dilation (a + r • d) c + (n : ℝ) * beta c := by
  dsimp only
  let box : Fin k → Fin D → mesh.Label := fun n =>
    secondBox mesh q D dilation (a + (n.val : CyclicGroup q D) * d)
  let h := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
    if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0)
  have hhpos : 0 < h := secondBox_global_gap_gcd_pos mesh a d hij hbox
  have hhle : h ≤ j.val - i.val := secondBox_global_gap_gcd_le mesh a d hij hbox
  have hret := secondBox_global_gap_gcd_is_return mesh hq a d hsmall (seed := (i, j)) hij hbox
  change secondBox mesh q D dilation (a + (↑(i.val + h) : CyclicGroup q D) * d) =
    secondBox mesh q D dilation (a + (i.val : CyclicGroup q D) * d) at hret
  rw [cyclic_progression_index_add] at hret
  let beta := yRep q D dilation (h • d)
  have hbeta (c : Fin D) : |beta c| ≤ 2 * mesh.H := by
    dsimp [beta]
    rw [← yRep_step_eq_of_secondBox_return mesh hq _ _ hret c]
    exact secondBox_same_distance mesh q D dilation hret c
  have hhk : h < k := hhle.trans_lt ((Nat.sub_le _ _).trans_lt j.isLt)
  refine ⟨hhpos, hhk, hbeta, ?_⟩
  intro r u v huv hv hsame
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  apply mesh.short_period_cyclic_lift hq (a + r • d) (h • d) beta
  · exact fun c => ⟨0, by simp [beta]⟩
  · exact halpha
  · intro c
    have hprod := mul_le_mul_of_nonneg_left (hbeta c) (by positivity : (0 : ℝ) ≤ k)
    linarith
  · nlinarith [mul_nonneg mesh.H_pos.le (sub_nonneg.mpr hk)]
  · exact huv.ne
  · exact huv.trans hv
  · exact hv
  · exact congrFun hsame

/-- Lemma A, R4: a literal collision on a lifted residue class constrains
the class vertex, and gives its norm polynomial at every lifted position. -/
theorem perturbationKey_collisionClass_norm_expansion (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (n e : CyclicGroup q D) {u v : ℕ} (huv : u < v) (hv : v < k)
    (hkey : perturbationKey mesh q D dilation (n + u • e) =
      perturbationKey mesh q D dilation (n + v • e))
    (haff : ∀ j < k, yRep q D dilation (n + j • e) = fun i =>
      yRep q D dilation n i + (j : ℝ) * yRep q D dilation e i) :
    let A := yRep q D dilation n
    let beta := yRep q D dilation e
    let sigma : ℝ := (u : ℝ) + v
    let W := (q : ℝ) ^ 2 * ∑ i, (beta i) ^ 2
    let zeta := (q : ℝ) ^ 2 * (2 * ∑ i, A i * beta i + sigma * ∑ i, (beta i) ^ 2)
    |zeta| < 1 ∧ ∀ j < k, normSq (scaledYRep q D dilation (n + j • e)) =
      (q : ℝ) ^ 2 * (∑ i, (A i) ^ 2) + (j : ℝ) * ((j : ℝ) - sigma) * W + (j : ℝ) * zeta := by
  dsimp only
  let A := yRep q D dilation n
  let beta := yRep q D dilation e
  have hs (j : ℕ) (hj : j < k) : scaledYRep q D dilation (n + j • e) =
      fun i => (q : ℝ) * (A i + (j : ℝ) * beta i) := by
    funext i
    simp only [scaledYRep]
    rw [congrFun (haff j hj) i]
  have huvR : (u : ℝ) < v := by exact_mod_cast huv
  have hz := perturbationKey_affine_vertex_bound A beta (u : ℝ) (v : ℝ) huvR hkey rfl
    (hs u (huv.trans hv)) (hs v hv)
  refine ⟨hz.trans_le (div_le_one (sub_pos.mpr huvR) |>.mpr ?_), ?_⟩
  · have h : (u : ℝ) + 1 ≤ v := by exact_mod_cast huv
    linarith
  · intro j hj
    rw [hs j hj]
    simp only [normSq]
    have hsc : (∑ i, ((q : ℝ) * (A i + (j : ℝ) * beta i)) ^ 2) =
        (q : ℝ) ^ 2 * ∑ i, (A i + (j : ℝ) * beta i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsc, carry_quadratic_identity (q : ℝ) (j : ℝ) ((u : ℝ) + v) A beta]

/-- Equal boxes force congruent class indices for the global gap gcd. This
is the selection rule for feeding actual literal collisions to the lift. -/
theorem globalBoxGapGcd_mod_eq_of_label_eq {Box : Type*} [DecidableEq Box]
    {k : ℕ} (box : Fin k → Box) {i j : Fin k} (hij : i.val ≤ j.val) (hbox : box i = box j) :
    let h := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0)
    i.val % h = j.val % h := by
  dsimp only
  let h := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
    if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0)
  have hd : h ∣ j.val - i.val := by
    simpa [h, hij, hbox] using (Finset.gcd_dvd
      (s := (Finset.univ : Finset (Fin k × Fin k)))
      (f := fun p => if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0)
      (Finset.mem_univ (i, j)))
  obtain ⟨m, hm⟩ := hd
  have he : j.val = i.val + h * m := by omega
  change i.val % h = j.val % h
  rw [he, Nat.add_mod, Nat.mul_mod_right]
  simp

/-- Actual literal collisions in the indexed cyclic progression give a
bounded vertex and the exact norm polynomial on their entire gcd residue
class. No heavy-label return hypothesis is needed. -/
theorem perturbationKey_globalCollision_norm_expansion (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) (a d : CyclicGroup q D)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1) (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    {i j : Fin k} (hij : i.val < j.val)
    (hkey : perturbationKey mesh q D dilation (a + (i.val : CyclicGroup q D) * d) =
      perturbationKey mesh q D dilation (a + (j.val : CyclicGroup q D) * d)) :
    let box : Fin k → Fin D → mesh.Label := fun m =>
      secondBox mesh q D dilation (a + (m.val : CyclicGroup q D) * d)
    let h := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0)
    let r := i.val % h
    let A := yRep q D dilation (a + r • d)
    let beta := yRep q D dilation (h • d)
    let sigma : ℝ := ((i.val / h : ℕ) : ℝ) + ((j.val / h : ℕ) : ℝ)
    let W := (q : ℝ) ^ 2 * ∑ c, (beta c) ^ 2
    let zeta := (q : ℝ) ^ 2 * (2 * ∑ c, A c * beta c + sigma * ∑ c, (beta c) ^ 2)
    |zeta| < 1 ∧ ∀ m : Fin k, m.val % h = r →
      let s : ℝ := ((m.val / h : ℕ) : ℝ)
      normSq (scaledYRep q D dilation (a + (m.val : CyclicGroup q D) * d)) =
        (q : ℝ) ^ 2 * (∑ c, (A c) ^ 2) + s * (s - sigma) * W + s * zeta := by
  let box : Fin k → Fin D → mesh.Label := fun m =>
    secondBox mesh q D dilation (a + (m.val : CyclicGroup q D) * d)
  let h := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
    if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0)
  let r := i.val % h
  have hb : box i = box j := congrArg Prod.fst hkey
  have hmod : j.val % h = r := (globalBoxGapGcd_mod_eq_of_label_eq box hij.le hb).symm
  have hidx (m : Fin k) (hm : m.val % h = r) :
      a + (m.val : CyclicGroup q D) * d = (a + r • d) + (m.val / h) • (h • d) := by
    rw [add_assoc, ← mul_nsmul, ← add_nsmul, ← hm, Nat.mod_add_div, nsmul_eq_mul]
  have hk' := hkey
  rw [hidx i rfl, hidx j hmod] at hk'
  have hu : i.val / h < j.val / h := by
    by_contra! hcontra
    have hmul := Nat.mul_le_mul_left h hcontra
    have hi := Nat.mod_add_div i.val h
    have hj := Nat.mod_add_div j.val h
    rw [hmod] at hj
    change r + h * (i.val / h) = i.val at hi
    omega
  have hv : j.val / h < k := (Nat.div_le_self _ _).trans_lt j.isLt
  have hA := secondBox_global_gap_gcd_collision_affine mesh hq a d hsmall halpha hij hb
  have haff := hA.2.2.2 r (i.val / h) (j.val / h) hu hv (congrArg Prod.fst hk')
  obtain ⟨hz, hformula⟩ := perturbationKey_collisionClass_norm_expansion mesh (a + r • d)
    (h • d) hu hv hk' haff
  refine ⟨hz, ?_⟩
  intro m hm
  change m.val % h = r at hm
  dsimp only
  rw [hidx m hm]
  exact hformula (m.val / h) ((Nat.div_le_self _ _).trans_lt m.isLt)

/-- The fixed-cell norm representation of Lemma A*. The integer digit
part `N` becomes an integer offset; the remaining carry cross term is a
bounded tail. All other base-point dependence is through three global
scalars, and the real class slope is `c + s`. -/
theorem collisionClass_digitCell_norm_formula {D : ℕ}
    (q c s sigma : ℝ) (Y T beta delta : Fin D → ℝ) (N : ℤ) (tail : ℝ)
    (hcross : q ^ 2 * (∑ i : Fin D, Y i * delta i) = (N : ℝ) + tail) :
    let A : Fin D → ℝ := fun i => Y i + c * (T i + beta i) - delta i
    let zeta := q ^ 2 * (2 * (∑ i : Fin D, A i * beta i) + sigma * (∑ i : Fin D, (beta i) ^ 2))
    let G := q ^ 2 * (∑ i : Fin D, (Y i) ^ 2) + 2 * c * (q ^ 2 * (∑ i : Fin D, Y i * T i)) +
      (s * (s - sigma) - c ^ 2 - c * sigma) * (q ^ 2 * (∑ i : Fin D, (beta i) ^ 2)) +
      q ^ 2 * (∑ i : Fin D, (c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i))
    q ^ 2 * (∑ i, (A i + s * beta i) ^ 2) = (-2 * (N : ℝ)) + G - 2 * tail + (c + s) * zeta := by
  dsimp only
  let A : Fin D → ℝ := fun i => Y i + c * (T i + beta i) - delta i
  change q ^ 2 * (∑ i, (A i + s * beta i) ^ 2) = _
  rw [carry_quadratic_identity q s sigma A beta]
  have hbase := collisionClass_baseNorm_zeta q c sigma Y T beta delta
  have hz : (∑ i, (2 * A i * beta i + sigma * (beta i) ^ 2)) =
      2 * (∑ i, A i * beta i) + sigma * (∑ i, (beta i) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnorm : q ^ 2 * (∑ i, (A i) ^ 2) =
      q ^ 2 * (∑ i, (Y i) ^ 2) + 2 * c * (q ^ 2 * ∑ i, Y i * T i) -
      (c ^ 2 + c * sigma) * (q ^ 2 * ∑ i, (beta i) ^ 2) -
      2 * (q ^ 2 * ∑ i, Y i * delta i) +
      q ^ 2 * (∑ i : Fin D, (c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i)) +
      c * (q ^ 2 * (2 * (∑ i, A i * beta i) + sigma * (∑ i, (beta i) ^ 2))) := by
    change q ^ 2 * (∑ i, (A i) ^ 2) = _ at hbase
    have hsum : (∑ i, ((Y i) ^ 2 + 2 * c * Y i * T i -
        (c ^ 2 + c * sigma) * (beta i) ^ 2 - 2 * Y i * delta i +
        c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i)) =
        (∑ i, (Y i) ^ 2) + 2 * c * (∑ i, Y i * T i) -
        (c ^ 2 + c * sigma) * (∑ i, (beta i) ^ 2) - 2 * (∑ i, Y i * delta i) +
        (∑ i, (c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 - 2 * c * T i * delta i)) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hT : (∑ i, 2 * c * Y i * T i) = ∑ i, 2 * c * (Y i * T i) :=
        Finset.sum_congr rfl fun i _ => by ring
      have hd : (∑ i, 2 * Y i * delta i) = ∑ i, 2 * (Y i * delta i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hT, hd]
      ring
    change q ^ 2 * (∑ i, (A i) ^ 2) = _
    rw [hbase, hsum]
    change _ + c * (q ^ 2 * (∑ i, (2 * A i * beta i + sigma * (beta i) ^ 2))) = _
    rw [hz]
    ring
  rw [hnorm, hcross]
  change _ = (-2 * (N : ℝ)) + _ - 2 * tail +
    (c + s) * (q ^ 2 * (2 * (∑ i, A i * beta i) + sigma * (∑ i, (beta i) ^ 2)))
  ring

/-- The norm band on a collision class is affine in the shared quadratic
parameters and in the carry-basis projections. This is the actual
rank-dimensional parameter interface: the only remaining class-specific
real parameter is `zeta` (in `(-1,1)` in realized applications). -/
theorem collisionClass_digitCell_rankProjection_formula {D r : ℕ}
    (q c s sigma : ℝ) (Y T beta delta : Fin D → ℝ)
    (g : Fin r → ℝ) (v : Fin r → Fin D → ℝ)
    (hdelta : ∀ i, delta i = ∑ l, g l * v l i) :
    let A : Fin D → ℝ := fun i => Y i + c * (T i + beta i) - delta i
    let zeta := q ^ 2 * (2 * (∑ i : Fin D, A i * beta i) +
      sigma * (∑ i : Fin D, (beta i) ^ 2))
    q ^ 2 * (∑ i, (A i + s * beta i) ^ 2) =
      q ^ 2 * (∑ i, (Y i) ^ 2) +
        2 * c * (q ^ 2 * (∑ i, Y i * T i)) +
        (s * (s - sigma) - c ^ 2 - c * sigma) *
          (q ^ 2 * (∑ i, (beta i) ^ 2)) -
        2 * (∑ l, g l * (q ^ 2 * (∑ i, Y i * v l i))) +
        q ^ 2 * (∑ i, (c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 -
          2 * c * T i * delta i)) + (c + s) * zeta := by
  dsimp only
  let cross := q ^ 2 * ∑ i, Y i * delta i
  have hcross : q ^ 2 * (∑ i, Y i * delta i) = ((0 : ℤ) : ℝ) + cross := by
    simp [cross]
  have hformula := collisionClass_digitCell_norm_formula
    q c s sigma Y T beta delta (0 : ℤ) cross hcross
  have hprojection := collisionClass_baseNorm_basis_projection q Y delta g v hdelta
  rw [hformula]
  dsimp [cross]
  rw [hprojection]
  ring

/-- The collision-class norm is affine in the three shared quadratic
scalars, the rank-indexed carry projections, and its one local vertex scalar.
This is the exact affine form expected by the fixed-cell arrangement count. -/
theorem collisionClass_digitCell_affine_parameterization {D r : ℕ}
    (q c s sigma : ℝ) (Y T beta delta : Fin D → ℝ)
    (g : Fin r → ℝ) (v : Fin r → Fin D → ℝ)
    (hdelta : ∀ i, delta i = ∑ l, g l * v l i) :
    let A : Fin D → ℝ := fun i => Y i + c * (T i + beta i) - delta i
    let zeta := q ^ 2 * (2 * (∑ i : Fin D, A i * beta i) +
      sigma * (∑ i, (beta i) ^ 2))
    ∃ global : AffineForm 3, ∃ tail : AffineForm r,
      global.linear = (fun j => if j.val = 0 then 1 else if j.val = 1 then 2 * c
        else s * (s - sigma) - c ^ 2 - c * sigma) ∧
      global.constant = q ^ 2 * ∑ i, (c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 -
        2 * c * T i * delta i) ∧
      tail.linear = (fun l => -2 * g l) ∧ tail.constant = 0 ∧
      global.eval (fun j => if j.val = 0 then q ^ 2 * ∑ i, (Y i) ^ 2
        else if j.val = 1 then q ^ 2 * ∑ i, Y i * T i
        else q ^ 2 * ∑ i, (beta i) ^ 2) +
      tail.eval (fun l => q ^ 2 * ∑ i, Y i * v l i) + (c + s) * zeta =
        q ^ 2 * (∑ i, (A i + s * beta i) ^ 2) := by
  dsimp only
  let A : Fin D → ℝ := fun i => Y i + c * (T i + beta i) - delta i
  let zeta := q ^ 2 * (2 * (∑ i : Fin D, A i * beta i) +
    sigma * (∑ i, (beta i) ^ 2))
  let global : AffineForm 3 :=
    ⟨(fun j => if j.val = 0 then 1 else if j.val = 1 then 2 * c
        else s * (s - sigma) - c ^ 2 - c * sigma),
      q ^ 2 * ∑ i, (c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 -
        2 * c * T i * delta i)⟩
  let tail : AffineForm r := ⟨(fun l => -2 * g l), 0⟩
  have hformula := collisionClass_digitCell_rankProjection_formula
    q c s sigma Y T beta delta g v hdelta
  refine ⟨global, tail, rfl, rfl, rfl, rfl, ?_⟩
  let point : Fin 3 → ℝ := fun j =>
    if j.val = 0 then q ^ 2 * ∑ i, (Y i) ^ 2
    else if j.val = 1 then q ^ 2 * ∑ i, Y i * T i
    else q ^ 2 * ∑ i, (beta i) ^ 2
  have hglobal : global.eval point =
      q ^ 2 * ∑ i, (Y i) ^ 2 +
        2 * c * (q ^ 2 * ∑ i, Y i * T i) +
        (s * (s - sigma) - c ^ 2 - c * sigma) *
          (q ^ 2 * ∑ i, (beta i) ^ 2) +
        q ^ 2 * ∑ i, (c ^ 2 * (T i) ^ 2 + (delta i) ^ 2 -
          2 * c * T i * delta i) := by
    simp [global, point, AffineForm.eval, Fin.sum_univ_succ]
    ring
  have htail : tail.eval (fun l => q ^ 2 * ∑ i, Y i * v l i) =
      -2 * ∑ l, g l * (q ^ 2 * ∑ i, Y i * v l i) := by
    calc
      _ = ∑ l, (-2 * g l) * (q ^ 2 * ∑ i, Y i * v l i) := by
        simp [tail, AffineForm.eval]
      _ = ∑ l, -2 * (g l * (q ^ 2 * ∑ i, Y i * v l i)) := by
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = -2 * ∑ l, g l * (q ^ 2 * ∑ i, Y i * v l i) := by
        rw [Finset.mul_sum]
  change global.eval point + tail.eval (fun l => q ^ 2 * ∑ i, Y i * v l i) +
      (c + s) * zeta = q ^ 2 * (∑ i, (A i + s * beta i) ^ 2)
  rw [hglobal, htail, hformula]
  ring

/-- The digit-tail affine term is exactly the direct evaluation of the class
carry against the shared anchor. This identity removes any need to bound the
rational coordinate coefficients individually. -/
theorem affineTail_eval_eq_class_delta {D r : ℕ}
    (q : ℝ) (Y delta : Fin D → ℝ) (g : Fin r → ℝ)
    (v : Fin r → Fin D → ℝ)
    (hdelta : ∀ t, delta t = ∑ j, g j * v j t)
    (tail : AffineForm r)
    (hlinear : tail.linear = fun j => -2 * g j)
    (hconstant : tail.constant = 0) :
    tail.eval (fun j => q ^ 2 * ∑ t, Y t * v j t) =
      -2 * q ^ 2 * ∑ t, Y t * delta t := by
  have hinner : (∑ j, g j * (∑ t, Y t * v j t)) =
      ∑ t, Y t * delta t := by
    calc
      _ = ∑ j, ∑ t, g j * (Y t * v j t) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      _ = ∑ t, ∑ j, g j * (Y t * v j t) := Finset.sum_comm
      _ = ∑ t, Y t * delta t := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hdelta t, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [AffineForm.eval, hlinear, hconstant]
  simp only [add_zero]
  calc
    _ = ∑ j, (-2 * q ^ 2) * (g j * (∑ t, Y t * v j t)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (-2 * q ^ 2) * ∑ j, g j * (∑ t, Y t * v j t) := by
      rw [Finset.mul_sum]
    _ = -2 * q ^ 2 * ∑ t, Y t * delta t := by rw [hinner]

theorem affineTail_eval_abs_le {D r h : ℕ}
    (q : ℝ) (Y delta : Fin D → ℝ) (g : Fin r → ℝ)
    (v : Fin r → Fin D → ℝ)
    (hdelta : ∀ t, delta t = ∑ j, g j * v j t)
    (hdeltaBound : ∀ t, |delta t| ≤ (h : ℝ))
    (hY : ∀ t, |Y t| ≤ (1 / 2 : ℝ))
    (tail : AffineForm r)
    (hlinear : tail.linear = fun j => -2 * g j)
    (hconstant : tail.constant = 0) :
    |tail.eval (fun j => q ^ 2 * ∑ t, Y t * v j t)| ≤
      q ^ 2 * (D : ℝ) * h := by
  have hsum : |∑ t, Y t * delta t| ≤ (D : ℝ) * ((1 / 2 : ℝ) * h) := by
    calc
      _ ≤ ∑ t, |Y t * delta t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin D, (1 / 2 : ℝ) * h := by
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul]
        exact mul_le_mul (hY t) (hdeltaBound t) (abs_nonneg _) (by positivity)
      _ = (D : ℝ) * ((1 / 2 : ℝ) * h) := by simp
  rw [affineTail_eval_eq_class_delta q Y delta g v hdelta tail hlinear hconstant]
  calc
    _ = 2 * q ^ 2 * |∑ t, Y t * delta t| := by
      simp [abs_mul, abs_of_nonneg (sq_nonneg q)]
    _ ≤ 2 * q ^ 2 * ((D : ℝ) * ((1 / 2 : ℝ) * h)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = q ^ 2 * (D : ℝ) * h := by ring

/-- Subtracting two actual class vertex equations eliminates the common
base point and leaves the carry/return projection in the fallback count. -/
theorem collisionClass_vertex_carry_projection {D : ℕ}
    (q c sigma sigma₀ : ℝ) (Y T beta delta : Fin D → ℝ) :
    let W := q ^ 2 * ∑ i, (beta i) ^ 2
    let B := q ^ 2 * ∑ i, T i * beta i
    let z₀ := q ^ 2 * (2 * (∑ i, Y i * beta i) + sigma₀ * (∑ i, (beta i) ^ 2))
    let z := q ^ 2 * (2 * (∑ i, (Y i + c * (T i + beta i) - delta i) * beta i) +
      sigma * (∑ i, (beta i) ^ 2))
    q ^ 2 * (∑ i, delta i * beta i) = c * B + (c + (sigma - sigma₀) / 2) * W + (z₀ - z) / 2 := by
  dsimp only
  have hdot : (∑ i, (Y i + c * (T i + beta i) - delta i) * beta i) =
      (∑ i, Y i * beta i) + c * ((∑ i, T i * beta i) + (∑ i, (beta i) ^ 2)) -
        (∑ i, delta i * beta i) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdot]
  ring

/-- The two coarse scalar cells of the fallback code approximate the
carry/return projection to within `3`, without encoding the local vertices. -/
theorem collisionClass_vertex_carry_projection_cell
    (L c w B W P z₀ z : ℝ) (hL : 0 < L) (hc : |c| ≤ 1) (hw : |w| ≤ L)
    (h₀ : |z₀| < 1) (hz : |z| < 1)
    (hP : P = c * B + w * W + (z₀ - z) / 2) :
    |c * (⌊B⌋ : ℝ) + w * (⌊L * W⌋ : ℝ) / L - P| < 3 := by
  let X : ℝ := (⌊B⌋ : ℝ) - B
  let Y : ℝ := ((⌊L * W⌋ : ℝ) - L * W) / L
  have hfloor (x : ℝ) : |(⌊x⌋ : ℝ) - x| < 1 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  have hX : |X| < 1 := hfloor B
  have hY : |Y| < 1 / L := by
    dsimp only [Y]
    rw [abs_div, abs_of_pos hL, div_lt_div_iff_of_pos_right hL]
    exact hfloor (L * W)
  have h₁ : |c * X| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg X)).trans_lt (by simpa using hX)
  have h₂ : |w * Y| < 1 := by
    rw [abs_mul]
    calc
      |w| * |Y| ≤ L * |Y| := mul_le_mul_of_nonneg_right hw (abs_nonneg Y)
      _ < L * (1 / L) := mul_lt_mul_of_pos_left hY hL
      _ = 1 := by field_simp
  have h₃ : |-(z₀ - z) / 2| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(abs_sub z₀ z).trans_lt (show |z₀| + |z| < 2 by linarith)]
  have heq : c * (⌊B⌋ : ℝ) + w * (⌊L * W⌋ : ℝ) / L - P =
      (c * X + w * Y) + (-(z₀ - z) / 2) := by
    rw [hP]
    dsimp [X, Y]
    field_simp
    ring
  rw [heq]
  exact (abs_add_le ..).trans_lt (by linarith [abs_add_le (c * X) (w * Y)])

/-- In the two-digit fallback code the first projection is uniquely rounded
and the second belongs to an explicit nine-element integer interval. -/
theorem fallback_twoDigit_projections_of_cell
    (q X P R : ℝ) (N₁ N₂ : ℤ) (hq : 32 ≤ q) (hX : |X - P| < 3)
    (hR : |R| < 1) (h₂ : |(N₂ : ℝ)| < q / 8)
    (hP : P = q * (N₁ : ℝ) + (N₂ : ℝ) + R) :
    let M := ⌊X / q + 1 / 2⌋
    let C := ⌊X - q * (M : ℝ)⌋
    M = N₁ ∧ N₂ ∈ Finset.Icc (C - 4) (C + 4) ∧
      (Finset.Icc (C - 4) (C + 4)).card = 9 := by
  dsimp only
  have hqpos : 0 < q := by linarith
  have hsmall : |X - q * (N₁ : ℝ) - (N₂ : ℝ)| < 4 := by
    rw [show X - q * (N₁ : ℝ) - (N₂ : ℝ) = (X - P) + R by rw [hP]; ring]
    exact (abs_add_le ..).trans_lt (by linarith)
  have hround : |X / q - (N₁ : ℝ)| < 1 / 2 := by
    rw [show X / q - (N₁ : ℝ) = (X - q * (N₁ : ℝ)) / q by field_simp]
    rw [abs_div, abs_of_pos hqpos, div_lt_iff₀ hqpos]
    have h := abs_add_le (X - q * (N₁ : ℝ) - (N₂ : ℝ)) (N₂ : ℝ)
    rw [sub_add_cancel] at h
    linarith
  have hM : ⌊X / q + 1 / 2⌋ = N₁ := by
    apply Int.floor_eq_iff.mpr
    have hr := abs_lt.mp hround
    constructor <;> linarith
  rw [hM]
  let C := ⌊X - q * (N₁ : ℝ)⌋
  refine ⟨rfl, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have hf := Int.floor_le (X - q * (N₁ : ℝ))
    have hr := (abs_lt.mp hsmall).2
    have h : (C : ℝ) - 4 ≤ (N₂ : ℝ) := by dsimp only [C]; linarith
    exact_mod_cast h
  · have hf := Int.lt_floor_add_one (X - q * (N₁ : ℝ))
    have hr := (abs_lt.mp hsmall).1
    have h : (N₂ : ℝ) < ((C + 5 : ℤ) : ℝ) := by dsimp only [C]; push_cast; linarith
    have hi : N₂ < C + 5 := by exact_mod_cast h
    omega
  · rw [Int.card_Icc]
    omega

/-- The actual return fixes one rational slope and a canonical integer carry
at every index, anchored at index zero rather than at a seed return. -/
theorem yRep_full_carry_path {q D dilation h : ℕ} (hq : 0 < q)
    (a d : CyclicGroup q D) (hh : 0 < h) :
    let A := yRep q D dilation a
    let beta := yRep q D dilation (h • d)
    ∃ t : Fin D → ℤ, (∀ i, 0 ≤ t i ∧ t i < h) ∧
      ∀ j : ℕ, ∀ i : Fin D,
        let x := A i + (j : ℝ) / h * ((t i : ℝ) + beta i)
        yRep q D dilation (a + j • d) i = x - (⌊x + 1 / 2⌋ : ℤ) := by
  dsimp only
  let A := yRep q D dilation a
  let beta := yRep q D dilation (h • d)
  have hL (i : Fin D) : ∃ L : ℤ,
      (h : ℝ) * yRep q D dilation d i = (L : ℝ) + beta i := by
    obtain ⟨z, hz⟩ := yRep_ap_congr hq dilation 0 d h i
    have hzero : yRep q D dilation 0 i = 0 := by
      simpa [yRep] using centered_int 0
    rw [zero_add, hzero, sub_zero] at hz
    refine ⟨-z, ?_⟩
    change _ = ((-z : ℤ) : ℝ) + yRep q D dilation (h • d) i
    push_cast
    linarith
  choose L hL using hL
  let t : Fin D → ℤ := fun i => L i % (h : ℤ)
  have hhZ : 0 < (h : ℤ) := by exact_mod_cast hh
  refine ⟨t, fun i => ⟨Int.emod_nonneg _ hhZ.ne', Int.emod_lt_of_pos _ hhZ⟩, ?_⟩
  intro j i
  let r := L i / (h : ℤ)
  have hsplit : (L i : ℝ) = (t i : ℝ) + (h : ℝ) * (r : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (L i) (h : ℤ)).symm
  have hslope : yRep q D dilation d i = ((t i : ℝ) + beta i) / h + (r : ℝ) := by
    have heq : yRep q D dilation d i - (r : ℝ) = ((t i : ℝ) + beta i) / h := by
      apply (eq_div_iff (by positivity : (h : ℝ) ≠ 0)).2
      nlinarith only [hL i, hsplit]
    linarith only [heq]
  obtain ⟨z, hz⟩ := yRep_ap_congr hq dilation a d j i
  let x := A i + (j : ℝ) / h * ((t i : ℝ) + beta i)
  let w : ℤ := z + (j : ℤ) * r
  have hpath : yRep q D dilation (a + j • d) i = x + (w : ℝ) := by
    dsimp [x, A, w]
    push_cast
    rw [hslope] at hz
    linarith only [hz, show (j : ℝ) * (((t i : ℝ) + beta i) / h + (r : ℝ)) =
      (j : ℝ) / h * ((t i : ℝ) + beta i) + (j : ℝ) * (r : ℝ) by ring]
  change _ = centered x
  rw [← centered_add_int x w, ← hpath]
  have hy := yRep_mem q D dilation (a + j • d) i
  unfold centered
  have hf : ⌊yRep q D dilation (a + j • d) i + 1 / 2⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [hy.1, hy.2]
  rw [hf]
  simp

/-- R3, scalar counting: retain both the literal half-open label and the
integer lift. Counting the circle words and the lift words independently
still gives a polynomial in the length and partition size. -/
theorem CirclePartition.exists_augmentedWord_family {Label : Type*} [Fintype Label]
    (P : CirclePartition Label) (k : ℕ) :
    ∃ S : Finset ((Fin k → Label) × (Fin k → ℤ)),
      (∀ a b : ℝ, 0 ≤ a → a ≤ 1 → |b| ≤ 1 →
        (P.word k a b, fun j : Fin k => ⌊a + (j : ℝ) * b⌋) ∈ S) ∧
      S.card ≤ (16 * (3 * k ^ 2 * Fintype.card Label + 1) ^ 6) *
        (16 * (k * (2 * k) + 1) ^ 6) := by
  classical
  let domain : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ |x 1| ≤ 1}
  let f (j : Fin k) : AffineForm 2 := ⟨![1, (j : ℝ)], 0⟩
  have hval (j : Fin k) (x : Fin 2 → ℝ) : (f j).eval x = x 0 + (j : ℝ) * x 1 := by
    simp [f, AffineForm.eval, Fin.sum_univ_two]
  have hb : ∀ x ∈ domain, ∀ j, -(k : ℝ) ≤ (f j).eval x ∧ (f j).eval x ≤ k := by
    intro x hx j
    change 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ |x 1| ≤ 1 at hx
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_iff.mpr j.isLt
    have hjlo := mul_le_mul_of_nonneg_left (abs_le.mp hx.2.2).1 hj
    have hjhi := mul_le_mul_of_nonneg_left (abs_le.mp hx.2.2).2 hj
    rw [hval]
    constructor <;> linarith [hx.1, hx.2.1]
  obtain ⟨W, hW, hcW⟩ := exists_affineFloorWord_family_signed f domain hb
  obtain ⟨V, hV, hcV⟩ := P.exists_word_family k
  refine ⟨V ×ˢ W, ?_, ?_⟩
  · intro a b ha ha' hb'
    refine Finset.mem_product.mpr ⟨hV _ _, ?_⟩
    let x : Fin 2 → ℝ := ![a, b]
    have hx : x ∈ domain := ⟨ha, ha', hb'⟩
    simpa only [hval, x, Matrix.cons_val_zero, Matrix.cons_val_one] using hW x hx
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hcV (by simpa using hcW)

/-- The actual box/carry word has a uniform finite cover, with size polynomial
in the mesh size and in `k` to the power `D`. The same carries simultaneously
supply the centered path and the bounded differences at class starts. -/
theorem exists_secondBox_augmentedWord_family (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) :
    ∃ S : Finset ((Fin k → Fin D → mesh.Label) × (Fin k → Fin D → ℤ)),
      (∀ (a d : CyclicGroup q D) (h : ℕ), 0 < h →
        let A := yRep q D dilation a
        let beta := yRep q D dilation (h • d)
        ∃ t : Fin D → ℤ, ∃ m : Fin k → Fin D → ℤ,
          (∀ i, 0 ≤ t i ∧ t i < h) ∧
          ((fun j => secondBox mesh q D dilation (a + (j.val : CyclicGroup q D) * d)), m) ∈ S ∧
          (∀ (j : Fin k) (i : Fin D), yRep q D dilation (a + (j.val : CyclicGroup q D) * d) i =
            A i + ((j : ℝ) / h) * ((t i : ℝ) + beta i) - (m j i : ℝ)) ∧
          (∀ (j : Fin k) (i : Fin D), j.val < h → |beta i| < 1 / (h : ℝ) →
            -(1 : ℤ) ≤ m j i ∧ m j i ≤ (h : ℤ) - 1)) ∧
      S.card ≤ ((16 * (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6) *
        (16 * (k * (2 * k) + 1) ^ 6)) ^ D := by
  classical
  let P := adaptivePartition mesh
  obtain ⟨V, hV, hcV⟩ := P.exists_augmentedWord_family k
  let decode (w : Fin D → (Fin k → mesh.Label) × (Fin k → ℤ)) :
      (Fin k → Fin D → mesh.Label) × (Fin k → Fin D → ℤ) :=
    (fun j i => (w i).1 j, fun j i => (w i).2 j)
  let S := (coordinateFamily (fun _ : Fin D => V)).image decode
  refine ⟨S, ?_, card_decoded_coordinateFamily_le _ _ (fun _ => hcV)⟩
  intro a d h hh
  dsimp only
  let A := yRep q D dilation a
  let beta := yRep q D dilation (h • d)
  obtain ⟨t, ht, hp⟩ := yRep_full_carry_path (dilation := dilation) hq a d hh
  let b (i : Fin D) : ℝ := ((t i : ℝ) + beta i) / h
  let x (j : Fin k) (i : Fin D) : ℝ := (A i + 1 / 2) + (j : ℝ) * b i
  let m (j : Fin k) (i : Fin D) : ℤ := ⌊x j i⌋
  have hpath (j : Fin k) (i : Fin D) :
      yRep q D dilation (a + (j.val : CyclicGroup q D) * d) i =
        A i + ((j : ℝ) / h) * ((t i : ℝ) + beta i) - (m j i : ℝ) := by
    have hx : x j i = A i + ((j : ℝ) / h) * ((t i : ℝ) + beta i) + 1 / 2 := by
      dsimp [x, b]
      ring
    simpa only [m, hx, A, beta, nsmul_eq_mul] using hp j.val i
  refine ⟨t, m, ht, ?_, hpath, ?_⟩
  · let w (i : Fin D) : (Fin k → mesh.Label) × (Fin k → ℤ) :=
      (P.word k (A i + 1 / 2) (b i), fun j => m j i)
    have hw (i : Fin D) : w i ∈ V := by
      have ha := yRep_mem q D dilation a i
      have hb := yRep_mem q D dilation (h • d) i
      have ht₀ : (0 : ℝ) ≤ (t i : ℝ) := by exact_mod_cast (ht i).1
      have ht₁ : (t i : ℝ) ≤ (h : ℝ) - 1 := by
        exact_mod_cast (show t i ≤ (h : ℤ) - 1 by linarith [(ht i).2])
      have hhR : (0 : ℝ) < h := by exact_mod_cast hh
      have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
      have hb' : |b i| ≤ 1 := by
        dsimp only [b, beta]
        rw [abs_div, abs_of_pos hhR, div_le_one hhR, abs_le]
        constructor <;> linarith [hb.1, hb.2]
      exact hV _ _ (by linarith [ha.1]) (by linarith [ha.2]) hb'
    refine Finset.mem_image.mpr ⟨w, Fintype.mem_piFinset.mpr hw, ?_⟩
    apply Prod.ext
    · funext j i
      change P.label (x j i) = mesh.meshLabel
        (yRep q D dilation (a + (j.val : CyclicGroup q D) * d) i)
      rw [← adaptivePartition_label]
      apply P.label_eq_of_sub_int (m j i)
      have hp := hpath j i
      dsimp only [x, b]
      linarith only [hp, show (j : ℝ) * (((t i : ℝ) + beta i) / h) =
        (j : ℝ) / h * ((t i : ℝ) + beta i) by ring]
    · rfl
  · intro j i hj hb
    exact progression_carry_mem_Icc hh hj (t i) (ht i).1 (ht i).2 (beta i) _ _ (m j i) hb
      (yRep_mem q D dilation a i)
      (yRep_mem q D dilation (a + (j.val : CyclicGroup q D) * d) i) (hpath j i)

/-- The augmented word gives the same bounded anchored carry vector for the
base-point cross term and the step-return projection. -/
theorem progressionCarry_relative {k D h : ℕ} (A beta : Fin D → ℝ)
    (t : Fin D → ℤ) (Y : Fin k → Fin D → ℝ) (m : Fin k → Fin D → ℤ)
    (hpath : ∀ (j : Fin k) i, Y j i =
      A i + (j : ℝ) / h * ((t i : ℝ) + beta i) - (m j i : ℝ))
    (hbound : ∀ (j : Fin k) i, j.val < h → -(1 : ℤ) ≤ m j i ∧ m j i ≤ (h : ℤ) - 1)
    {a₀ a : Fin k} (h₀ : a₀.val < h) (ha : a.val < h) :
    let c := ((a : ℝ) - (a₀ : ℝ)) / h
    let delta : Fin D → ℤ := fun i => m a i - m a₀ i
    (∀ i, |delta i| ≤ (h : ℤ)) ∧
      ∀ i, Y a i = Y a₀ i + c * ((t i : ℝ) + beta i) - (delta i : ℝ) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro i
    rw [abs_le]
    constructor <;> linarith [(hbound a i ha).1, (hbound a i ha).2,
      (hbound a₀ i h₀).1, (hbound a₀ i h₀).2]
  · intro i
    rw [hpath a i, hpath a₀ i, Int.cast_sub]
    ring

/-- The two digit forms in the actual `Fin D` representative coordinates
are `v` and `shiftOneInt v`. The manuscript's `S₁` and `S₂` are written
with an extra initial zero coordinate; applying both shifts directly to
un-padded carries would drop a genuine leading digit. -/
theorem yRep_actual_digit_forms {q D dilation : ℕ} (hq : 0 < q)
    (n : CyclicGroup q D) (digits : ℕ → ℤ)
    (hexp : ∀ i : Fin D, yRep q D dilation n i =
      DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val + 1))
    (v : Fin D → ℤ) :
    (q : ℝ) ^ 2 * (∑ i : Fin D, (v i : ℝ) * yRep q D dilation n i) =
      (((q : ℤ) * (∑ i : Fin D, v i * digits i.val) +
        ∑ i : Fin D, DigitRank.shiftOneInt D v i * digits i.val : ℤ) : ℝ) +
      ∑ i : Fin D, (v i : ℝ) * (if i.val = 0 then 0 else
        DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val - 1)) := by
  push_cast
  have hshift : (∑ i : Fin D, ((DigitRank.shiftOneInt D v i : ℤ) : ℝ) * (digits i.val : ℝ)) =
      ∑ i : Fin D, (v i : ℝ) * (if i.val = 0 then 0 else (digits (i.val - 1) : ℝ)) := by
    cases D with
    | zero => simp
    | succ D =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        simp only [DigitRank.shiftOneInt, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          Int.cast_zero, zero_mul, add_zero, Fin.val_zero, ↓reduceIte, mul_zero, zero_add]
        apply Finset.sum_congr rfl
        intro i hi
        have hlt : i.castSucc.val + 1 < D + 1 := Nat.succ_lt_succ i.isLt
        rw [dif_pos hlt]
        have he : (⟨i.castSucc.val + 1, hlt⟩ : Fin (D + 1)) = i.succ := Fin.ext rfl
        rw [he]
        simp
  rw [hshift]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hexp i, mul_left_comm ((q : ℝ) ^ 2),
    DigitRank.coord_two_digit_expansion _ _ _ (by positivity : (q : ℝ) ≠ 0)]
  by_cases hz : i.val = 0 <;> simp only [hz, ite_true, ite_false] <;> ring

/-- Every partial digit sum up to the dimension is another coordinate
(or zero), so all tails of a small actual step have the same small bound. -/
theorem yRep_actual_small_digit_tails {q D dilation : ℕ}
    (n : CyclicGroup q D) (digits : ℕ → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hexp : ∀ i : Fin D, yRep q D dilation n i =
      DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val + 1))
    (hsmall : ∀ i : Fin D, |yRep q D dilation n i| ≤ B) :
    ∀ j ≤ D, |DigitRank.coord (q : ℝ) (fun l => (digits l : ℝ)) j| ≤ B := by
  intro j hj
  cases j with
  | zero => simpa [DigitRank.coord] using hB
  | succ j =>
      have h := hsmall ⟨j, by omega⟩
      simpa only [hexp] using h

/-- The actual small-step digits obey the `B*(q+1)` bound, using the very
same expansion as the projections and the small tail. -/
theorem yRep_actual_small_digits {q D dilation : ℕ} (hq : 0 < q)
    (n : CyclicGroup q D) (digits : ℕ → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hexp : ∀ i : Fin D, yRep q D dilation n i =
      DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val + 1))
    (hsmall : ∀ i : Fin D, |yRep q D dilation n i| ≤ B) :
    ∀ j < D, |(digits j : ℝ)| ≤ ((q : ℝ) + 1) * B := by
  intro j hj
  let f := DigitRank.coord (q : ℝ) (fun l => (digits l : ℝ))
  have ht := yRep_actual_small_digit_tails n digits B hB hexp hsmall
  have hf : (digits j : ℝ) = (q : ℝ) * f (j + 1) - f j := by
    have hstep := DigitRank.coord_step (q : ℝ) (fun l => (digits l : ℝ)) j
      (by positivity : (q : ℝ) ≠ 0)
    change (q : ℝ) * f (j + 1) = (digits j : ℝ) + f j at hstep
    linarith
  rw [hf]
  calc
    _ ≤ |(q : ℝ) * f (j + 1)| + |f j| := abs_sub _ _
    _ ≤ (q : ℝ) * B + B := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      exact add_le_add (mul_le_mul_of_nonneg_left (ht (j + 1) (by omega)) (Nat.cast_nonneg q))
        (ht j hj.le)
    _ = _ := by ring

/-- A selected pair in each colliding residue class can be encoded by two
subsets of the `k` positions. Each subset has at most one member in each
residue class, so the code determines the selected pair and its vertex
index without storing an independent integer at each position. -/
theorem exists_collisionClass_pair_markers {Key : Type*} {k h : ℕ}
    (key : Fin k → Key) :
    let collides (r : ℕ) := ∃ i j : Fin k, i.val < j.val ∧
      i.val % h = r ∧ j.val % h = r ∧ key i = key j
    ∃ I J : Finset (Fin k),
      (∀ r : Fin h, collides r.val → ∃ i ∈ I, ∃ j ∈ J,
        i.val < j.val ∧ i.val % h = r.val ∧ j.val % h = r.val ∧ key i = key j ∧
          (∀ u ∈ I, u.val % h = r.val → u = i) ∧
          (∀ u ∈ J, u.val % h = r.val → u = j)) ∧
      (∀ i ∈ I, collides (i.val % h)) ∧ (∀ j ∈ J, collides (j.val % h)) := by
  classical
  dsimp only
  let C : Finset (Fin h) := Finset.univ.filter (fun r => ∃ i j : Fin k, i.val < j.val ∧
    i.val % h = r.val ∧ j.val % h = r.val ∧ key i = key j)
  have hw (r : {r // r ∈ C}) : ∃ i j : Fin k, i.val < j.val ∧
      i.val % h = r.val.val ∧ j.val % h = r.val.val ∧ key i = key j :=
    (Finset.mem_filter.mp r.property).2
  choose i j hlt hi hj heq using hw
  let I := C.attach.image i
  let J := C.attach.image j
  refine ⟨I, J, ?_, ?_, ?_⟩
  · intro r hr
    let s : {r // r ∈ C} := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    refine ⟨i s, Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩,
      j s, Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩,
      hlt s, hi s, hj s, heq s, ?_, ?_⟩
    · intro u hu hm
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
      have hts : t = s := Subtype.ext (Fin.ext ((hi t).symm.trans hm))
      rw [hts]
    · intro u hu hm
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
      have hts : t = s := Subtype.ext (Fin.ext ((hj t).symm.trans hm))
      rw [hts]
  · intro u hu
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨i s, j s, hlt s, rfl, (hj s).trans (hi s).symm, heq s⟩
  · intro u hu
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨i s, j s, hlt s, (hi s).trans (hj s).symm, rfl, heq s⟩

/-- Digit coefficient space in actual, un-padded `yRep` coordinates. -/
noncomputable def actualDigitCarrySpace {D : ℕ} (V : Submodule ℚ (Fin D → ℚ)) :
    Submodule ℚ (Fin D → ℚ) := V ⊔ V.map (DigitRank.shiftOne D)

theorem actualDigitCarrySpace_finrank_bounds {D : ℕ} (V : Submodule ℚ (Fin D → ℚ)) :
    Module.finrank ℚ V ≤ Module.finrank ℚ (actualDigitCarrySpace V) ∧
      Module.finrank ℚ (actualDigitCarrySpace V) ≤ 2 * Module.finrank ℚ V ∧
      Module.finrank ℚ (actualDigitCarrySpace V) ≤ D := by
  refine ⟨Submodule.finrank_mono le_sup_left, ?_, ?_⟩
  · exact (Submodule.finrank_add_le_finrank_add_finrank V _).trans
      ((Nat.add_le_add_left (Submodule.finrank_map_le (DigitRank.shiftOne D) V) _).trans
        (by omega))
  · simpa using (Submodule.finrank_le (actualDigitCarrySpace V))

/-- The descriptor's one-shift carry rank dominates the two-shift digit rank
used by the rich flip split: shifting `V + S₁V` produces `S₁V + S₂V`. -/
theorem digitRank_le_actualDigitCarrySpace_finrank {D : ℕ}
    (V : Submodule ℚ (Fin D → ℚ)) :
    DigitRank.digitRank V ≤ Module.finrank ℚ (actualDigitCarrySpace V) := by
  have hmap : (actualDigitCarrySpace V).map (DigitRank.shiftOne D) =
      DigitRank.shiftedCarrySpace V := by
    change (V ⊔ V.map (DigitRank.shiftOne D)).map (DigitRank.shiftOne D) =
      DigitRank.shiftedCarrySpace V
    rw [Submodule.map_sup]
    unfold DigitRank.shiftedCarrySpace
    rw [← Submodule.map_comp]
    rw [DigitRank.shiftTwo_eq_shiftOne_sq]
  change Module.finrank ℚ (DigitRank.shiftedCarrySpace V) ≤
    Module.finrank ℚ (actualDigitCarrySpace V)
  rw [← hmap]
  exact Submodule.finrank_map_le (DigitRank.shiftOne D) (actualDigitCarrySpace V)

/-- At fixed ambient dimension the geometric rank factor decreases as the
rank increases, provided `q ≥ 3`. -/
theorem oneNinth_rank_factor_mono {q D r rho : ℕ} (hq : 3 ≤ q)
    (hr : r ≤ rho) (hD : rho ≤ D) :
    9 ^ rho * (3 * q) ^ (D - rho) ≤ 9 ^ r * (3 * q) ^ (D - r) := by
  let t := rho - r
  have ht₁ : rho = r + t := by dsimp [t]; omega
  have ht₂ : D - (r + t) + t = D - r := by dsimp [t]; omega
  have hpow : 9 ^ t ≤ (3 * q) ^ t :=
    Nat.pow_le_pow_left (by omega : 9 ≤ 3 * q) t
  rw [ht₁, ← ht₂, pow_add, pow_add]
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    9 ^ t * (3 * q) ^ (D - (r + t)) ≤
        (3 * q) ^ t * (3 * q) ^ (D - (r + t)) :=
      Nat.mul_le_mul_right _ hpow
    _ = (3 * q) ^ (D - (r + t)) * (3 * q) ^ t := Nat.mul_comm _ _

/-- The fixed descriptor determines a basis of the actual digit rank, made
out of literal anchored carry differences and their one shift. Each basis
form is therefore eligible for the same fallback projection windows. -/
theorem exists_actualDigitCarry_basis {ι : Type*} {D h : ℕ}
    (delta : ι → Fin D → ℤ) (hd : ∀ a i, |delta a i| ≤ (h : ℤ)) :
    let V := Submodule.span ℚ (Set.range fun a => fun i => (delta a i : ℚ))
    let r := Module.finrank ℚ (actualDigitCarrySpace V)
    ∃ forms : Fin r → Fin D → ℤ,
      LinearIndependent ℚ (fun j i => (forms j i : ℚ)) ∧
      Submodule.span ℚ (Set.range fun j => fun i => (forms j i : ℚ)) = actualDigitCarrySpace V ∧
      (∀ j, ∃ a, forms j = delta a ∨ forms j = DigitRank.shiftOneInt D (delta a)) ∧
      ∀ j i, |forms j i| ≤ (h : ℤ) := by
  classical
  dsimp only
  let v (a : ι) (i : Fin D) : ℚ := delta a i
  let V := Submodule.span ℚ (Set.range v)
  let r := Module.finrank ℚ (actualDigitCarrySpace V)
  let G := Set.range v ∪ (DigitRank.shiftOne D '' Set.range v)
  have hG : Submodule.span ℚ G = actualDigitCarrySpace V := by
    simp only [G, actualDigitCarrySpace, V, Submodule.span_union, Submodule.map_span]
  obtain ⟨T, hTG, hcT, hsT, _hlT⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ G
  have hcard : T.card = r := by rw [hcT, hG]
  let e : Fin r ≃ (T : Set (Fin D → ℚ)) :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have hform (j : Fin r) : ∃ z : Fin D → ℤ, (fun i => (z i : ℚ)) = (e j).val ∧
      ∃ a, z = delta a ∨ z = DigitRank.shiftOneInt D (delta a) := by
    rcases hTG (e j).property with ⟨a, ha⟩ | ⟨x, ⟨a, rfl⟩, hx⟩
    · exact ⟨delta a, ha, a, Or.inl rfl⟩
    · exact ⟨DigitRank.shiftOneInt D (delta a), (DigitRank.shiftOne_cast_int (delta a)).symm.trans hx,
        a, Or.inr rfl⟩
  choose forms hf hsrc using hform
  have he : Set.range (fun j => fun i => (forms j i : ℚ)) = (T : Set (Fin D → ℚ)) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      change (fun i => (forms j i : ℚ)) ∈ (T : Set (Fin D → ℚ))
      rw [hf j]
      exact (e j).property
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      change (fun i => (forms (e.symm ⟨x, hx⟩) i : ℚ)) = x
      rw [hf, e.apply_symm_apply]
  have hspan : Submodule.span ℚ (Set.range fun j => fun i => (forms j i : ℚ)) =
      actualDigitCarrySpace V := by rw [he, hsT, hG]
  refine ⟨forms, ?_, hspan, hsrc, ?_⟩
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin r) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun j => fun i => (forms j i : ℚ)))
    rw [hspan, Fintype.card_fin]
  · intro j i
    obtain ⟨a, h | h⟩ := hsrc j
    · rw [h]
      exact hd a i
    · rw [h]
      exact DigitRank.shiftOneInt_abs_le _ (hd a) i

/-- Agreeing on the actual return digits determines the progression step.
Both the return gap and the dilation are invertible modulo the cyclic size. -/
theorem step_eq_of_return_digits_eq {q D dilation h : ℕ} (hq : 0 < q)
    (hunit : Nat.Coprime dilation (q ^ D)) (hgap : Nat.Coprime h (q ^ D))
    {d e : CyclicGroup q D} (ds es : ℕ → ℤ)
    (hd : ∀ i : Fin D, yRep q D dilation (h • d) i =
      DigitRank.coord (q : ℝ) (fun j => (ds j : ℝ)) (i.val + 1))
    (he : ∀ i : Fin D, yRep q D dilation (h • e) i =
      DigitRank.coord (q : ℝ) (fun j => (es j : ℝ)) (i.val + 1))
    (hde : ∀ j < D, ds j = es j) : d = e := by
  have hcoord : ∀ j ≤ D, DigitRank.coord (q : ℝ) (fun j => (ds j : ℝ)) j =
      DigitRank.coord (q : ℝ) (fun j => (es j : ℝ)) j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [DigitRank.coord, hde j (by omega), ih (by omega)]
  have hret : h • d = h • e := by
    by_contra hne
    obtain ⟨i, hi⟩ := yRep_coordinate_separation hq hunit hne
    rw [hd i, he i, hcoord (i.val + 1) i.isLt, sub_self, mul_zero, abs_zero] at hi
    norm_num at hi
  let : NeZero (q ^ D) := ⟨(pow_pos hq D).ne'⟩
  have hu : IsUnit (h : CyclicGroup q D) := (ZMod.isUnit_iff_coprime _ _).mpr hgap
  exact hu.mul_left_cancel (by simpa only [nsmul_eq_mul] using hret)

/-- The actual step digit expansion has a small weighted error, not merely
small digits: the residual is bounded by the step box radius times the
`ℓ¹` norm of the carry vector. -/
theorem yRep_actual_small_digit_tail_dot_le {q D dilation : ℕ}
    (n : CyclicGroup q D) (digits : ℕ → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hexp : ∀ i : Fin D, yRep q D dilation n i =
      DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val + 1))
    (hsmall : ∀ i : Fin D, |yRep q D dilation n i| ≤ B) (v : Fin D → ℤ) :
    |∑ i : Fin D, (v i : ℝ) * (if i.val = 0 then 0 else
        DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val - 1))| ≤
      (∑ i : Fin D, |(v i : ℝ)|) * B := by
  let F (i : Fin D) : ℝ := if i.val = 0 then 0 else
    DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val - 1)
  have hF (i : Fin D) : |F i| ≤ B := by
    dsimp only [F]
    split
    · simpa using hB
    · exact yRep_actual_small_digit_tails n digits B hB hexp hsmall (i.val - 1) (by omega)
  change |∑ i : Fin D, (v i : ℝ) * F i| ≤ _
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hF i) (abs_nonneg _))

/-- The exact nine-choice decoder applied to a bounded actual return, with
explicit scalar hypotheses separating the dimension estimates from geometry. -/
theorem actualReturn_twoDigit_projections_of_cell {q D dilation h : ℕ}
    (hq : 32 ≤ q) (n : CyclicGroup q D) (digits : ℕ → ℤ) (v : Fin D → ℤ)
    (B X : ℝ) (hB : 0 ≤ B)
    (hexp : ∀ i : Fin D, yRep q D dilation n i =
      DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val + 1))
    (hsmall : ∀ i : Fin D, |yRep q D dilation n i| ≤ B)
    (hv : ∀ i, |v i| ≤ (h : ℤ))
    (hR : (D : ℝ) * h * B < 1)
    (h₂ : (D : ℝ) * h * (((q : ℝ) + 1) * B) < (q : ℝ) / 8)
    (hX : |X - (q : ℝ) ^ 2 * (∑ i : Fin D, (v i : ℝ) * yRep q D dilation n i)| < 3) :
    let M := ⌊X / (q : ℝ) + 1 / 2⌋
    let C := ⌊X - (q : ℝ) * (M : ℝ)⌋
    M = ∑ i : Fin D, v i * digits i.val ∧
      (∑ i : Fin D, DigitRank.shiftOneInt D v i * digits i.val) ∈ Finset.Icc (C - 4) (C + 4) := by
  dsimp only
  have hqpos : 0 < q := by omega
  let N₁ : ℤ := ∑ i : Fin D, v i * digits i.val
  let N₂ : ℤ := ∑ i : Fin D, DigitRank.shiftOneInt D v i * digits i.val
  let R : ℝ := ∑ i : Fin D, (v i : ℝ) * (if i.val = 0 then 0 else
    DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val - 1))
  have htail : |R| < 1 := by
    have hnorm : (∑ i : Fin D, |(v i : ℝ)|) ≤ (D : ℝ) * h := by
      calc
        _ ≤ ∑ _i : Fin D, (h : ℝ) := Finset.sum_le_sum fun i _ => by exact_mod_cast hv i
        _ = _ := by simp
    exact (yRep_actual_small_digit_tail_dot_le n digits B hB hexp hsmall v).trans_lt
      ((mul_le_mul_of_nonneg_right hnorm hB).trans_lt hR)
  have hN₂ : |(N₂ : ℝ)| < (q : ℝ) / 8 := by
    have hsd := yRep_actual_small_digits hqpos n digits B hB hexp hsmall
    apply lt_of_le_of_lt ?_ h₂
    dsimp only [N₂]
    push_cast
    calc
      _ ≤ ∑ i : Fin D, |(DigitRank.shiftOneInt D v i : ℝ) * (digits i.val : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin D, (h : ℝ) * (((q : ℝ) + 1) * B) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul (by exact_mod_cast DigitRank.shiftOneInt_abs_le v hv i)
          (hsd i.val i.isLt) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp [mul_assoc]
  have hP : (q : ℝ) ^ 2 * (∑ i : Fin D, (v i : ℝ) * yRep q D dilation n i) =
      (q : ℝ) * (N₁ : ℝ) + (N₂ : ℝ) + R := by
    have hp := yRep_actual_digit_forms hqpos n digits hexp v
    simpa only [N₁, N₂, R, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hp
  obtain ⟨hfirst, hsecond, _⟩ := fallback_twoDigit_projections_of_cell (q : ℝ) X _ R N₁ N₂
    (by exact_mod_cast hq) hX htail hN₂ hP
  exact ⟨hfirst, hsecond⟩

/-- Lemma C* inside a fixed actual carry descriptor and fixed scalar cells.
The projections of a basis of the digit carry space cost at most nine
choices each. The remaining coordinates contribute only `D-r` digits. -/
theorem card_steps_of_actualReturn_cells {ι : Type*} {q D dilation h L : ℕ}
    (S : Finset (CyclicGroup q D)) (delta : ι → Fin D → ℤ) (X : ι → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hL : ((q : ℝ) + 1) * B ≤ (L : ℝ))
    (hq : 32 ≤ q) (hqOdd : Odd q) (hgap : Nat.Coprime h (q ^ D))
    (hunit : Nat.Coprime dilation (q ^ D))
    (hdelta : ∀ a i, |delta a i| ≤ (h : ℤ))
    (hR : (D : ℝ) * h * B < 1)
    (h₂ : (D : ℝ) * h * (((q : ℝ) + 1) * B) < (q : ℝ) / 8)
    (hsmall : ∀ d ∈ S, ∀ i : Fin D, |yRep q D dilation (h • d) i| ≤ B)
    (hX : ∀ d ∈ S, ∀ a,
      |X a - (q : ℝ) ^ 2 * (∑ i : Fin D,
        (delta a i : ℝ) * yRep q D dilation (h • d) i)| < 3) :
    let V := Submodule.span ℚ (Set.range fun a => fun i => (delta a i : ℚ))
    let r := Module.finrank ℚ (actualDigitCarrySpace V)
    S.card ≤ 9 ^ r * (2 * L + 1) ^ (D - r) := by
  classical
  dsimp only
  have hqpos : 0 < q := by omega
  choose digits _ hexp using
    fun d : CyclicGroup q D => yRep_has_coord_expansion (dilation := dilation) hqpos hqOdd (h • d)
  let code (d : CyclicGroup q D) (i : Fin D) : ℤ := digits d i.val
  have hinj : ∀ d ∈ S, ∀ e ∈ S, code d = code e → d = e := by
    intro d _ e _ he
    apply step_eq_of_return_digits_eq hqpos hunit hgap (digits d) (digits e) (hexp d) (hexp e)
    intro j hj
    exact congrFun he ⟨j, hj⟩
  have hcode : ∀ d ∈ S, ∀ i, -(L : ℤ) ≤ code d i ∧ code d i ≤ L := by
    intro d hd i
    have hi := yRep_actual_small_digits hqpos (h • d) (digits d) B hB
      (hexp d) (hsmall d hd) i.val i.isLt
    have hz : |code d i| ≤ (L : ℤ) := by
      have hr : |((code d i : ℤ) : ℝ)| ≤ (L : ℝ) := hi.trans hL
      exact_mod_cast hr
    exact abs_le.mp hz
  obtain ⟨forms, hLI, _, hsrc, _⟩ := exists_actualDigitCarry_basis delta hdelta
  choose src hsrc using hsrc
  let M (a : ι) : ℤ := ⌊X a / (q : ℝ) + 1 / 2⌋
  let C (a : ι) : ℤ := ⌊X a - (q : ℝ) * (M a : ℝ)⌋
  let base := fun j => if forms j = delta (src j) then (M (src j) : ℚ)
    else ((C (src j) - 4 : ℤ) : ℚ)
  have hwindow : ∀ d ∈ S, ∀ j, ∃ b : Fin 9,
      (∑ i, (code d i : ℚ) * (forms j i : ℚ)) = base j + (b.val : ℚ) := by
    intro d hd j
    have hproj := actualReturn_twoDigit_projections_of_cell hq (h • d) (digits d)
      (delta (src j)) B (X (src j)) hB (hexp d) (hsmall d hd) (hdelta (src j)) hR h₂
      (hX d hd (src j))
    change M (src j) = ∑ i, delta (src j) i * digits d i.val ∧
      (∑ i, DigitRank.shiftOneInt D (delta (src j)) i * digits d i.val) ∈
        Finset.Icc (C (src j) - 4) (C (src j) + 4) at hproj
    by_cases hj : forms j = delta (src j)
    · refine ⟨0, ?_⟩
      rw [show base j = (M (src j) : ℚ) by simp only [base, if_pos hj]]
      simp only [hj, Fin.val_zero, Nat.cast_zero, add_zero, code]
      exact_mod_cast (show (∑ i, digits d i.val * delta (src j) i) = M (src j) by
        simpa only [mul_comm] using hproj.1.symm)
    · have hj' := (hsrc j).resolve_left hj
      let v : ℤ := ∑ i, DigitRank.shiftOneInt D (delta (src j)) i * digits d i.val
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hproj.2
      change C (src j) - 4 ≤ v at hlo
      change v ≤ C (src j) + 4 at hhi
      let b : Fin 9 := ⟨(v - (C (src j) - 4)).toNat, by omega⟩
      have hb : v = C (src j) - 4 + (b.val : ℤ) := by dsimp [b]; omega
      refine ⟨b, ?_⟩
      rw [show base j = ((C (src j) - 4 : ℤ) : ℚ) by simp only [base, if_neg hj]]
      simp only [hj', code]
      exact_mod_cast (show (∑ i, digits d i.val * DigitRank.shiftOneInt D (delta (src j)) i) =
          C (src j) - 4 + (b.val : ℤ) by simpa only [v, mul_comm] using hb)
  let anchor d j := if hd : d ∈ S then Classical.choose (hwindow d hd j) else 0
  have hforms : ∀ d ∈ S, ∀ j,
      (∑ i, (code d i : ℚ) * (forms j i : ℚ)) = base j + ((anchor d j).val : ℚ) := by
    intro d hd j
    simpa only [anchor, dif_pos hd] using Classical.choose_spec (hwindow d hd j)
  have hc := DigitRank.card_le_anchored_bounded_integer_form_fibers S Finset.univ anchor
    _ hLI (fun a j => base j + ((a j).val : ℚ)) code (fun _ _ => Finset.mem_univ _)
    hinj hcode hforms
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hc

/-- The fallback needs only two modulus-sized scalar cells. Here the discrete
carry differences, class offsets, slopes and return numerators are fixed;
the class vertices are only bounded, not encoded. -/
theorem card_steps_of_actualReturn_vertices {ι : Type*} {q D dilation h k L : ℕ}
    (S : Finset (CyclicGroup q D)) (delta : ι → Fin D → ℤ)
    (T : Fin D → ℤ) (c sigma : ι → ℝ) (sigma₀ : ℝ)
    (Y₀ : CyclicGroup q D → Fin D → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hL : ((q : ℝ) + 1) * B ≤ (L : ℝ))
    (hq : 32 ≤ q) (hqOdd : Odd q) (hgap : Nat.Coprime h (q ^ D))
    (hunit : Nat.Coprime dilation (q ^ D))
    (hdelta : ∀ a i, |delta a i| ≤ (h : ℤ)) (hT : ∀ i, |T i| ≤ (k : ℤ))
    (hc : ∀ a, |c a| ≤ 1) (hsigma : ∀ a, |c a + (sigma a - sigma₀) / 2| ≤ (k : ℝ) + 1)
    (hR : (D : ℝ) * h * B < 1)
    (h₂ : (D : ℝ) * h * (((q : ℝ) + 1) * B) < (q : ℝ) / 8)
    (hsmall : ∀ d ∈ S, ∀ i : Fin D, |yRep q D dilation (h • d) i| ≤ B)
    (hvertex : ∀ d ∈ S,
      let beta := yRep q D dilation (h • d)
      |(q : ℝ) ^ 2 * (2 * (∑ i, Y₀ d i * beta i) + sigma₀ * (∑ i, (beta i) ^ 2))| < 1 ∧
      ∀ a, |(q : ℝ) ^ 2 * (2 * (∑ i,
        (Y₀ d i + c a * ((T i : ℝ) + beta i) - (delta a i : ℝ)) * beta i) +
          sigma a * (∑ i, (beta i) ^ 2))| < 1) :
    let V := Submodule.span ℚ (Set.range fun a => fun i => (delta a i : ℚ))
    let r := Module.finrank ℚ (actualDigitCarrySpace V)
    S.card ≤ (2 * (q ^ 2 * D * (k + 1)) + 1) ^ 2 *
      (9 ^ r * (2 * L + 1) ^ (D - r)) := by
  classical
  dsimp only
  let beta d := yRep q D dilation (h • d)
  let U d : ℝ := (q : ℝ) ^ 2 * ∑ i, (T i : ℝ) * beta d i
  let W d : ℝ := (q : ℝ) ^ 2 * ∑ i, (beta d i) ^ 2
  let C : ℕ := q ^ 2 * D * (k + 1)
  let I := Finset.Icc (-(C : ℤ)) (C : ℤ)
  let code d : ℤ × ℤ := (⌊U d⌋, ⌊((k : ℝ) + 1) * W d⌋)
  have hbeta (d : CyclicGroup q D) (i : Fin D) : |beta d i| ≤ 1 := by
    have hi := yRep_mem q D dilation (h • d) i
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hmaps : (S : Set (CyclicGroup q D)).MapsTo code (↑(I ×ˢ I) : Set (ℤ × ℤ)) := by
    intro d _
    apply Finset.mem_product.mpr
    have hmem {v : ℝ} (hv : |v| ≤ (C : ℝ)) : ⌊v⌋ ∈ I := by
      obtain ⟨hl, hu⟩ := abs_le.mp hv
      refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using hl), ?_⟩
      have hf : (⌊v⌋ : ℝ) ≤ (C : ℝ) := (Int.floor_le v).trans hu
      exact_mod_cast hf
    constructor
    · apply hmem
      dsimp only [U]
      rw [abs_mul, abs_of_nonneg (sq_nonneg (q : ℝ))]
      have hsum : |∑ i, (T i : ℝ) * beta d i| ≤ (D : ℝ) * (k + 1) := by
        calc
          _ ≤ ∑ i, |(T i : ℝ) * beta d i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin D, ((k : ℝ) + 1) := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul]
            have hTk : |(T i : ℝ)| ≤ (k : ℝ) := by exact_mod_cast hT i
            simpa using mul_le_mul (hTk.trans (by linarith)) (hbeta d i) (abs_nonneg _)
              (by positivity : 0 ≤ (k : ℝ) + 1)
          _ = _ := by simp [mul_add]
      push_cast [C]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum (sq_nonneg (q : ℝ))
    · apply hmem
      have hnon : 0 ≤ W d := by dsimp only [W]; positivity
      rw [abs_of_nonneg (mul_nonneg (by positivity) hnon)]
      have hsum : (∑ i, (beta d i) ^ 2) ≤ (D : ℝ) := by
        calc
          _ ≤ ∑ _i : Fin D, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            have hi := hbeta d i
            have hh := mul_le_mul hi hi (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
            simpa only [← sq, sq_abs, one_pow] using hh
          _ = _ := by simp
      have hW : W d ≤ (q : ℝ) ^ 2 * D :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg (q : ℝ))
      push_cast [C]
      convert mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (k : ℝ) + 1) using 1
      all_goals first | rfl | ring
  let r := Module.finrank ℚ (actualDigitCarrySpace
    (Submodule.span ℚ (Set.range fun a => fun i => (delta a i : ℚ))))
  let M := 9 ^ r * (2 * L + 1) ^ (D - r)
  have hfiber (u : ℤ × ℤ) : (S.filter fun d => code d = u).card ≤ M := by
    let X (a : ι) : ℝ := c a * (u.1 : ℝ) +
      (c a + (sigma a - sigma₀) / 2) * (u.2 : ℝ) / ((k : ℝ) + 1)
    apply card_steps_of_actualReturn_cells _ delta X B hB hL hq hqOdd hgap hunit
      hdelta hR h₂
    · intro d hd
      exact hsmall d (Finset.mem_filter.mp hd).1
    · intro d hd a
      obtain ⟨hdS, hdcode⟩ := Finset.mem_filter.mp hd
      obtain ⟨hz₀, hz⟩ := hvertex d hdS
      have hp := collisionClass_vertex_carry_projection (q : ℝ) (c a) (sigma a) sigma₀
        (Y₀ d) (fun i => (T i : ℝ)) (beta d) (fun i => (delta a i : ℝ))
      have he := collisionClass_vertex_carry_projection_cell ((k : ℝ) + 1) (c a)
        (c a + (sigma a - sigma₀) / 2) (U d) (W d) _ _ _ (by positivity)
        (hc a) (hsigma a) hz₀ (hz a) hp
      change |c a * ((code d).1 : ℝ) + (c a + (sigma a - sigma₀) / 2) *
        ((code d).2 : ℝ) / ((k : ℝ) + 1) - _| < 3 at he
      rw [hdcode] at he
      exact he
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ _u ∈ I ×ˢ I, M := Finset.sum_le_sum fun u _ => hfiber u
    _ = _ := by
      have hcard : I.card = 2 * C + 1 := by
        dsimp only [I]
        rw [Int.card_Icc]
        omega
      simp [Finset.card_product, hcard, pow_two, C, M, r]

/-- Discrete common input to the certificate and the fallback. The two masks
encode just one witnessing pair per collision class. -/
structure CollisionCarryDescriptor (Label : Type*) (k D : ℕ) where
  gap : Fin k
  numerator : Fin D → Fin k
  boxes : Fin k → Fin D → Label
  carries : Fin k → Fin D → ℤ
  left : Finset (Fin k)
  right : Finset (Fin k)

/-- The class flags must both cover every collision class and contain only
positions selected for such classes. A pair is recoverable from the flags
and class residue without encoding a matching. -/
def CollisionCarryDescriptor.Marks {Label Key : Type*} {k D : ℕ}
    (C : CollisionCarryDescriptor Label k D) (key : Fin k → Key) : Prop :=
  let collides (r : ℕ) := ∃ i j : Fin k, i.val < j.val ∧
    i.val % C.gap.val = r ∧ j.val % C.gap.val = r ∧ key i = key j
  C.left.Nonempty ∧
    (∀ r : Fin C.gap.val, collides r.val → ∃ i ∈ C.left, ∃ j ∈ C.right,
      i.val < j.val ∧ i.val % C.gap.val = r.val ∧ j.val % C.gap.val = r.val ∧ key i = key j ∧
        (∀ u ∈ C.left, u.val % C.gap.val = r.val → u = i) ∧
        (∀ u ∈ C.right, u.val % C.gap.val = r.val → u = j)) ∧
    (∀ i ∈ C.left, collides (i.val % C.gap.val)) ∧ (∀ j ∈ C.right, collides (j.val % C.gap.val))

/-- Collision markers are invariant under finite encodings that preserve
exactly which positions have equal keys. -/
theorem CollisionCarryDescriptor.Marks.of_key_eq_iff
    {Label Key₁ Key₂ : Type*} {k D : ℕ}
    (C : CollisionCarryDescriptor Label k D)
    (raw : Fin k → Key₁) (encoded : Fin k → Key₂)
    (hEq : ∀ i j, encoded i = encoded j ↔ raw i = raw j)
    (H : C.Marks raw) : C.Marks encoded := by
  classical
  rcases H with ⟨hleft, hcover, hleftColl, hrightColl⟩
  refine ⟨hleft, ?_, ?_, ?_⟩
  · intro r hr
    rcases hr with ⟨i, j, hij, hi, hj, hkey⟩
    rcases hcover r ⟨i, j, hij, hi, hj, (hEq i j).mp hkey⟩ with
      ⟨i₀, hi₀, j₀, hj₀, hij₀, hri, hrj, hkey₀, hleft₀, hright₀⟩
    exact ⟨i₀, hi₀, j₀, hj₀, hij₀, hri, hrj, (hEq i₀ j₀).mpr hkey₀,
      hleft₀, hright₀⟩
  · intro i hi
    rcases hleftColl i hi with ⟨i₀, j₀, hij, hri, hrj, hkey⟩
    exact ⟨i₀, j₀, hij, hri, hrj, (hEq i₀ j₀).mpr hkey⟩
  · intro j hj
    rcases hrightColl j hj with ⟨i₀, j₀, hij, hri, hrj, hkey⟩
    exact ⟨i₀, j₀, hij, hri, hrj, (hEq i₀ j₀).mpr hkey⟩

/-- Repeated-key positions can be defined from a finite word even when its
ambient key type is infinite. -/
noncomputable def finiteWordRepeatedKeyPositions
    {Key : Type*} [DecidableEq Key] {k : ℕ} (raw : Fin k → Key) :
    Finset (Fin k) :=
  Finset.univ.filter fun i =>
    1 < (Finset.univ.filter fun j : Fin k => raw j = raw i).card

/-- Residue classes containing a repeated key, without requiring the ambient
key type itself to be finite. -/
noncomputable def finiteWordResidueCollisionPositions
    {Key : Type*} [DecidableEq Key] {k h : ℕ} (raw : Fin k → Key) :
    Finset (Fin k) :=
  Finset.univ.filter fun j =>
    j.val % h ∈ (finiteWordRepeatedKeyPositions raw).image fun i => i.val % h

/-- The finite fiber encoding of an arbitrary key word preserves exactly the
repeated-key residue classes, even for infinite ambient key types. -/
theorem residueCollisionPositions_fiberEncoding_eq
    {Key : Type*} [DecidableEq Key] {k h : ℕ}
    (raw : Fin k → Key) :
    residueCollisionPositions (h := h)
        (fun i => (Finset.univ.filter fun j : Fin k => raw j = raw i)) =
      finiteWordResidueCollisionPositions (h := h) raw := by
  classical
  let encoded (i : Fin k) := Finset.univ.filter fun j : Fin k => raw j = raw i
  have hEq (i j : Fin k) : encoded i = encoded j ↔ raw i = raw j := by
    constructor
    · intro he
      have hi : i ∈ encoded i := by simp [encoded]
      rw [he] at hi
      simpa [encoded] using hi
    · intro hij
      ext t
      simp [encoded, hij]
  have hfiber (i : Fin k) :
      (Finset.univ.filter fun j : Fin k => encoded j = encoded i) =
        (Finset.univ.filter fun j : Fin k => raw j = raw i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hEq j i
  have hrep : repeatedKeyPositions encoded =
      finiteWordRepeatedKeyPositions raw := by
    ext i
    simp only [repeatedKeyPositions, finiteWordRepeatedKeyPositions,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfiber i]
  have hres : repeatedKeyResidues (h := h) encoded =
      (finiteWordRepeatedKeyPositions raw).image fun i => i.val % h := by
    simp [repeatedKeyResidues, hrep]
  unfold residueCollisionPositions finiteWordResidueCollisionPositions
  rw [hres]

/-- Geometric data associated with an actual start and step by the code. -/
def CollisionCarryDescriptor.Realizes (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (C : CollisionCarryDescriptor mesh.Label k D)
    (a d : CyclicGroup q D) : Prop :=
  let n (j : Fin k) := a + (j.val : CyclicGroup q D) * d
  let h := C.gap.val
  let beta := yRep q D dilation (h • d)
  0 < h ∧ h = (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
    if p.1.val ≤ p.2.val ∧ C.boxes p.1 = C.boxes p.2 then p.2.val - p.1.val else 0) ∧
  (∀ j, C.boxes j = secondBox mesh q D dilation (n j)) ∧
  (∀ v, (C.numerator v).val < h ∧ |beta v| ≤ 2 * mesh.H) ∧
  (∀ (j : Fin k) v, yRep q D dilation (n j) v = yRep q D dilation a v +
    ((j : ℝ) / h) * (((C.numerator v).val : ℝ) + beta v) - (C.carries j v : ℝ)) ∧
  (∀ (j : Fin k) v, j.val < h → -(1 : ℤ) ≤ C.carries j v ∧ C.carries j v ≤ (h : ℤ) - 1) ∧
  C.Marks (fun j => perturbationKey mesh q D dilation (n j))

/-- A realized descriptor's gap is the gcd of collisions in any key whose
first coordinate is exactly the descriptor's box label. This identifies the
residue modulus used by the rich-flip split with the descriptor's own gap. -/
theorem CollisionCarryDescriptor.gap_eq_first_coordinate_collision_gcd
    (mesh : AdaptiveMesh) {Band : Type*} [DecidableEq Band]
    {k D : ℕ} (C : CollisionCarryDescriptor mesh.Label k D)
    (key : Fin k → (Fin D → mesh.Label) × Band)
    (hbox : ∀ i, (key i).1 = C.boxes i)
    {q dilation : ℕ}
    (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) :
    C.gap.val = (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ (key p.1).1 = (key p.2).1
      then p.2.val - p.1.val else 0) := by
  have hreal := H.2.1
  change C.gap.val = (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
    if p.1.val ≤ p.2.val ∧ C.boxes p.1 = C.boxes p.2
    then p.2.val - p.1.val else 0) at hreal
  calc
    C.gap.val = (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
        if p.1.val ≤ p.2.val ∧ C.boxes p.1 = C.boxes p.2
        then p.2.val - p.1.val else 0) := hreal
    _ = (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
        if p.1.val ≤ p.2.val ∧ (key p.1).1 = (key p.2).1
        then p.2.val - p.1.val else 0) := by
      congr 1
      funext p
      simp [hbox]

/-- Equal literal keys with the descriptor box as first coordinate lie in
one residue class modulo the realized descriptor gap. This is the exact
residue-class interface required by the rich-flip certificate split. -/
theorem CollisionCarryDescriptor.same_key_same_gap_residue
    (mesh : AdaptiveMesh) {Band : Type*} [DecidableEq Band]
    {k D : ℕ} (C : CollisionCarryDescriptor mesh.Label k D)
    (key : Fin k → (Fin D → mesh.Label) × Band)
    (hbox : ∀ i, (key i).1 = C.boxes i)
    {q dilation : ℕ}
    (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) :
    ∀ i j, key i = key j → i.val % C.gap.val = j.val % C.gap.val := by
  have hgap := C.gap_eq_first_coordinate_collision_gcd mesh key hbox a d H
  apply pair_box_return_divisor_residue key
  intro i j hij hfirst
  have hd := boxReturnGapGcd_dvd (fun t => (key t).1) hij hfirst
  rw [← hgap] at hd
  exact hd

/-- A realized geometric key word admits a genuinely finite encoding with
exactly the same key equalities, marker data, and collision residues. -/
theorem realized_finiteLiteralKey_encoding
    (mesh : AdaptiveMesh) {k D q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) :
    ∃ encoded : Fin k → Finset (Fin k),
      (∀ i j, encoded i = encoded j ↔
        perturbationKey mesh q D dilation
          (a + (i.val : CyclicGroup q D) * d) =
        perturbationKey mesh q D dilation
          (a + (j.val : CyclicGroup q D) * d)) ∧
      C.Marks encoded ∧
      ∀ i j, encoded i = encoded j →
        i.val % C.gap.val = j.val % C.gap.val := by
  classical
  let raw (i : Fin k) := perturbationKey mesh q D dilation
    (a + (i.val : CyclicGroup q D) * d)
  let encoded (i : Fin k) := Finset.univ.filter fun j : Fin k => raw j = raw i
  have hEq (i j : Fin k) : encoded i = encoded j ↔ raw i = raw j := by
    constructor
    · intro he
      have hi : i ∈ encoded i := by simp [encoded]
      rw [he] at hi
      simpa [encoded] using hi
    · intro hij
      ext t
      simp [encoded, hij]
  have hmarks : C.Marks raw := by
    simpa [raw] using H.2.2.2.2.2.2
  have hbox : ∀ i, (raw i).1 = C.boxes i := by
    intro i
    simpa [raw, perturbationKey, yGeometricKey, geometricKey] using
      (H.2.2.1 i).symm
  have hres := C.same_key_same_gap_residue mesh raw hbox a d H
  refine ⟨encoded, ?_, ?_, ?_⟩
  · intro i j
    exact hEq i j
  · exact CollisionCarryDescriptor.Marks.of_key_eq_iff C raw encoded hEq hmarks
  · intro i j hij
    exact hres i j ((hEq i j).mp hij)

set_option maxHeartbeats 600000 in
/-- All actual progressions with a literal repeated key have a discrete
carry descriptor drawn from a common finite family of low entropy. The
start and step are not stored in this descriptor. -/
theorem exists_collisionCarryDescriptor_family (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1) (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D) :
    ∃ F : Finset (CollisionCarryDescriptor mesh.Label k D),
      (∀ a d : CyclicGroup q D,
        let n (j : Fin k) := a + (j.val : CyclicGroup q D) * d
        let key := fun j => perturbationKey mesh q D dilation (n j)
        (∃ i j : Fin k, i.val < j.val ∧ key i = key j) →
        ∃ C ∈ F, C.Realizes mesh (dilation := dilation) a d) ∧
      F.card ≤ (k ^ (D + 1) * ((16 * (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6) *
        (16 * (k * (2 * k) + 1) ^ 6)) ^ D) * (2 ^ k * 2 ^ k) := by
  classical
  obtain ⟨S, hS, hcS⟩ := exists_secondBox_augmentedWord_family mesh (D := D)
    (dilation := dilation) (k := k) hq
  let G := (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin D → Fin k))
  let M := (Finset.univ : Finset (Finset (Fin k))) ×ˢ (Finset.univ : Finset (Finset (Fin k)))
  let F := ((G ×ˢ S) ×ˢ M).image fun p =>
    CollisionCarryDescriptor.mk p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2
  refine ⟨F, ?_, ?_⟩
  · intro a d
    dsimp only
    let n (j : Fin k) := a + (j.val : CyclicGroup q D) * d
    let key := fun j => perturbationKey mesh q D dilation (n j)
    let box := fun j => secondBox mesh q D dilation (n j)
    rintro ⟨i, j, hij, heq⟩
    have hb : box i = box j := congrArg Prod.fst heq
    let h := (Finset.univ : Finset (Fin k × Fin k)).gcd (fun p =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0)
    obtain ⟨hh, hhk, hβ, _⟩ := secondBox_global_gap_gcd_collision_affine mesh hq a d
      hsmall halpha hij hb
    change 0 < h at hh
    change h < k at hhk
    change ∀ v, |yRep q D dilation (h • d) v| ≤ 2 * mesh.H at hβ
    obtain ⟨t, m, ht, hm, hp, hm'⟩ := hS a d h hh
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh
    have hhkR : (h : ℝ) ≤ k := by exact_mod_cast hhk.le
    have hβ' (v : Fin D) : |yRep q D dilation (h • d) v| < 1 / (h : ℝ) := by
      apply (hβ v).trans_lt
      rw [lt_div_iff₀ hhR]
      nlinarith [mul_le_mul_of_nonneg_left hhkR mesh.H_pos.le,
        mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) mesh.H_pos.le]
    let t₀ (v : Fin D) : Fin k := ⟨(t v).toNat, by have := ht v; omega⟩
    have ht₀ (v : Fin D) : ((t₀ v).val : ℤ) = t v := Int.toNat_of_nonneg (ht v).1
    obtain ⟨I, J, hIJ, hI, hJ⟩ := exists_collisionClass_pair_markers (h := h) key
    have hmod : i.val % h = j.val % h := globalBoxGapGcd_mod_eq_of_label_eq box hij.le hb
    let r : Fin h := ⟨i.val % h, Nat.mod_lt _ hh⟩
    obtain ⟨u, huI, _, _, _⟩ := hIJ r ⟨i, j, hij, rfl, hmod.symm, heq⟩
    let C := CollisionCarryDescriptor.mk ⟨h, hhk⟩ t₀ box m I J
    refine ⟨C, ?_, hh, rfl, fun _ => rfl, ?_, ?_, ?_, ⟨⟨u, huI⟩, hIJ, hI, hJ⟩⟩
    · apply Finset.mem_image.mpr
      refine ⟨(((⟨h, hhk⟩, t₀), (box, m)), (I, J)), ?_, rfl⟩
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_product.mpr ⟨by simp [G], hm⟩, by simp [M]⟩
    · intro v
      exact ⟨by have := (ht v).2; change (t v).toNat < h; omega, hβ v⟩
    · intro l v
      have htR : ((t₀ v).val : ℝ) = (t v : ℝ) := by exact_mod_cast ht₀ v
      change yRep q D dilation (n l) v = yRep q D dilation a v + ((l : ℝ) / h) *
        (((t₀ v).val : ℝ) + yRep q D dilation (h • d) v) - (m l v : ℝ)
      rw [htR]
      exact hp l v
    · intro l v hl
      exact hm' l v hl (hβ' v)
  · calc
      F.card ≤ ((G ×ˢ S) ×ˢ M).card := Finset.card_image_le
      _ = G.card * S.card * M.card := by simp [Finset.card_product, mul_assoc]
      _ ≤ (k ^ (D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ D) * (2 ^ k * 2 ^ k) := by
        have hg : G.card = k ^ (D + 1) := by simp [G, pow_succ, mul_comm]
        have hm : M.card = 2 ^ k * 2 ^ k := by simp [M]
        rw [hg, hm]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcS)

namespace CollisionCarryDescriptor

variable {Label Key : Type*} {k D : ℕ}

theorem gap_coprime_primePower (s : OneNinthPrimeScale k)
    (C : CollisionCarryDescriptor s.mesh.Label k D)
    {dilation : ℕ} (a d : CyclicGroup s.q D)
    (H : C.Realizes s.mesh (dilation := dilation) a d) :
    Nat.Coprime C.gap.val (s.q ^ D) := by
  have hgapPos : 0 < C.gap.val := H.1
  have hgapPrime : C.gap.val < s.P := by
    have hp := s.prime_lower
    omega
  have hcop : Nat.Coprime C.gap.val ((s.P ^ s.e) ^ D) :=
    ((Nat.coprime_of_lt_prime (Nat.ne_of_gt hgapPos) hgapPrime s.prime).symm.pow_right s.e).pow_right D
  rw [s.q_eq_pow]
  exact hcop

/-- Residue representative of the collision class containing a flagged position. -/
def classStart (C : CollisionCarryDescriptor Label k D) (i : Fin k) : Fin k :=
  ⟨i.val % C.gap.val, (Nat.mod_le _ _).trans_lt i.isLt⟩

/-- The first collision class is determined by the first-position flags. -/
noncomputable def anchor (C : CollisionCarryDescriptor Label k D) : Fin k := by
  classical
  exact if he : (C.left.image C.classStart).Nonempty then (C.left.image C.classStart).min' he else C.gap

theorem exists_classStart_eq_anchor (C : CollisionCarryDescriptor Label k D) (h : C.left.Nonempty) :
    ∃ i ∈ C.left, C.classStart i = C.anchor := by
  classical
  have he : (C.left.image C.classStart).Nonempty := h.image _
  rw [anchor, dif_pos he]
  exact Finset.mem_image.mp (Finset.min'_mem _ _)

/-- A descriptor-only representative for each residue class. When the class
has a left marker, choose its least such position; otherwise use a harmless
fallback. Thus this choice is independent of the realization direction. -/
noncomputable def canonicalLeftRepresentative
    (C : CollisionCarryDescriptor Label k D) (hleft : C.left.Nonempty)
    (j : Fin k) : {i : Fin k // i ∈ C.left} := by
  classical
  let S := C.left.filter fun i => C.classStart i = C.classStart j
  by_cases hS : S.Nonempty
  · exact ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).1⟩
  · exact ⟨C.left.min' hleft, Finset.min'_mem _ _⟩

/-- Every progression index splits into its collision-class residue and a
number of full descriptor-gap returns. This is the index decomposition needed
to view each collision class as a subprogression with step `gap • d`. -/
theorem index_smul_eq_classStart_add_gapReturns
    (C : CollisionCarryDescriptor Label k D) {X : Type*} [AddCommMonoid X]
    (i : Fin k) (x : X) :
    i.val • x = (C.classStart i).val • x +
      (i.val / C.gap.val) • (C.gap.val • x) := by
  have hindex : (C.classStart i).val + (i.val / C.gap.val) * C.gap.val = i.val := by
    change i.val % C.gap.val + (i.val / C.gap.val) * C.gap.val = i.val
    rw [Nat.mul_comm]
    exact Nat.mod_add_div _ _
  calc
    i.val • x = (C.classStart i).val • x +
        (i.val / C.gap.val * C.gap.val) • x := by
      rw [← congrArg (fun n : ℕ => n • x) hindex, add_nsmul]
    _ = (C.classStart i).val • x +
        (i.val / C.gap.val) • (C.gap.val • x) := by rw [mul_nsmul']

theorem progressionPoint_eq_classStart_add_gapReturns
    (C : CollisionCarryDescriptor Label k D) {q : ℕ}
    (a d : CyclicGroup q D) (i : Fin k) :
    a + (i.val : CyclicGroup q D) * d =
      (a + (C.classStart i).val • d) +
        (i.val / C.gap.val) • (C.gap.val • d) := by
  have h := C.index_smul_eq_classStart_add_gapReturns i d
  simpa [nsmul_eq_mul, add_assoc] using congrArg (fun x : CyclicGroup q D => a + x) h

theorem left_unique_of_same_residue (C : CollisionCarryDescriptor Label k D)
    (key : Fin k → Key) (H : C.Marks key) (hgap : 0 < C.gap.val)
    {i j : Fin k} (hi : i ∈ C.left) (hj : j ∈ C.left)
    (hmod : i.val % C.gap.val = j.val % C.gap.val) : i = j := by
  classical
  let r : Fin C.gap.val := ⟨i.val % C.gap.val, Nat.mod_lt _ hgap⟩
  have hcollides := H.2.2.1 i hi
  obtain ⟨u, hu, v, hv, huv, hur, hvr, hkey, hleft, hright⟩ := H.2.1 r hcollides
  have hiu : i = u := hleft i hi (by simp [r])
  have hju : j = u := hleft j hj (by simp [r, hmod])
  exact hiu.trans hju.symm

theorem canonicalLeftRepresentative_eq_of_classStart
    (C : CollisionCarryDescriptor Label k D) (hleft : C.left.Nonempty)
    (key : Fin k → Key) (Hmarks : C.Marks key) (hgap : 0 < C.gap.val)
    {i : {i : Fin k // i ∈ C.left}} (j : Fin k)
    (hstart : C.classStart i.val = C.classStart j) :
    C.canonicalLeftRepresentative hleft j = i := by
  classical
  have hS : (C.left.filter fun u => C.classStart u = C.classStart j).Nonempty :=
    ⟨i.val, Finset.mem_filter.mpr ⟨i.property, hstart⟩⟩
  apply Subtype.ext
  simp [canonicalLeftRepresentative, hS]
  symm
  apply C.left_unique_of_same_residue key Hmarks hgap i.property
    (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1
  have hv := congrArg Fin.val hstart
  have hc := congrArg Fin.val (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  simpa only [classStart] using hv.trans hc.symm

theorem canonicalLeftRepresentative_classStart_eq
    (C : CollisionCarryDescriptor Label k D) (hleft : C.left.Nonempty)
    (j : Fin k)
    (hclass : ∃ i ∈ C.left, C.classStart i = C.classStart j) :
    C.classStart (C.canonicalLeftRepresentative hleft j).val = C.classStart j := by
  classical
  let S := C.left.filter fun i => C.classStart i = C.classStart j
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hstart⟩ := hclass
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hstart⟩⟩
  simpa [canonicalLeftRepresentative, S, hS] using
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2

/-- Every position in a residue class containing a repeated literal key has
one marked left representative. The descriptor's equal-key residue invariant
is the only geometric input; this converts the finite rich-flip positions to
the class-indexed carry formulas. -/
theorem residueCollisionPosition_has_left
    (C : CollisionCarryDescriptor Label k D) [Fintype Key] [DecidableEq Key]
    (key : Fin k → Key) (H : C.Marks key) (hgap : 0 < C.gap.val)
    (hres : ∀ i j, key i = key j →
      i.val % C.gap.val = j.val % C.gap.val)
    {j : Fin k}
    (hj : j ∈ residueCollisionPositions (h := C.gap.val) key) :
    ∃ i ∈ C.left, i.val % C.gap.val = j.val % C.gap.val := by
  classical
  have hresidue : j.val % C.gap.val ∈ repeatedKeyResidues
      (h := C.gap.val) key := by
    exact (Finset.mem_filter.mp hj).2
  obtain ⟨r, hr, hmod⟩ := Finset.mem_image.mp hresidue
  have hcard : 1 < (Finset.univ.filter fun u : Fin k => key u = key r).card := by
    exact (Finset.mem_filter.mp hr).2
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hcard
  have huk : key u = key r := (Finset.mem_filter.mp hu).2
  have hvk : key v = key r := (Finset.mem_filter.mp hv).2
  have hsame : key u = key v := huk.trans hvk.symm
  have humod := hres u r huk
  have hvmod := hres v r hvk
  have hcollides : ∃ x y : Fin k, x.val < y.val ∧
      x.val % C.gap.val = j.val % C.gap.val ∧
      y.val % C.gap.val = j.val % C.gap.val ∧ key x = key y := by
    rcases lt_or_gt_of_ne huv with huv' | huv'
    · exact ⟨u, v, huv', by rw [humod, hmod], by rw [hvmod, hmod], hsame⟩
    · exact ⟨v, u, huv', by rw [hvmod, hmod], by rw [humod, hmod], hsame.symm⟩
  let residue : Fin C.gap.val := ⟨j.val % C.gap.val, Nat.mod_lt _ hgap⟩
  obtain ⟨i, hi, _l, _hl, _lt, hires, _hls, _heq, _left, _right⟩ :=
    H.2.1 residue hcollides
  exact ⟨i, hi, hires⟩

theorem residueCollisionPosition_unique_left
    (C : CollisionCarryDescriptor Label k D) [Fintype Key] [DecidableEq Key]
    (key : Fin k → Key) (H : C.Marks key) (hgap : 0 < C.gap.val)
    (hres : ∀ i j, key i = key j →
      i.val % C.gap.val = j.val % C.gap.val)
    {j : Fin k}
    (hj : j ∈ residueCollisionPositions (h := C.gap.val) key) :
    ∃! i, i ∈ C.left ∧ i.val % C.gap.val = j.val % C.gap.val := by
  obtain ⟨i, hi, hmod⟩ := C.residueCollisionPosition_has_left
    key H hgap hres hj
  refine ⟨i, ⟨hi, hmod⟩, ?_⟩
  intro i' hi'
  exact C.left_unique_of_same_residue key H hgap hi'.1 hi
    (hi'.2.trans hmod.symm)

theorem residueCollisionPosition_classStart_eq
    (C : CollisionCarryDescriptor Label k D) [Fintype Key] [DecidableEq Key]
    (key : Fin k → Key) (H : C.Marks key) (hgap : 0 < C.gap.val)
    (hres : ∀ i j, key i = key j →
      i.val % C.gap.val = j.val % C.gap.val)
    {j : Fin k}
    (hj : j ∈ residueCollisionPositions (h := C.gap.val) key) :
    ∃ i ∈ C.left, C.classStart i = C.classStart j := by
  obtain ⟨i, hi, hmod⟩ := C.residueCollisionPosition_has_left
    key H hgap hres hj
  refine ⟨i, hi, Fin.ext ?_⟩
  simp only [classStart]
  exact hmod

/-- Recover the unique marked right endpoint of the local collision pair. -/
noncomputable def mate (C : CollisionCarryDescriptor Label k D) (i : Fin k) : Fin k := by
  classical
  exact if he : ∃ j ∈ C.right, j.val % C.gap.val = i.val % C.gap.val then Classical.choose he else i

theorem mate_spec (C : CollisionCarryDescriptor Label k D) (key : Fin k → Key)
    (H : C.Marks key) {i : Fin k} (hi : i ∈ C.left) :
    i.val < (C.mate i).val ∧ (C.mate i).val % C.gap.val = i.val % C.gap.val ∧
      key i = key (C.mate i) := by
  classical
  have hh : 0 < C.gap.val ∨ C.gap.val = 0 := Nat.eq_zero_or_pos _ |>.symm
  by_cases hpos : 0 < C.gap.val
  · let r : Fin C.gap.val := ⟨i.val % C.gap.val, Nat.mod_lt _ hpos⟩
    obtain ⟨u, hu, v, hv, huv, hur, hvr, hkey, hleft, hright⟩ := H.2.1 r (H.2.2.1 i hi)
    have hei := hleft i hi rfl
    subst u
    have he : ∃ j ∈ C.right, j.val % C.gap.val = i.val % C.gap.val := ⟨v, hv, hvr⟩
    have hmate : C.mate i = v := by
      rw [mate, dif_pos he]
      exact hright _ (Classical.choose_spec he).1 (Classical.choose_spec he).2
    rw [hmate]
    exact ⟨huv, hvr, hkey⟩
  · have he := hh.resolve_left hpos
    obtain ⟨u, v, huv, hu, hv, _⟩ := H.2.2.1 i hi
    simp only [he, Nat.mod_zero] at hu hv
    omega

/-- Vertex index recovered from the two flags of one class. -/
noncomputable def sigma (C : CollisionCarryDescriptor Label k D) (i : Fin k) : ℝ :=
  ((i.val / C.gap.val : ℕ) : ℝ) + (((C.mate i).val / C.gap.val : ℕ) : ℝ)

/-- The original carry difference, anchored at the first collision class. -/
noncomputable def delta (C : CollisionCarryDescriptor Label k D) (i : Fin k) (v : Fin D) : ℤ :=
  C.carries (C.classStart i) v - C.carries C.anchor v

/-- Offset of a collision class from the first collision class. -/
noncomputable def classOffset (C : CollisionCarryDescriptor Label k D) (i : Fin k) : ℝ :=
  ((C.classStart i : ℝ) - (C.anchor : ℝ)) / C.gap.val

/-- The anchor is the least flagged residue, so each realized collision
class has a nonnegative anchored offset. -/
theorem classOffset_nonneg_of_mem (C : CollisionCarryDescriptor Label k D)
    (hleft : C.left.Nonempty) (hgap : 0 < C.gap.val)
    {i : Fin k} (hi : i ∈ C.left) :
    0 ≤ C.classOffset i := by
  classical
  have hmem : C.classStart i ∈ C.left.image C.classStart :=
    Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hmin := Finset.min'_le (C.left.image C.classStart) (C.classStart i) hmem
  have hanchor : C.anchor ≤ C.classStart i := by
    simpa [anchor, Finset.image_nonempty.mpr hleft] using hmin
  have hval : C.anchor.val ≤ (C.classStart i).val :=
    Fin.le_iff_val_le_val.mp hanchor
  have hvalR : (C.anchor.val : ℝ) ≤ ((C.classStart i).val : ℝ) := by
    exact_mod_cast hval
  have hgapR : (0 : ℝ) < (C.gap.val : ℝ) := by exact_mod_cast hgap
  rw [classOffset]
  change 0 ≤ (((C.classStart i).val : ℝ) - (C.anchor.val : ℝ)) /
    (C.gap.val : ℝ)
  exact div_nonneg (by linarith) hgapR.le


theorem numerator_abs_le_k (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) :
    ∀ v, |((C.numerator v).val : ℤ)| ≤ (k : ℤ) := by
  intro v
  have hlt : (C.numerator v).val < C.gap.val := H.2.2.2.1 v |>.1
  have hle : (C.numerator v).val ≤ k := by omega
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast hle

theorem classOffset_abs_le_one (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    ∀ i ∈ C.left, |C.classOffset i| ≤ 1 := by
  intro i hi
  have hgap := H.1
  have hi_lt : (C.classStart i).val < C.gap.val := by
    simp only [classStart]
    exact Nat.mod_lt _ hgap
  obtain ⟨i₀, hi₀, hanchor⟩ := exists_classStart_eq_anchor C hleft
  have h₀_lt : C.anchor.val < C.gap.val := by
    rw [← hanchor]
    simp only [classStart]
    exact Nat.mod_lt _ hgap
  have hx : ((C.classStart i).val : ℝ) ≤ C.gap.val := by exact_mod_cast hi_lt.le
  have hy : (C.anchor.val : ℝ) ≤ C.gap.val := by exact_mod_cast h₀_lt.le
  have hnum : |((C.classStart i).val : ℝ) - (C.anchor.val : ℝ)| ≤ C.gap.val := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hgR : (0 : ℝ) < (C.gap.val : ℝ) := by exact_mod_cast hgap
  change |((C.classStart i : ℝ) - (C.anchor : ℝ)) / (C.gap.val : ℝ)| ≤ 1
  rw [abs_div, abs_of_pos hgR]
  exact (div_le_one₀ hgR).2 hnum

/-- The coefficient multiplying the bounded collision-vertex error at a
progression index is nonnegative and lies within the fixed-cell slope budget.
The residue condition identifies the class, while the quotient counts full
returns of its gap. -/
theorem classOffset_add_returnQuotient_bounds (mesh : AdaptiveMesh)
    {q dilation : ℕ} (C : CollisionCarryDescriptor mesh.Label k D)
    (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d)
    (hleft : C.left.Nonempty) (hgap : 0 < C.gap.val)
    {i m : Fin k} (hi : i ∈ C.left)
    (_hres : m.val % C.gap.val = (C.classStart i).val) :
    0 ≤ ((m.val / C.gap.val : ℕ) : ℝ) + C.classOffset i ∧
      ((m.val / C.gap.val : ℕ) : ℝ) + C.classOffset i ≤
        2 * ((k / C.gap.val + 1 : ℕ) : ℝ) + 5 := by
  have hco := C.classOffset_abs_le_one mesh a d H hleft i hi
  have hco0 := C.classOffset_nonneg_of_mem hleft hgap hi
  have hco1 : C.classOffset i ≤ 1 := (abs_le.mp hco).2
  have hm : m.val ≤ k := Nat.le_of_lt m.isLt
  have hquot : m.val / C.gap.val ≤ k / C.gap.val :=
    Nat.div_le_div_right hm
  have hquotR : ((m.val / C.gap.val : ℕ) : ℝ) ≤
      ((k / C.gap.val : ℕ) : ℝ) := by
    exact_mod_cast hquot
  have hnonneg : (0 : ℝ) ≤ ((m.val / C.gap.val : ℕ) : ℝ) := by positivity
  constructor
  · linarith
  · have hquot' : ((k / C.gap.val : ℕ) : ℝ) ≤
        ((k / C.gap.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (k / C.gap.val)
    nlinarith

theorem sigma_abs_le_twice_k (C : CollisionCarryDescriptor Label k D)
    (i : Fin k) :
    0 ≤ C.sigma i ∧ C.sigma i ≤ 2 * (k : ℝ) := by
  dsimp [sigma]
  have h₁ : ((i.val / C.gap.val : ℕ) : ℝ) ≤ k := by
    have h := Nat.div_le_self i.val C.gap.val
    exact_mod_cast h.trans (Nat.le_of_lt i.isLt)
  have h₂ : (((C.mate i).val / C.gap.val : ℕ) : ℝ) ≤ k := by
    have h := Nat.div_le_self (C.mate i).val C.gap.val
    exact_mod_cast h.trans (Nat.le_of_lt (C.mate i).isLt)
  constructor
  · positivity
  · nlinarith [h₁, h₂]

theorem classOffset_sigma_bound (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    (i₀ : Fin k) (_hi₀ : i₀ ∈ C.left) :
    ∀ i ∈ C.left,
      |C.classOffset i + (C.sigma i - C.sigma i₀) / 2| ≤ (k : ℝ) + 1 := by
  have hco := C.classOffset_abs_le_one mesh a d H hleft
  have hs i := C.sigma_abs_le_twice_k i
  intro i hi
  have hdiff : |C.sigma i - C.sigma i₀| ≤ 2 * (k : ℝ) := by
    obtain ⟨hlo, hhi⟩ := hs i
    obtain ⟨hlo₀, hhi₀⟩ := hs i₀
    apply abs_le.mpr
    constructor <;> nlinarith
  have hhalf : |(C.sigma i - C.sigma i₀) / 2| ≤ (k : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  calc
    |C.classOffset i + (C.sigma i - C.sigma i₀) / 2| ≤
        |C.classOffset i| + |(C.sigma i - C.sigma i₀) / 2| := abs_add_le _ _
    _ ≤ 1 + (k : ℝ) := add_le_add (hco i hi) hhalf
    _ = (k : ℝ) + 1 := by ring

/-- Every flagged collision class has the same bounded carry difference
relative to the first class that is used in the rank code. -/
theorem anchored_carry_identity (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    (∀ i ∈ C.left, ∀ v, |C.delta i v| ≤ (C.gap.val : ℤ)) ∧
      ∀ i ∈ C.left, ∀ v,
        yRep q D dilation (a + (C.classStart i).val • d) v =
          yRep q D dilation (a + C.anchor.val • d) v +
            C.classOffset i * (((C.numerator v).val : ℝ) +
              yRep q D dilation (C.gap.val • d) v) - (C.delta i v : ℝ) := by
  classical
  rcases H with ⟨hh, _, _, hnum, hpath, hbound, _⟩
  obtain ⟨i₀, hi₀, hstart₀⟩ := exists_classStart_eq_anchor C hleft
  have h₀ : C.anchor.val < C.gap.val := by
    rw [← hstart₀]
    exact Nat.mod_lt _ hh
  let Y (j : Fin k) (v : Fin D) :=
    yRep q D dilation (a + (j.val : CyclicGroup q D) * d) v
  let t (v : Fin D) : ℤ := (C.numerator v).val
  have hcarry : ∀ (j : Fin k) (v : Fin D), j.val < C.gap.val →
      -(1 : ℤ) ≤ C.carries j v ∧ C.carries j v ≤ (C.gap.val : ℤ) - 1 := hbound
  have hrelative (i : Fin k) (hi : i ∈ C.left) :
      (∀ v, |C.carries (C.classStart i) v - C.carries C.anchor v| ≤
        (C.gap.val : ℤ)) ∧
      ∀ v, Y (C.classStart i) v = Y C.anchor v +
        (((C.classStart i : ℝ) - (C.anchor : ℝ)) / C.gap.val) *
          ((t v : ℝ) + yRep q D dilation (C.gap.val • d) v) -
          (C.carries (C.classStart i) v - C.carries C.anchor v : ℝ) := by
    have h := progressionCarry_relative (A := yRep q D dilation a)
      (beta := yRep q D dilation (C.gap.val • d)) (t := t) (Y := Y)
      (m := C.carries) hpath hcarry (a₀ := C.anchor) (a := C.classStart i) h₀
      (by exact Nat.mod_lt _ hh)
    simpa only [Y, t, nsmul_eq_mul, Int.cast_sub] using h
  refine ⟨?_, ?_⟩
  · intro i hi v
    have h := hrelative i hi
    simpa only [delta] using h.1 v
  · intro i hi v
    have hp := (hrelative i hi).2 v
    have ht : (t v : ℝ) = ((C.numerator v).val : ℝ) := by simp [t]
    rw [ht] at hp
    simpa only [Y, delta, classOffset, nsmul_eq_mul, Int.cast_sub] using hp

/-- The common digit rank of the discrete descriptor, occupied by the
literal (un-padded) carry differences and their single shifts. -/
noncomputable def digitRank (C : CollisionCarryDescriptor Label k D) : ℕ :=
  Module.finrank ℚ (actualDigitCarrySpace (Submodule.span ℚ (Set.range
    fun i : {i // i ∈ C.left} => fun v => (C.delta i.val v : ℚ))))

/-- Select a digit-carry basis from descriptor data alone. The forms and
span identity are independent of any geometric realization; realizability is
needed only later to prove the numeric bound on these already fixed forms. -/
theorem exists_descriptor_digitCarry_basis
    (C : CollisionCarryDescriptor Label k D) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      LinearIndependent ℚ (fun j v => (forms j v : ℚ)) ∧
      Submodule.span ℚ (Set.range fun j v => (forms j v : ℚ)) =
        actualDigitCarrySpace (Submodule.span ℚ (Set.range
          fun i : {i // i ∈ C.left} => fun v => (C.delta i.val v : ℚ))) ∧
      ∀ j, ∃ i : {i // i ∈ C.left},
        forms j = C.delta i.val ∨
        forms j = DigitRank.shiftOneInt D (C.delta i.val) := by
  classical
  let delta (i : {i // i ∈ C.left}) (v : Fin D) := C.delta i.val v
  let V := Submodule.span ℚ (Set.range fun i => fun v => (delta i v : ℚ))
  let r := Module.finrank ℚ (actualDigitCarrySpace V)
  have hG : Submodule.span ℚ
      (Set.range (fun i => fun v => (delta i v : ℚ)) ∪
        DigitRank.shiftOne D '' Set.range (fun i => fun v => (delta i v : ℚ))) =
      actualDigitCarrySpace V := by
    simp only [actualDigitCarrySpace, V, Submodule.span_union, Submodule.map_span]
  obtain ⟨T, hTG, hcT, hsT, _hlT⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ
      (Set.range (fun i => fun v => (delta i v : ℚ)) ∪
        DigitRank.shiftOne D '' Set.range (fun i => fun v => (delta i v : ℚ)))
  have hcard : T.card = r := by rw [hcT, hG]
  let e : Fin r ≃ (T : Set (Fin D → ℚ)) :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have hform (j : Fin r) : ∃ z : Fin D → ℤ,
      (fun v => (z v : ℚ)) = (e j).val ∧
      ∃ i : {i // i ∈ C.left},
        z = C.delta i.val ∨ z = DigitRank.shiftOneInt D (C.delta i.val) := by
    rcases hTG (e j).property with ⟨i, hi⟩ | ⟨x, ⟨i, rfl⟩, hi⟩
    · exact ⟨C.delta i.val, hi, i, Or.inl rfl⟩
    · exact ⟨DigitRank.shiftOneInt D (C.delta i.val),
        (DigitRank.shiftOne_cast_int (C.delta i.val)).symm.trans hi,
        i, Or.inr rfl⟩
  choose forms hf hsrc using hform
  have he : Set.range (fun j => fun v => (forms j v : ℚ)) = (T : Set (Fin D → ℚ)) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      change (fun v => (forms j v : ℚ)) ∈ (T : Set (Fin D → ℚ))
      rw [hf j]
      exact (e j).property
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      change (fun v => (forms (e.symm ⟨x, hx⟩) v : ℚ)) = x
      rw [hf, e.apply_symm_apply]
  have hspan : Submodule.span ℚ
      (Set.range fun j => fun v => (forms j v : ℚ)) = actualDigitCarrySpace V := by
    rw [he, hsT, hG]
  refine ⟨forms, ?_, hspan, ?_⟩
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin r) =
      Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun j => fun v => (forms j v : ℚ)))
    rw [hspan, Fintype.card_fin]
  · intro j
    obtain ⟨i, hi | hi⟩ := hsrc j
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr hi⟩

/-- Canonical (noncomputable) digit-carry basis fixed by descriptor data. -/
noncomputable def descriptorDigitCarryBasis
    (C : CollisionCarryDescriptor Label k D) :
    Fin C.digitRank → Fin D → ℤ :=
  Classical.choose C.exists_descriptor_digitCarry_basis

theorem descriptorDigitCarryBasis_spec
    (C : CollisionCarryDescriptor Label k D) :
    LinearIndependent ℚ (fun j v => (C.descriptorDigitCarryBasis j v : ℚ)) ∧
      Submodule.span ℚ (Set.range fun j v =>
        (C.descriptorDigitCarryBasis j v : ℚ)) =
          actualDigitCarrySpace (Submodule.span ℚ (Set.range
            fun i : {i // i ∈ C.left} => fun v => (C.delta i.val v : ℚ))) ∧
      ∀ j, ∃ i : {i // i ∈ C.left},
        C.descriptorDigitCarryBasis j = C.delta i.val ∨
        C.descriptorDigitCarryBasis j = DigitRank.shiftOneInt D (C.delta i.val) :=
  Classical.choose_spec C.exists_descriptor_digitCarry_basis

/-- The descriptor's shared actual-digit rank has a basis of literal bounded
carry differences and their shifts, so both fallback projections use the
same rank index. -/
theorem exists_rank_basis (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      LinearIndependent ℚ (fun j v => (forms j v : ℚ)) ∧
      Submodule.span ℚ (Set.range fun j v => (forms j v : ℚ)) =
        actualDigitCarrySpace (Submodule.span ℚ (Set.range
          fun i : {i // i ∈ C.left} => fun v => (C.delta i.val v : ℚ))) ∧
      (∀ j, ∃ i : {i // i ∈ C.left},
        forms j = C.delta i.val ∨ forms j = DigitRank.shiftOneInt D (C.delta i.val)) ∧
      ∀ j v, |forms j v| ≤ (C.gap.val : ℤ) := by
  obtain ⟨hLI, hspan, hsrc⟩ := C.descriptorDigitCarryBasis_spec
  have hbound : ∀ j v,
      |C.descriptorDigitCarryBasis j v| ≤ (C.gap.val : ℤ) := by
    intro j v
    obtain ⟨i, hi | hi⟩ := hsrc j
    · rw [hi]
      exact (C.anchored_carry_identity mesh a d H hleft).1 i.val i.property v
    · rw [hi]
      exact DigitRank.shiftOneInt_abs_le _
        ((C.anchored_carry_identity mesh a d H hleft).1 i.val i.property) v
  exact ⟨C.descriptorDigitCarryBasis, hLI, hspan, hsrc, hbound⟩

/-- Each actual carry difference in a realized descriptor has rational
coordinates against its bounded carry-rank basis. This exposes the precise
rank-indexed parameters needed by the digit-cell count. -/
theorem delta_rank_coordinates (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    (i : {i // i ∈ C.left}) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      (∀ j v, |forms j v| ≤ (C.gap.val : ℤ)) ∧
      ∃ coeff : Fin C.digitRank → ℚ,
        ∀ v, (C.delta i.val v : ℚ) =
          ∑ j, coeff j * (forms j v : ℚ) := by
  obtain ⟨forms, _hLI, hspan, _hsource, hbound⟩ :=
    C.exists_rank_basis mesh a d H hleft
  let V : Submodule ℚ (Fin D → ℚ) := Submodule.span ℚ
    (Set.range fun t : {t // t ∈ C.left} =>
      fun v => (C.delta t.val v : ℚ))
  have hdelta : (fun v => (C.delta i.val v : ℚ)) ∈ V :=
    Submodule.subset_span ⟨i, rfl⟩
  have hdelta' : (fun v => (C.delta i.val v : ℚ)) ∈
      actualDigitCarrySpace V := Submodule.mem_sup_left hdelta
  have hmem : (fun v => (C.delta i.val v : ℚ)) ∈ Submodule.span ℚ
      (Set.range fun j => fun v => (forms j v : ℚ)) := by
    rw [hspan]
    exact hdelta'
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨coeff, hcoeff⟩ := hmem
  refine ⟨forms, hbound, coeff, ?_⟩
  intro v
  have hv := congrFun hcoeff v
  simpa [smul_eq_mul] using hv.symm

/-- Once a bounded carry basis has been selected for a descriptor, its
coordinates for every marked left carry are algebraic data of the descriptor
alone; they do not depend on which realization supplied the basis. -/
theorem delta_coordinates_of_common_basis
    (C : CollisionCarryDescriptor Label k D)
    (forms : Fin C.digitRank → Fin D → ℤ)
    (hspan : Submodule.span ℚ
      (Set.range fun j => fun v => (forms j v : ℚ)) =
        actualDigitCarrySpace (Submodule.span ℚ
          (Set.range fun i : {i // i ∈ C.left} =>
            fun v => (C.delta i.val v : ℚ)))) :
    ∀ i : {i // i ∈ C.left},
      ∃ coeff : Fin C.digitRank → ℚ,
        ∀ v, (C.delta i.val v : ℚ) =
          ∑ j, coeff j * (forms j v : ℚ) := by
  intro i
  let V : Submodule ℚ (Fin D → ℚ) := Submodule.span ℚ
    (Set.range fun t : {t // t ∈ C.left} =>
      fun v => (C.delta t.val v : ℚ))
  have hdelta : (fun v => (C.delta i.val v : ℚ)) ∈ V :=
    Submodule.subset_span ⟨i, rfl⟩
  have hdelta' : (fun v => (C.delta i.val v : ℚ)) ∈ actualDigitCarrySpace V :=
    Submodule.mem_sup_left hdelta
  have hmem : (fun v => (C.delta i.val v : ℚ)) ∈
      Submodule.span ℚ (Set.range fun j => fun v => (forms j v : ℚ)) := by
    rw [hspan]
    exact hdelta'
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨coeff, hcoeff⟩ := hmem
  refine ⟨coeff, ?_⟩
  intro v
  have hv := congrFun hcoeff v
  simpa [smul_eq_mul] using hv.symm

noncomputable def descriptorDigitCarryCoefficients
    (C : CollisionCarryDescriptor Label k D) (i : {i // i ∈ C.left}) :
    Fin C.digitRank → ℚ :=
  Classical.choose (C.delta_coordinates_of_common_basis
    C.descriptorDigitCarryBasis C.descriptorDigitCarryBasis_spec.2.1 i)

theorem descriptorDigitCarryCoefficients_spec
    (C : CollisionCarryDescriptor Label k D) (i : {i // i ∈ C.left}) :
    ∀ v, (C.delta i.val v : ℚ) =
      ∑ j, C.descriptorDigitCarryCoefficients i j *
        (C.descriptorDigitCarryBasis j v : ℚ) :=
  Classical.choose_spec (C.delta_coordinates_of_common_basis
    C.descriptorDigitCarryBasis C.descriptorDigitCarryBasis_spec.2.1 i)

/-- The global affine form for one descriptor class and progression index.
Its coefficients depend only on the discrete descriptor and modulus. -/
noncomputable def descriptorGlobalForm
    (C : CollisionCarryDescriptor Label k D) (q : ℕ)
    (i : {i // i ∈ C.left}) (m : Fin k) : AffineForm 3 := by
  let c := C.classOffset i.val
  let s : ℝ := ((m.val / C.gap.val : ℕ) : ℝ)
  let sigma := C.sigma i.val
  exact ⟨(fun j => if j.val = 0 then 1 else if j.val = 1 then 2 * c
      else s * (s - sigma) - c ^ 2 - c * sigma),
    (q : ℝ) ^ 2 * ∑ v, (c ^ 2 * (((C.numerator v).val : ℝ) ^ 2) +
      ((C.delta i.val v : ℤ) : ℝ) ^ 2 -
        2 * c * ((C.numerator v).val : ℝ) * ((C.delta i.val v : ℤ) : ℝ))⟩

/-- The digit-tail affine form is likewise fixed by the descriptor's common
carry basis and coordinate vector. -/
noncomputable def descriptorTailForm
    (C : CollisionCarryDescriptor Label k D)
    (i : {i // i ∈ C.left}) : AffineForm C.digitRank :=
  ⟨(fun j => -2 * (C.descriptorDigitCarryCoefficients i j : ℝ)), 0⟩

/-- Any two marked representatives of the same descriptor class yield the
same canonical affine forms. This is the cross-realization invariance needed
when aggregating directions in one descriptor fiber. -/
theorem descriptor_forms_eq_of_same_classStart
    (C : CollisionCarryDescriptor Label k D) (q : ℕ)
    (key : Fin k → Key) (Hmarks : C.Marks key) (hgap : 0 < C.gap.val)
    {i₁ i₂ : {i // i ∈ C.left}} (j : Fin k)
    (hstart : C.classStart i₁.val = C.classStart i₂.val) :
    C.descriptorGlobalForm q i₁ j = C.descriptorGlobalForm q i₂ j ∧
      C.descriptorTailForm i₁ = C.descriptorTailForm i₂ := by
  have hmod : i₁.val.val % C.gap.val = i₂.val.val % C.gap.val := by
    have hv := congrArg Fin.val hstart
    simpa only [classStart] using hv
  have hi := C.left_unique_of_same_residue key Hmarks hgap
    i₁.property i₂.property hmod
  have heq : i₁ = i₂ := Subtype.ext hi
  subst i₂
  exact ⟨rfl, rfl⟩

/-- One bounded carry-rank basis works simultaneously for every left-flag
class of a realized descriptor, and every class carry has coefficients in
that common basis. This uniformity is required by the fixed-cell count. -/
theorem all_delta_rank_coordinates (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      (∀ j v, |forms j v| ≤ (C.gap.val : ℤ)) ∧
      ∀ i : {i // i ∈ C.left},
        ∃ coeff : Fin C.digitRank → ℚ,
          ∀ v, (C.delta i.val v : ℚ) =
            ∑ j, coeff j * (forms j v : ℚ) := by
  let forms := C.descriptorDigitCarryBasis
  obtain ⟨_hLI, _hspan, hsrc⟩ := C.descriptorDigitCarryBasis_spec
  have hbound : ∀ j v, |forms j v| ≤ (C.gap.val : ℤ) := by
    intro j v
    change |C.descriptorDigitCarryBasis j v| ≤ (C.gap.val : ℤ)
    obtain ⟨i, hi | hi⟩ := hsrc j
    · rw [hi]
      exact (C.anchored_carry_identity mesh a d H hleft).1 i.val i.property v
    · rw [hi]
      exact DigitRank.shiftOneInt_abs_le _
        ((C.anchored_carry_identity mesh a d H hleft).1 i.val i.property) v
  refine ⟨forms, hbound, ?_⟩
  intro i
  exact ⟨C.descriptorDigitCarryCoefficients i,
    C.descriptorDigitCarryCoefficients_spec i⟩

/-- The rank-projection digit-cell identity is available directly for every
realized descriptor class, with its carry coordinates supplied by the actual
bounded descriptor basis. -/
theorem realized_collisionClass_digitCell_rankProjection_formula
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    (i : {i // i ∈ C.left})
    (qR c s sigma : ℝ) (Y T beta : Fin D → ℝ) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      ∃ coeff : Fin C.digitRank → ℚ,
      let g : Fin C.digitRank → ℝ := fun j => (coeff j : ℝ)
      let v : Fin C.digitRank → Fin D → ℝ := fun j t => (forms j t : ℝ)
      let delta : Fin D → ℝ := fun t => (C.delta i.val t : ℝ)
      let A : Fin D → ℝ := fun t => Y t + c * (T t + beta t) - delta t
      let zeta := qR ^ 2 * (2 * (∑ t, A t * beta t) +
        sigma * (∑ t, (beta t) ^ 2))
      qR ^ 2 * (∑ t, (A t + s * beta t) ^ 2) =
        qR ^ 2 * (∑ t, (Y t) ^ 2) +
          2 * c * (qR ^ 2 * (∑ t, Y t * T t)) +
          (s * (s - sigma) - c ^ 2 - c * sigma) *
            (qR ^ 2 * (∑ t, (beta t) ^ 2)) -
          2 * (∑ j, g j * (qR ^ 2 * (∑ t, Y t * v j t))) +
          qR ^ 2 * (∑ t, (c ^ 2 * (T t) ^ 2 + (delta t) ^ 2 -
            2 * c * T t * delta t)) + (c + s) * zeta := by
  obtain ⟨forms, _hbound, coeff, hcoeff⟩ :=
    C.delta_rank_coordinates mesh a d H hleft i
  refine ⟨forms, coeff, ?_⟩
  let g : Fin C.digitRank → ℝ := fun j => (coeff j : ℝ)
  let v : Fin C.digitRank → Fin D → ℝ := fun j t => (forms j t : ℝ)
  let delta : Fin D → ℝ := fun t => (C.delta i.val t : ℝ)
  have hdelta : ∀ t, delta t = ∑ j, g j * v j t := by
    intro t
    have hq := hcoeff t
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hr
    simpa [delta, g, v] using hr
  simpa [g, v, delta] using
    collisionClass_digitCell_rankProjection_formula qR c s sigma
      Y T beta delta g v hdelta

/-- Every realized collision class has an explicit affine digit-cell
parameterization in its actual bounded descriptor rank coordinates. -/
theorem realized_collisionClass_digitCell_affine_parameterization
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    (i : {i // i ∈ C.left})
    (qR c s sigma : ℝ) (Y T beta : Fin D → ℝ) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      ∃ global : AffineForm 3, ∃ tail : AffineForm C.digitRank,
        let v : Fin C.digitRank → Fin D → ℝ := fun j t => (forms j t : ℝ)
        let delta : Fin D → ℝ := fun t => (C.delta i.val t : ℝ)
        let A : Fin D → ℝ := fun t => Y t + c * (T t + beta t) - delta t
        let zeta := qR ^ 2 * (2 * (∑ t, A t * beta t) +
          sigma * (∑ t, (beta t) ^ 2))
        global.eval (fun j => if j.val = 0 then qR ^ 2 * ∑ t, (Y t) ^ 2
          else if j.val = 1 then qR ^ 2 * ∑ t, Y t * T t
          else qR ^ 2 * ∑ t, (beta t) ^ 2) +
        tail.eval (fun j => qR ^ 2 * ∑ t, Y t * v j t) + (c + s) * zeta =
          qR ^ 2 * ∑ t, (A t + s * beta t) ^ 2 := by
  obtain ⟨forms, _hbound, coeff, hcoeff⟩ :=
    C.delta_rank_coordinates mesh a d H hleft i
  let g : Fin C.digitRank → ℝ := fun j => (coeff j : ℝ)
  let v : Fin C.digitRank → Fin D → ℝ := fun j t => (forms j t : ℝ)
  let delta : Fin D → ℝ := fun t => (C.delta i.val t : ℝ)
  have hdelta : ∀ t, delta t = ∑ j, g j * v j t := by
    intro t
    have hq := hcoeff t
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hr
    simpa [delta, g, v] using hr
  obtain ⟨global, tail, _hglobalLinear, _hglobalConstant, _htailLinear,
    _htailConstant, hparam⟩ :=
    collisionClass_digitCell_affine_parameterization qR c s sigma
      Y T beta delta g v hdelta
  exact ⟨forms, global, tail, by simpa [g, v, delta] using hparam⟩

/-- Expanding the affine point on a collision-class subprogression gives
exactly the quadratic vertex formula, with the scalar error attached to its
return quotient. -/
theorem sum_sq_affine_eq_vertex_error {D : ℕ} (qR s sigma : ℝ)
    (A beta : Fin D → ℝ) :
    qR ^ 2 * (∑ v, (A v + s * beta v) ^ 2) =
      qR ^ 2 * (∑ v, (A v) ^ 2) +
        s * (s - sigma) * (qR ^ 2 * ∑ v, (beta v) ^ 2) +
        s * (qR ^ 2 * (2 * ∑ v, A v * beta v + sigma * ∑ v, (beta v) ^ 2)) := by
  have hsum : (∑ v, (A v + s * beta v) ^ 2) =
      (∑ v, (A v) ^ 2) + 2 * s * (∑ v, A v * beta v) +
        s ^ 2 * (∑ v, (beta v) ^ 2) := by
    calc
      _ = ∑ v, ((A v) ^ 2 + 2 * s * (A v * beta v) + s ^ 2 * (beta v) ^ 2) := by
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [hsum]
  ring

/-- A single carry basis gives simultaneous affine digit-cell equations
for every class in a realized descriptor. The three global inputs and the
rank-length tail input are shared across classes; only the affine forms and
bounded class-vertex parameter vary with the class. -/
theorem realized_collisionClass_digitCell_affine_family
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    (qR : ℝ) (Y T beta : Fin D → ℝ)
    (c s sigma : {i // i ∈ C.left} → ℝ) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      (∀ j v, |forms j v| ≤ (C.gap.val : ℤ)) ∧
      ∀ i : {i // i ∈ C.left},
        ∃ global : AffineForm 3, ∃ tail : AffineForm C.digitRank,
          let v : Fin C.digitRank → Fin D → ℝ := fun j t => (forms j t : ℝ)
          let delta : Fin D → ℝ := fun t => (C.delta i.val t : ℝ)
          let A : Fin D → ℝ := fun t => Y t + c i * (T t + beta t) - delta t
          let zeta := qR ^ 2 * (2 * (∑ t, A t * beta t) +
            sigma i * (∑ t, (beta t) ^ 2))
          global.eval (fun j => if j.val = 0 then qR ^ 2 * ∑ t, (Y t) ^ 2
            else if j.val = 1 then qR ^ 2 * ∑ t, Y t * T t
            else qR ^ 2 * ∑ t, (beta t) ^ 2) +
          tail.eval (fun j => qR ^ 2 * ∑ t, Y t * v j t) +
            (c i + s i) * zeta =
              qR ^ 2 * ∑ t, (A t + s i * beta t) ^ 2 := by
  obtain ⟨forms, hbound, hcoords⟩ :=
    C.all_delta_rank_coordinates mesh a d H hleft
  refine ⟨forms, hbound, ?_⟩
  intro i
  obtain ⟨coeff, hcoeff⟩ := hcoords i
  let g : Fin C.digitRank → ℝ := fun j => (coeff j : ℝ)
  let v : Fin C.digitRank → Fin D → ℝ := fun j t => (forms j t : ℝ)
  let delta : Fin D → ℝ := fun t => (C.delta i.val t : ℝ)
  have hdelta : ∀ t, delta t = ∑ j, g j * v j t := by
    intro t
    have hq := hcoeff t
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hr
    simpa [delta, g, v] using hr
  obtain ⟨global, tail, _hglobalLinear, _hglobalConstant, _htailLinear,
    _htailConstant, hparam⟩ :=
    collisionClass_digitCell_affine_parameterization qR (c i) (s i) (sigma i)
      Y T beta delta g v hdelta
  exact ⟨global, tail, by simpa [g, v, delta] using hparam⟩

/-- Flags recover a small actual vertex, and the same vertex describes every
position of the class. -/
theorem vertex_norm (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1) (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) {i : Fin k} (hi : i ∈ C.left) :
    let h := C.gap.val
    let beta := yRep q D dilation (h • d)
    let A := yRep q D dilation (a + (C.classStart i).val • d)
    let W := (q : ℝ) ^ 2 * ∑ v, (beta v) ^ 2
    let zeta := (q : ℝ) ^ 2 * (2 * ∑ v, A v * beta v + C.sigma i * ∑ v, (beta v) ^ 2)
    |zeta| < 1 ∧ ∀ m : Fin k, m.val % h = (C.classStart i).val →
      let s : ℝ := ((m.val / h : ℕ) : ℝ)
      normSq (scaledYRep q D dilation (a + (m.val : CyclicGroup q D) * d)) =
        (q : ℝ) ^ 2 * (∑ v, (A v) ^ 2) + s * (s - C.sigma i) * W + s * zeta := by
  let key (j : Fin k) := perturbationKey mesh q D dilation (a + (j.val : CyclicGroup q D) * d)
  obtain ⟨hlt, _, he⟩ := C.mate_spec key H.2.2.2.2.2.2 hi
  have hv := perturbationKey_globalCollision_norm_expansion mesh hq a d hsmall halpha hlt he
  simpa only [← H.2.2.1, ← H.2.1, classStart, sigma] using hv

/-- The actual scaled norm at any progression index in a realized collision
class is represented by its rank-dimensional digit-cell affine forms plus a
bounded class-vertex error times the anchored return coefficient. -/
theorem realized_collisionClass_norm_digitCell_formula_of_basis
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    (forms : Fin C.digitRank → Fin D → ℤ)
    (coeffs : {i : Fin k // i ∈ C.left} → Fin C.digitRank → ℚ)
    (hcoords : ∀ i : {i : Fin k // i ∈ C.left}, ∀ t,
      (C.delta i.val t : ℚ) =
        ∑ j, coeffs i j * (forms j t : ℚ))
    (i : {i : Fin k // i ∈ C.left}) (m : Fin k)
    (hmod : m.val % C.gap.val = (C.classStart i.val).val) :
    ∃ global : AffineForm 3, ∃ tail : AffineForm C.digitRank,
        let v : Fin C.digitRank → Fin D → ℝ := fun j t => (forms j t : ℝ)
        let Y : Fin D → ℝ := fun t =>
          yRep q D dilation (a + C.anchor.val • d) t
        let T : Fin D → ℝ := fun t => (C.numerator t).val
        let beta : Fin D → ℝ := fun t => yRep q D dilation (C.gap.val • d) t
        let delta : Fin D → ℝ := fun t => (C.delta i.val t : ℝ)
        let A : Fin D → ℝ := fun t => Y t + C.classOffset i.val * (T t + beta t) - delta t
        let zeta := (q : ℝ) ^ 2 *
          (2 * (∑ t, A t * beta t) + C.sigma i.val * (∑ t, (beta t) ^ 2))
        let x : Fin 3 → ℝ := fun j =>
          if j.val = 0 then (q : ℝ) ^ 2 * ∑ t, (Y t) ^ 2
          else if j.val = 1 then (q : ℝ) ^ 2 * ∑ t, Y t * T t
          else (q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2
        let y : Fin C.digitRank → ℝ := fun j =>
          (q : ℝ) ^ 2 * ∑ t, Y t * v j t
        global.eval x + tail.eval y +
          (C.classOffset i.val + ((m.val / C.gap.val : ℕ) : ℝ)) * zeta =
          normSq (scaledYRep q D dilation
            (a + (m.val : CyclicGroup q D) * d)) ∧
        |zeta| < 1 ∧
        0 ≤ C.classOffset i.val + ((m.val / C.gap.val : ℕ) : ℝ) ∧
        C.classOffset i.val + ((m.val / C.gap.val : ℕ) : ℝ) ≤
          2 * ((k / C.gap.val + 1 : ℕ) : ℝ) + 5 ∧
        (perturbationKey mesh q D dilation
          (a + (m.val : CyclicGroup q D) * d)).2 =
          ⌊global.eval x + tail.eval y +
            (C.classOffset i.val + ((m.val / C.gap.val : ℕ) : ℝ)) * zeta⌋ ∧
        |tail.eval y| ≤ ((q ^ 2 * D * C.gap.val : ℕ) : ℝ) ∧
        |global.eval x| ≤
          ((D * q ^ 2 + q ^ 2 * D * C.gap.val +
            2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) ∧
        global = C.descriptorGlobalForm q i m ∧
        tail = ⟨(fun j => -2 * (coeffs i j : ℝ)), 0⟩ := by
  classical
  let Y : Fin D → ℝ := fun t =>
    yRep q D dilation (a + C.anchor.val • d) t
  let T : Fin D → ℝ := fun t => (C.numerator t).val
  let beta : Fin D → ℝ := fun t => yRep q D dilation (C.gap.val • d) t
  let delta : Fin D → ℝ := fun t => (C.delta i.val t : ℝ)
  let c := C.classOffset i.val
  let s : ℝ := ((m.val / C.gap.val : ℕ) : ℝ)
  let sigma := C.sigma i.val
  let coeff := coeffs i
  have hcoeff := hcoords i
  let g : Fin C.digitRank → ℝ := fun j => (coeff j : ℝ)
  let v : Fin C.digitRank → Fin D → ℝ := fun j t => (forms j t : ℝ)
  have hdelta : ∀ t, delta t = ∑ j, g j * v j t := by
    intro t
    have hq := hcoeff t
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hr
    simpa [delta, g, v] using hr
  obtain ⟨globalWitness, tailWitness, hglobalLinear, hglobalConstant,
    htailLinear, htailConstant, hparam⟩ :=
    collisionClass_digitCell_affine_parameterization (q : ℝ) c s sigma
      Y T beta delta g v hdelta
  let global := C.descriptorGlobalForm q i m
  let tail : AffineForm C.digitRank :=
    ⟨(fun j => -2 * (coeff j : ℝ)), 0⟩
  have hglobalEq : globalWitness = global := by
    apply congrArg₂ AffineForm.mk
    · funext j
      simpa [global, descriptorGlobalForm, c, s, sigma] using
        congrFun hglobalLinear j
    · simpa [global, descriptorGlobalForm, c, s, sigma, T, delta] using
        hglobalConstant
  have htailEq : tailWitness = tail := by
    apply congrArg₂ AffineForm.mk
    · funext j
      simpa [tail, g] using congrFun htailLinear j
    · simpa [tail] using htailConstant
  have htailLinearFixed : tail.linear = fun j => -2 * g j := by
    rw [← htailEq]
    exact htailLinear
  have htailConstantFixed : tail.constant = 0 := by
    rw [← htailEq]
    exact htailConstant
  have hparamFixed := hparam
  rw [hglobalEq, htailEq] at hparamFixed
  let A : Fin D → ℝ := fun t => Y t + c * (T t + beta t) - delta t
  let zeta := (q : ℝ) ^ 2 *
    (2 * (∑ t, A t * beta t) + sigma * (∑ t, (beta t) ^ 2))
  let x : Fin 3 → ℝ := fun j =>
    if j.val = 0 then (q : ℝ) ^ 2 * ∑ t, (Y t) ^ 2
    else if j.val = 1 then (q : ℝ) ^ 2 * ∑ t, Y t * T t
    else (q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2
  let y : Fin C.digitRank → ℝ := fun j =>
    (q : ℝ) ^ 2 * ∑ t, Y t * v j t
  have hdeltaBound : ∀ t, |delta t| ≤ (C.gap.val : ℝ) := by
    intro t
    have h := (C.anchored_carry_identity mesh a d H hleft).1
      i.val i.property t
    have hcast : |((C.delta i.val t : ℤ) : ℝ)| ≤ (C.gap.val : ℝ) := by
      exact_mod_cast h
    simpa [delta] using hcast
  have hY : ∀ t, |Y t| ≤ (1 / 2 : ℝ) := by
    intro t
    have hy := yRep_mem q D dilation (a + C.anchor.val • d) t
    rw [abs_le]
    exact ⟨hy.1, le_of_lt hy.2⟩
  have hbase : (∀ t, yRep q D dilation (a + (C.classStart i.val).val • d) t = A t) := by
    intro t
    have hc := (C.anchored_carry_identity mesh a d H hleft).2 i.val i.property t
    simpa [A, Y, T, beta, delta, c] using hc
  have hvertexAll := C.vertex_norm mesh a d hq hsmall halpha H i.property
  have hvertex := hvertexAll.2 m hmod
  have hbaseSq : (∑ t, yRep q D dilation
      (a + (C.classStart i.val).val • d) t ^ 2) = (∑ t, (A t) ^ 2) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [hbase t]
  have hbaseCross : (∑ t, yRep q D dilation
      (a + (C.classStart i.val).val • d) t * beta t) =
      (∑ t, A t * beta t) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [hbase t]
  have hbaseAffineSq : (∑ t, (yRep q D dilation
      (a + (C.classStart i.val).val • d) t + s * beta t) ^ 2) =
      (∑ t, (A t + s * beta t) ^ 2) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [hbase t]
  have hzeta : (q : ℝ) ^ 2 *
      (2 * (∑ t, yRep q D dilation
        (a + (C.classStart i.val).val • d) t * beta t) +
        sigma * (∑ t, (beta t) ^ 2)) = zeta := by
    unfold zeta
    rw [hbaseCross]
  have hzetaBound : |zeta| < 1 := by
    have hzetaRaw := hvertexAll.1
    change |(q : ℝ) ^ 2 *
      (2 * (∑ t, yRep q D dilation
        (a + (C.classStart i.val).val • d) t * beta t) +
        sigma * (∑ t, (beta t) ^ 2))| < 1 at hzetaRaw
    rw [hbaseCross] at hzetaRaw
    simpa [zeta] using hzetaRaw
  have hvertex' : normSq (scaledYRep q D dilation
      (a + (m.val : CyclicGroup q D) * d)) =
      (q : ℝ) ^ 2 * (∑ t, (A t) ^ 2) +
        s * (s - sigma) * ((q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2) + s * zeta := by
    rw [hzeta, hbaseSq] at hvertex
    simpa only [beta, s, sigma] using hvertex
  have hquad := sum_sq_affine_eq_vertex_error (q : ℝ) s sigma
    (fun t => yRep q D dilation (a + (C.classStart i.val).val • d) t) beta
  have hquad' : (q : ℝ) ^ 2 * (∑ t, (A t + s * beta t) ^ 2) =
      (q : ℝ) ^ 2 * (∑ t, (A t) ^ 2) +
        s * (s - sigma) * ((q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2) + s * zeta := by
    rw [hbaseSq, hbaseCross, hbaseAffineSq] at hquad
    simpa only [A, beta, zeta] using hquad
  dsimp only [c, s, sigma, Y, T, beta, delta, g, v, A, zeta, x, y]
    at hparamFixed ⊢
  have hnorm : global.eval x + tail.eval y + (c + s) * zeta =
      normSq (scaledYRep q D dilation
        (a + (m.val : CyclicGroup q D) * d)) := by
    calc
      _ = (q : ℝ) ^ 2 * (∑ t, (A t + s * beta t) ^ 2) := hparamFixed
      _ = normSq (scaledYRep q D dilation
          (a + (m.val : CyclicGroup q D) * d)) := by
        rw [hquad', hvertex']
  have hslope := C.classOffset_add_returnQuotient_bounds mesh a d H hleft H.1
    i.property hmod
  refine ⟨global, tail, hnorm, hzetaBound, ?_, ?_, ?_, ?_⟩
  · linarith [hslope.1]
  · linarith [hslope.2]
  · have hfloor := congrArg Int.floor hnorm
    simpa [perturbationKey, yGeometricKey, geometricKey, scaledYRep,
      c, s, zeta, x, y, Y, T, beta, A, delta, v] using hfloor.symm
  · constructor
    · push_cast
      exact affineTail_eval_abs_le (q : ℝ) Y delta g v hdelta
        hdeltaBound hY tail htailLinearFixed htailConstantFixed
    · constructor
      · have hnormSq := normSq_scaled_yRep_bounds q D dilation
          (a + (m.val : CyclicGroup q D) * d)
        have hscaledNonneg : 0 ≤ normSq (scaledYRep q D dilation
            (a + (m.val : CyclicGroup q D) * d)) := by
          change 0 ≤ normSq (fun i => (q : ℝ) *
            yRep q D dilation (a + (m.val : CyclicGroup q D) * d) i)
          exact hnormSq.1
        have hnormSq' : |normSq (scaledYRep q D dilation
            (a + (m.val : CyclicGroup q D) * d))| ≤ (D * q ^ 2 : ℕ) := by
          rw [abs_of_nonneg hscaledNonneg]
          change normSq (fun i => (q : ℝ) *
            yRep q D dilation (a + (m.val : CyclicGroup q D) * d) i) ≤ _
          exact hnormSq.2
        have hslope' : 0 ≤ c + s ∧
            c + s ≤ 2 * ((k / C.gap.val + 1 : ℕ) : ℝ) + 5 := by
          constructor <;> dsimp [c, s] at * <;> linarith [hslope.1, hslope.2]
        have hcs_nonneg : 0 ≤ c + s := hslope'.1
        have hproduct : |(c + s) * zeta| ≤
            2 * ((k / C.gap.val + 1 : ℕ) : ℝ) + 5 := by
          rw [abs_mul, abs_of_nonneg hcs_nonneg]
          calc
            (c + s) * |zeta| ≤ (c + s) * 1 :=
              mul_le_mul_of_nonneg_left (le_of_lt hzetaBound) hcs_nonneg
            _ = c + s := mul_one _
            _ ≤ 2 * ((k / C.gap.val + 1 : ℕ) : ℝ) + 5 := hslope'.2
        have htriangle : |global.eval x| ≤
            |normSq (scaledYRep q D dilation
              (a + (m.val : CyclicGroup q D) * d))| +
            |tail.eval y| + |(c + s) * zeta| := by
          have heq : global.eval x =
              normSq (scaledYRep q D dilation
                (a + (m.val : CyclicGroup q D) * d)) - tail.eval y -
                (c + s) * zeta := by linarith [hnorm]
          rw [heq]
          have hfirst := abs_add_le
            (normSq (scaledYRep q D dilation (a + (m.val : CyclicGroup q D) * d)))
            (-tail.eval y)
          rw [abs_neg] at hfirst
          have hfirst' :
              |(normSq (scaledYRep q D dilation
                (a + (m.val : CyclicGroup q D) * d)) - tail.eval y)| ≤
                |normSq (scaledYRep q D dilation
                  (a + (m.val : CyclicGroup q D) * d))| + |tail.eval y| := by
            simpa [sub_eq_add_neg, abs_neg] using hfirst
          have hsecond := abs_add_le
            ((normSq (scaledYRep q D dilation
              (a + (m.val : CyclicGroup q D) * d))) - tail.eval y)
            (-((c + s) * zeta))
          rw [abs_neg] at hsecond
          calc
            |(normSq (scaledYRep q D dilation
                (a + (m.val : CyclicGroup q D) * d)) - tail.eval y -
                (c + s) * zeta)| ≤
                |(normSq (scaledYRep q D dilation
                  (a + (m.val : CyclicGroup q D) * d)) - tail.eval y)| +
                  |(c + s) * zeta| := by simpa [sub_eq_add_neg] using hsecond
            _ ≤ (|normSq (scaledYRep q D dilation
                  (a + (m.val : CyclicGroup q D) * d))| + |tail.eval y|) +
                  |(c + s) * zeta| := by linarith [hfirst']
        have htailBound := affineTail_eval_abs_le (q : ℝ) Y delta g v hdelta
          hdeltaBound hY tail htailLinearFixed htailConstantFixed
        push_cast at hnormSq' htailBound hproduct
        push_cast
        linarith
      · exact ⟨rfl, rfl⟩

/-- One basis of bounded integer carry projections works simultaneously for
all realized collision classes and all progression positions in those classes.
Only the affine forms and the bounded vertex-error coefficient vary by index;
the global and rank-tail inputs remain the same. -/
theorem realized_collisionClass_norm_digitCell_formula_family
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      (∀ j v, |forms j v| ≤ (C.gap.val : ℤ)) ∧
      forms = C.descriptorDigitCarryBasis ∧
      ∀ i : {i : Fin k // i ∈ C.left}, ∀ m : Fin k,
        m.val % C.gap.val = (C.classStart i.val).val →
        ∃ global : AffineForm 3, ∃ tail : AffineForm C.digitRank,
          let v : Fin C.digitRank → Fin D → ℝ := fun j t => (forms j t : ℝ)
          let Y : Fin D → ℝ := fun t =>
            yRep q D dilation (a + C.anchor.val • d) t
          let T : Fin D → ℝ := fun t => (C.numerator t).val
          let beta : Fin D → ℝ := fun t => yRep q D dilation (C.gap.val • d) t
          let delta : Fin D → ℝ := fun t => (C.delta i.val t : ℝ)
          let A : Fin D → ℝ := fun t => Y t + C.classOffset i.val * (T t + beta t) - delta t
          let zeta := (q : ℝ) ^ 2 *
            (2 * (∑ t, A t * beta t) + C.sigma i.val * (∑ t, (beta t) ^ 2))
          let x : Fin 3 → ℝ := fun j =>
            if j.val = 0 then (q : ℝ) ^ 2 * ∑ t, (Y t) ^ 2
            else if j.val = 1 then (q : ℝ) ^ 2 * ∑ t, Y t * T t
            else (q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2
          let y : Fin C.digitRank → ℝ := fun j =>
            (q : ℝ) ^ 2 * ∑ t, Y t * v j t
          global.eval x + tail.eval y +
            (C.classOffset i.val + ((m.val / C.gap.val : ℕ) : ℝ)) * zeta =
            normSq (scaledYRep q D dilation
              (a + (m.val : CyclicGroup q D) * d)) ∧
          |zeta| < 1 ∧
          0 ≤ C.classOffset i.val + ((m.val / C.gap.val : ℕ) : ℝ) ∧
          C.classOffset i.val + ((m.val / C.gap.val : ℕ) : ℝ) ≤
            2 * ((k / C.gap.val + 1 : ℕ) : ℝ) + 5 ∧
          (perturbationKey mesh q D dilation
            (a + (m.val : CyclicGroup q D) * d)).2 =
            ⌊global.eval x + tail.eval y +
              (C.classOffset i.val + ((m.val / C.gap.val : ℕ) : ℝ)) * zeta⌋ ∧
          |tail.eval y| ≤ ((q ^ 2 * D * C.gap.val : ℕ) : ℝ) ∧
          |global.eval x| ≤
            ((D * q ^ 2 + q ^ 2 * D * C.gap.val +
              2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) ∧
          global = C.descriptorGlobalForm q i m ∧
          tail = C.descriptorTailForm i := by
  let forms := C.descriptorDigitCarryBasis
  obtain ⟨_hLI, _hspan, hsrc⟩ := C.descriptorDigitCarryBasis_spec
  have hbound : ∀ j v, |forms j v| ≤ (C.gap.val : ℤ) := by
    intro j v
    change |C.descriptorDigitCarryBasis j v| ≤ (C.gap.val : ℤ)
    obtain ⟨i, hi | hi⟩ := hsrc j
    · rw [hi]
      exact (C.anchored_carry_identity mesh a d H hleft).1 i.val i.property v
    · rw [hi]
      exact DigitRank.shiftOneInt_abs_le _
        ((C.anchored_carry_identity mesh a d H hleft).1 i.val i.property) v
  let coeffs := C.descriptorDigitCarryCoefficients
  have hcoords : ∀ i : {i : Fin k // i ∈ C.left}, ∀ t,
      (C.delta i.val t : ℚ) =
        ∑ j, coeffs i j * (forms j t : ℚ) := by
    intro i t
    exact C.descriptorDigitCarryCoefficients_spec i t
  refine ⟨forms, hbound, rfl, ?_⟩
  intro i m hmod
  obtain ⟨global, tail, hformula, hzeta, hlo, hhi, hfloor, htail,
    hglobal, hglobalForm, htailForm⟩ :=
    C.realized_collisionClass_norm_digitCell_formula_of_basis
      mesh a d hq hsmall halpha H hleft forms coeffs hcoords i m hmod
  exact ⟨global, tail, hformula, hzeta, hlo, hhi, hfloor, htail,
    hglobal, hglobalForm, by simpa [descriptorTailForm] using htailForm⟩

/-- The descriptor-canonical affine forms have the fixed-cell evaluation
bounds at every index whose residue class has a left marker. The selected
representative is descriptor-canonical, so these bounds apply uniformly
across all realized directions with the same descriptor. -/
theorem realized_descriptorClass_canonical_form_bounds
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    (j : Fin k)
    (hclass : ∃ i ∈ C.left, C.classStart i = C.classStart j) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      forms = C.descriptorDigitCarryBasis ∧
      ∃ global : AffineForm 3, ∃ tail : AffineForm C.digitRank,
        global = C.descriptorGlobalForm q (C.canonicalLeftRepresentative hleft j) j ∧
        tail = C.descriptorTailForm (C.canonicalLeftRepresentative hleft j) ∧
        let v : Fin C.digitRank → Fin D → ℝ := fun n t => (forms n t : ℝ)
        let Y : Fin D → ℝ := fun t =>
          yRep q D dilation (a + C.anchor.val • d) t
        let T : Fin D → ℝ := fun t => (C.numerator t).val
        let beta : Fin D → ℝ := fun t => yRep q D dilation (C.gap.val • d) t
        let x : Fin 3 → ℝ := fun n =>
          if n.val = 0 then (q : ℝ) ^ 2 * ∑ t, (Y t) ^ 2
          else if n.val = 1 then (q : ℝ) ^ 2 * ∑ t, Y t * T t
          else (q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2
        let y : Fin C.digitRank → ℝ := fun n =>
          (q : ℝ) ^ 2 * ∑ t, Y t * v n t
        |global.eval x| ≤
          ((D * q ^ 2 + q ^ 2 * D * C.gap.val +
            2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) ∧
        |tail.eval y| ≤ ((q ^ 2 * D * C.gap.val : ℕ) : ℝ) := by
  obtain ⟨forms, _hbound, hforms, hfamily⟩ :=
    C.realized_collisionClass_norm_digitCell_formula_family
      mesh a d hq hsmall halpha H hleft
  let i := C.canonicalLeftRepresentative hleft j
  have hstart : C.classStart i.val = C.classStart j :=
    C.canonicalLeftRepresentative_classStart_eq hleft j hclass
  have hmod : j.val % C.gap.val = (C.classStart i.val).val := by
    have hv := congrArg Fin.val hstart.symm
    simpa only [classStart] using hv
  obtain ⟨global, tail, _hformula, _hzeta, _hlo, _hhi, _hfloor,
      htailBound, hglobalBound, hglobalForm, htailForm⟩ := hfamily i j hmod
  refine ⟨forms, hforms, global, tail, ?_, ?_, ?_⟩
  · simpa [i] using hglobalForm
  · simpa [i] using htailForm
  · simpa [i] using And.intro hglobalBound htailBound

/-- Fixed global and tail forms for an entire descriptor: use the canonical
form on occupied residue classes and the zero form on empty classes. -/
noncomputable def descriptorFixedCellGlobalForm
    (C : CollisionCarryDescriptor Label k D) (q : ℕ)
    (hleft : C.left.Nonempty) (j : Fin k) : AffineForm 3 := by
  classical
  exact if h : ∃ i ∈ C.left, C.classStart i = C.classStart j then
    C.descriptorGlobalForm q (C.canonicalLeftRepresentative hleft j) j else
      ⟨fun _ => 0, 0⟩

noncomputable def descriptorFixedCellTailForm
    (C : CollisionCarryDescriptor Label k D)
    (hleft : C.left.Nonempty) (j : Fin k) : AffineForm C.digitRank := by
  classical
  exact if h : ∃ i ∈ C.left, C.classStart i = C.classStart j then
    C.descriptorTailForm (C.canonicalLeftRepresentative hleft j) else
      ⟨fun _ => 0, 0⟩

def descriptorFixedCellParameterDomain
    (C : CollisionCarryDescriptor Label k D) (q : ℕ)
    (hleft : C.left.Nonempty) :
    Set ((Fin 3 → ℝ) × (Fin C.digitRank → ℝ)) :=
  {z | ∀ j,
    |(C.descriptorFixedCellGlobalForm q hleft j).eval z.1| ≤
      ((D * q ^ 2 + q ^ 2 * D * C.gap.val +
        2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) ∧
    |(C.descriptorFixedCellTailForm hleft j).eval z.2| ≤
      ((q ^ 2 * D * C.gap.val : ℕ) : ℝ)}

/-- The actual norm parameters of any realization of a descriptor lie in
one common fixed-cell domain, with bounds on every occupied class. -/
theorem realized_descriptorClass_parameters_mem_domain
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    let forms := C.descriptorDigitCarryBasis
    let v : Fin C.digitRank → Fin D → ℝ := fun n t => (forms n t : ℝ)
    let Y : Fin D → ℝ := fun t => yRep q D dilation (a + C.anchor.val • d) t
    let T : Fin D → ℝ := fun t => (C.numerator t).val
    let beta : Fin D → ℝ := fun t => yRep q D dilation (C.gap.val • d) t
    let x : Fin 3 → ℝ := fun n =>
      if n.val = 0 then (q : ℝ) ^ 2 * ∑ t, (Y t) ^ 2
      else if n.val = 1 then (q : ℝ) ^ 2 * ∑ t, Y t * T t
      else (q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2
    let y : Fin C.digitRank → ℝ := fun n =>
      (q : ℝ) ^ 2 * ∑ t, Y t * v n t
    (x, y) ∈ C.descriptorFixedCellParameterDomain q hleft := by
  intro forms v Y T beta x y
  change ∀ j,
    |(C.descriptorFixedCellGlobalForm q hleft j).eval x| ≤
      ((D * q ^ 2 + q ^ 2 * D * C.gap.val +
        2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) ∧
    |(C.descriptorFixedCellTailForm hleft j).eval y| ≤
      ((q ^ 2 * D * C.gap.val : ℕ) : ℝ)
  intro j
  by_cases hclass : ∃ i ∈ C.left, C.classStart i = C.classStart j
  · obtain ⟨forms', hforms', global, tail, hglobalForm, htailForm, hbounds⟩ :=
      C.realized_descriptorClass_canonical_form_bounds
        mesh a d hq hsmall halpha H hleft j hclass
    have hglobal : C.descriptorFixedCellGlobalForm q hleft j = global := by
      simp [descriptorFixedCellGlobalForm, hclass, hglobalForm]
    have htail : C.descriptorFixedCellTailForm hleft j = tail := by
      simp [descriptorFixedCellTailForm, hclass, htailForm]
    have hforms'' : forms' = forms := by
      dsimp [forms]
      exact hforms'
    rw [← hglobal, ← htail, hforms''] at hbounds
    simpa [v, Y, T, beta, x, y] using hbounds
  · simp [descriptorFixedCellGlobalForm, descriptorFixedCellTailForm,
      hclass, AffineForm.eval]
    constructor <;> positivity

/-- Common class and slope data for a descriptor's fixed-cell arrangement.
Empty residue classes contribute zero slope and are absent from all repeated
keysets. -/
noncomputable def descriptorFixedCellSlope
    (C : CollisionCarryDescriptor Label k D) (hleft : C.left.Nonempty)
    (j : Fin k) : ℝ := by
  classical
  exact if h : ∃ i ∈ C.left, C.classStart i = C.classStart j then
    ((j.val / C.gap.val : ℕ) : ℝ) +
      C.classOffset (C.canonicalLeftRepresentative hleft j).val else 0

def descriptorFixedCellClass
    (C : CollisionCarryDescriptor Label k D) (hgap : 0 < C.gap.val)
    (j : Fin k) : Fin C.gap.val :=
  ⟨j.val % C.gap.val, Nat.mod_lt _ hgap⟩

theorem realized_descriptorFixedCell_slope_bounds
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    ∀ j, 0 ≤ C.descriptorFixedCellSlope hleft j ∧
      C.descriptorFixedCellSlope hleft j ≤
        ((2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) := by
  intro j
  by_cases hclass : ∃ i ∈ C.left, C.classStart i = C.classStart j
  · let i := C.canonicalLeftRepresentative hleft j
    have hstart : C.classStart i.val = C.classStart j :=
      C.canonicalLeftRepresentative_classStart_eq hleft j hclass
    have hmod : j.val % C.gap.val = (C.classStart i.val).val := by
      have hv := congrArg Fin.val hstart.symm
      simpa only [classStart] using hv
    have hb := C.classOffset_add_returnQuotient_bounds mesh a d H hleft H.1
      i.property hmod
    simpa [descriptorFixedCellSlope, hclass, i] using hb
  · simp [descriptorFixedCellSlope, hclass]
    positivity

/-- The shared carry basis and per-position norm/floor formula apply directly
on every position in a repeated-key residue class: the class is routed through
its unique marked left representative before invoking the digit-cell identity. -/
theorem realized_residueCollision_norm_digitCell_formula_family
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    [Fintype Key] [DecidableEq Key] (key : Fin k → Key)
    (Hmarks : C.Marks key)
    (hres : ∀ i j, key i = key j →
      i.val % C.gap.val = j.val % C.gap.val) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      (∀ j v, |forms j v| ≤ (C.gap.val : ℤ)) ∧
      forms = C.descriptorDigitCarryBasis ∧
      ∀ j : Fin k,
        j ∈ residueCollisionPositions (h := C.gap.val) key →
        ∃ i : {i : Fin k // i ∈ C.left}, C.classStart i = C.classStart j ∧
          ∃ global : AffineForm 3, ∃ tail : AffineForm C.digitRank,
            let v : Fin C.digitRank → Fin D → ℝ := fun n t => (forms n t : ℝ)
            let Y : Fin D → ℝ := fun t =>
              yRep q D dilation (a + C.anchor.val • d) t
            let T : Fin D → ℝ := fun t => (C.numerator t).val
            let beta : Fin D → ℝ := fun t => yRep q D dilation (C.gap.val • d) t
            let delta : Fin D → ℝ := fun t => (C.delta i t : ℝ)
            let A : Fin D → ℝ := fun t =>
              Y t + C.classOffset i * (T t + beta t) - delta t
            let zeta := (q : ℝ) ^ 2 *
              (2 * (∑ t, A t * beta t) + C.sigma i * (∑ t, (beta t) ^ 2))
            let x : Fin 3 → ℝ := fun n =>
              if n.val = 0 then (q : ℝ) ^ 2 * ∑ t, (Y t) ^ 2
              else if n.val = 1 then (q : ℝ) ^ 2 * ∑ t, Y t * T t
              else (q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2
            let y : Fin C.digitRank → ℝ := fun n =>
              (q : ℝ) ^ 2 * ∑ t, Y t * v n t
            global.eval x + tail.eval y +
              (C.classOffset i + ((j.val / C.gap.val : ℕ) : ℝ)) * zeta =
              normSq (scaledYRep q D dilation
                (a + (j.val : CyclicGroup q D) * d)) ∧
            |zeta| < 1 ∧
            0 ≤ C.classOffset i + ((j.val / C.gap.val : ℕ) : ℝ) ∧
            C.classOffset i + ((j.val / C.gap.val : ℕ) : ℝ) ≤
              2 * ((k / C.gap.val + 1 : ℕ) : ℝ) + 5 ∧
            (perturbationKey mesh q D dilation
              (a + (j.val : CyclicGroup q D) * d)).2 =
              ⌊global.eval x + tail.eval y +
                (C.classOffset i + ((j.val / C.gap.val : ℕ) : ℝ)) * zeta⌋ ∧
            |tail.eval y| ≤ ((q ^ 2 * D * C.gap.val : ℕ) : ℝ) ∧
            |global.eval x| ≤
              ((D * q ^ 2 + q ^ 2 * D * C.gap.val +
                2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) ∧
            global = C.descriptorGlobalForm q i j ∧
            tail = C.descriptorTailForm i := by
  obtain ⟨forms, hbound, hforms, hfamily⟩ :=
    C.realized_collisionClass_norm_digitCell_formula_family
      mesh a d hq hsmall halpha H hleft
  refine ⟨forms, hbound, hforms, ?_⟩
  intro j hj
  obtain ⟨i, hi, hstart⟩ := C.residueCollisionPosition_classStart_eq
    key Hmarks H.1 hres hj
  let iLeft : {i : Fin k // i ∈ C.left} := ⟨i, hi⟩
  have hmod : j.val % C.gap.val = (C.classStart iLeft).val := by
    have hv := congrArg Fin.val hstart.symm
    simpa only [classStart] using hv
  refine ⟨iLeft, hstart, ?_⟩
  simpa [iLeft] using hfamily iLeft j hmod

/-- Choose per-position global and tail affine forms once, rather than leaving
an existential witness at each use of the residue-collision formula. The
selected marked representative and its bounds are retained for fixed-cell
coverage. -/
theorem realized_residueCollision_formula_functions
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    [Fintype Key] [DecidableEq Key] (key : Fin k → Key)
    (Hmarks : C.Marks key)
    (hres : ∀ i j, key i = key j →
      i.val % C.gap.val = j.val % C.gap.val) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      (∀ j v, |forms j v| ≤ (C.gap.val : ℤ)) ∧
      forms = C.descriptorDigitCarryBasis ∧
      ∃ chosen : Fin k → {i : Fin k // i ∈ C.left},
      ∃ global : Fin k → AffineForm 3,
      ∃ tail : Fin k → AffineForm C.digitRank,
      ∀ j : Fin k, j ∈ residueCollisionPositions (h := C.gap.val) key →
        chosen j = C.canonicalLeftRepresentative hleft j ∧
        (chosen j).val ∈ C.left ∧ C.classStart (chosen j) = C.classStart j ∧
        let v : Fin C.digitRank → Fin D → ℝ := fun n t => (forms n t : ℝ)
        let Y : Fin D → ℝ := fun t =>
          yRep q D dilation (a + C.anchor.val • d) t
        let T : Fin D → ℝ := fun t => (C.numerator t).val
        let beta : Fin D → ℝ := fun t => yRep q D dilation (C.gap.val • d) t
        let delta : Fin D → ℝ := fun t => (C.delta (chosen j) t : ℝ)
        let A : Fin D → ℝ := fun t =>
          Y t + C.classOffset (chosen j) * (T t + beta t) - delta t
        let zeta := (q : ℝ) ^ 2 *
          (2 * (∑ t, A t * beta t) + C.sigma (chosen j) * (∑ t, (beta t) ^ 2))
        let x : Fin 3 → ℝ := fun n =>
          if n.val = 0 then (q : ℝ) ^ 2 * ∑ t, (Y t) ^ 2
          else if n.val = 1 then (q : ℝ) ^ 2 * ∑ t, Y t * T t
          else (q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2
        let y : Fin C.digitRank → ℝ := fun n =>
          (q : ℝ) ^ 2 * ∑ t, Y t * v n t
        (global j).eval x + (tail j).eval y +
          (C.classOffset (chosen j) + ((j.val / C.gap.val : ℕ) : ℝ)) * zeta =
          normSq (scaledYRep q D dilation
            (a + (j.val : CyclicGroup q D) * d)) ∧
        |zeta| < 1 ∧
        0 ≤ C.classOffset (chosen j) + ((j.val / C.gap.val : ℕ) : ℝ) ∧
        C.classOffset (chosen j) + ((j.val / C.gap.val : ℕ) : ℝ) ≤
          2 * ((k / C.gap.val + 1 : ℕ) : ℝ) + 5 ∧
        (perturbationKey mesh q D dilation
          (a + (j.val : CyclicGroup q D) * d)).2 =
          ⌊(global j).eval x + (tail j).eval y +
            (C.classOffset (chosen j) + ((j.val / C.gap.val : ℕ) : ℝ)) * zeta⌋ ∧
        |(tail j).eval y| ≤ ((q ^ 2 * D * C.gap.val : ℕ) : ℝ) ∧
        |(global j).eval x| ≤
          ((D * q ^ 2 + q ^ 2 * D * C.gap.val +
            2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) ∧
        global j = C.descriptorGlobalForm q (chosen j) j ∧
        tail j = C.descriptorTailForm (chosen j) := by
  classical
  obtain ⟨forms, hbound, hforms, hfamily⟩ :=
    C.realized_residueCollision_norm_digitCell_formula_family
      mesh a d hq hsmall halpha H hleft key Hmarks hres
  let chosen : Fin k → {i : Fin k // i ∈ C.left} := fun j =>
    C.canonicalLeftRepresentative hleft j
  let global : Fin k → AffineForm 3 := fun j =>
    if hj : j ∈ residueCollisionPositions (h := C.gap.val) key then
      Classical.choose ((Classical.choose_spec (hfamily j hj)).2)
    else ⟨fun _ => 0, 0⟩
  let tail : Fin k → AffineForm C.digitRank := fun j =>
    if hj : j ∈ residueCollisionPositions (h := C.gap.val) key then
      Classical.choose (Classical.choose_spec
        ((Classical.choose_spec (hfamily j hj)).2))
    else ⟨fun _ => 0, 0⟩
  refine ⟨forms, hbound, hforms, chosen, global, tail, ?_⟩
  intro j hj
  have hspec := Classical.choose_spec (hfamily j hj)
  have hglobal := Classical.choose_spec hspec.2
  have htail := Classical.choose_spec hglobal
  let iLeft : {i : Fin k // i ∈ C.left} := Classical.choose (hfamily j hj)
  have hchosen : chosen j = iLeft := by
    simp only [chosen]
    exact C.canonicalLeftRepresentative_eq_of_classStart hleft key Hmarks H.1
      (i := iLeft) j hspec.1
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact (chosen j).property
  · rw [hchosen]
    exact hspec.1
  · rw [hchosen]
    simpa [global, tail, hj, iLeft] using htail

/-- A scalar attached to the unique marked left representative of a
residue-collision class admits one shared `Fin gap` value per class. -/
theorem residueCollision_leftRepresentative_scalar_parameter
    (C : CollisionCarryDescriptor Label k D) [Fintype Key] [DecidableEq Key]
    (key : Fin k → Key) (Hmarks : C.Marks key)
    (hgap : 0 < C.gap.val)
    (hres : ∀ i j, key i = key j →
      i.val % C.gap.val = j.val % C.gap.val)
    (f : Fin k → ℝ) (hf : ∀ i ∈ C.left, |f i| ≤ 1) :
    ∃ eta : Fin C.gap.val → ℝ,
      (∀ c, |eta c| ≤ 1) ∧
      ∀ (j : Fin k) (hj : j ∈ residueCollisionPositions
        (h := C.gap.val) key),
        f (Classical.choose (C.residueCollisionPosition_has_left
          key Hmarks hgap hres hj)) =
          eta ⟨j.val % C.gap.val, Nat.mod_lt _ hgap⟩ := by
  classical
  let J := residueCollisionPositions (h := C.gap.val) key
  let representative (j : Fin k) (hj : j ∈ J) : Fin k :=
    Classical.choose (C.residueCollisionPosition_has_left key Hmarks hgap hres hj)
  have hleft (j : Fin k) (hj : j ∈ J) : representative j hj ∈ C.left :=
    (Classical.choose_spec
      (C.residueCollisionPosition_has_left key Hmarks hgap hres hj)).1
  have hmod (j : Fin k) (hj : j ∈ J) :
      (representative j hj).val % C.gap.val = j.val % C.gap.val :=
    (Classical.choose_spec
      (C.residueCollisionPosition_has_left key Hmarks hgap hres hj)).2
  let g : Fin k → ℝ := fun j => if hj : j ∈ J then f (representative j hj) else 0
  have hstable : ∀ i j, i.val % C.gap.val = j.val % C.gap.val →
      (i ∈ J ↔ j ∈ J) := by
    intro i j hmodij
    unfold J residueCollisionPositions
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hmodij]
  have hconstant : ∀ i j, i ∈ J → j ∈ J →
      i.val % C.gap.val = j.val % C.gap.val → g i = g j := by
    intro i j hi hj hsame
    have hrep : representative i hi = representative j hj :=
      C.left_unique_of_same_residue key Hmarks hgap
        (hleft i hi) (hleft j hj)
        ((hmod i hi).trans (hsame.trans (hmod j hj).symm))
    simp [g, hi, hj, hrep]
  let canonical (c : Fin C.gap.val) : Fin k :=
    ⟨c.val, lt_of_lt_of_le c.isLt (by have := C.gap.isLt; omega)⟩
  let eta : Fin C.gap.val → ℝ := fun c =>
    if hc : canonical c ∈ J then g (canonical c) else 0
  refine ⟨eta, ?_, ?_⟩
  · intro c
    by_cases hc : canonical c ∈ J
    · have hrepLeft := hleft (canonical c) hc
      have hvalue : eta c = f (representative (canonical c) hc) := by
        simp [eta, g, representative, J, hc]
      rw [hvalue]
      exact hf _ hrepLeft
    · simp [eta, hc]
  · intro j hj
    let c : Fin C.gap.val := ⟨j.val % C.gap.val, Nat.mod_lt _ hgap⟩
    have hmodj : j.val % C.gap.val = (canonical c).val % C.gap.val := by
      simp [canonical, c]
    have hc : canonical c ∈ J := (hstable j _ hmodj).mp hj
    have hgeq : g j = g (canonical c) := hconstant j _ hj hc hmodj
    have hselected : f (Classical.choose (C.residueCollisionPosition_has_left
        key Hmarks hgap hres hj)) = g j := by
      simp [g, representative, J, hj]
    have heta : g (canonical c) = eta c := by
      simp [eta, hc]
    calc
      f (Classical.choose (C.residueCollisionPosition_has_left
          key Hmarks hgap hres hj)) = g j := hselected
      _ = g (canonical c) := hgeq
      _ = eta c := heta

/-- Any left representative chosen uniformly for each selected position can
use the shared residue parameter from the canonical marked representative.
Uniqueness on each left residue class identifies the two representatives. -/
theorem residueCollision_chosen_left_scalar_parameter
    (C : CollisionCarryDescriptor Label k D) [Fintype Key] [DecidableEq Key]
    (key : Fin k → Key) (Hmarks : C.Marks key) (hgap : 0 < C.gap.val)
    (hres : ∀ i j, key i = key j →
      i.val % C.gap.val = j.val % C.gap.val)
    (chosen : Fin k → Fin k)
    (hchosen : ∀ j, j ∈ residueCollisionPositions
      (h := C.gap.val) key →
      chosen j ∈ C.left ∧ C.classStart (chosen j) = C.classStart j)
    (f : Fin k → ℝ) (hf : ∀ i ∈ C.left, |f i| ≤ 1) :
    ∃ eta : Fin C.gap.val → ℝ,
      (∀ c, |eta c| ≤ 1) ∧
      ∀ (j : Fin k), j ∈ residueCollisionPositions
        (h := C.gap.val) key →
        f (chosen j) = eta ⟨j.val % C.gap.val, Nat.mod_lt _ hgap⟩ := by
  obtain ⟨eta, hetaBound, heta⟩ := C.residueCollision_leftRepresentative_scalar_parameter
    key Hmarks hgap hres f hf
  refine ⟨eta, hetaBound, ?_⟩
  intro j hj
  have hleft := hchosen j hj
  have hmod : (chosen j).val % C.gap.val = j.val % C.gap.val := by
    have hv := congrArg Fin.val hleft.2
    simpa only [classStart] using hv
  have hsame := C.left_unique_of_same_residue key Hmarks hgap
    hleft.1
    (Classical.choose_spec (C.residueCollisionPosition_has_left
      key Hmarks hgap hres hj)).1
    (hmod.trans ((Classical.choose_spec (C.residueCollisionPosition_has_left
      key Hmarks hgap hres hj)).2).symm)
  rw [hsame]
  exact heta j hj

/-- The anchored vertex-error coefficient is bounded by one and factors
through a shared class parameter on every residue-collision position. -/
theorem realized_residueCollision_zeta_parameter
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    [Fintype Key] [DecidableEq Key] (key : Fin k → Key)
    (Hmarks : C.Marks key)
    (hres : ∀ i j, key i = key j →
      i.val % C.gap.val = j.val % C.gap.val) :
    ∃ eta : Fin C.gap.val → ℝ,
      (∀ c, |eta c| ≤ 1) ∧
      ∀ (j : Fin k) (hj : j ∈ residueCollisionPositions
        (h := C.gap.val) key),
        let i := Classical.choose (C.residueCollisionPosition_has_left
          key Hmarks H.1 hres hj)
        (q : ℝ) ^ 2 * (2 * (∑ v,
          (yRep q D dilation (a + C.anchor.val • d) v +
            C.classOffset i * (((C.numerator v).val : ℝ) +
              yRep q D dilation (C.gap.val • d) v) - (C.delta i v : ℝ)) *
            yRep q D dilation (C.gap.val • d) v) +
          C.sigma i * ∑ v, (yRep q D dilation (C.gap.val • d) v) ^ 2) =
          eta ⟨j.val % C.gap.val, Nat.mod_lt _ H.1⟩ := by
  let zeta (i : Fin k) : ℝ := (q : ℝ) ^ 2 * (2 * (∑ v,
      (yRep q D dilation (a + C.anchor.val • d) v +
        C.classOffset i * (((C.numerator v).val : ℝ) +
          yRep q D dilation (C.gap.val • d) v) - (C.delta i v : ℝ)) *
        yRep q D dilation (C.gap.val • d) v) +
      C.sigma i * ∑ v, (yRep q D dilation (C.gap.val • d) v) ^ 2)
  have hzetaBound : ∀ i ∈ C.left, |zeta i| ≤ 1 := by
    intro i hi
    let beta (v : Fin D) := yRep q D dilation (C.gap.val • d) v
    have hv := C.vertex_norm mesh a d hq hsmall halpha H hi
    change |(q : ℝ) ^ 2 * (2 * ∑ v,
      yRep q D dilation (a + (C.classStart i).val • d) v * beta v +
        C.sigma i * ∑ v, (beta v) ^ 2)| < 1 ∧ _ at hv
    have hrel := (C.anchored_carry_identity mesh a d H hleft).2 i hi
    have hsum : (∑ v, (yRep q D dilation (a + C.anchor.val • d) v +
        C.classOffset i * (((C.numerator v).val : ℝ) + beta v) -
          (C.delta i v : ℝ)) * beta v) =
        ∑ v, yRep q D dilation (a + (C.classStart i).val • d) v * beta v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← hrel v]
    have hz := hv.1
    rw [← hsum] at hz
    simpa [zeta, beta] using (le_of_lt hz)
  obtain ⟨eta, hetaBound, heta⟩ := C.residueCollision_leftRepresentative_scalar_parameter
    key Hmarks H.1 hres zeta hzetaBound
  refine ⟨eta, hetaBound, ?_⟩
  intro j hj
  simpa [zeta] using heta j hj

/-- The class-constant carry-error coefficient remains shared when each
position uses its marked representative selected by the class-start routing
lemma. This is the scalar interface needed alongside the canonical affine
forms in a fixed-cell keyset count. -/
theorem realized_residueCollision_chosen_zeta_parameter
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    [Fintype Key] [DecidableEq Key] (key : Fin k → Key)
    (Hmarks : C.Marks key)
    (hres : ∀ i j, key i = key j →
      i.val % C.gap.val = j.val % C.gap.val) :
    ∃ chosen : Fin k → Fin k,
    ∃ eta : Fin C.gap.val → ℝ,
      (∀ c, |eta c| ≤ 1) ∧
      ∀ (j : Fin k) (_hj : j ∈ residueCollisionPositions
        (h := C.gap.val) key),
        chosen j ∈ C.left ∧ C.classStart (chosen j) = C.classStart j ∧
        (q : ℝ) ^ 2 * (2 * (∑ v,
          (yRep q D dilation (a + C.anchor.val • d) v +
            C.classOffset (chosen j) * (((C.numerator v).val : ℝ) +
              yRep q D dilation (C.gap.val • d) v) -
              (C.delta (chosen j) v : ℝ)) *
            yRep q D dilation (C.gap.val • d) v) +
          C.sigma (chosen j) *
            ∑ v, (yRep q D dilation (C.gap.val • d) v) ^ 2) =
          eta ⟨j.val % C.gap.val, Nat.mod_lt _ H.1⟩ := by
  classical
  let zeta (i : Fin k) : ℝ := (q : ℝ) ^ 2 * (2 * (∑ v,
      (yRep q D dilation (a + C.anchor.val • d) v +
        C.classOffset i * (((C.numerator v).val : ℝ) +
          yRep q D dilation (C.gap.val • d) v) - (C.delta i v : ℝ)) *
        yRep q D dilation (C.gap.val • d) v) +
      C.sigma i * ∑ v, (yRep q D dilation (C.gap.val • d) v) ^ 2)
  let route (j : Fin k) (hj : j ∈ residueCollisionPositions
      (h := C.gap.val) key) :=
    C.residueCollisionPosition_classStart_eq key Hmarks H.1 hres hj
  let chosen : Fin k → Fin k := fun j =>
    if hj : j ∈ residueCollisionPositions (h := C.gap.val) key then
      Classical.choose (route j hj)
    else C.gap
  obtain ⟨eta, hetaBound, heta⟩ := C.realized_residueCollision_zeta_parameter
    mesh a d hq hsmall halpha H hleft key Hmarks hres
  refine ⟨chosen, eta, hetaBound, ?_⟩
  intro j _hj
  have hroute := Classical.choose_spec (route j _hj)
  have hcanonical := Classical.choose_spec
    (C.residueCollisionPosition_has_left key Hmarks H.1 hres _hj)
  have hchosenLeft : chosen j ∈ C.left := by
    simpa [chosen, _hj, route] using hroute.1
  have hchosenStart : C.classStart (chosen j) = C.classStart j := by
    simpa [chosen, _hj, route] using hroute.2
  have hchosenMod : (chosen j).val % C.gap.val = j.val % C.gap.val := by
    have hv := congrArg Fin.val hchosenStart
    simpa only [classStart] using hv
  have hsame := C.left_unique_of_same_residue key Hmarks H.1
    hchosenLeft hcanonical.1 (hchosenMod.trans hcanonical.2.symm)
  refine ⟨hchosenLeft, hchosenStart, ?_⟩
  have hzeta : zeta (chosen j) = eta ⟨j.val % C.gap.val, Nat.mod_lt _ H.1⟩ := by
    rw [hsame]
    simpa [zeta] using heta j _hj
  simpa [zeta] using hzeta

/-- Every actual repeated-key position of a realized descriptor has its
literal key represented by one shared affine parameter pair and one
class-indexed error value. The affine forms are descriptor-canonical, while
the residue parameter is shared across all positions of each class. -/
theorem realized_residueCollision_literalKey_formula
    (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    ∃ forms : Fin C.digitRank → Fin D → ℤ,
      (∀ n v, |forms n v| ≤ (C.gap.val : ℤ)) ∧
      forms = C.descriptorDigitCarryBasis ∧
      ∃ chosen : Fin k → {i : Fin k // i ∈ C.left},
      ∃ global : Fin k → AffineForm 3,
      ∃ tail : Fin k → AffineForm C.digitRank,
      ∃ eta : Fin C.gap.val → ℝ,
      (∀ c, |eta c| ≤ 1) ∧
      ∀ j : Fin k, j ∈ finiteWordResidueCollisionPositions (h := C.gap.val)
          (fun i => perturbationKey mesh q D dilation
            (a + (i.val : CyclicGroup q D) * d)) →
        let v : Fin C.digitRank → Fin D → ℝ := fun n t => (forms n t : ℝ)
        let Y : Fin D → ℝ := fun t => yRep q D dilation (a + C.anchor.val • d) t
        let T : Fin D → ℝ := fun t => (C.numerator t).val
        let beta : Fin D → ℝ := fun t => yRep q D dilation (C.gap.val • d) t
        let x : Fin 3 → ℝ := fun n =>
          if n.val = 0 then (q : ℝ) ^ 2 * ∑ t, (Y t) ^ 2
          else if n.val = 1 then (q : ℝ) ^ 2 * ∑ t, Y t * T t
          else (q : ℝ) ^ 2 * ∑ t, (beta t) ^ 2
        let y : Fin C.digitRank → ℝ := fun n =>
          (q : ℝ) ^ 2 * ∑ t, Y t * v n t
        chosen j = C.canonicalLeftRepresentative hleft j ∧
        |(global j).eval x| ≤
            ((D * q ^ 2 + q ^ 2 * D * C.gap.val +
              2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) ∧
        |(tail j).eval y| ≤ ((q ^ 2 * D * C.gap.val : ℕ) : ℝ) ∧
        0 ≤ C.classOffset (chosen j) +
          ((j.val / C.gap.val : ℕ) : ℝ) ∧
        C.classOffset (chosen j) + ((j.val / C.gap.val : ℕ) : ℝ) ≤
          ((2 * (k / C.gap.val + 1) + 5 : ℕ) : ℝ) ∧
        global j = C.descriptorGlobalForm q (chosen j) j ∧
        tail j = C.descriptorTailForm (chosen j) ∧
        perturbationKey mesh q D dilation
          (a + (j.val : CyclicGroup q D) * d) =
          (C.boxes j, ⌊(global j).eval x + (tail j).eval y +
            (C.classOffset (chosen j) +
              ((j.val / C.gap.val : ℕ) : ℝ)) *
                eta ⟨j.val % C.gap.val, Nat.mod_lt _ H.1⟩⌋) := by
  classical
  let raw (i : Fin k) := perturbationKey mesh q D dilation
    (a + (i.val : CyclicGroup q D) * d)
  let key (i : Fin k) := Finset.univ.filter fun j : Fin k => raw j = raw i
  have hEq (i j : Fin k) : key i = key j ↔ raw i = raw j := by
    constructor
    · intro he
      have hi : i ∈ key i := by simp [key, raw]
      rw [he] at hi
      simpa [key] using hi
    · intro hij
      ext t
      simp [key, hij]
  have HmarksRaw : C.Marks raw := by
    simpa [raw] using H.2.2.2.2.2.2
  have hbox : ∀ i, (raw i).1 = C.boxes i := by
    intro i
    simpa [raw, perturbationKey, yGeometricKey, geometricKey] using
      (H.2.2.1 i).symm
  have Hmarks : C.Marks key :=
    CollisionCarryDescriptor.Marks.of_key_eq_iff C raw key hEq HmarksRaw
  have hresRaw := C.same_key_same_gap_residue mesh raw hbox a d H
  have hres (i j : Fin k) (he : key i = key j) :
      i.val % C.gap.val = j.val % C.gap.val := hresRaw i j ((hEq i j).mp he)
  have hpositions : residueCollisionPositions (h := C.gap.val) key =
      finiteWordResidueCollisionPositions (h := C.gap.val) raw := by
    simpa [key, raw] using residueCollisionPositions_fiberEncoding_eq raw
  obtain ⟨forms, hbound, hforms, chosen, global, tail, hformula⟩ :=
    C.realized_residueCollision_formula_functions mesh a d hq hsmall
      halpha H hleft key Hmarks hres
  obtain ⟨chosenEta, eta, hetaBound, heta⟩ :=
    C.realized_residueCollision_chosen_zeta_parameter mesh a d hq hsmall
      halpha H hleft key Hmarks hres
  refine ⟨forms, hbound, hforms, chosen, global, tail, eta, hetaBound, ?_⟩
  intro j hj
  have hjKey : j ∈ residueCollisionPositions (h := C.gap.val) key := by
    rw [hpositions]
    exact hj
  have hform := hformula j hjKey
  rcases hform with ⟨_hcanonical, _hleft, _hstart, hnorm, _hzetaBound, hbNonneg,
    hbBound, hfloor, htailBound, hglobalBound, hglobalForm, htailForm⟩
  have hetaSpec := heta j hjKey
  have hmodChosen : (chosen j).val % C.gap.val = j.val % C.gap.val := by
    have hv := congrArg Fin.val _hstart
    simpa only [classStart] using hv
  have hmodEta : (chosenEta j).val % C.gap.val = j.val % C.gap.val := by
    have hv := congrArg Fin.val hetaSpec.2.1
    simpa only [classStart] using hv
  have hsame := C.left_unique_of_same_residue key Hmarks H.1
    (chosen j).property hetaSpec.1 (hmodChosen.trans hmodEta.symm)
  have hzeta : (q : ℝ) ^ 2 * (2 * (∑ t,
      (yRep q D dilation (a + C.anchor.val • d) t +
        C.classOffset (chosen j) * (((C.numerator t).val : ℝ) +
          yRep q D dilation (C.gap.val • d) t) -
          (C.delta (chosen j) t : ℝ)) * yRep q D dilation (C.gap.val • d) t) +
      C.sigma (chosen j) * ∑ t,
        (yRep q D dilation (C.gap.val • d) t) ^ 2) =
      eta ⟨j.val % C.gap.val, Nat.mod_lt _ H.1⟩ := by
    rw [hsame]
    exact hetaSpec.2.2
  have hband : (perturbationKey mesh q D dilation
        (a + (j.val : CyclicGroup q D) * d)).2 =
      ⌊(global j).eval (fun n =>
          if n.val = 0 then (q : ℝ) ^ 2 * ∑ t,
            (yRep q D dilation (a + C.anchor.val • d) t) ^ 2
          else if n.val = 1 then (q : ℝ) ^ 2 * ∑ t,
            yRep q D dilation (a + C.anchor.val • d) t * (C.numerator t).val
          else (q : ℝ) ^ 2 * ∑ t,
            (yRep q D dilation (C.gap.val • d) t) ^ 2) +
        (tail j).eval (fun n => (q : ℝ) ^ 2 * ∑ t,
          yRep q D dilation (a + C.anchor.val • d) t * (forms n t : ℝ)) +
        (C.classOffset (chosen j) + ((j.val / C.gap.val : ℕ) : ℝ)) *
          eta ⟨j.val % C.gap.val, Nat.mod_lt _ H.1⟩⌋ := by
    rw [hzeta] at hfloor
    exact hfloor
  refine ⟨_hcanonical, ?_, ?_, hbNonneg, ?_, hglobalForm, htailForm, ?_⟩
  · simpa using hglobalBound
  · simpa using htailBound
  · exact_mod_cast hbBound
  · apply Prod.ext
    · exact (H.2.2.1 j).symm
    · simpa using hband

/-- The marker-selected vertices give exactly the bounded base and class
terms needed for the two-cell progression count. The base vertex is the
first flagged collision class; every other term uses its anchored carry. -/
theorem anchored_vertex_bounds (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    ∃ i₀ ∈ C.left, C.classStart i₀ = C.anchor ∧
      |(q : ℝ) ^ 2 * (2 * ∑ v, yRep q D dilation (a + C.anchor.val • d) v *
        yRep q D dilation (C.gap.val • d) v + C.sigma i₀ *
          ∑ v, (yRep q D dilation (C.gap.val • d) v) ^ 2)| < 1 ∧
      ∀ i ∈ C.left, |(q : ℝ) ^ 2 * (2 * ∑ v,
        (yRep q D dilation (a + C.anchor.val • d) v + C.classOffset i *
          (((C.numerator v).val : ℝ) + yRep q D dilation (C.gap.val • d) v) -
            (C.delta i v : ℝ)) * yRep q D dilation (C.gap.val • d) v +
          C.sigma i * ∑ v, (yRep q D dilation (C.gap.val • d) v) ^ 2)| < 1 := by
  classical
  obtain ⟨i₀, hi₀, hstart₀⟩ := exists_classStart_eq_anchor C hleft
  let beta (v : Fin D) := yRep q D dilation (C.gap.val • d) v
  refine ⟨i₀, hi₀, hstart₀, ?_, ?_⟩
  · have hv := C.vertex_norm mesh a d hq hsmall halpha H hi₀
    change |(q : ℝ) ^ 2 * (2 * ∑ v,
      yRep q D dilation (a + (C.classStart i₀).val • d) v * beta v +
        C.sigma i₀ * ∑ v, (beta v) ^ 2)| < 1 ∧ _ at hv
    have hz := hv.1
    rw [hstart₀] at hz
    simpa only [beta] using hz
  · intro i hi
    have hv := C.vertex_norm mesh a d hq hsmall halpha H hi
    change |(q : ℝ) ^ 2 * (2 * ∑ v,
      yRep q D dilation (a + (C.classStart i).val • d) v * beta v +
        C.sigma i * ∑ v, (beta v) ^ 2)| < 1 ∧ _ at hv
    have hz := hv.1
    have hrel := (C.anchored_carry_identity mesh a d H hleft).2 i hi
    have hsum : (∑ v, (yRep q D dilation (a + C.anchor.val • d) v +
        C.classOffset i * (((C.numerator v).val : ℝ) + beta v) -
          (C.delta i v : ℝ)) * beta v) =
        ∑ v, yRep q D dilation (a + (C.classStart i).val • d) v * beta v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← hrel v]
    rw [hsum]
    simpa only [beta] using hz

theorem anchored_vertex_bounds_at (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 0 < q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty)
    (i₀ : Fin k) (hi₀ : i₀ ∈ C.left) (hanchor : C.classStart i₀ = C.anchor) :
    |(q : ℝ) ^ 2 * (2 * ∑ v, yRep q D dilation (a + C.anchor.val • d) v *
      yRep q D dilation (C.gap.val • d) v + C.sigma i₀ *
        ∑ v, (yRep q D dilation (C.gap.val • d) v) ^ 2)| < 1 ∧
      ∀ i ∈ C.left, |(q : ℝ) ^ 2 * (2 * ∑ v,
        (yRep q D dilation (a + C.anchor.val • d) v + C.classOffset i *
          (((C.numerator v).val : ℝ) + yRep q D dilation (C.gap.val • d) v) -
            (C.delta i v : ℝ)) * yRep q D dilation (C.gap.val • d) v +
          C.sigma i * ∑ v, (yRep q D dilation (C.gap.val • d) v) ^ 2)| < 1 := by
  classical
  obtain ⟨i, hi, hstart, hbase, hall⟩ :=
    C.anchored_vertex_bounds mesh a d hq hsmall halpha H hleft
  have hmarks := H.2.2.2.2.2.2
  have hmod : i.val % C.gap.val = i₀.val % C.gap.val := by
    simpa only [classStart] using congrArg Fin.val (hstart.trans hanchor.symm)
  have heq := C.left_unique_of_same_residue
    (fun j => perturbationKey mesh q D dilation
      (a + (j.val : CyclicGroup q D) * d)) hmarks H.1 hi hi₀ hmod
  subst i
  exact ⟨hbase, hall⟩

/-- Apply the two-cell fallback count to an actual marked descriptor. The
carry coordinates and the common anchor are taken from the descriptor itself;
only the elementary scale/rank hypotheses remain as inputs. -/
theorem card_steps_of_realized_descriptor_vertices (mesh : AdaptiveMesh)
    {q dilation L : ℕ} (C : CollisionCarryDescriptor mesh.Label k D)
    (a : CyclicGroup q D) (d₀ : CyclicGroup q D)
    (H₀ : C.Realizes mesh (dilation := dilation) a d₀)
    (S : Finset (CyclicGroup q D))
    (H : ∀ d ∈ S, C.Realizes mesh (dilation := dilation) a d)
    (hleft : C.left.Nonempty) (i₀ : Fin k) (hi₀ : i₀ ∈ C.left)
    (hanchor : C.classStart i₀ = C.anchor)
    (B : ℝ) (hB : 0 ≤ B) (hL : ((q : ℝ) + 1) * B ≤ (L : ℝ))
    (hq : 32 ≤ q) (hqOdd : Odd q) (hgap : Nat.Coprime C.gap.val (q ^ D))
    (hunit : Nat.Coprime dilation (q ^ D))
    (hmeshSmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (hR : (D : ℝ) * C.gap.val * B < 1)
    (h₂ : (D : ℝ) * C.gap.val * (((q : ℝ) + 1) * B) < (q : ℝ) / 8)
    (hsmall : ∀ d ∈ S, ∀ v : Fin D,
      |yRep q D dilation (C.gap.val • d) v| ≤ B) :
    let I := {i : Fin k // i ∈ C.left}
    let delta : I → Fin D → ℤ := fun i v => C.delta i.val v
    S.card ≤ (2 * (q ^ 2 * D * (k + 1)) + 1) ^ 2 *
      (9 ^ Module.finrank ℚ (actualDigitCarrySpace
        (Submodule.span ℚ (Set.range fun i : I => fun v => (delta i v : ℚ)))) *
        (2 * L + 1) ^ (D - Module.finrank ℚ (actualDigitCarrySpace
          (Submodule.span ℚ (Set.range fun i : I => fun v => (delta i v : ℚ)))))) := by
  classical
  let I : Type := {i : Fin k // i ∈ C.left}
  let delta : I → Fin D → ℤ := fun i v => C.delta i.val v
  let T : Fin D → ℤ := fun v => (C.numerator v).val
  let c : I → ℝ := fun i => C.classOffset i.val
  let sigma : I → ℝ := fun i => C.sigma i.val
  let Y₀ : CyclicGroup q D → Fin D → ℝ := fun d v =>
    yRep q D dilation (a + C.anchor.val • d) v
  have hT := C.numerator_abs_le_k mesh a d₀ H₀
  have hc := C.classOffset_abs_le_one mesh a d₀ H₀ hleft
  have hsigma := C.classOffset_sigma_bound mesh a d₀ H₀ hleft i₀ hi₀
  have hdelta : ∀ i : I, ∀ v, |delta i v| ≤ (C.gap.val : ℤ) := by
    intro i v
    obtain ⟨hbound, _⟩ := C.anchored_carry_identity mesh a d₀ H₀ hleft
    exact hbound i.val i.property v
  have hvertex : ∀ d ∈ S,
      let beta := yRep q D dilation (C.gap.val • d)
      |(q : ℝ) ^ 2 * (2 * (∑ i, Y₀ d i * beta i) + C.sigma i₀ *
        (∑ i, (beta i) ^ 2))| < 1 ∧
      ∀ i : I, |(q : ℝ) ^ 2 * (2 * (∑ v,
        (Y₀ d v + c i * ((T v : ℝ) + beta v) - (delta i v : ℝ)) * beta v) +
          sigma i * (∑ v, (beta v) ^ 2))| < 1 := by
    intro d hd
    have hv := C.anchored_vertex_bounds_at mesh a d (by omega)
      hmeshSmall halpha (H d hd) hleft i₀ hi₀ hanchor
    rcases hv with ⟨hz₀, hz⟩
    refine ⟨?_, ?_⟩
    · simpa only [Y₀] using hz₀
    · intro i
      simpa only [Y₀, c, sigma, T, delta, Int.cast_natCast] using hz i.val i.property
  have hsmall' : ∀ d ∈ S, ∀ v : Fin D,
      |yRep q D dilation (C.gap.val • d) v| ≤ B := hsmall
  have hT' : ∀ v, |(T v)| ≤ (k : ℤ) := by simpa only [T] using hT
  have hc' : ∀ i : I, |c i| ≤ 1 := by
    intro i
    exact hc i.val i.property
  have hsigma' : ∀ i : I, |c i + (sigma i - C.sigma i₀) / 2| ≤ (k : ℝ) + 1 := by
    intro i
    exact hsigma i.val i.property
  simpa only [I, delta] using
    (card_steps_of_actualReturn_vertices (S := S) (delta := delta) T c sigma
      (C.sigma i₀) Y₀ B hB hL hq hqOdd hgap hunit hdelta hT' hc' hsigma'
      hR h₂ hsmall' hvertex)

end CollisionCarryDescriptor

/-- The one-ninth scale supplies the two analytic scalar margins needed by
`card_steps_of_realized_descriptor_vertices` when each small digit is bounded
by the actual mesh displacement `2H`. This isolates the scale calculation;
`h32D` is available eventually from `OneNinthPrimeScale.eventually_second_projection_margin`.
-/
theorem OneNinthPrimeScale.actual_return_scalar_margins {k dilation : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D)
    (a d : CyclicGroup s.q s.D)
    (H : C.Realizes s.mesh (dilation := dilation) a d) :
    (s.D : ℝ) * C.gap.val * (2 * s.mesh.H) < 1 ∧
      (s.D : ℝ) * C.gap.val * (((s.q : ℝ) + 1) * (2 * s.mesh.H)) <
        (s.q : ℝ) / 8 := by
  have hgapPos : 0 < C.gap.val := H.1
  have hgapPosR : (0 : ℝ) < (C.gap.val : ℝ) := by exact_mod_cast hgapPos
  have hgapR : (C.gap.val : ℝ) < (k : ℝ) := by
    exact_mod_cast C.gap.isLt
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsmallD : (s.D : ℝ) < (k : ℝ) / 32 := by
    have hcast : (32 * s.D : ℝ) < k := by exact_mod_cast h32D
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 32)).2
    nlinarith
  have hmesh : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hDgap : (s.D : ℝ) * (C.gap.val : ℝ) < (k : ℝ) ^ 2 / 32 := by
    calc
      (s.D : ℝ) * (C.gap.val : ℝ) <
          ((k : ℝ) / 32) * (C.gap.val : ℝ) :=
        mul_lt_mul_of_pos_right hsmallD hgapPosR
      _ ≤ ((k : ℝ) / 32) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hgapR.le (by positivity)
      _ = (k : ℝ) ^ 2 / 32 := by ring
  have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hbase : (s.D : ℝ) * C.gap.val * (2 * s.mesh.H) < 1 / 16 := by
    rw [hmesh]
    rw [show 2 * (1 / (k : ℝ) ^ 2) = 2 / (k : ℝ) ^ 2 by ring]
    rw [show (s.D : ℝ) * (C.gap.val : ℝ) * (2 / (k : ℝ) ^ 2) =
      2 * ((s.D : ℝ) * (C.gap.val : ℝ)) / (k : ℝ) ^ 2 by ring]
    apply (div_lt_iff₀ hk2pos).2
    nlinarith [hDgap]
  have hqNat : 0 < s.q := lt_of_lt_of_le (by decide) s.two_le
  have hqpos : (0 : ℝ) < s.q := by exact_mod_cast hqNat
  have hratio : ((s.q : ℝ) + 1) / (s.q : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hqpos).2
    have hqgeone : 1 ≤ s.q := by omega
    have hqR : (1 : ℝ) ≤ s.q := by exact_mod_cast hqgeone
    nlinarith
  have hbaseNonneg : 0 ≤ (s.D : ℝ) * C.gap.val * (2 * s.mesh.H) := by
    apply mul_nonneg
    · exact mul_nonneg (by positivity) (by positivity)
    · exact mul_nonneg (by norm_num) s.mesh.H_pos.le
  have hprod : (s.D : ℝ) * C.gap.val * (2 * s.mesh.H) *
      (((s.q : ℝ) + 1) / (s.q : ℝ)) < 1 / 8 := by
    calc
      _ ≤ (s.D : ℝ) * C.gap.val * (2 * s.mesh.H) * 2 :=
        mul_le_mul_of_nonneg_left hratio hbaseNonneg
      _ < (1 / 16 : ℝ) * 2 := by nlinarith [hbase]
      _ = 1 / 8 := by norm_num
  have hsecond : (s.D : ℝ) * C.gap.val * (((s.q : ℝ) + 1) *
      (2 * s.mesh.H)) < (s.q : ℝ) / 8 := by
    calc
      _ = (s.q : ℝ) * ((s.D : ℝ) * C.gap.val * (2 * s.mesh.H) *
          (((s.q : ℝ) + 1) / (s.q : ℝ))) := by
        field_simp [ne_of_gt hqpos]
      _ < (s.q : ℝ) * (1 / 8) := mul_lt_mul_of_pos_left hprod hqpos
      _ = (s.q : ℝ) / 8 := by ring
  exact ⟨lt_of_lt_of_le hbase (by norm_num), hsecond⟩

/-- Specialize the rank-sensitive count to a realized descriptor at the
actual prime-power scale. The mesh, dilation, gap-coprimality, vertex scale,
both scalar margins, and the integer `L` covering the mesh error are all
instantiated from the scale. -/
theorem OneNinthPrimeScale.card_steps_of_realized_descriptor_vertices
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D)
    (a d₀ : CyclicGroup s.q s.D)
    (H₀ : C.Realizes s.mesh
      (dilation := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) a d₀)
    (S : Finset (CyclicGroup s.q s.D))
    (H : ∀ d ∈ S, C.Realizes s.mesh
      (dilation := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) a d)
    (hleft : C.left.Nonempty) (i₀ : Fin k) (hi₀ : i₀ ∈ C.left)
    (hanchor : C.classStart i₀ = C.anchor) :
    let L : ℕ := ⌈((s.q : ℝ) + 1) * (2 * s.mesh.H)⌉₊
    let I := {i : Fin k // i ∈ C.left}
    let delta : I → Fin s.D → ℤ := fun i v => C.delta i.val v
    S.card ≤ (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
      (9 ^ Module.finrank ℚ (actualDigitCarrySpace
        (Submodule.span ℚ (Set.range fun i : I => fun v => (delta i v : ℚ)))) *
        (2 * L + 1) ^ (s.D - Module.finrank ℚ (actualDigitCarrySpace
          (Submodule.span ℚ (Set.range fun i : I => fun v => (delta i v : ℚ)))))) := by
  classical
  let L : ℕ := ⌈((s.q : ℝ) + 1) * (2 * s.mesh.H)⌉₊
  have hL : ((s.q : ℝ) + 1) * (2 * s.mesh.H) ≤ (L : ℝ) := by
    exact Nat.le_ceil _
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
      (by exact_mod_cast (show 0 < k by omega)) _)
  have hk32 : 32 < k := by omega
  have hPpow : s.P ≤ s.P ^ s.e :=
    Nat.le_self_pow (Nat.ne_of_gt s.exponent_pos) s.P
  have hP : 2 * k < s.P := s.prime_lower
  have hP64 : 64 < s.P := by omega
  have hq : 32 ≤ s.q := by
    rw [s.q_eq_pow]
    omega
  have hgap := CollisionCarryDescriptor.gap_coprime_primePower s C a d₀ H₀
  have hunit := s.runCode_dilation_coprime hscale
  have hmesh : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hmeshSmall : 4 * (k : ℝ) * s.mesh.H < 1 := by
    rw [hmesh]
    have hkR : (4 : ℝ) < k := by exact_mod_cast (by omega : 4 < k)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    calc
      4 * (k : ℝ) * (1 / (k : ℝ) ^ 2) = 4 / k := by field_simp
      _ < 1 := (div_lt_one hkpos).2 hkR
  have hpow : (s.q : ℝ) ^ s.D ≤ (s.q : ℝ) ^ (s.D + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ s.q by omega)) (by omega)
  have halpha : s.mesh.alpha ≤ 1 / (s.q : ℝ) ^ s.D := by
    have hrecip := one_div_le_one_div_of_le
      (by positivity : (0 : ℝ) < (s.q : ℝ) ^ s.D) hpow
    simpa [OneNinthPrimeScale.mesh] using hrecip
  obtain ⟨hR, h₂⟩ := s.actual_return_scalar_margins h32D C a d₀ H₀
  have hsmall : ∀ d ∈ S, ∀ v : Fin s.D,
      |yRep s.q s.D (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
        (C.gap.val • d) v| ≤ 2 * s.mesh.H := by
    intro d hd v
    exact (H d hd).2.2.2.1 v |>.2
  simpa only [L] using
    (CollisionCarryDescriptor.card_steps_of_realized_descriptor_vertices
      s.mesh C a d₀ H₀ S H hleft i₀ hi₀ hanchor (2 * s.mesh.H)
      (mul_nonneg (by norm_num) s.mesh.H_pos.le) hL hq s.q_odd hgap hunit
      hmeshSmall halpha hR h₂ hsmall)

/-- The rank-adaptive count for one realized descriptor fiber, at the
one-ninth scale. -/
noncomputable def oneNinthDescriptorFiberBound {k : ℕ}
    (s : OneNinthPrimeScale k)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D) : ℕ :=
  (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
    (9 ^ C.digitRank *
      (2 * ⌈((s.q : ℝ) + 1) * (2 * s.mesh.H)⌉₊ + 1) ^
        (s.D - C.digitRank))

theorem oneNinthDescriptorFiberBound_le_q_scale {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D) :
    oneNinthDescriptorFiberBound s C ≤
      (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
        (9 ^ C.digitRank * (3 * s.q) ^ (s.D - C.digitRank)) := by
  have hk : 2 ≤ k := by
    have hDpos : 0 < s.D := by
      rw [s.hD]
      exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
        (by exact_mod_cast (show 0 < k by omega)) _)
    omega
  have hq : 1 ≤ s.q := by have hq := s.two_le; omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hqR : (1 : ℝ) ≤ s.q := by exact_mod_cast hq
  have hmesh : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hceil : ⌈((s.q : ℝ) + 1) * (2 * s.mesh.H)⌉₊ ≤ s.q := by
    apply Nat.ceil_le.mpr
    rw [hmesh]
    have hksq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hnum : 2 * ((s.q : ℝ) + 1) ≤ 4 * s.q := by nlinarith
    have hmul : 4 * (s.q : ℝ) ≤ s.q * (k : ℝ) ^ 2 := by
      simpa [mul_comm] using
        (mul_le_mul_of_nonneg_left hksq (by positivity : (0 : ℝ) ≤ s.q))
    have hprod : 2 * ((s.q : ℝ) + 1) ≤ s.q * (k : ℝ) ^ 2 :=
      hnum.trans hmul
    rw [show ((s.q : ℝ) + 1) * (2 * (1 / (k : ℝ) ^ 2)) =
      2 * ((s.q : ℝ) + 1) / (k : ℝ) ^ 2 by ring]
    exact (div_le_iff₀ (sq_pos_of_pos (by positivity : (0 : ℝ) < k))).2 hprod
  have hbase : 2 * ⌈((s.q : ℝ) + 1) * (2 * s.mesh.H)⌉₊ + 1 ≤ 3 * s.q := by omega
  unfold oneNinthDescriptorFiberBound
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hbase _))

/-- The two-shift digit rank used by the rich flip split, for a descriptor's
rational span of carry differences. -/
noncomputable def CollisionCarryDescriptor.splitDigitRank {Label : Type*}
    {k D : ℕ} (C : CollisionCarryDescriptor Label k D) : ℕ :=
  DigitRank.digitRank (Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
    fun v => (C.delta i.val v : ℚ)))

/-- Express the realized-descriptor fiber estimate using the two-shift
carry rank used by the rich flip split. The descriptor's one-shift rank is
at least this rank, and the one-ninth geometric factor decreases with rank. -/
theorem oneNinthDescriptorFiberBound_le_split_rank_scale {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D) :
    let V := Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
      fun v => (C.delta i.val v : ℚ))
    oneNinthDescriptorFiberBound s C ≤
      (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
        (9 ^ DigitRank.digitRank V *
          (3 * s.q) ^ (s.D - DigitRank.digitRank V)) := by
  dsimp
  let V := Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
    fun v => (C.delta i.val v : ℚ))
  have hsplit : DigitRank.digitRank V ≤ C.digitRank := by
    simpa [V, CollisionCarryDescriptor.digitRank] using
      digitRank_le_actualDigitCarrySpace_finrank V
  have hdesc : C.digitRank ≤ s.D := by
    simpa only [CollisionCarryDescriptor.digitRank] using
      (actualDigitCarrySpace_finrank_bounds V).2.2
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact Nat.ceil_pos.mpr
      (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k by omega)) _)
  have hk32 : 32 < k := by omega
  have hP64 : 64 < s.P := by have hP := s.prime_lower; omega
  have hPpow : s.P ≤ s.P ^ s.e :=
    Nat.le_self_pow (Nat.ne_of_gt s.exponent_pos) s.P
  have hq : 3 ≤ s.q := by
    rw [s.q_eq_pow]
    have hq32 : 32 ≤ s.P ^ s.e := by omega
    omega
  have hfactor := oneNinth_rank_factor_mono hq hsplit hdesc
  have hbase := oneNinthDescriptorFiberBound_le_q_scale s h32D C
  calc
    oneNinthDescriptorFiberBound s C ≤
        (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ C.digitRank * (3 * s.q) ^ (s.D - C.digitRank)) := hbase
    _ ≤ (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ DigitRank.digitRank V *
            (3 * s.q) ^ (s.D - DigitRank.digitRank V)) :=
      Nat.mul_le_mul_left _ hfactor

/-- The direction union over a descriptor stratum homogeneous in the
split rank inherits the split-rank fiber estimate. -/
theorem oneNinth_split_rank_homogeneous_descriptor_union_bound {k : ℕ}
    (s : OneNinthPrimeScale k) (rho : ℕ)
    (F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D))
    (hRank : ∀ C ∈ F, C.splitDigitRank = rho)
    (hF : F.card ≤ (k ^ (s.D + 1) *
      ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
        (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k))
    (fibers : CollisionCarryDescriptor s.mesh.Label k s.D →
      Finset (CyclicGroup s.q s.D))
    (hfiber : ∀ C ∈ F, (fibers C).card ≤
      (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
        (9 ^ C.splitDigitRank * (3 * s.q) ^ (s.D - C.splitDigitRank))) :
    (F.biUnion fibers).card ≤
      ((k ^ (s.D + 1) *
        ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
          (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ rho * (3 * s.q) ^ (s.D - rho))) := by
  calc
    _ ≤ ∑ C ∈ F, (fibers C).card := Finset.card_biUnion_le
    _ ≤ ∑ C ∈ F,
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ rho * (3 * s.q) ^ (s.D - rho))) := by
      apply Finset.sum_le_sum
      intro C hC
      simpa [hRank C hC] using hfiber C hC
    _ = F.card *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ rho * (3 * s.q) ^ (s.D - rho))) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hF

/-- After paying `q^digitRank` possibilities for a rank-sized certificate,
the rank-adaptive direction fiber costs at most `q^D` up to a `9^D`
constant. This is the local exponent cancellation needed for a joint
certificate/progression entropy estimate. -/
theorem oneNinth_rank_weighted_descriptor_fiber_bound {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D) :
    s.q ^ C.digitRank * oneNinthDescriptorFiberBound s C ≤
      (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
        (9 ^ s.D * s.q ^ s.D) := by
  have hrank : C.digitRank ≤ s.D := by
    simpa only [CollisionCarryDescriptor.digitRank] using
      (actualDigitCarrySpace_finrank_bounds
        (Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
          fun v => (C.delta i.val v : ℚ)))).2.2
  have hq : 1 ≤ s.q := by have hq := s.two_le; omega
  have hbase := oneNinthDescriptorFiberBound_le_q_scale s h32D C
  have hcoeff : 9 ^ C.digitRank * 3 ^ (s.D - C.digitRank) ≤ 9 ^ s.D := by
    calc
      _ ≤ 9 ^ C.digitRank * 9 ^ (s.D - C.digitRank) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 9) _)
      _ = 9 ^ s.D := by rw [← pow_add]; congr 1; omega
  have hqpow : s.q ^ C.digitRank * s.q ^ (s.D - C.digitRank) = s.q ^ s.D := by
    rw [← pow_add]
    congr 1
    omega
  have hcore : s.q ^ C.digitRank *
      (9 ^ C.digitRank * (3 * s.q) ^ (s.D - C.digitRank)) ≤
        9 ^ s.D * s.q ^ s.D := by
    rw [mul_pow]
    calc
      s.q ^ C.digitRank * (9 ^ C.digitRank *
          (3 ^ (s.D - C.digitRank) * s.q ^ (s.D - C.digitRank))) =
          (9 ^ C.digitRank * 3 ^ (s.D - C.digitRank)) *
            (s.q ^ C.digitRank * s.q ^ (s.D - C.digitRank)) := by ring
      _ = (9 ^ C.digitRank * 3 ^ (s.D - C.digitRank)) * s.q ^ s.D := by
        rw [hqpow]
      _ ≤ 9 ^ s.D * s.q ^ s.D := Nat.mul_le_mul_right _ hcoeff
  calc
    _ ≤ s.q ^ C.digitRank *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ C.digitRank * (3 * s.q) ^ (s.D - C.digitRank))) :=
      Nat.mul_le_mul_left _ hbase
    _ = (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
        (s.q ^ C.digitRank *
          (9 ^ C.digitRank * (3 * s.q) ^ (s.D - C.digitRank))) := by ring
    _ ≤ (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
        (9 ^ s.D * s.q ^ s.D) := Nat.mul_le_mul_left _ hcore

/-- Paying for a certificate at the split rank is no more expensive than
paying at the descriptor rank, so its product with the repeated-direction
fiber retains the same `9^D q^D` cancellation bound. -/
theorem oneNinth_split_rank_weighted_descriptor_fiber_bound {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (C : CollisionCarryDescriptor s.mesh.Label k s.D) :
    s.q ^ C.splitDigitRank * oneNinthDescriptorFiberBound s C ≤
      (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
        (9 ^ s.D * s.q ^ s.D) := by
  have hsplit : C.splitDigitRank ≤ C.digitRank := by
    simpa [CollisionCarryDescriptor.splitDigitRank,
      CollisionCarryDescriptor.digitRank] using
      digitRank_le_actualDigitCarrySpace_finrank
        (Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
          fun v => (C.delta i.val v : ℚ)))
  have hq : 1 ≤ s.q := by have h := s.two_le; omega
  have hpow : s.q ^ C.splitDigitRank ≤ s.q ^ C.digitRank :=
    Nat.pow_le_pow_right hq hsplit
  calc
    s.q ^ C.splitDigitRank * oneNinthDescriptorFiberBound s C ≤
        s.q ^ C.digitRank * oneNinthDescriptorFiberBound s C :=
      Nat.mul_le_mul_right _ hpow
    _ ≤ (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ s.D * s.q ^ s.D) :=
      oneNinth_rank_weighted_descriptor_fiber_bound s h32D C

theorem oneNinth_rank_homogeneous_descriptor_family_sum_bound {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k) (rho : ℕ)
    (F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D))
    (hRank : ∀ C ∈ F, C.digitRank = rho)
    (hF : F.card ≤ (k ^ (s.D + 1) *
      ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
        (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) :
    (∑ C ∈ F, oneNinthDescriptorFiberBound s C) ≤
      ((k ^ (s.D + 1) *
        ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
          (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ rho * (3 * s.q) ^ (s.D - rho))) := by
  have hlocal : ∀ C ∈ F,
      oneNinthDescriptorFiberBound s C ≤
        (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ rho * (3 * s.q) ^ (s.D - rho)) := by
    intro C hC
    simpa [hRank C hC] using oneNinthDescriptorFiberBound_le_q_scale s h32D C
  calc
    _ ≤ ∑ C ∈ F,
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ rho * (3 * s.q) ^ (s.D - rho))) :=
      Finset.sum_le_sum (fun C hC => hlocal C hC)
    _ = F.card *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ rho * (3 * s.q) ^ (s.D - rho))) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hF

/-- The union of all direction fibers in a rank-homogeneous descriptor
family inherits the same rank-sensitive bound, not merely a bound on the
sum of fiber cardinalities. -/
theorem oneNinth_rank_homogeneous_descriptor_union_bound {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k) (rho : ℕ)
    (F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D))
    (hRank : ∀ C ∈ F, C.digitRank = rho)
    (hF : F.card ≤ (k ^ (s.D + 1) *
      ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
        (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k))
    (fibers : CollisionCarryDescriptor s.mesh.Label k s.D →
      Finset (CyclicGroup s.q s.D))
    (hfiber : ∀ C ∈ F, (fibers C).card ≤ oneNinthDescriptorFiberBound s C) :
    (F.biUnion fibers).card ≤
      ((k ^ (s.D + 1) *
        ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
          (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ rho * (3 * s.q) ^ (s.D - rho))) := by
  calc
    _ ≤ ∑ C ∈ F, (fibers C).card := Finset.card_biUnion_le
    _ ≤ ∑ C ∈ F, oneNinthDescriptorFiberBound s C :=
      Finset.sum_le_sum (fun C hC => hfiber C hC)
    _ ≤ _ := oneNinth_rank_homogeneous_descriptor_family_sum_bound
      s h32D rho F hRank hF

/-- The descriptor-family entropy bound remains valid when certificates
are indexed by the split rank rather than the larger one-shift rank. -/
theorem oneNinth_split_rank_weighted_descriptor_family_sum_bound {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D))
    (hF : F.card ≤ (k ^ (s.D + 1) *
      ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
        (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) :
    (∑ C ∈ F, s.q ^ C.splitDigitRank * oneNinthDescriptorFiberBound s C) ≤
      ((k ^ (s.D + 1) *
        ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
          (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ s.D * s.q ^ s.D)) := by
  calc
    _ ≤ ∑ C ∈ F,
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ s.D * s.q ^ s.D)) :=
      Finset.sum_le_sum (fun C hC =>
        oneNinth_split_rank_weighted_descriptor_fiber_bound s h32D C)
    _ = F.card *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ s.D * s.q ^ s.D)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hF

theorem oneNinth_rank_weighted_descriptor_family_sum_bound {k : ℕ}
    (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D))
    (hF : F.card ≤ (k ^ (s.D + 1) *
      ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
        (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) :
    (∑ C ∈ F, s.q ^ C.digitRank * oneNinthDescriptorFiberBound s C) ≤
      ((k ^ (s.D + 1) *
        ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
          (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ s.D * s.q ^ s.D)) := by
  calc
    _ ≤ ∑ C ∈ F,
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ s.D * s.q ^ s.D)) :=
      Finset.sum_le_sum (fun C hC => oneNinth_rank_weighted_descriptor_fiber_bound
        s h32D C)
    _ = F.card *
        ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
          (9 ^ s.D * s.q ^ s.D)) := by simp
    _ ≤ _ := by
      exact Nat.mul_le_mul_right _ hF

/-- For one fixed starting point, every direction with a literal repeated
perturbation key lies in one of the finitely many realized descriptor fibers.
Each fiber is also bounded by the descriptor's rank-adaptive count, so the
final finite sum is now a usable global collision-count interface. -/
theorem OneNinthPrimeScale.repeated_key_directions_le_descriptor_fibers
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k) (a : CyclicGroup s.q s.D) :
    ∃ F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D),
      F.card ≤ (k ^ (s.D + 1) *
        ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
          (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k) ∧
      ∃ fibers : CollisionCarryDescriptor s.mesh.Label k s.D →
          Finset (CyclicGroup s.q s.D),
        (∀ d : CyclicGroup s.q s.D,
          (∃ i j : Fin k, i.val < j.val ∧
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (i.val : CyclicGroup s.q s.D) * d) =
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (j.val : CyclicGroup s.q s.D) * d)) →
          ∃ C ∈ F, d ∈ fibers C) ∧
        (∀ C, ∀ d ∈ fibers C,
          (∃ i j : Fin k, i.val < j.val ∧
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (i.val : CyclicGroup s.q s.D) * d) =
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (j.val : CyclicGroup s.q s.D) * d)) ∧
          C.Realizes s.mesh
            (dilation := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) a d) ∧
        (∀ C ∈ F, (fibers C).card ≤ oneNinthDescriptorFiberBound s C) ∧
        ∃ R : Finset (CyclicGroup s.q s.D),
          (∀ d ∈ R,
            ∃ i j : Fin k, i.val < j.val ∧
              perturbationKey s.mesh s.q s.D
                (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
                (a + (i.val : CyclicGroup s.q s.D) * d) =
              perturbationKey s.mesh s.q s.D
                (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
                (a + (j.val : CyclicGroup s.q s.D) * d)) ∧
          (∀ d, (∃ i j : Fin k, i.val < j.val ∧
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (i.val : CyclicGroup s.q s.D) * d) =
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (j.val : CyclicGroup s.q s.D) * d)) → d ∈ R) ∧
          R.card ≤ ∑ C ∈ F, oneNinthDescriptorFiberBound s C := by
  classical
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmesh : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hmeshSmall : 4 * (k : ℝ) * s.mesh.H < 1 := by
    rw [hmesh]
    have hk4 : (4 : ℝ) < k := by
      have hDpos : 0 < s.D := by
        rw [s.hD]
        exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkR _)
      have hnat : 32 < k := by omega
      exact_mod_cast (by omega : 4 < k)
    calc
      4 * (k : ℝ) * (1 / (k : ℝ) ^ 2) = 4 / k := by field_simp
      _ < 1 := (div_lt_one hkR).2 hk4
  have hk32 : 32 < k := by
    have hDpos : 0 < s.D := by
      rw [s.hD]
      exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hkR _)
    omega
  have hq : 32 ≤ s.q := by
    rw [s.q_eq_pow]
    calc
      32 ≤ s.P := by have := s.prime_lower; omega
      _ ≤ s.P ^ s.e := Nat.le_self_pow (Nat.ne_of_gt s.exponent_pos) s.P
  have hpow : (s.q : ℝ) ^ s.D ≤ (s.q : ℝ) ^ (s.D + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ s.q by omega)) (Nat.le_succ _)
  have halpha : s.mesh.alpha ≤ 1 / (s.q : ℝ) ^ s.D := by
    have hrecip := one_div_le_one_div_of_le
      (by positivity : (0 : ℝ) < (s.q : ℝ) ^ s.D) hpow
    simpa [OneNinthPrimeScale.mesh] using hrecip
  obtain ⟨F, hcover, hFcard⟩ := exists_collisionCarryDescriptor_family s.mesh
    (q := s.q) (D := s.D)
    (dilation := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
    (k := k) (by exact_mod_cast (show 0 < s.q by omega)) hmeshSmall halpha
  let repeated (d : CyclicGroup s.q s.D) :=
    ∃ i j : Fin k, i.val < j.val ∧
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
        (a + (i.val : CyclicGroup s.q s.D) * d) =
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
        (a + (j.val : CyclicGroup s.q s.D) * d)
  let fibers (C : CollisionCarryDescriptor s.mesh.Label k s.D) :=
    Finset.univ.filter fun d => repeated d ∧ C.Realizes s.mesh
      (dilation := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) a d
  have hfiber : ∀ C ∈ F, (fibers C).card ≤ oneNinthDescriptorFiberBound s C := by
    intro C hCF
    by_cases hne : (fibers C).Nonempty
    · obtain ⟨d₀, hd₀⟩ := hne
      have H₀ : C.Realizes s.mesh
          (dilation := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) a d₀ :=
        (Finset.mem_filter.mp hd₀).2.2
      have hleft : C.left.Nonempty := H₀.2.2.2.2.2.2.1
      obtain ⟨i₀, hi₀, hanchor⟩ := C.exists_classStart_eq_anchor hleft
      have Hall : ∀ d ∈ fibers C, C.Realizes s.mesh
          (dilation := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) a d := by
        intro d hd
        exact (Finset.mem_filter.mp hd).2.2
      have hcount := s.card_steps_of_realized_descriptor_vertices h32D hscale
        C a d₀ H₀ (fibers C) Hall hleft i₀ hi₀ hanchor
      simpa [oneNinthDescriptorFiberBound, CollisionCarryDescriptor.digitRank] using hcount
    · have hempty : fibers C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty, oneNinthDescriptorFiberBound]
  refine ⟨F, hFcard, fibers, ?_, ?_, hfiber, ?_⟩
  · intro d hd
    obtain ⟨C, hCF, hreal⟩ := hcover a d hd
    exact ⟨C, hCF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hreal⟩⟩
  · intro C d hd
    exact (Finset.mem_filter.mp hd).2
  · let R := Finset.univ.filter repeated
    refine ⟨R, ?_, ?_, ?_⟩
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
    · calc
        R.card ≤ (F.biUnion fibers).card := Finset.card_le_card (by
          intro d hd
          obtain ⟨C, hCF, hreal⟩ := hcover a d (Finset.mem_filter.mp hd).2
          exact Finset.mem_biUnion.mpr ⟨C, hCF,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2, hreal⟩⟩)
        _ ≤ ∑ C ∈ F, (fibers C).card := Finset.card_biUnion_le
        _ ≤ ∑ C ∈ F, oneNinthDescriptorFiberBound s C :=
          Finset.sum_le_sum (fun C hC => hfiber C hC)

/-- Every repeated-key direction in the finite descriptor cover has exactly
the descriptor's gap as the first-coordinate collision gcd used by the rich
flip residue classes. This makes the low-entropy descriptor rank and the
split's collision modulus refer to the same realization. -/
theorem OneNinthPrimeScale.repeated_key_fiber_collision_gap_identity
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k) (a : CyclicGroup s.q s.D) :
    ∃ F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D),
      F.card ≤ (k ^ (s.D + 1) *
        ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
          (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k) ∧
      ∃ fibers : CollisionCarryDescriptor s.mesh.Label k s.D →
          Finset (CyclicGroup s.q s.D),
        (∀ d, (∃ i j : Fin k, i.val < j.val ∧
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (i.val : CyclicGroup s.q s.D) * d) =
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (j.val : CyclicGroup s.q s.D) * d)) →
          ∃ C ∈ F, d ∈ fibers C) ∧
        ∀ C d, d ∈ fibers C → C.gap.val =
          (Finset.univ : Finset (Fin k × Fin k)).gcd (fun q =>
            if q.1.val ≤ q.2.val ∧
                (perturbationKey s.mesh s.q s.D
                  (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
                  (a + (q.1.val : CyclicGroup s.q s.D) * d)).1 =
                (perturbationKey s.mesh s.q s.D
                  (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
                  (a + (q.2.val : CyclicGroup s.q s.D) * d)).1
            then q.2.val - q.1.val else 0) ∧
          ∀ i j : Fin k, perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (i.val : CyclicGroup s.q s.D) * d) =
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (j.val : CyclicGroup s.q s.D) * d) →
            i.val % C.gap.val = j.val % C.gap.val := by
  classical
  obtain ⟨F, hF, fibers, hcover, hrealizes, _hfiber, _hrest⟩ :=
    s.repeated_key_directions_le_descriptor_fibers h32D hscale a
  refine ⟨F, hF, fibers, hcover, ?_⟩
  intro C d hd
  have H := (hrealizes C d hd).2
  have hboxes : ∀ i, C.boxes i = secondBox s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
      (a + (i.val : CyclicGroup s.q s.D) * d) := H.2.2.1
  let key : Fin k → (Fin s.D → s.mesh.Label) × ℤ := fun i =>
    perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
      (a + (i.val : CyclicGroup s.q s.D) * d)
  have hbox : ∀ i, (key i).1 = C.boxes i := by
    intro i
    simp [key, perturbationKey, yGeometricKey, geometricKey, hboxes]
  have hgap := C.gap_eq_first_coordinate_collision_gcd s.mesh key hbox a d H
  have hres := C.same_key_same_gap_residue s.mesh key hbox a d H
  constructor
  · simpa [key] using hgap
  · intro i j heq
    apply hres i j
    simpa [key] using heq

/-- Stratify the actual repeated-key directions for one start by the
split rank of a realizing collision descriptor. Each stratum inherits the
rank-adaptive fiber exponent used by the rich flip argument. -/
theorem OneNinthPrimeScale.repeated_key_directions_rank_stratified
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k) (a : CyclicGroup s.q s.D) :
    ∃ rankedFibers : Fin (s.D + 1) → Finset (CyclicGroup s.q s.D),
      (∀ d : CyclicGroup s.q s.D,
        (∃ i j : Fin k, i.val < j.val ∧
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (i.val : CyclicGroup s.q s.D) * d) =
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (j.val : CyclicGroup s.q s.D) * d)) →
        ∃ r, d ∈ rankedFibers r) ∧
      (∀ r : Fin (s.D + 1),
        (rankedFibers r).card ≤
          ((k ^ (s.D + 1) *
            ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
              (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
            ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
              (9 ^ r.val * (3 * s.q) ^ (s.D - r.val)))) ∧
      (∀ d : CyclicGroup s.q s.D,
        (∃ i j : Fin k, i.val < j.val ∧
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (i.val : CyclicGroup s.q s.D) * d) =
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (j.val : CyclicGroup s.q s.D) * d)) →
        ∃ r, d ∈ rankedFibers r ∧
          ∃ C : CollisionCarryDescriptor s.mesh.Label k s.D,
          C.splitDigitRank = r.val ∧
          C.Realizes s.mesh
            (dilation := OAI.QuantitativeVanDerWaerden.dilation
              (fixedScale k) k) a d) ∧
      ∀ (r : Fin (s.D + 1)) (d : CyclicGroup s.q s.D),
        d ∈ rankedFibers r →
        ∃ C : CollisionCarryDescriptor s.mesh.Label k s.D,
          C.splitDigitRank = r.val ∧
          C.Realizes s.mesh
            (dilation := OAI.QuantitativeVanDerWaerden.dilation
              (fixedScale k) k) a d := by
  classical
  obtain ⟨F, hF, fibers, hcover, hrealizes, hfiber, _⟩ :=
    s.repeated_key_directions_le_descriptor_fibers h32D hscale a
  let rankedFibers : Fin (s.D + 1) → Finset (CyclicGroup s.q s.D) :=
    fun r => (F.filter fun C => C.splitDigitRank = r.val).biUnion fibers
  refine ⟨rankedFibers, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨C, hCF, hdfiber⟩ := hcover d hd
    have hrank : C.splitDigitRank ≤ s.D := by
      have hsplit : C.splitDigitRank ≤ C.digitRank := by
        simpa [CollisionCarryDescriptor.splitDigitRank,
          CollisionCarryDescriptor.digitRank] using
          digitRank_le_actualDigitCarrySpace_finrank
            (Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
              fun v => (C.delta i.val v : ℚ)))
      have hactual : C.digitRank ≤ s.D := by
        simpa only [CollisionCarryDescriptor.digitRank] using
          (actualDigitCarrySpace_finrank_bounds
            (Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
              fun v => (C.delta i.val v : ℚ)))).2.2
      exact hsplit.trans hactual
    let r : Fin (s.D + 1) := ⟨C.splitDigitRank, Nat.lt_succ_of_le hrank⟩
    refine ⟨r, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨C, Finset.mem_filter.mpr ⟨hCF, ?_⟩, hdfiber⟩
    rfl
  · intro r
    let F_r := F.filter fun C => C.splitDigitRank = r.val
    have hF_r : F_r.card ≤
        (k ^ (s.D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k) :=
      (Finset.card_filter_le _ _).trans hF
    have hRank_r : ∀ C ∈ F_r, C.splitDigitRank = r.val := by
      intro C hC
      exact (Finset.mem_filter.mp hC).2
    have hfiber_r : ∀ C ∈ F_r,
        (fibers C).card ≤
          (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
            (9 ^ C.splitDigitRank * (3 * s.q) ^ (s.D - C.splitDigitRank)) := by
      intro C hC
      exact (hfiber C (Finset.mem_filter.mp hC).1).trans
        (oneNinthDescriptorFiberBound_le_split_rank_scale s h32D C)
    simpa [rankedFibers, F_r] using
      oneNinth_split_rank_homogeneous_descriptor_union_bound
        s r.val F_r hRank_r hF_r fibers hfiber_r
  · constructor
    · intro d hd
      obtain ⟨C, hCF, hdfiber⟩ := hcover d hd
      have hsplit : C.splitDigitRank ≤ C.digitRank := by
        simpa [CollisionCarryDescriptor.splitDigitRank,
          CollisionCarryDescriptor.digitRank] using
          digitRank_le_actualDigitCarrySpace_finrank
            (Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
              fun v => (C.delta i.val v : ℚ)))
      have hactual : C.digitRank ≤ s.D := by
        simpa only [CollisionCarryDescriptor.digitRank] using
          (actualDigitCarrySpace_finrank_bounds
            (Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
              fun v => (C.delta i.val v : ℚ)))).2.2
      have hrank : C.splitDigitRank ≤ s.D := hsplit.trans hactual
      let r : Fin (s.D + 1) := ⟨C.splitDigitRank, Nat.lt_succ_of_le hrank⟩
      have hmem : d ∈ rankedFibers r := by
        apply Finset.mem_biUnion.mpr
        refine ⟨C, Finset.mem_filter.mpr ⟨hCF, ?_⟩, hdfiber⟩
        rfl
      refine ⟨r, hmem, C, rfl, (hrealizes C d hdfiber).2⟩
    · intro r d hd
      obtain ⟨C, hCr, hdf⟩ := Finset.mem_biUnion.mp hd
      have hrank : C.splitDigitRank = r.val := (Finset.mem_filter.mp hCr).2
      exact ⟨C, hrank, (hrealizes C d hdf).2⟩

/-- Keep the realizing descriptor attached to each repeated-key direction,
including its exact split-rank index. This witness form is needed to feed the
rank-stratified counting theorem into the descriptor-dependent rich-flip
probability estimate. -/
theorem OneNinthPrimeScale.repeated_key_direction_descriptor_rank_witness
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k) (a : CyclicGroup s.q s.D) :
    ∃ F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D),
      F.card ≤ (k ^ (s.D + 1) *
        ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
          (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k) ∧
      ∃ fibers : CollisionCarryDescriptor s.mesh.Label k s.D →
          Finset (CyclicGroup s.q s.D),
        ∀ d : CyclicGroup s.q s.D,
          (∃ i j : Fin k, i.val < j.val ∧
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (i.val : CyclicGroup s.q s.D) * d) =
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (j.val : CyclicGroup s.q s.D) * d)) →
          ∃ C ∈ F, d ∈ fibers C ∧
            ∃ r : Fin (s.D + 1), r.val = C.splitDigitRank ∧
              C.Realizes s.mesh
                (dilation := OAI.QuantitativeVanDerWaerden.dilation
                  (fixedScale k) k) a d := by
  obtain ⟨F, hF, fibers, hcover, hrealizes, _, _, _⟩ :=
    s.repeated_key_directions_le_descriptor_fibers h32D hscale a
  refine ⟨F, hF, fibers, ?_⟩
  intro d hd
  obtain ⟨C, hCF, hdf⟩ := hcover d hd
  have H : C.Realizes s.mesh
      (dilation := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) a d :=
    (hrealizes C d hdf).2
  have hsplit : C.splitDigitRank ≤ C.digitRank := by
    simpa [CollisionCarryDescriptor.splitDigitRank,
      CollisionCarryDescriptor.digitRank] using
      digitRank_le_actualDigitCarrySpace_finrank
        (Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
          fun v => (C.delta i.val v : ℚ)))
  have hactual : C.digitRank ≤ s.D := by
    simpa only [CollisionCarryDescriptor.digitRank] using
      (actualDigitCarrySpace_finrank_bounds
        (Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} =>
          fun v => (C.delta i.val v : ℚ)))).2.2
  have hrank : C.splitDigitRank ≤ s.D := hsplit.trans hactual
  refine ⟨C, hCF, hdf, ⟨⟨C.splitDigitRank, Nat.lt_succ_of_le hrank⟩, rfl, H⟩⟩

/-- The ambient cyclic group has the prime-power cardinality used in the
rank-stratified count. -/
theorem oneNinth_cyclicGroup_card {q D : ℕ} [NeZero (q ^ D)] :
    Fintype.card (CyclicGroup q D) = q ^ D := by
  simp [CyclicGroup]

/-- The group-volume factor and the rank-adaptive fiber factor have the
expected `q^(2D-rho)` scale, up to the harmless `9^D` constant. -/
theorem oneNinth_rank_scale_le {q D rho : ℕ} (hr : rho ≤ D) :
    q ^ D * (9 ^ rho * (3 * q) ^ (D - rho)) ≤
      9 ^ D * q ^ (2 * D - rho) := by
  have hpow : 3 ^ (D - rho) ≤ 9 ^ (D - rho) :=
    Nat.pow_le_pow_left (by decide : 3 ≤ 9) _
  have hfactor : 9 ^ rho * 3 ^ (D - rho) ≤ 9 ^ D := by
    calc
      9 ^ rho * 3 ^ (D - rho) ≤ 9 ^ rho * 9 ^ (D - rho) :=
        Nat.mul_le_mul_left _ hpow
      _ = 9 ^ D := by rw [← Nat.pow_add, Nat.add_sub_of_le hr]
  calc
    q ^ D * (9 ^ rho * (3 * q) ^ (D - rho)) =
        q ^ D * ((9 ^ rho * 3 ^ (D - rho)) * q ^ (D - rho)) := by
          rw [Nat.mul_pow]
          ring
    _ ≤ q ^ D * (9 ^ D * q ^ (D - rho)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfactor)
    _ = 9 ^ D * (q ^ D * q ^ (D - rho)) := by ac_rfl
    _ = 9 ^ D * q ^ (2 * D - rho) := by
      rw [← Nat.pow_add]
      congr 2
      omega

/-- The repeated-key progression pairs over the whole cyclic group admit a
rank stratification with the retained `q^(D-rho)` fiber exponent. -/
theorem all_repeated_key_progressions_rank_stratified
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k) :
    ∃ rankedPairs : Fin (s.D + 1) → Finset
        (CyclicGroup s.q s.D × CyclicGroup s.q s.D),
      (∀ a d : CyclicGroup s.q s.D,
        (∃ i j : Fin k, i.val < j.val ∧
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (i.val : CyclicGroup s.q s.D) * d) =
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (j.val : CyclicGroup s.q s.D) * d)) →
        ∃ r, (a, d) ∈ rankedPairs r) ∧
      (∀ r : Fin (s.D + 1),
        (rankedPairs r).card ≤
          Fintype.card (CyclicGroup s.q s.D) *
          ((k ^ (s.D + 1) *
            ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
              (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
            ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
              (9 ^ r.val * (3 * s.q) ^ (s.D - r.val)))) ∧
      (∀ a d : CyclicGroup s.q s.D,
        (∃ i j : Fin k, i.val < j.val ∧
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (i.val : CyclicGroup s.q s.D) * d) =
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (j.val : CyclicGroup s.q s.D) * d)) →
        ∃ r, (a, d) ∈ rankedPairs r ∧
          ∃ C : CollisionCarryDescriptor s.mesh.Label k s.D,
            C.splitDigitRank = r.val ∧
            C.Realizes s.mesh
              (dilation := OAI.QuantitativeVanDerWaerden.dilation
                (fixedScale k) k) a d) ∧
      ∀ (r : Fin (s.D + 1)) (ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D),
        ad ∈ rankedPairs r →
        ∃ C : CollisionCarryDescriptor s.mesh.Label k s.D,
          C.splitDigitRank = r.val ∧
          C.Realizes s.mesh
            (dilation := OAI.QuantitativeVanDerWaerden.dilation
              (fixedScale k) k) ad.1 ad.2 := by
  classical
  let strataAt : CyclicGroup s.q s.D →
      Fin (s.D + 1) → Finset (CyclicGroup s.q s.D) := fun a =>
    Classical.choose (s.repeated_key_directions_rank_stratified h32D hscale a)
  have hlocal a :=
    Classical.choose_spec (s.repeated_key_directions_rank_stratified h32D hscale a)
  let rankedPairs : Fin (s.D + 1) →
      Finset (CyclicGroup s.q s.D × CyclicGroup s.q s.D) := fun r =>
    Finset.univ.biUnion fun a => (strataAt a r).image fun d => (a, d)
  refine ⟨rankedPairs, ?_, ?_, ?_, ?_⟩
  · intro a d hd
    obtain ⟨r, hrd⟩ := (hlocal a).1 d hd
    refine ⟨r, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨d, hrd, rfl⟩
  · intro r
    calc
      (rankedPairs r).card ≤
          ∑ a : CyclicGroup s.q s.D, ((strataAt a r).image fun d => (a, d)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ a : CyclicGroup s.q s.D, (strataAt a r).card :=
        Finset.sum_le_sum fun a _ => Finset.card_image_le
      _ ≤ ∑ _a : CyclicGroup s.q s.D,
          ((k ^ (s.D + 1) *
            ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
              (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
            ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
              (9 ^ r.val * (3 * s.q) ^ (s.D - r.val))) :=
        Finset.sum_le_sum fun a _ => (hlocal a).2.1 r
      _ = _ := by simp [Nat.mul_assoc]
  · intro a d hd
    obtain ⟨r, hrd, C, hrank, hreal⟩ := (hlocal a).2.2.1 d hd
    have hpair : (a, d) ∈ rankedPairs r := by
      apply Finset.mem_biUnion.mpr
      refine ⟨a, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨d, hrd, rfl⟩
    exact ⟨r, hpair, C, hrank, hreal⟩
  · intro r ad had
    obtain ⟨a, ha, hadImage⟩ := Finset.mem_biUnion.mp had
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hadImage
    obtain ⟨C, hrank, hreal⟩ := (hlocal a).2.2.2 r d hd
    exact ⟨C, hrank, hreal⟩

/-- The same repeated-key rank strata, expressed directly at the
`q^(2D-rho)` scale that can be compared with rich-event probabilities. -/
theorem all_repeated_key_progressions_rank_stratified_q_power
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k) :
    ∃ rankedPairs : Fin (s.D + 1) → Finset
        (CyclicGroup s.q s.D × CyclicGroup s.q s.D),
      (∀ a d : CyclicGroup s.q s.D,
        (∃ i j : Fin k, i.val < j.val ∧
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (i.val : CyclicGroup s.q s.D) * d) =
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (j.val : CyclicGroup s.q s.D) * d)) →
        ∃ r, (a, d) ∈ rankedPairs r) ∧
      ∀ r : Fin (s.D + 1),
        (rankedPairs r).card ≤
          ((k ^ (s.D + 1) *
            ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
              (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
            ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
              (9 ^ s.D * s.q ^ (2 * s.D - r.val))) := by
  obtain ⟨rankedPairs, hcover, hbound⟩ :=
    all_repeated_key_progressions_rank_stratified s h32D hscale
  refine ⟨rankedPairs, hcover, ?_⟩
  intro r
  let hNz : NeZero (s.q ^ s.D) :=
    ⟨by rw [s.q_eq_pow]; exact s.qD_nonzero⟩
  have hcard : Fintype.card (CyclicGroup s.q s.D) = s.q ^ s.D :=
    @oneNinth_cyclicGroup_card cfg s.q s.D hNz
  have hrank : r.val ≤ s.D := by omega
  calc
    (rankedPairs r).card ≤
        Fintype.card (CyclicGroup s.q s.D) *
          ((k ^ (s.D + 1) *
            ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
              (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
            ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
              (9 ^ r.val * (3 * s.q) ^ (s.D - r.val))) := hbound.1 r
    _ = (k ^ (s.D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k) *
          ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
            (s.q ^ s.D * (9 ^ r.val * (3 * s.q) ^ (s.D - r.val)))) := by
          rw [hcard]
          ac_rfl
    _ ≤ (k ^ (s.D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k) *
          ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
            (9 ^ s.D * s.q ^ (2 * s.D - r.val))) := by
          set A := (k ^ (s.D + 1) *
            ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
              (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)
          set B := (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2
          calc
            _ = A * (B * (s.q ^ s.D *
                (9 ^ r.val * (3 * s.q) ^ (s.D - r.val)))) := by ac_rfl
            _ ≤ A * (B * (9 ^ s.D * s.q ^ (2 * s.D - r.val))) :=
              Nat.mul_le_mul_left A
                (Nat.mul_le_mul_left B
                  (oneNinth_rank_scale_le (q := s.q) hrank))
            _ = _ := by ac_rfl
    _ = _ := by ring_nf

/-- Summing the rank-stratified bounds gives an explicit count for all
repeated-key progression pairs, with the rank entropy visible in the sum. -/
theorem all_repeated_key_progressions_total_rank_bound
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k) :
    (Finset.univ.filter fun ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D =>
      ∃ i j : Fin k, i.val < j.val ∧
        perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
          (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2) =
        perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)).card ≤
      (∑ r : Fin (s.D + 1),
        ((k ^ (s.D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k) *
          ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
            (9 ^ s.D * s.q ^ (2 * s.D - r.val))))) := by
  classical
  obtain ⟨rankedPairs, hcover, hbound⟩ :=
    all_repeated_key_progressions_rank_stratified_q_power s h32D hscale
  let repeatedPairs := Finset.univ.filter fun ad :
      CyclicGroup s.q s.D × CyclicGroup s.q s.D =>
    ∃ i j : Fin k, i.val < j.val ∧
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
        (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2) =
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
        (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)
  have hsubset : repeatedPairs ⊆ Finset.univ.biUnion rankedPairs := by
    intro ad had
    obtain ⟨_, hrepeat⟩ := Finset.mem_filter.mp had
    obtain ⟨r, hr⟩ := hcover ad.1 ad.2 hrepeat
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩
  calc
    _ = repeatedPairs.card := by rfl
    _ ≤ (Finset.univ.biUnion rankedPairs).card := Finset.card_le_card hsubset
    _ ≤ ∑ r : Fin (s.D + 1), (rankedPairs r).card := Finset.card_biUnion_le
    _ ≤ ∑ r : Fin (s.D + 1),
        ((k ^ (s.D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k) *
          ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
            (9 ^ s.D * s.q ^ (2 * s.D - r.val)))) :=
      Finset.sum_le_sum fun r _ => hbound r

/-- Aggregate the repeated-key direction count over all starting points. This
is the full finite-group count interface needed before comparing descriptor
entropy to the event probabilities. -/
theorem all_repeated_key_progressions_le_rank_sum
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k) :
    ∃ descriptors : CyclicGroup s.q s.D →
        Finset (CollisionCarryDescriptor s.mesh.Label k s.D),
      ∃ repeatedSteps : CyclicGroup s.q s.D → Finset (CyclicGroup s.q s.D),
        (∀ a, (descriptors a).card ≤ (k ^ (s.D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) ∧
        (∀ a d, d ∈ repeatedSteps a ↔
          ∃ i j : Fin k, i.val < j.val ∧
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (i.val : CyclicGroup s.q s.D) * d) =
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (j.val : CyclicGroup s.q s.D) * d)) ∧
        (∑ a : CyclicGroup s.q s.D, (repeatedSteps a).card ≤
          ∑ a : CyclicGroup s.q s.D,
            ∑ C ∈ descriptors a, oneNinthDescriptorFiberBound s C) := by
  classical
  choose descriptors hdescCard fibers hcover hfiber hfiberCard repeatedSteps
    hRepeated hRepeatedCover hRepeatedCard using
    (fun a : CyclicGroup s.q s.D =>
      s.repeated_key_directions_le_descriptor_fibers h32D hscale a)
  refine ⟨descriptors, repeatedSteps, ?_, ?_, ?_⟩
  · exact hdescCard
  · intro a d
    exact ⟨hRepeated a d, hRepeatedCover a d⟩
  · exact Finset.sum_le_sum (fun a ha => hRepeatedCard a)

theorem all_repeated_key_progressions_weighted_fiber_sum_bound
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k) :
    ∃ descriptors : CyclicGroup s.q s.D →
        Finset (CollisionCarryDescriptor s.mesh.Label k s.D),
      ∃ repeatedSteps : CyclicGroup s.q s.D → Finset (CyclicGroup s.q s.D),
        (∀ a, (descriptors a).card ≤ (k ^ (s.D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) ∧
        (∀ a d, d ∈ repeatedSteps a ↔
          ∃ i j : Fin k, i.val < j.val ∧
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (i.val : CyclicGroup s.q s.D) * d) =
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (a + (j.val : CyclicGroup s.q s.D) * d)) ∧
        let cap := (k ^ (s.D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)
        let localBound :=
          (2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
            (9 ^ s.D * s.q ^ s.D)
        (∑ a : CyclicGroup s.q s.D,
          ∑ C ∈ descriptors a,
            s.q ^ C.splitDigitRank * oneNinthDescriptorFiberBound s C) ≤
          Fintype.card (CyclicGroup s.q s.D) * (cap * localBound) := by
  classical
  obtain ⟨descriptors, repeatedSteps, hcard, hrepeated, _⟩ :=
    all_repeated_key_progressions_le_rank_sum s h32D hscale
  refine ⟨descriptors, repeatedSteps, hcard, hrepeated, ?_⟩
  dsimp only
  calc
    _ ≤ ∑ _a : CyclicGroup s.q s.D,
        ((k ^ (s.D + 1) *
          ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
            (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k) *
          ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
            (9 ^ s.D * s.q ^ s.D))) :=
      Finset.sum_le_sum fun a _ =>
        oneNinth_split_rank_weighted_descriptor_family_sum_bound s h32D
          (descriptors a) (hcard a)
    _ = _ := by simp

/-- The actual repeated-key progression family admits a rank-wise union
probability estimate. It combines the geometric rank stratification with
rank-dependent event probabilities; the bound is stated with the same
explicit bucket sizes used by `all_repeated_key_progressions_rank_stratified`.
This is the aggregation interface needed when the rich-event split supplies
a different tail estimate in each carry-rank stratum. -/
theorem all_repeated_key_progressions_rank_probability_bound
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k)
    {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (events : (CyclicGroup s.q s.D × CyclicGroup s.q s.D) → Finset Ω)
    (eventBound : Fin (s.D + 1) → ℝ)
    (hevent : ∀ r ad, ad ∈ (Classical.choose
        (all_repeated_key_progressions_rank_stratified s h32D hscale)) r →
      FiniteProbability.prob w (events ad) ≤ eventBound r) :
    ∃ rankedPairs : Fin (s.D + 1) → Finset
        (CyclicGroup s.q s.D × CyclicGroup s.q s.D),
      (∀ a d : CyclicGroup s.q s.D,
        (∃ i j : Fin k, i.val < j.val ∧
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (i.val : CyclicGroup s.q s.D) * d) =
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (j.val : CyclicGroup s.q s.D) * d)) →
        ∃ r, (a, d) ∈ rankedPairs r) ∧
      (∀ r : Fin (s.D + 1),
        (rankedPairs r).card ≤
          Fintype.card (CyclicGroup s.q s.D) *
          ((k ^ (s.D + 1) *
            ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
              (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
            ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
              (9 ^ r.val * (3 * s.q) ^ (s.D - r.val)))) ∧
      FiniteProbability.prob w
        ((Finset.univ.filter fun ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D =>
          ∃ i j : Fin k, i.val < j.val ∧
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2) =
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)).biUnion events) ≤
        ∑ r : Fin (s.D + 1),
          ((rankedPairs r).card : ℝ) * eventBound r := by
  classical
  let rankedPairs := Classical.choose
    (all_repeated_key_progressions_rank_stratified s h32D hscale)
  have hstrata := Classical.choose_spec
    (all_repeated_key_progressions_rank_stratified s h32D hscale)
  refine ⟨rankedPairs, hstrata.1, hstrata.2.1, ?_⟩
  let repeatedPairs := Finset.univ.filter fun ad :
      CyclicGroup s.q s.D × CyclicGroup s.q s.D =>
    ∃ i j : Fin k, i.val < j.val ∧
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
        (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2) =
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
        (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)
  have hsubset : repeatedPairs.biUnion events ⊆
      Finset.univ.biUnion (fun r : Fin (s.D + 1) =>
        (rankedPairs r).biUnion events) := by
    intro ω hω
    obtain ⟨ad, had, hωad⟩ := Finset.mem_biUnion.mp hω
    obtain ⟨r, hr⟩ := hstrata.1 ad.1 ad.2 (Finset.mem_filter.mp had).2
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨ad, hr, hωad⟩⟩
  calc
    _ ≤ FiniteProbability.prob w
        (Finset.univ.biUnion (fun r : Fin (s.D + 1) =>
          (rankedPairs r).biUnion events)) := FiniteProbability.prob_mono hw hsubset
    _ ≤ ∑ r : Fin (s.D + 1),
          FiniteProbability.prob w ((rankedPairs r).biUnion events) :=
      FiniteProbability.prob_biUnion_le hw Finset.univ _
    _ ≤ ∑ r : Fin (s.D + 1),
          ∑ ad ∈ rankedPairs r, FiniteProbability.prob w (events ad) :=
      Finset.sum_le_sum fun r _ => FiniteProbability.prob_biUnion_le hw
        (rankedPairs r) events
    _ ≤ ∑ r : Fin (s.D + 1),
          ∑ _ad ∈ rankedPairs r, eventBound r := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro ad had
      have had' : ad ∈ (Classical.choose
          (all_repeated_key_progressions_rank_stratified s h32D hscale)) r := by
        change ad ∈ rankedPairs r at had
        exact had
      exact hevent r ad had'
    _ = ∑ r : Fin (s.D + 1),
          ((rankedPairs r).card : ℝ) * eventBound r := by
      congr 1
      funext r
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Descriptor-aware form of the repeated-key union estimate. The rank
stratification retains a realizing carry descriptor for every pair in every
bucket, so event bounds may be proved from the descriptor rank and geometry
rather than supplied as an unrelated pairwise hypothesis. -/
theorem all_repeated_key_progressions_rank_probability_bound_of_descriptor
    {k : ℕ} (s : OneNinthPrimeScale k) (h32D : 32 * s.D < k)
    (hscale : fixedScale k < k)
    {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (events : (CyclicGroup s.q s.D × CyclicGroup s.q s.D) → Finset Ω)
    (eventBound : Fin (s.D + 1) → ℝ)
    (hevent : ∀ (r : Fin (s.D + 1))
      (ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D),
      ad ∈ (Classical.choose
        (all_repeated_key_progressions_rank_stratified s h32D hscale)) r →
      ∀ C : CollisionCarryDescriptor s.mesh.Label k s.D,
        C.splitDigitRank = r.val →
        C.Realizes s.mesh
          (dilation := OAI.QuantitativeVanDerWaerden.dilation
            (fixedScale k) k) ad.1 ad.2 →
        FiniteProbability.prob w (events ad) ≤ eventBound r) :
    ∃ rankedPairs : Fin (s.D + 1) → Finset
        (CyclicGroup s.q s.D × CyclicGroup s.q s.D),
      (∀ a d : CyclicGroup s.q s.D,
        (∃ i j : Fin k, i.val < j.val ∧
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (i.val : CyclicGroup s.q s.D) * d) =
          perturbationKey s.mesh s.q s.D
            (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
            (a + (j.val : CyclicGroup s.q s.D) * d)) →
        ∃ r, (a, d) ∈ rankedPairs r) ∧
      (∀ r : Fin (s.D + 1),
        (rankedPairs r).card ≤
          Fintype.card (CyclicGroup s.q s.D) *
          ((k ^ (s.D + 1) *
            ((16 * (3 * k ^ 2 * Fintype.card s.mesh.Label + 1) ^ 6) *
              (16 * (k * (2 * k) + 1) ^ 6)) ^ s.D) * (2 ^ k * 2 ^ k)) *
            ((2 * (s.q ^ 2 * s.D * (k + 1)) + 1) ^ 2 *
              (9 ^ r.val * (3 * s.q) ^ (s.D - r.val)))) ∧
      FiniteProbability.prob w
        ((Finset.univ.filter fun ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D =>
          ∃ i j : Fin k, i.val < j.val ∧
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2) =
            perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
              (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)).biUnion events) ≤
        ∑ r : Fin (s.D + 1),
          ((rankedPairs r).card : ℝ) * eventBound r := by
  have hstrata := Classical.choose_spec
    (all_repeated_key_progressions_rank_stratified s h32D hscale)
  apply all_repeated_key_progressions_rank_probability_bound
    s h32D hscale w hw events eventBound
  intro r ad had
  obtain ⟨C, hrank, hrealizes⟩ := hstrata.2.2.2 r ad had
  exact hevent r ad had C hrank hrealizes

end OAI.QuantitativeVanDerWaerden


