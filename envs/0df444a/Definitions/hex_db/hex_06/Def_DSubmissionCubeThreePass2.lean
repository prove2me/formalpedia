-- Prove2me | Definitions.hex_db.hex_06.Def_DSubmissionCubeThreePass2
-- name    : DSubmissionCubeThreePass2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:21:05.986077+00:00
-- url     : https://prove2.me/theorems/db06ebbe-6463-582a-9734-521b7fe958f5
-- title:
--   D module Submission.Cube.ThreePass
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_af.hex_9a.Def_DSubmissionCubeCubeZeta2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Three subset sums give the physical product

Source: `research/adaptive_dft/grouped_edge_rise.md`, section
"Three subset sums give the physical product".

Conventions (matching the note).  Rows are indexed by grades `S : Finset (Fin m)`; on
each symbol the grade order is (absent, present).

* The *descending* pass `pass Q (downSchedule m)` processes downward edges
  `X → X \ {j}` and adds `Q_j • row X` to row `X \ {j}`; by `pass_downSchedule` it is
  `Z`, `(Zx)_Y = ∑_{X ⊇ Y} Q_{X\Y} x_X`, whose single-symbol factor is
  `Z_j = [[I, Q_j], [0, I]]`.
* The *ascending* pass `pass Q (upSchedule m)` processes upward edges `Y → Y ∪ {i}`
  and adds `Q_i • row Y` to row `Y ∪ {i}`; it is the grade transpose `Zᵗ`
  (`Z_jᵗ = [[I, 0], [Q_j, I]]`), and with weights `-Q_j` it is `(Zᵗ)⁻¹`.
* The grade sign is `D`, `(Dx)_S = (-1)^{|S|} x_S`.

`threePass Q x` runs, in temporal order: ascending with `-Q_j`, descending with `Q_j`,
grade sign, ascending with `Q_j`, i.e. it applies `Zᵗ D Z (Zᵗ)⁻¹`.

Main theorem `threePass_apply`: for commuting involutions `Q_j` (here elements of a
commutative ring `A` acting on `M`), `threePass Q x T = Q_{[m]} • x_{Tᶜ}`.  The proof is
direct subset-sum algebra: `Zᵗ D Z y` at `T` equals `∑_{X ∩ T = ∅} Q_{T ∪ X} y_X`
(`sum_sign_down`), and the alternating interval sum collapses the first pass
(`sum_disjoint_up`).  `threePass_apply_of_commute` transfers the result to an arbitrary
ring with a pairwise commuting family of involutions (e.g. `Module.End ℂ V`).
-/

namespace Cube

open Finset
open scoped List

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Alternating sums over intervals -/

lemma sum_interval_neg_one_pow (Y Z : Finset (ι)) :
    (∑ X : Finset (ι), if Y ⊆ X ∧ X ⊆ Z then (-1 : ℤ) ^ (X \ Y).card else 0) =
      if Y = Z then 1 else 0 := by
  classical
  by_cases hYZ : Y ⊆ Z
  · rw [← Finset.sum_filter]
    have : (∑ X ∈ univ.filter (fun X => Y ⊆ X ∧ X ⊆ Z), (-1 : ℤ) ^ (X \ Y).card) =
        ∑ t ∈ (Z \ Y).powerset, (-1 : ℤ) ^ t.card := by
      refine Finset.sum_nbij' (fun X => X \ Y) (fun t => t ∪ Y) ?_ ?_ ?_ ?_ ?_
      · intro X hX
        simp only [mem_filter, mem_univ, true_and] at hX
        simp only [mem_powerset]
        exact sdiff_subset_sdiff hX.2 subset_rfl
      · intro t ht
        simp only [mem_powerset] at ht
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨subset_union_right, union_subset (ht.trans sdiff_subset) hYZ⟩
      · intro X hX
        simp only [mem_filter, mem_univ, true_and] at hX
        exact sdiff_union_of_subset hX.1
      · intro t ht
        simp only [mem_powerset] at ht
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact h
          · exact absurd h h'
        · intro h; exact ⟨Or.inl h, (mem_sdiff.1 (ht h)).2⟩
      · intro X _; rfl
    rw [this, Finset.sum_powerset_neg_one_pow_card]
    congr 1
    apply propext
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Subset.antisymm hYZ h, fun h => by rw [h]⟩
  · rw [if_neg (fun h : Y = Z => hYZ (by rw [h]))]
    refine Finset.sum_eq_zero fun X _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hYZ (h1.trans h2)

/-! ## The composite -/

section Def

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- The three subset sums and the grade sign, in temporal order:
ascending with `-Q_j`, descending with `Q_j`, grade sign `(-1)^{|S|}`, ascending with
`Q_j`. -/
def threePass (Q : Fin m → A) (x : Finset (Fin m) → M) : Finset (Fin m) → M :=
  let u := pass (fun j => -Q j) (upSchedule m) x
  let v := pass Q (downSchedule m) u
  let w : Finset (Fin m) → M := fun S => ((-1 : ℤ) ^ S.card) • v S
  pass Q (upSchedule m) w

end Def

/-! ## Products of commuting involutions -/

section CommRing

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- `Q_R = ∏_{j ∈ R} Q_j`. -/
def Qs (Q : ι → A) (R : Finset (ι)) : A := ∏ j ∈ R, Q j

lemma qprod_eq_Qs (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j)) (R : Finset (Fin m)) :
    qprod Q hQ R = Qs Q R :=
  Finset.noncommProd_eq_prod _ _

lemma Qs_union (Q : ι → A) {R R' : Finset (ι)} (h : Disjoint R R') :
    Qs Q (R ∪ R') = Qs Q R * Qs Q R' := by
  classical
  exact Finset.prod_union h

lemma Qs_mul_self (Q : ι → A) (hinv : ∀ j, Q j * Q j = 1) (R : Finset (ι)) :
    Qs Q R * Qs Q R = 1 := by
  unfold Qs
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => hinv j

/-- For commuting involutions, `Q_R Q_{R'} = Q_{R \ R'} Q_{R' \ R}`. -/
lemma Qs_mul_Qs (Q : ι → A) (hinv : ∀ j, Q j * Q j = 1) (R R' : Finset (ι)) :
    Qs Q R * Qs Q R' = Qs Q (R \ R') * Qs Q (R' \ R) := by
  classical
  have h1 : Qs Q R = Qs Q (R \ R') * Qs Q (R ∩ R') := by
    unfold Qs
    rw [← Finset.prod_sdiff (inter_subset_left : R ∩ R' ⊆ R), sdiff_inter_self_left]
  have h2 : Qs Q R' = Qs Q (R' \ R) * Qs Q (R ∩ R') := by
    unfold Qs
    rw [← Finset.prod_sdiff (inter_subset_right : R ∩ R' ⊆ R'), inter_comm,
      sdiff_inter_self_left]
  rw [h1, h2]
  have := Qs_mul_self Q hinv (R ∩ R')
  calc Qs Q (R \ R') * Qs Q (R ∩ R') * (Qs Q (R' \ R) * Qs Q (R ∩ R'))
      = Qs Q (R \ R') * Qs Q (R' \ R) * (Qs Q (R ∩ R') * Qs Q (R ∩ R')) := by ring
    _ = _ := by rw [this, mul_one]

lemma qprod_neg_eq (Q : Fin m → A) (R : Finset (Fin m)) :
    qprod (fun j => -Q j) (fun _ _ => Commute.all _ _) R = (-1) ^ R.card * Qs Q R := by
  rw [qprod_eq_Qs, Qs, Finset.prod_neg]; rfl

lemma neg_one_pow_smul_eq (n : ℕ) (a : A) (v : M) :
    ((-1 : A) ^ n * a) • v = ((-1 : ℤ) ^ n) • (a • v) := by
  rw [mul_smul, ← Int.cast_smul_eq_zsmul A]
  simp

/-! ## The four stages -/

/-- First stage: `(Zᵗ)⁻¹ x`, `u_X = ∑_{Y ⊆ X} (-1)^{|X \ Y|} Q_{X\Y} x_Y`. -/
lemma pass_up_neg (Q : Fin m → A) (x : Finset (Fin m) → M) (X : Finset (Fin m)) :
    pass (fun j => -Q j) (upSchedule m) x X =
      ∑ Y ∈ univ.filter (· ⊆ X), ((-1 : ℤ) ^ (X \ Y).card) • (Qs Q (X \ Y) • x Y) := by
  rw [pass_upSchedule _ (fun _ _ => Commute.all _ _)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [qprod_neg_eq, neg_one_pow_smul_eq]

/-- `Zᵗ D Z y` at `T` is `∑_{X ∩ T = ∅} Q_{T ∪ X} y_X`. -/
lemma sum_sign_down (Q : ι → A) (hinv : ∀ j, Q j * Q j = 1) (y : Finset (ι) → M)
    (T : Finset (ι)) :
    (∑ S ∈ univ.filter (· ⊆ T), Qs Q (T \ S) •
        (((-1 : ℤ) ^ S.card) • ∑ X ∈ univ.filter (S ⊆ ·), Qs Q (X \ S) • y X)) =
      ∑ X ∈ univ.filter (fun X => Disjoint T X), Qs Q (T ∪ X) • y X := by
  classical
  have step1 : ∀ S, (if S ⊆ T then Qs Q (T \ S) •
        (((-1 : ℤ) ^ S.card) • ∑ X ∈ univ.filter (S ⊆ ·), Qs Q (X \ S) • y X) else 0) =
      ∑ X, if S ⊆ (T ∩ X) then ((-1 : ℤ) ^ S.card) • ((Qs Q (T \ X) * Qs Q (X \ T)) • y X)
        else 0 := by
    intro S
    split_ifs with hST
    · rw [Finset.sum_filter, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hSX : S ⊆ X
      · have e1 : (T \ S) \ (X \ S) = T \ X := by
          ext x; simp only [mem_sdiff]; constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun h => h3 ⟨h, h2⟩⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => h2 (hSX h)⟩, fun h => h2 h.1⟩
        have e2 : (X \ S) \ (T \ S) = X \ T := by
          ext x; simp only [mem_sdiff]; constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun h => h3 ⟨h, h2⟩⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => h2 (hST h)⟩, fun h => h2 h.1⟩
        rw [if_pos hSX, if_pos (subset_inter hST hSX), smul_comm, ← mul_smul,
          Qs_mul_Qs Q hinv, e1, e2]
      · rw [if_neg hSX, if_neg (fun h => hSX (h.trans inter_subset_right)), smul_zero,
          smul_zero]
    · symm
      refine Finset.sum_eq_zero fun X _ => ?_
      rw [if_neg (fun h => hST (h.trans inter_subset_left))]
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun S _ => step1 S), Finset.sum_comm,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_smul]
  have hfilt : univ.filter (fun S => S ⊆ T ∩ X) = (T ∩ X).powerset := by
    ext S; simp
  rw [hfilt, Finset.sum_powerset_neg_one_pow_card]
  by_cases hd : Disjoint T X
  · rw [if_pos (disjoint_iff_inter_eq_empty.1 hd), if_pos hd, one_smul, sdiff_eq_self_of_disjoint hd,
      sdiff_eq_self_of_disjoint hd.symm, Qs_union Q hd]
  · rw [if_neg (fun h => hd (disjoint_iff_inter_eq_empty.2 h)), if_neg hd, zero_smul]

/-- `∑_{X ∩ T = ∅} Q_{T ∪ X} ((Zᵗ)⁻¹ x)_X = Q_{[m]} x_{Tᶜ}`. -/
lemma sum_disjoint_up (Q : ι → A) (hinv : ∀ j, Q j * Q j = 1) (x : Finset (ι) → M)
    (T : Finset (ι)) :
    (∑ X ∈ univ.filter (fun X => Disjoint T X), Qs Q (T ∪ X) •
        ∑ Y ∈ univ.filter (· ⊆ X), ((-1 : ℤ) ^ (X \ Y).card) • (Qs Q (X \ Y) • x Y)) =
      Qs Q univ • x Tᶜ := by
  classical
  have step1 : ∀ X, (if Disjoint T X then Qs Q (T ∪ X) •
        ∑ Y ∈ univ.filter (· ⊆ X), ((-1 : ℤ) ^ (X \ Y).card) • (Qs Q (X \ Y) • x Y) else 0) =
      ∑ Y, (if Y ⊆ X ∧ X ⊆ Tᶜ then (-1 : ℤ) ^ (X \ Y).card else 0) •
        (Qs Q (T ∪ Y) • x Y) := by
    intro X
    split_ifs with hTX
    · rw [Finset.sum_filter, Finset.smul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      by_cases hYX : Y ⊆ X
      · rw [if_pos hYX, if_pos ⟨hYX, fun z hz => mem_compl.2 fun hzT =>
          disjoint_left.1 hTX hzT hz⟩, smul_comm, ← mul_smul]
        congr 2
        have hU : T ∪ X = (T ∪ Y) ∪ (X \ Y) := by
          ext z; simp only [mem_union, mem_sdiff]
          constructor
          · rintro (h | h)
            · exact Or.inl (Or.inl h)
            · by_cases hz : z ∈ Y
              · exact Or.inl (Or.inr hz)
              · exact Or.inr ⟨h, hz⟩
          · rintro ((h | h) | ⟨h, _⟩)
            · exact Or.inl h
            · exact Or.inr (hYX h)
            · exact Or.inr h
        have hD : Disjoint (T ∪ Y) (X \ Y) := by
          rw [disjoint_union_left]
          exact ⟨disjoint_of_subset_right sdiff_subset hTX, disjoint_sdiff⟩
        rw [hU, Qs_union Q hD, mul_assoc, Qs_mul_self Q hinv, mul_one]
      · rw [if_neg hYX, if_neg (fun h => hYX h.1), smul_zero, zero_smul]
    · symm
      refine Finset.sum_eq_zero fun Y _ => ?_
      rw [if_neg, zero_smul]
      rintro ⟨-, h⟩
      exact hTX (disjoint_left.2 fun z hzT hzX => mem_compl.1 (h hzX) hzT)
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun X _ => step1 X), Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_congr rfl (fun Y _ => by rw [sum_interval_neg_one_pow Y Tᶜ])]
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' univ Tᶜ, if_pos (mem_univ _), union_compl]

/-- **Three-pass physical product.** For commuting involutions `Q_j` the composite
`Zᵗ D Z (Zᵗ)⁻¹` sends `x` to `T ↦ Q_{[m]} • x_{Tᶜ}`. -/
theorem threePass_apply (Q : Fin m → A) (hinv : ∀ j, Q j * Q j = 1)
    (x : Finset (Fin m) → M) (T : Finset (Fin m)) :
    threePass Q x T = (∏ j, Q j) • x Tᶜ := by
  have hQ : ∀ i j, Commute (Q i) (Q j) := fun _ _ => Commute.all _ _
  simp only [threePass]
  rw [pass_upSchedule Q hQ]
  simp only [qprod_eq_Qs]
  simp_rw [pass_downSchedule Q hQ, qprod_eq_Qs]
  rw [sum_sign_down Q hinv]
  simp_rw [pass_up_neg Q x]
  exact sum_disjoint_up Q hinv x T

end CommRing

/-! ## Transfer to a commuting family in an arbitrary ring -/

section Ring

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- **Three-pass physical product, noncommutative ambient ring.** For a pairwise
commuting family of involutions `Q_j` in any ring `A` acting on `M` (for instance
`A = Module.End ℂ V`), `threePass Q x T = Q_{[m]} • x_{Tᶜ}`. -/
theorem threePass_apply_of_commute (Q : Fin m → A) (hQ : ∀ i j, Commute (Q i) (Q j))
    (hinv : ∀ j, Q j * Q j = 1) (x : Finset (Fin m) → M) (T : Finset (Fin m)) :
    threePass Q x T = qprod Q hQ univ • x Tᶜ := by
  classical
  let S := Subring.closure (Set.range Q)
  letI : CommRing S := Subring.closureCommRingOfComm (fun a ha b hb => by
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact hQ i j)
  let Q' : Fin m → S := fun j => ⟨Q j, Subring.subset_closure ⟨j, rfl⟩⟩
  have h1 : threePass Q' x T = threePass Q x T := rfl
  have h2 := threePass_apply Q' (fun j => Subtype.ext (hinv j)) x T
  have h3 : ∀ R : Finset (Fin m), ((∏ j ∈ R, Q' j : S) : A) = qprod Q hQ R := by
    intro R
    induction R using Finset.induction_on with
    | empty => simp
    | insert j R hj ih =>
      rw [Finset.prod_insert hj, qprod_insert' Q hQ hj, ← ih]
      rfl
  rw [← h1, h2, ← h3]
  rfl

end Ring

end Cube


