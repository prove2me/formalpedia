-- Prove2me | solution 1 for P07EffectiveEightMinimumQuarticMultiplicationRankThirty
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T18:32:44.33298+00:00
-- url     : https://prove2.me/submissions/2f5e210f-1f32-4234-bad9-47c4fb501e78

import Theorems.hex_4b.hex_3e.Thm_P07EffectiveEightQuarticMultiplicationRankAtLeastThirty
import Theorems.hex_b8.hex_5b.Thm_P07EffectiveEightMinimumPairingRankTwelve
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace P07BlockRank
abbrev F2 := ZMod 2
variable {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

def submoduleProductEquiv {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module F2 V] [Module F2 W] (U : Submodule F2 V) (T : Submodule F2 W) :
    (U.prod T) ≃ₗ[F2] U × T where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_block_diagonal (A : Matrix m n F2) (B : Matrix p q F2) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  let bin := (Pi.basisFun F2 n).prod (Pi.basisFun F2 q)
  let bout := (Pi.basisFun F2 m).prod (Pi.basisFun F2 p)
  have hmat : LinearMap.toMatrix bin bout (A.mulVecLin.prodMap B.mulVecLin) =
      Matrix.fromBlocks A 0 0 B := by
    ext (i | i) (j | j) <;> simp [bin, bout, LinearMap.toMatrix_apply]
  rw [← hmat, Matrix.rank_eq_finrank_range_toLin _ bout bin, Matrix.toLin_toMatrix]
  rw [LinearMap.range_prodMap]
  calc
    _ = Module.finrank F2 (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) :=
      (submoduleProductEquiv _ _).finrank_eq
    _ = A.rank + B.rank := by rw [Module.finrank_prod]; rfl

end P07BlockRank

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace P07PairingMultiplication
open P07FourForm P07GlobalUpper

abbrev F2 := ZMod 2
abbrev Support := Finset (Fin 8)

def dual (f : Support → F2) (s : Support) : F2 := f (Finset.univ \ s)

/-- The pairing of the complementary four-form is a submatrix of multiplication. -/
theorem pairing_eq_submatrix (f : Support → F2) :
    pairing (dual f) = (multiplication f).submatrix
      (fun a : Pair => Finset.univ \ a.1) (fun b : Pair => b.1) := by
  classical
  ext a b
  have hdiff : (Finset.univ \ a.1) \ b.1 = Finset.univ \ (a.1 ∪ b.1) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
    tauto
  have hsub : b.1 ⊆ Finset.univ \ a.1 ↔ Disjoint a.1 b.1 := by
    rw [Finset.subset_sdiff]
    simp only [Finset.subset_univ, true_and, disjoint_comm]
  by_cases hab : Disjoint a.1 b.1
  · have hcard : (Finset.univ \ (a.1 ∪ b.1)).card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_union_of_disjoint hab, a.2, b.2]
    simp [pairing, dual, multiplication, Matrix.submatrix, hab, hsub.mpr hab, hdiff, hcard]
  · have hnot : ¬ b.1 ⊆ Finset.univ \ a.1 := fun hs => hab (hsub.mp hs)
    simp [pairing, multiplication, Matrix.submatrix, hab, hnot]

theorem pairing_rank_le_multiplication_rank (f : Support → F2) :
    (pairing (dual f)).rank ≤ (multiplication f).rank := by
  rw [pairing_eq_submatrix]
  exact Matrix.rank_submatrix_le _ _ _

end P07PairingMultiplication

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07GradeBlocks
open P07GlobalUpper
abbrev Support := Finset (Fin 8)
abbrev F2 := ZMod 2
abbrev Grade (k : ℕ) := {s : Support // s.card = k}

def block (f : Support → F2) (k : ℕ) : Matrix (Grade (k+4)) (Grade k) F2 :=
  (multiplication f).submatrix Subtype.val Subtype.val

abbrev Rows := Grade 4 ⊕ Grade 5 ⊕ Grade 6 ⊕ Grade 7 ⊕ Grade 8
abbrev Cols := Grade 0 ⊕ Grade 1 ⊕ Grade 2 ⊕ Grade 3 ⊕ Grade 4

def row : Rows → Support := Sum.elim Subtype.val (Sum.elim Subtype.val
  (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)))
def col : Cols → Support := Sum.elim Subtype.val (Sum.elim Subtype.val
  (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)))

def diagonal (f : Support → F2) : Matrix Rows Cols F2 :=
  Matrix.fromBlocks (block f 0) 0 0 (Matrix.fromBlocks (block f 1) 0 0
    (Matrix.fromBlocks (block f 2) 0 0 (Matrix.fromBlocks (block f 3) 0 0 (block f 4))))

private theorem zero_of_card_ne (f : Support → F2) (o i : Support)
    (h : o.card ≠ i.card + 4) : multiplication f o i = 0 := by
  by_contra hn
  have hs : i ⊆ o ∧ (o \ i).card = 4 := by
    by_contra hc
    simp [multiplication, hc] at hn
  have hi : o ∩ i = i := Finset.inter_eq_right.mpr hs.1
  have hc := Finset.card_sdiff_add_card_inter o i
  rw [hi, hs.2] at hc
  omega

theorem submatrix_eq_diagonal (f : Support → F2) :
    (multiplication f).submatrix row col = diagonal f := by
  ext a b
  rcases a with a | a | a | a | a <;>
    rcases b with b | b | b | b | b <;>
    simp only [Matrix.submatrix_apply, row, col, Sum.elim_inl, Sum.elim_inr,
      diagonal, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, block]
  all_goals first | rfl | (apply zero_of_card_ne; simp [Sum.elim, a.2, b.2])

theorem grade_rank_lower_bound (f : Support → F2) :
    (block f 0).rank + (block f 1).rank + (block f 2).rank +
      (block f 3).rank + (block f 4).rank ≤ (multiplication f).rank := by
  classical
  have h := Matrix.rank_submatrix_le (multiplication f) row col
  rw [submatrix_eq_diagonal] at h
  simp only [diagonal, P07BlockRank.rank_block_diagonal] at h
  omega

end P07GradeBlocks

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07GradePair
open P07GlobalUpper P07FourForm P07GradeBlocks P07PairingMultiplication

noncomputable def complementPair : Pair ≃ Grade 6 where
  toFun a := ⟨Finset.univ \ a.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, a.2]⟩
  invFun a := ⟨Finset.univ \ a.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, a.2]⟩
  left_inv a := by
    apply Subtype.ext
    exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
  right_inv a := by
    apply Subtype.ext
    exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)

theorem grade_two_rank_eq_pairing (f : Finset (Fin 8) → ZMod 2) :
    (block f 2).rank = (pairing (dual f)).rank := by
  classical
  have heq : (block f 2).submatrix complementPair (Equiv.refl Pair) = pairing (dual f) := by
    rw [pairing_eq_submatrix]
    rfl
  have h := Matrix.rank_submatrix (block f 2) complementPair (Equiv.refl Pair)
  rw [heq] at h
  exact h.symm

end P07GradePair

namespace P07GradeBlocksUpper
open P07GlobalUpper (multiplication)
open P07GradeBlocks

noncomputable def pickRow (s : Support) : Unit ⊕ Rows :=
  if h : s.card = 4 then .inr (.inl ⟨s,h⟩)
  else if h : s.card = 5 then .inr (.inr (.inl ⟨s,h⟩))
  else if h : s.card = 6 then .inr (.inr (.inr (.inl ⟨s,h⟩)))
  else if h : s.card = 7 then .inr (.inr (.inr (.inr (.inl ⟨s,h⟩))))
  else if h : s.card = 8 then .inr (.inr (.inr (.inr (.inr ⟨s,h⟩))))
  else .inl ()
noncomputable def pickCol (s : Support) : Unit ⊕ Cols :=
  if h : s.card = 0 then .inr (.inl ⟨s,h⟩)
  else if h : s.card = 1 then .inr (.inr (.inl ⟨s,h⟩))
  else if h : s.card = 2 then .inr (.inr (.inr (.inl ⟨s,h⟩)))
  else if h : s.card = 3 then .inr (.inr (.inr (.inr (.inl ⟨s,h⟩))))
  else if h : s.card = 4 then .inr (.inr (.inr (.inr (.inr ⟨s,h⟩))))
  else .inl ()

private theorem card_upper (s : Support) : s.card ≤ 8 := by
  simpa using Finset.card_le_univ s

private theorem row_chosen (s : Support) (h : 4 ≤ s.card) :
    ∃ r, pickRow s = Sum.inr r ∧ row r = s := by
  have hu := card_upper s
  interval_cases hs : s.card <;> simp_all [pickRow, row]

private theorem col_chosen (s : Support) (h : s.card ≤ 4) :
    ∃ c, pickCol s = Sum.inr c ∧ col c = s := by
  interval_cases hs : s.card <;> simp_all [pickCol, col]

private theorem row_missing (s : Support) (h : s.card < 4) : pickRow s = Sum.inl () := by
  have h4 : s.card ≠ 4 := by omega
  have h5 : s.card ≠ 5 := by omega
  have h6 : s.card ≠ 6 := by omega
  have h7 : s.card ≠ 7 := by omega
  have h8 : s.card ≠ 8 := by omega
  simp [pickRow, h4, h5, h6, h7, h8]

private theorem col_missing (s : Support) (h : 4 < s.card) : pickCol s = Sum.inl () := by
  have h0 : s.card ≠ 0 := by omega
  have h1 : s.card ≠ 1 := by omega
  have h2 : s.card ≠ 2 := by omega
  have h3 : s.card ≠ 3 := by omega
  have h4 : s.card ≠ 4 := by omega
  simp [pickCol, h0, h1, h2, h3, h4]

private theorem zero_of_card_ne (f : Support → F2) (o i : Support)
    (h : o.card ≠ i.card + 4) : multiplication f o i = 0 := by
  by_contra hn
  have hs : i ⊆ o ∧ (o \ i).card = 4 := by
    by_contra hc
    simp [multiplication, hc] at hn
  have hi : o ∩ i = i := Finset.inter_eq_right.mpr hs.1
  have hc := Finset.card_sdiff_add_card_inter o i
  rw [hi, hs.2] at hc
  omega

def extended (f : Support → F2) : Matrix (Unit ⊕ Rows) (Unit ⊕ Cols) F2 :=
  Matrix.fromBlocks 0 0 0 (diagonal f)

theorem full_eq_extended_submatrix (f : Support → F2) :
    multiplication f = (extended f).submatrix pickRow pickCol := by
  classical
  ext o i
  by_cases ho : 4 ≤ o.card
  · by_cases hi : i.card ≤ 4
    · obtain ⟨r, hr, hro⟩ := row_chosen o ho
      obtain ⟨c, hc, hci⟩ := col_chosen i hi
      rw [Matrix.submatrix_apply, hr, hc]
      simp only [extended, Matrix.fromBlocks_apply₂₂, ← submatrix_eq_diagonal,
        Matrix.submatrix_apply, hro, hci]
    · have hm := col_missing i (by omega)
      have hz : multiplication f o i = 0 := zero_of_card_ne f o i (by have := card_upper o; omega)
      cases hh : pickRow o <;> simp [Matrix.submatrix_apply, hm, extended, hz, hh]
  · have hm := row_missing o (by omega)
    have hz : multiplication f o i = 0 := zero_of_card_ne f o i (by omega)
    cases hh : pickCol i <;> simp [Matrix.submatrix_apply, hm, extended, hz, hh]

theorem grade_rank_exact (f : Support → F2) :
    (multiplication f).rank = (block f 0).rank + (block f 1).rank + (block f 2).rank +
      (block f 3).rank + (block f 4).rank := by
  classical
  have hlo := grade_rank_lower_bound f
  have hhi := Matrix.rank_submatrix_le (extended f) pickRow pickCol
  rw [← full_eq_extended_submatrix] at hhi
  simp only [extended, P07BlockRank.rank_block_diagonal, Matrix.rank_zero, zero_add,
    diagonal] at hhi
  omega

end P07GradeBlocksUpper

theorem solution :
    (∀ f : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2)
        (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 →
      30 ≤ (P07GlobalUpper.multiplication f).rank) ∧
    (∃ f : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2)
        (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 ∧
      (P07GlobalUpper.multiplication f).rank = 30) := by
  classical
  refine ⟨P07EffectiveEightQuarticMultiplicationRankAtLeastThirty, ?_⟩
  obtain ⟨g, heff, hpair⟩ := P07EffectiveEightMinimumPairingRankTwelve.2
  let f : Finset (Fin 8) → ZMod 2 := fun s => g (Finset.univ \ s)
  have hdual : P07PairingMultiplication.dual f = g := by
    funext s
    simp [P07PairingMultiplication.dual, f,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ s)]
  have heff_f : Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (P07PairingMultiplication.dual f))) = 8 := by
    rw [hdual]
    exact heff
  have c0 : Fintype.card (P07GradeBlocks.Grade 0) = 1 := by decide
  have c1 : Fintype.card (P07GradeBlocks.Grade 1) = 8 := by decide
  have c7 : Fintype.card (P07GradeBlocks.Grade 7) = 8 := by decide
  have c8 : Fintype.card (P07GradeBlocks.Grade 8) = 1 := by decide
  have h0 := Matrix.rank_le_card_width (P07GradeBlocks.block f 0)
  have h1 := Matrix.rank_le_card_width (P07GradeBlocks.block f 1)
  have h3 := Matrix.rank_le_card_height (P07GradeBlocks.block f 3)
  have h4 := Matrix.rank_le_card_height (P07GradeBlocks.block f 4)
  rw [c0] at h0
  rw [c1] at h1
  rw [c7] at h3
  rw [c8] at h4
  have h2 : (P07GradeBlocks.block f 2).rank ≤ 12 := by
    rw [P07GradePair.grade_two_rank_eq_pairing, hdual, hpair]
  have hupper : (P07GlobalUpper.multiplication f).rank ≤ 30 := by
    rw [P07GradeBlocksUpper.grade_rank_exact]
    omega
  have hlower := P07EffectiveEightQuarticMultiplicationRankAtLeastThirty f heff_f
  exact ⟨f, heff_f, le_antisymm hupper hlower⟩

#print axioms solution
