-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.prism_tele
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:47.403418+00:00
-- url     : https://prove2.me/submissions/65b6b37a-5f92-4ce5-8ffb-aa5fd4db2dd2

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
theorem solution {A : Type*} [AddCommGroup A] (m : ℕ) (X : Fin (m + 1) → Fin (m + 2) → A)
    (h1 : ∀ i : Fin m, X i.succ i.succ.castSucc = X i.castSucc i.castSucc.succ) :
    ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • ∑ k : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) • X i k =
      X 0 0 - X (Fin.last m) (Fin.last (m + 1)) +
        ∑ i : Fin (m + 1), ∑ l : Fin m, (-1 : ℤ) ^ (i : ℕ) • (-1 : ℤ) ^ (skip i l : ℕ) • X i (skip i l) := by
  have hi : ∀ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • ∑ k : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) • X i k =
      (X i i.castSucc - X i i.succ) +
        ∑ l : Fin m, (-1 : ℤ) ^ (i : ℕ) • (-1 : ℤ) ^ (skip i l : ℕ) • X i (skip i l) := by
    intro i
    rw [Fin.sum_univ_succAbove _ i.castSucc, Fin.sum_univ_succAbove _ i, Fin.succAbove_castSucc_self]
    have e1 : (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow]; simp
    simp only [smul_add, Finset.smul_sum, smul_smul, Fin.val_castSucc, Fin.val_succ, pow_succ, e1]
    have e2 : (-1 : ℤ) ^ (i : ℕ) * ((-1 : ℤ) ^ (i : ℕ) * (-1)) = -1 := by
      rw [← mul_assoc, e1]; simp
    rw [e2, one_smul, neg_smul, one_smul, sub_eq_add_neg, add_assoc]
    rfl
  simp only [hi, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  rw [Fin.sum_univ_succ (fun i : Fin (m + 1) => X i i.castSucc), Fin.sum_univ_castSucc (fun i : Fin (m + 1) => X i i.succ)]
  simp only [h1]
  simp only [Fin.castSucc_zero, Fin.succ_last]
  abel
