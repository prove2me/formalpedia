-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.sign_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:26:14.189042+00:00
-- url     : https://prove2.me/submissions/9477e1e4-9ab2-4791-84a7-144609aa7096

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
theorem solution (a b c e : ℕ) (h : Odd (a + b + c + e)) :
    (-1 : ℤ) ^ a * (-1) ^ b = -((-1) ^ c * (-1) ^ e) := by
  have h' : (-1 : ℤ) ^ (a + b + c + e) = -1 := h.neg_one_pow
  rw [pow_add, pow_add, pow_add] at h'
  rcases neg_one_pow_eq_or ℤ a with ha | ha <;> rcases neg_one_pow_eq_or ℤ b with hb | hb <;>
    rcases neg_one_pow_eq_or ℤ c with hc | hc <;> rcases neg_one_pow_eq_or ℤ e with he | he <;>
    simp_all
