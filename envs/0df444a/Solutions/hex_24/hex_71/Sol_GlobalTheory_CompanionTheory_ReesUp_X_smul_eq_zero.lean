-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.X_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:19:49.166958+00:00
-- url     : https://prove2.me/submissions/224c9fcc-773b-41c5-b17a-88d95177b6ef

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_68.hex_03.Thm_GlobalTheory_CompanionTheory_ReesUp_rees_ext
import Theorems.hex_4e.hex_40.Thm_GlobalTheory_CompanionTheory_ReesUp_cv_X_zero
import Theorems.hex_a0.hex_7b.Thm_GlobalTheory_CompanionTheory_ReesUp_cv_X_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
namespace GlobalTheory.CompanionTheory.ReesUp
theorem _root_.solution {T : C} (x : Φ.rees.obj T) (h : ∀ r, Φ.μ • (cv Φ x r).1 = 0) :
    (X : ℤ[X]) • x = 0 :=
  rees_ext Φ fun r => by
    cases r with
    | zero => exact cv_X_zero Φ x
    | succ r => exact (cv_X_succ Φ x r).trans (h r)
end GlobalTheory.CompanionTheory.ReesUp
