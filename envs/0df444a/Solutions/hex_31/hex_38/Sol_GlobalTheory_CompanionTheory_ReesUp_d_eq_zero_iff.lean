-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.d_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:12.917798+00:00
-- url     : https://prove2.me/submissions/ff9365dd-b3fc-4e67-8d0d-549510d2ef2f

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_f4.hex_77.Thm_GlobalTheory_CompanionTheory_ReesUp_ext_comp
import Theorems.hex_f1.hex_2b.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_d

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
theorem _root_.solution (n : ℕ) (c : Cn Φ.rees n) :
    d Φ.rees n c = 0 ↔ ∀ r, d (Φ.S r).fn n (comp Φ r c) = 0 := by
  constructor
  · intro h r
    rw [← comp_d, h]; rfl
  · intro h
    exact ext_comp Φ fun r => by rw [comp_d, h r]; rfl
end GlobalTheory.CompanionTheory.ReesUp
