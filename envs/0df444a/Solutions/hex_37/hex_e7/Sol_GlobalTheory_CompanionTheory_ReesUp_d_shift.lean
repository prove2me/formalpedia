-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.d_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:04.437996+00:00
-- url     : https://prove2.me/submissions/745c7cb1-3339-4cbe-90dc-b1614c26fabc

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_f4.hex_77.Thm_GlobalTheory_CompanionTheory_ReesUp_ext_comp
import Theorems.hex_f1.hex_2b.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_d
import Theorems.hex_1f.hex_3c.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_shift_zero
import Theorems.hex_2d.hex_db.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_shift_succ
import Theorems.hex_13.hex_21.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_X_zero
import Theorems.hex_ca.hex_ba.Thm_GlobalTheory_CompanionTheory_ReesUp_comp_X_succ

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
theorem _root_.solution {μ' ξ : R} (hμ : Φ.μ = μ' * ξ)
    (hξ : ∀ r T x, x ∈ (Φ.S r).S T → ξ • x ∈ (Φ.S (r + 1)).S T) {n : ℕ} (y : Cn Φ.rees (n + 1))
    (x : ∀ r, Cn (Φ.S r).fn n) (hx : ∀ r, d (Φ.S r).fn n (x r) = μ' • comp Φ r y) :
    d Φ.rees n (shiftC Φ fun r => (Mor.ofNatTrans (up Φ ξ hξ r)).pullC n (x r)) = (X : ℤ[X]) • y := by
  refine ext_comp Φ fun r => ?_
  rw [comp_d]
  cases r with
  | zero =>
    rw [comp_X_zero, comp_shift_zero]
    exact map_zero _
  | succ r =>
    rw [comp_shift_succ, (Mor.ofNatTrans (up Φ ξ hξ r)).d_pullC n (x r), hx r]
    funext s
    apply Subtype.ext
    rw [comp_X_succ]
    change ξ • (μ' • (comp Φ r y s).1) = _
    rw [hμ, mul_comm μ' ξ, mul_smul]
end GlobalTheory.CompanionTheory.ReesUp
