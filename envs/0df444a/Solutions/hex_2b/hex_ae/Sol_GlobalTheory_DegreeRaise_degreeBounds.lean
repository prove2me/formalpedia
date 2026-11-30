-- Prove2me | solution 1 for GlobalTheory.DegreeRaise.degreeBounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:41:30.045174+00:00
-- url     : https://prove2.me/submissions/f848b8a7-4b4b-4b73-93c5-465a192072ae

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_12.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegreeStatement
import Definitions.hex_8a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicMonodromyPolynomialsRaiseDegree
import Theorems.hex_8d.hex_74.Thm_GlobalTheory_DegreeRaise_bounds_of_mem
import Theorems.hex_5d.hex_17.Thm_GlobalTheory_DegreeRaise_rootPoly_monic
import Theorems.hex_1b.hex_61.Thm_GlobalTheory_DegreeRaise_mem_roots_rootPoly
import Theorems.hex_86.hex_2b.Thm_GlobalTheory_DegreeRaise_card_degrees_le
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.DegreeRaise
open GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds
namespace GlobalTheory.DegreeRaise
theorem _root_.solution {e : ℕ} [NeZero e] (Sig : Finset (ZMod e)) (c : ZMod e) (A' : ℕ) :
    DegreeBounds Sig c A' where
  lt_of_mem₁ i hi := by have := bounds_of_mem hi; nlinarith
  mem_Ico₂ j hj := by have := bounds_of_mem hj; constructor <;> nlinarith
  monic₁ := rootPoly_monic _
  monic₂ := rootPoly_monic _
  disjoint_roots := by
    rw [Multiset.disjoint_left]
    intro x h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_roots_rootPoly h1
    obtain ⟨j, hj, hij⟩ := mem_roots_rootPoly h2
    have := bounds_of_mem hi
    have := bounds_of_mem hj
    have : i = j := by exact_mod_cast hij
    omega
  card₁ := (card_degrees_le _ _ _ _).trans (by simp)
  card₂ := (card_degrees_le _ _ _ _).trans (by rw [show 2 * A' - A' = A' by omega])
end GlobalTheory.DegreeRaise
