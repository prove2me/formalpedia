-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.DualCosets.cosetInd_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:19:37.325491+00:00
-- url     : https://prove2.me/submissions/d902ad52-29e7-408c-be6d-4907fd97f6ed

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_c6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorDualLatticeIndicaStatement
import Definitions.hex_0b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicatorStatement
import Definitions.hex_bd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingCharIndicatorDualLatticeCosets
import Theorems.hex_37.hex_65.Thm_GlobalTheory_FinPl_Comm_DualCosets_inDual_add
import Theorems.hex_76.hex_bd.Thm_GlobalTheory_FinPl_Comm_DualCosets_inDual_smul
import Theorems.hex_c6.hex_ef.Thm_GlobalTheory_FinPl_Comm_DualCosets_inDual_of_lifts
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_08.hex_8c.Thm_GlobalTheory_FinPl_CosetPairing_inDual_of_lifts
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum InDual Lifts)
open GlobalTheory.FinPl.Comm (fpair)
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm GlobalTheory.FinPl.Comm.DualCosets
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.FinPl.Comm.DualCosets
theorem _root_.solution (q : Unif k) (L : Submodule 𝒪[k] (n → k)) (f : Module.Dual 𝓀[k] (Red L)) (η : n → k)
    (h : cosetInd q L f η ≠ 0) : InDual L (q.1 • η) := by
  unfold cosetInd at h
  by_cases hc : ∃ F : n → k, Lifts L F f ∧ InDual L (η - q.inv • F)
  · obtain ⟨F, hF, hd⟩ := hc
    have hq1 : q.1 • q.inv = 1 := by
      rw [Algebra.smul_def, Unif.inv]
      exact mul_inv_cancel₀ q.ne_zero
    have hq : q.1 • (q.inv • F) = F := by
      rw [← smul_assoc, hq1, one_smul]
    have h3 : q.1 • η = q.1 • (η - q.inv • F) + F := by
      rw [smul_sub, hq, sub_add_cancel]
    rw [h3]
    exact inDual_add (inDual_smul hd q.1) (inDual_of_lifts hF)
  · exact absurd (if_neg hc) h
end GlobalTheory.FinPl.Comm.DualCosets
