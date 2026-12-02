-- Prove2me | solution 1 for P2M_LateralTheory_E_TruncationInclusionIso_truncData__fd9af3d361ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:35:25.951484+00:00
-- url     : https://prove2.me/submissions/409e794b-449b-42f0-93a8-6d5e1c2d5de9

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
import Theorems.hex_5f.hex_fc.Thm_P2M_LateralTheory_E_TruncationInclusionIso_isIso__T_3a710d5594cb
import Theorems.hex_89.hex_6d.Thm_P2M_LateralTheory_E_TruncationInclusionIso__T_nat_d516d2a0fb70
import Theorems.hex_22.hex_43.Thm_LateralTheory_E_DescIntPf_RelZS_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf LateralTheory.E.TruncPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncationInclusionIso
namespace LateralTheory.E.TruncationInclusionIso
theorem _root_.solution : TruncData' := by
  intro R _ K L f n hz
  refine ⟨(n + 1).toNat, sT K (-(n + 1)), sT L (-(n + 1)), sTMap f _, ιT K _, ιT L _, fun i hi => ?_, ιT_nat f _,
    fun p hp => ⟨isIso_ιT K hp, isIso_ιT L hp⟩, fun p hp => ⟨zero_below K hp, zero_below L hp⟩⟩
  by_cases h : -(n + 1) ≤ i
  · have hi' : 0 < i := by omega
    have := isIso_ιT K h
    have := isIso_ιT L h
    exact ⟨(hz i hi').1.of_iso (asIso ((ιT K _).f i)), (hz i hi').2.of_iso (asIso ((ιT L _).f i))⟩
  · exact ⟨zero_below K (by omega), zero_below L (by omega)⟩
end LateralTheory.E.TruncationInclusionIso
