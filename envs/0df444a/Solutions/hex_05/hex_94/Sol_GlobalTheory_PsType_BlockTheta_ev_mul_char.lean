-- Prove2me | solution 1 for GlobalTheory.PsType.BlockTheta.ev_mul_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:30:18.507118+00:00
-- url     : https://prove2.me/submissions/1bfb2787-cfd4-463a-bffe-60dae5cbe45f

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.BlockTheta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PsType.BlockTheta
theorem _root_.solution (χ η : kˣ →* ℂˣ) (x : k) : ev (χ * η) x = ev χ x * ev η x := by
  unfold ev
  split_ifs with h
  · simp
  · simp
end GlobalTheory.PsType.BlockTheta
