-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.SmoothIntegrals.xv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:28.362482+00:00
-- url     : https://prove2.me/submissions/a8d6714b-cdcb-4a7f-91df-cac2be1cd508

import Definitions.hex_f1.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothA
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
import Definitions.hex_da.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnInvReal
import Definitions.hex_42.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothB
import Theorems.hex_06.hex_8c.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_gI_infGL_val
import Theorems.hex_5a.hex_d2.Thm_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_uOf_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Metric Set
open GlobalTheory.CuspRep
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.SmoothIntegrals
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.CG.SmoothIntegrals
theorem _root_.solution {x : Lie E n} (hx : x ∈ invSet E n) (v : InfinitePlace E) :
    (gI v (infGL E n (uOf x))).val = xv v x := by
  rw [gI_infGL_val, uOf_val hx]
  rfl
end PositivityTheory.Rg.BcB.CG.SmoothIntegrals
