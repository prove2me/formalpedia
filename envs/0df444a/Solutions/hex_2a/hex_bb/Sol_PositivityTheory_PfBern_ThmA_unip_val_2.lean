-- Prove2me | solution 2 for PositivityTheory.PfBern.ThmA.unip_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:51:29.938706+00:00
-- url     : https://prove2.me/submissions/33d27f90-2958-41fd-9256-309c971e7a6f

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_d2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGL
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable (k : Type) [Field k]
variable {k}
theorem solution {n : ℕ} (w : Multiplicative (Fin n → k)) :
    ((unip k n w : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) = 1 + colMat k n w.toAdd := by 
  rfl
