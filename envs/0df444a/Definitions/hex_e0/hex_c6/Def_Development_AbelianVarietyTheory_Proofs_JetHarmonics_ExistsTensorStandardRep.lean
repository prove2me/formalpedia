-- Prove2me | Definitions.hex_e0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTensorStandardRep
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTensorStandardRep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:51:53.684841+00:00
-- url     : https://prove2.me/theorems/e0c67c24-ec42-5743-b9c3-29d2b1ad23c1
-- title:
--   Exists Tensor Standard Rep
-- statement:
--   Definitions and structural lemmas for Exists Tensor Standard Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTensorStandardRep.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_1a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExpansionUwGroup
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
noncomputable section
namespace GlobalTheory.TensorStd
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k : ℕ}
def tenOp (C : Fin k → Fin k → ℂ) (A : V →L[ℂ] V) :
    PiLp 2 (fun _ : Fin k => V) →L[ℂ] PiLp 2 (fun _ : Fin k => V) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => V)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun c => ∑ d, C c d • (A ∘L PiLp.proj 2 (fun _ : Fin k => V) d)
end GlobalTheory.TensorStd
namespace GlobalTheory
open TensorStd
end GlobalTheory


