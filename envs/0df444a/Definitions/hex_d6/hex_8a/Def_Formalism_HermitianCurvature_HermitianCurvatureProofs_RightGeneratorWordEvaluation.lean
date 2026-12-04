-- Prove2me | Definitions.hex_d6.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightGeneratorWordEvaluation
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RightGeneratorWordEvaluation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:13:32.557026+00:00
-- url     : https://prove2.me/theorems/d68a0068-f76d-575b-9537-cdaef8166f05
-- title:
--   Right Generator Word Evaluation
-- statement:
--   Definitions and structural lemmas for Right Generator Word Evaluation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightGeneratorWordEvaluation.lean

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace FExpR
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def Rep (m : ℕ∞) (O : Set (B.Mat k r)) (φ : B.Mat k r → E) : Prop :=
  ∃ F : B.Mat k r → E, ContDiffOn ℝ (m : WithTop ℕ∞) F O ∧ ∀ x ∈ O, x ∈ B.GV k r → φ x = F x
end FExpR
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


