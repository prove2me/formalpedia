-- Prove2me | Definitions.hex_03.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqWigMapsValueECas
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqWigMapsValueECas
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:28:26.762231+00:00
-- url     : https://prove2.me/theorems/03109f2e-5086-5479-bd34-62e0a8ebc7a8
-- title:
--   Cut BPEq Wig Maps Value ECas
-- statement:
--   Definitions and structural lemmas for Cut BPEq Wig Maps Value ECas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutBPEqWigMapsValueECas.lean

import Definitions.hex_48.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowKAllPos
import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.WigCas
open Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Qr
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def casV {n : ℕ} (ν : Fin n → ℂ) : ℂ := ∑ a, ν a ^ 2 + ∑ a, ∑ b, if a < b then ν a - ν b else 0
end Formalism.FourierDecayAlt.P.WigCas
end


