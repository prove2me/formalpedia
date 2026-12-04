-- Prove2me | Definitions.hex_40.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroOfTrace
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroOfTrace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:14:52.922188+00:00
-- url     : https://prove2.me/theorems/40f2ee60-e932-5028-95f6-3d30bb834800
-- title:
--   Herm Zero Of Trace
-- statement:
--   Definitions and structural lemmas for Herm Zero Of Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroOfTrace.lean

import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}
def sg (i : Fin (2 * r + k + 1)) : ℂ := if i.val = r + k then -1 else 1
def KI (k r : ℕ) : Fin (2 * r + k + 1) := ⟨r + k, by omega⟩
end
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym


