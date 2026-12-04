-- Prove2me | Definitions.hex_b3.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolLevi
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolLevi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:13:50.88738+00:00
-- url     : https://prove2.me/theorems/b3069a23-7564-5fba-8e3b-6e12ab9992f2
-- title:
--   Cut Jf SSymbol Levi
-- statement:
--   Definitions and structural lemmas for Cut Jf SSymbol Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymbolLevi.lean

import Definitions.hex_22.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FltZeroEq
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
def pw (i : Fin (2 * r + k + 1)) : ℂ := if r ≤ i.val ∧ i.val ≤ r + k then 1 else 0
end
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
namespace Formalism.FourierDecayAlt.P.CutMP.JfS
end Formalism.FourierDecayAlt.P.CutMP.JfS


