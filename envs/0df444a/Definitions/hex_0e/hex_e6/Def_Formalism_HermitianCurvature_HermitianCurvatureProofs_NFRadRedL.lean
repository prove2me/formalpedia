-- Prove2me | Definitions.hex_0e.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:07.502079+00:00
-- url     : https://prove2.me/theorems/0ee6bbd8-ac75-5f73-b740-5cb2fcb8ec57
-- title:
--   NFRad Red L
-- statement:
--   Definitions and structural lemmas for NFRad Red L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedL.lean

import Definitions.hex_8a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.NFRadRedL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
variable {k r : ℕ}
def cinv (g : Q.Mx k r) : Q.Mx k r := (g + 1)⁻¹ * (g - 1)
end Formalism.FourierDecayAlt.P.NFRadRedL


