-- Prove2me | Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:33:16.59447+00:00
-- url     : https://prove2.me/theorems/dbf43721-60f0-5ee3-bd4c-f26022ed9a96
-- title:
--   Cut HLFrozen
-- statement:
--   Definitions and structural lemmas for Cut HLFrozen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLFrozen.lean

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
section comm
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
end comm
section aa
variable {A : Type} [Ring A] [Algebra ℂ A] {k r : ℕ}
end aa
section what₂
variable {k r j : ℕ}
end what₂
end Formalism.FourierDecayAlt.P.CutHL


