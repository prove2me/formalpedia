-- Prove2me | Definitions.hex_f0.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CellIdentityShifted
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CellIdentityShifted
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:54:04.90355+00:00
-- url     : https://prove2.me/theorems/f056f517-7bb8-5043-9bb2-84ec0c04de7a
-- title:
--   Cell Identity Shifted
-- statement:
--   Definitions and structural lemmas for Cell Identity Shifted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CellIdentityShifted.lean

import Definitions.hex_a0.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmBpAtEqOfShiftR
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBPEq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section swap
variable {k r : ℕ} {Wp Wq Wq' : Type}
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq']
end swap
end
end Formalism.FourierDecayAlt.P.CutBPEq


