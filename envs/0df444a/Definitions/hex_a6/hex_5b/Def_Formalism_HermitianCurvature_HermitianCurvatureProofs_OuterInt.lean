-- Prove2me | Definitions.hex_a6.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterInt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterInt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:41.175774+00:00
-- url     : https://prove2.me/theorems/a65bd65f-474c-58bf-b6ee-515eb89941af
-- title:
--   Outer Int
-- statement:
--   Definitions and structural lemmas for Outer Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterInt.lean

import Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Theorems.hex_f8.hex_b1.Thm_Formalism_FourierDecayAlt_Q_TInvW_outer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBM
section outer
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
end outer
end Formalism.FourierDecayAlt.P.PBM


