-- Prove2me | Definitions.hex_5c.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMain
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMain
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:03:26.463957+00:00
-- url     : https://prove2.me/theorems/5ce31605-0d9b-587c-9608-34852180679a
-- title:
--   Cut Main
-- statement:
--   Definitions and structural lemmas for Cut Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMain.lean

import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_f5.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimTop
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_40.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimZeroNPf
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
section place
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end place
end
end Formalism.FourierDecayAlt.P.CutBP


