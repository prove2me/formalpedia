-- Prove2me | Definitions.hex_35.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NonzeroKFinite
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NonzeroKFinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:09:32.73257+00:00
-- url     : https://prove2.me/theorems/35e88e03-6df4-5149-91e3-08d46086322a
-- title:
--   Nonzero KFinite
-- statement:
--   Definitions and structural lemmas for Nonzero KFinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/NonzeroKFinite.lean

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_cb.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.QuantumDeterminants
end Formalism.MainNotions.S.Pv.AmpDDPf


