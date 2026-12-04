-- Prove2me | Definitions.hex_08.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateTopBound
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateTopBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:19:25.330319+00:00
-- url     : https://prove2.me/theorems/0877527c-62db-5ba4-aac5-712cb2ff9a0a
-- title:
--   Germ Rate Top Bound
-- statement:
--   Definitions and structural lemmas for Germ Rate Top Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermRateTopBound.lean

import Definitions.hex_3d.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCore
import Definitions.hex_65.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVNonloc
import Definitions.hex_f6.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBK Formalism.FourierDecayAlt.P.GermRealisation Formalism.FourierDecayAlt.P.GermFibreKernels Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
end
end Formalism.FourierDecayAlt.P.GermRateSplit
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBK Formalism.FourierDecayAlt.P.GermRealisation Formalism.FourierDecayAlt.P.GermFibreKernels Formalism.FourierDecayAlt.P.GermRateSplit Finset
open scoped ComplexConjugate InnerProductSpace
end Formalism.FourierDecayAlt.P


