-- Prove2me | solution 1 for Formalism.HermitianLattices.CumulantEstimateDefs.exponent_alpha_bound
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:11:46.377914+00:00
-- url     : https://prove2.me/submissions/d3f8e543-ead8-455b-b4c7-c6d03686ab70

import Mathlib
import Definitions.hex_cf.hex_b2.Def_Formalism_GL3MeanSquares_QuadraticFormLowerBound
import Definitions.hex_0e.hex_4b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HilbertSchmidtHalfBound
import Theorems.hex_eb.hex_62.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_alphaT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.CumulantEstimateDefs
namespace Formalism.HermitianLattices.CumulantEstimateDefs
theorem _root_.solution : DecayExponentLowerBound := CumulantEstimates.alphaT
end Formalism.HermitianLattices.CumulantEstimateDefs
