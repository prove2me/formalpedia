-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion.first_polynomial_degree_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:01:09.205532+00:00
-- url     : https://prove2.me/submissions/31d7ad08-313d-4923-9b60-ac40a288972e

import Definitions.hex_86.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeActionExpansion
import Definitions.hex_7c.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordMonicExtraction
import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Theorems.hex_6c.hex_4b.Thm_Formalism_FourierDecayAlt_P_PolynomialDegreeExpansion_first_polynomial_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities Formalism.FourierDecayAlt.P.RealWeightedForms
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
theorem _root_.solution : DegreeIdentityOfParts := fun _ _ _ => first_polynomial_degree
end Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
