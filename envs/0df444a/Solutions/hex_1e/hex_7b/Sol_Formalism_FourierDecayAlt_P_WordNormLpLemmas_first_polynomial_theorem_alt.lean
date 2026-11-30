-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WordNormLpLemmas.first_polynomial_theorem_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:06:46.777177+00:00
-- url     : https://prove2.me/submissions/cd1e4f8e-47b6-4a91-b3ba-08e0bf41cd0f

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_5f.hex_a5.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_p1c
import Theorems.hex_5c.hex_83.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_first_polynomial_corollary_identity
import Theorems.hex_c2.hex_0c.Thm_Formalism_FourierDecayAlt_P_DualKernelLemmas_p1a
import Theorems.hex_6c.hex_4b.Thm_Formalism_FourierDecayAlt_P_PolynomialDegreeExpansion_first_polynomial_degree
import Theorems.hex_a6.hex_89.Thm_Formalism_FourierDecayAlt_P_PolynomialDegreeExpansion_u72


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WordNormLpLemmas
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities Formalism.FourierDecayAlt.P.DualKernelLemmas Formalism.FourierDecayAlt.P.RealWeightedForms
  Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.WordNormLpLemmas
theorem _root_.solution : PlaneWaveBoundAllPlaces := ⟨p1a, first_polynomial_degree, u72, p1c, first_polynomial_corollary_identity⟩
end Formalism.FourierDecayAlt.P.WordNormLpLemmas
