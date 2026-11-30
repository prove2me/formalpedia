-- Prove2me | solution 1 for UpperTheory.Esk.EllipticTermsContribution.mk_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:26:04.143721+00:00
-- url     : https://prove2.me/submissions/a341f93d-840e-4a8f-ac6c-0da87fd696b3

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_4f.hex_eb.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_EllipticTermsContributionProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.EllipticTermsContribution
open UpperTheory.Esk
namespace UpperTheory.Esk.EllipticTermsContribution
theorem _root_.solution {F : Type} [Field F] (q : PG F) : ((q.out : GL (Fin 2) F) : PG F) = q := Quotient.out_eq' q
end UpperTheory.Esk.EllipticTermsContribution
