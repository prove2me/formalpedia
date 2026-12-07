-- Prove2me | solution 2 for UpperTheory.Esk.EllipticTermsContribution.mk_out
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:29.815007+00:00
-- url     : https://prove2.me/submissions/8fc2c6bd-ea6a-4cc9-b690-0c83b7358a8c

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
theorem solution {F : Type} [Field F] (q : PG F) : ((q.out : GL (Fin 2) F) : PG F) = q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
