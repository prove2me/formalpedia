-- Prove2me | solution 2 for UpperTheory.Esk.Dat.smulC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:39.951898+00:00
-- url     : https://prove2.me/submissions/db6ad9cf-9edc-4d45-bfba-53bc607d5ec1

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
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
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.Dat
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)
theorem solution (δ : PG F) (γ : D.Cj) : D.el (δ • γ) = δ * D.el γ * δ⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
