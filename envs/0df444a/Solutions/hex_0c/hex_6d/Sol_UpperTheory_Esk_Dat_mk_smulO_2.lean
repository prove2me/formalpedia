-- Prove2me | solution 2 for UpperTheory.Esk.Dat.mk_smulO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:02:09.77798+00:00
-- url     : https://prove2.me/submissions/e6bf626a-45c1-45b0-bda4-5f22c19744a7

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
theorem solution (γ : GL (Fin 2) F) (x : Gf) : (γ : PG F) • (show D.Om from (x : Gf ⧸ D.H)) = ((D.j γ * x : Gf) : Gf ⧸ D.H) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
