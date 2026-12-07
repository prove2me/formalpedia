-- Prove2me | solution 2 for UpperTheory.Esk.ActionsPreserveMeasuresLemmas.smulX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:02.28537+00:00
-- url     : https://prove2.me/submissions/86984318-1c2e-4651-aa94-358d5794092c

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_c1.hex_3e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ActionsPreserveMeasuresProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ActionsPreserveMeasuresLemmas
open UpperTheory.Esk
theorem solution {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf) (g : GL (Fin 2) F) (z : D.Xs) :
    ((g : PG F) • z) = (fun v => D.r v g • z v : I → P) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
