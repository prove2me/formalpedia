-- Prove2me | solution 1 for GlobalTheory.ThetaRatSum.dot_elim_left
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:36:16.380509+00:00
-- url     : https://prove2.me/submissions/2f8f0c81-cd63-4a51-9e93-c7bef6d9f8a3

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_e1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharApplyEqAdelicCharStatement
import Definitions.hex_01.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalCoordsEqPosMulAdeleHaarStatement
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictTranslatedDiagonalMemStatement
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummablePartialFourierAdelicSchwartzRationalPairStatement
import Definitions.hex_d0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenberg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open scoped FourierTransform
noncomputable section
open GlobalTheory GlobalTheory.ThetaRatSum
open MeasureTheory GroundTheory.Automorphic.GJMatrix
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution (a b : κ → AF F) : Sum.elim a a ⬝ᵥ Sum.elim b 0 = ∑ i, a i * b i := by
  simp [dotProduct, Fintype.sum_sum_type]
