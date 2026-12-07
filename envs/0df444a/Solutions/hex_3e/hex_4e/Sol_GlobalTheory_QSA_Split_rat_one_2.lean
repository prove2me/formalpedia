-- Prove2me | solution 2 for GlobalTheory.QSA.Split.rat_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:16.458363+00:00
-- url     : https://prove2.me/submissions/ec19b69a-080a-448d-a05a-930d5facbf33

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionSplitOfIsotropicNormStatement
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSL2AdelesStatement
import Definitions.hex_32.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneSplitQuaternionAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Split
variable {F : Type} [Field F] [NumberField F] {a b : F}
variable (φ : ℍ[F, a, b] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)
theorem solution : rat (1 : ℍ[F, a, b]) = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
