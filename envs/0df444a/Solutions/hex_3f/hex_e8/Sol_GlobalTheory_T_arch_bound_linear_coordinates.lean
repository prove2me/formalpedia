-- Prove2me | solution 1 for GlobalTheory.T.arch_bound_linear_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:55.920524+00:00
-- url     : https://prove2.me/submissions/039c7dde-e480-42e9-83da-f400b055333a

import Mathlib
import Definitions.hex_97.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearCoordinates
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearCoordinatesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_49.hex_a8.Thm_GlobalTheory_ThetaDecay_arch_bound_pair
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n d : ℕ) (κ : Type) [Fintype κ]
    (f : Matrix (Fin n) (Fin d) (AE F E) →ₗ[AF F] (κ → AF F) × (κ → AF F)), ∃ K : ℝ, 0 ≤ K ∧
    ∀ (x : Matrix (Fin n) (Fin d) (AE F E)) (B : ℝ), 0 ≤ B →
    (∀ w k l r, ‖archAt F w ((coB F E).repr (x k l) r)‖ ≤ B) →
    ∀ w i, ‖archAt F w ((f x).1 i)‖ ≤ K * B ∧ ‖archAt F w ((f x).2 i)‖ ≤ K * B := by
  first | exact @GlobalTheory.ThetaDecay.arch_bound_pair | exact GlobalTheory.ThetaDecay.arch_bound_pair | (intros; apply GlobalTheory.ThetaDecay.arch_bound_pair <;> assumption)
end _root_.GlobalTheory.T
