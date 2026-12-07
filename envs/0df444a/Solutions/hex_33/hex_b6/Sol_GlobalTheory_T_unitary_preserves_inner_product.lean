-- Prove2me | solution 1 for GlobalTheory.T.unitary_preserves_inner_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:30:28.688994+00:00
-- url     : https://prove2.me/submissions/e75c6295-d0ec-436b-a37e-0003b8c0c386

import Mathlib
import Definitions.hex_fd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPreservesInnerProduct
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPreservesInnerProductStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_ae.Thm_GlobalTheory_L2PairingPolar_pairing_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (T : Module.End ℂ ((κ → AF F) → ℂ)),
    (∀ φ ∈ schA F κ, T φ ∈ schA F κ) →
    (∀ μ : @Measure (κ → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ → ∀ φ ∈ schA F κ,
      ∫⁻ x, ‖T φ x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ) →
    ∀ μ : @Measure (κ → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ → ∀ f ∈ schA F κ, ∀ g ∈ schA F κ,
      ∫ x, T f x * starRingEnd ℂ (T g x) ∂μ = ∫ x, f x * starRingEnd ℂ (g x) ∂μ := by
  first | exact @GlobalTheory.L2PairingPolar.pairing_eq | exact GlobalTheory.L2PairingPolar.pairing_eq | (intros; apply GlobalTheory.L2PairingPolar.pairing_eq <;> assumption)
end _root_.GlobalTheory.T
