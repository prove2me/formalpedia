-- Prove2me | solution 1 for GlobalTheory.T.unipotent_invariant_functional_two_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:26.262257+00:00
-- url     : https://prove2.me/submissions/296eb21a-4c41-4814-9fa9-4799e837c216

import Mathlib
import Definitions.hex_e8.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDim
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_a1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDimStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_25.hex_23.Thm_GlobalTheory_FullRankCoinv_JacReduce_jac_reduce
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (ν : kˣ →* ℂˣ), 1 ≤ n → 2 * n < d → GlobalTheory.SmGL.IsSmoothChar ν → GlobalTheory.SmGL.IsUnitaryChar ν →
  ∀ ℓ : (GL (Fin d) k → ℂ) →ₗ[ℂ] ℂ,
    (∀ u : GL (Fin d) k, GlobalTheory.JacBlock₂.IsUnipStd u → ∀ f ∈ GlobalTheory.FullRankCoinv.indSp k n d ν, ℓ (fun h => f (h * u)) = ℓ f) →
    ∀ f ∈ GlobalTheory.FullRankCoinv.indSp k n d ν, ∃ p q : ℂ, ∀ x : kˣ,
      ℓ (fun h => f (h * GlobalTheory.JacBlock₂.diagFirst x)) = p + q * (((ν x)⁻¹ : ℂˣ) : ℂ) * GlobalTheory.SplitFlip.apow x (((d : ℂ) - 2 * (n : ℂ)) / 2)) → (GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (ν : kˣ →* ℂˣ), 1 ≤ n → 2 * n < d → GlobalTheory.SmGL.IsSmoothChar ν → GlobalTheory.SmGL.IsUnitaryChar ν →
  ∀ Λ₀ : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ,
    (∀ (g : GL (Fin n) k), ∀ Ψ ∈ SB (Matrix (Fin n) (Fin d) k), Λ₀ (GlobalTheory.FullRankCoinv.lact ν g Ψ - Ψ) = 0) →
    (∀ u : GL (Fin d) k, GlobalTheory.JacBlock₂.IsUnipStd u → ∀ Ψ ∈ SB (Matrix (Fin n) (Fin d) k), Λ₀ (fun Y => Ψ (Y * u.1)) = Λ₀ Ψ) →
    (∀ Ψ ∈ SB (Matrix (Fin n) (Fin d) k), ∃ Ψ₀ ∈ GlobalTheory.FullRankCoinv.fullRk k n d,
      Ψ - Ψ₀ ∈ Submodule.span ℂ {z | ∃ (g : GL (Fin n) k) (Ψ' : Matrix (Fin n) (Fin d) k → ℂ),
        Ψ' ∈ SB (Matrix (Fin n) (Fin d) k) ∧ z = GlobalTheory.FullRankCoinv.lact ν g Ψ' - Ψ'}) →
    ∀ Ψ ∈ SB (Matrix (Fin n) (Fin d) k), ∃ p q : ℂ, ∀ x : kˣ,
      Λ₀ (fun Y => Ψ (Y * (GlobalTheory.JacBlock₂.diagFirst x).1)) = p + q * (((ν x)⁻¹ : ℂˣ) : ℂ) * GlobalTheory.SplitFlip.apow x (((d : ℂ) - 2 * (n : ℂ)) / 2)) := by
  first | exact @GlobalTheory.FullRankCoinv.JacReduce.jac_reduce | exact GlobalTheory.FullRankCoinv.JacReduce.jac_reduce | (intros; apply GlobalTheory.FullRankCoinv.JacReduce.jac_reduce <;> assumption)
end _root_.GlobalTheory.T
