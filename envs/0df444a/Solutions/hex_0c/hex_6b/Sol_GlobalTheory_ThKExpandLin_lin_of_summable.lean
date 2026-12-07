-- Prove2me | solution 1 for GlobalTheory.ThKExpandLin.lin_of_summable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:00:13.921661+00:00
-- url     : https://prove2.me/submissions/1589140e-320d-4d27-9cc6-ae224e5c18f6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneEquivariantStatement
import Definitions.hex_5f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneInjective
import Theorems.hex_f8.hex_95.Thm_GlobalTheory_ThKExpandLin_rho_add
import Theorems.hex_d4.hex_5e.Thm_GlobalTheory_ThKExpandLin_rho_smul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_28.hex_31.Thm_GlobalTheory_HeisSchA_rho_mem_schA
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
noncomputable section
open GlobalTheory GlobalTheory.ThKExpandLin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThKExpandLin
theorem _root_.solution {ι : Type} (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ)
    (e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁) (he : ∀ Φ ∈ schA F (Fin n × Fin d), e₀ Φ ∈ schA F (Fin n × Fin d₁))
    (u : ι → Matrix (Fin n) (Fin d) (AE F E))
    (hs : ∀ Ψ ∈ schA F (Fin n × Fin d), Summable fun ξ => thetaSum F (e₀ (M.co.rho ψ (u ξ) Ψ))) :
    (∀ Ψ ∈ schA F (Fin n × Fin d), ∀ Ψ' ∈ schA F (Fin n × Fin d),
      (∑' ξ, thetaSum F (e₀ (M.co.rho ψ (u ξ) (Ψ + Ψ')))) =
        (∑' ξ, thetaSum F (e₀ (M.co.rho ψ (u ξ) Ψ))) + ∑' ξ, thetaSum F (e₀ (M.co.rho ψ (u ξ) Ψ'))) ∧
    ∀ c : ℂ, ∀ Ψ : Fn F n d,
      (∑' ξ, thetaSum F (e₀ (M.co.rho ψ (u ξ) (c • Ψ)))) = c * ∑' ξ, thetaSum F (e₀ (M.co.rho ψ (u ξ) Ψ)) := by
  refine ⟨fun Ψ hΨ Ψ' hΨ' => ?_, fun c Ψ => ?_⟩
  · have h : ∀ ξ, thetaSum F (e₀ (M.co.rho ψ (u ξ) (Ψ + Ψ'))) =
        thetaSum F (e₀ (M.co.rho ψ (u ξ) Ψ)) + thetaSum F (e₀ (M.co.rho ψ (u ξ) Ψ')) := fun ξ => by
      rw [rho_add, map_add]
      exact GlobalTheory.WeilM.thetaSum_add F (he _ (GlobalTheory.HeisSchA.rho_mem_schA M ψ hψ _ Ψ hΨ))
        (he _ (GlobalTheory.HeisSchA.rho_mem_schA M ψ hψ _ Ψ' hΨ'))
    rw [tsum_congr h]
    exact (hs Ψ hΨ).tsum_add (hs Ψ' hΨ')
  · have h : ∀ ξ, thetaSum F (e₀ (M.co.rho ψ (u ξ) (c • Ψ))) = c * thetaSum F (e₀ (M.co.rho ψ (u ξ) Ψ)) := fun ξ => by
      rw [rho_smul, map_smul]
      exact GlobalTheory.WeilM.thetaSum_smul F c _
    rw [tsum_congr h, tsum_mul_left]
end GlobalTheory.ThKExpandLin
