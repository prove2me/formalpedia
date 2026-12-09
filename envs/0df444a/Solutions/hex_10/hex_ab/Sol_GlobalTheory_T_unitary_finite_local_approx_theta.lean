-- Prove2me | solution 1 for GlobalTheory.T.unitary_finite_local_approx_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:29.253565+00:00
-- url     : https://prove2.me/submissions/759b145a-15ae-432a-91b6-a91b0d413d69

import Mathlib
import Definitions.hex_ef.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteLocalApproxTheta
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteLocalApproxThetaStatement
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ce.hex_bf.Thm_GlobalTheory_FinFactor_om_pure_factor
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E)
    (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ hf ∈ UAt σ W (fun u : AF F => u.2), ∀ h : Pl F → UA σ W.J,
      (∀ v, h v ∈ UAt σ W (evFin F v) ∧ ∀ u : AF F, At (evFin F v) u → u • mat (h v) = u • mat hf) →
      ∃ S : Finset (Pl F), ∀ T : Finset (Pl F), S ⊆ T → ∀ (f : SInf F (Fin n × Fin d))
        (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ), (∀ v, φ v ∈ SB _) → (∀ v ∉ T, φ v = M.vac v) →
        ∃ φ₁ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ,
          (∀ v, φ₁ v ∈ SB _ ∧ Acts (evFin F v) (om (1, h v)) (φ v) (φ₁ v)) ∧ (∀ v ∉ T, φ₁ v = M.vac v) ∧
          om (1, hf) (pure f φ) = pure f φ₁ := by
  first | exact @GlobalTheory.FinFactor.om_pure_factor | exact GlobalTheory.FinFactor.om_pure_factor | (intros; apply GlobalTheory.FinFactor.om_pure_factor <;> assumption)
end _root_.GlobalTheory.T
