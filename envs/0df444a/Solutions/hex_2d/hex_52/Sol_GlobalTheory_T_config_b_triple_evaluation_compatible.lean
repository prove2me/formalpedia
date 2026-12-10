-- Prove2me | solution 1 for GlobalTheory.T.config_b_triple_evaluation_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:13:01.043054+00:00
-- url     : https://prove2.me/submissions/165420bd-3000-4813-adff-77311ae7a182

import Mathlib
import Definitions.hex_8c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleEvaluationCompatible
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleEvaluationCompatibleStatement
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a9.hex_67.Thm_GlobalTheory_ThK_EvUniqB_uniq
import Theorems.hex_fc.hex_9e.Thm_PI_KoszulExact_uniq
import Theorems.hex_d8.hex_27.Thm_PI_StabSplit_Alg_uniq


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ S : Fn F (b + 2) (a + (b + 2)) →ₗ[ℂ] Fn F b (a + b),
      (∀ Φ ∈ schA F (Fin (b + 2) × Fin (a + (b + 2))), S Φ ∈ schA F (Fin b × Fin (a + b))) →
      (∀ z, ∀ Φ ∈ schA F (Fin (b + 2) × Fin (a + (b + 2))),
        S (G.M'.co.rho B.ψ (incM F H.ι * z * (incM F H'.ι)ᵀ) Φ) = G₁.M'.co.rho B.ψ z (S Φ)) →
      (∀ u ∈ isoB H H', ∀ Φ ∈ schA F (Fin (b + 2) × Fin (a + (b + 2))), S (G.M'.co.rho B.ψ u Φ) = S Φ) →
      (∃ (ei : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)))
        (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (a + b) → Fv F v) → ℂ),
        (∀ v, ev v (G.M'.vac v) = G₁.M'.vac v ∧ (SB _).map (ev v) = SB _) ∧
        ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) → S (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
      ∃ c : ℂ, ∀ Φ ∈ schA F (Fin (b + 2) × Fin (a + (b + 2))), S Φ = c • e' Φ := by
  first | exact @GlobalTheory.ThK.EvUniqB.uniq | exact GlobalTheory.ThK.EvUniqB.uniq | (intros; apply GlobalTheory.ThK.EvUniqB.uniq <;> assumption)
end _root_.GlobalTheory.T
