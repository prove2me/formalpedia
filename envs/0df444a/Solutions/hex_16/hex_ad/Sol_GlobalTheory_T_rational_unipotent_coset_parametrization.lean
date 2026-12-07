-- Prove2me | solution 1 for GlobalTheory.T.rational_unipotent_coset_parametrization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:42:44.351327+00:00
-- url     : https://prove2.me/submissions/c8fa2627-2f76-4830-8f86-3325b7118eb0

import Mathlib
import Definitions.hex_7a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCosetParametrization
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCosetParametrizationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_87.hex_26.Thm_GlobalTheory_ThK_IsoCoset_coset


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (x₀ : Fin n → E), form σ J x₀ x₀ = 0 → x₀ ≠ 0 →
    ∀ γ : {x : Fin n → E // x ≠ 0 ∧ form σ J x x = 0} → UA σ J, (∀ x, γ x ∈ ratU σ J ∧ mat (γ x) *ᵥ incV F x.1 = incV F x₀) →
    ∀ δ ∈ ratU σ J, ∃! x, δ * (γ x)⁻¹ ∈ ratU σ J ⊓ Subgroup.closure {g : UA σ J | mat g *ᵥ incV F x₀ = incV F x₀} := by
  first | exact @GlobalTheory.ThK.IsoCoset.coset | exact GlobalTheory.ThK.IsoCoset.coset | (intros; apply GlobalTheory.ThK.IsoCoset.coset <;> assumption)
end _root_.GlobalTheory.T
