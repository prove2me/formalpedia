-- Prove2me | solution 1 for GlobalTheory.T.skew_plane_gram_of_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:02:33.183464+00:00
-- url     : https://prove2.me/submissions/d6313d9d-394d-4f0b-8b7c-5b2ee631d216

import Mathlib
import Definitions.hex_2a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneGramOfComplement
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_65.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneGramOfComplementStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_e4.hex_c9.Thm_GlobalTheory_PlaneCompl_complement_skew
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ →
    ∀ (n n₁ : ℕ) (Y : Spc F E n) (r s : ℕ), Y.IsSkew σ B r s → ∀ (H : Plane E n n₁) (J₁ : Matrix (Fin n₁) (Fin n₁) E), n = n₁ + 2 →
      form σ Y.J H.x H.x = 0 → form σ Y.J H.y H.y = 0 → form σ Y.J H.x H.y = 1 →
      (∀ u, form σ Y.J (H.ι *ᵥ u) H.x = 0 ∧ form σ Y.J (H.ι *ᵥ u) H.y = 0) → H.ιᵀ * Y.J * H.ι.map σ = J₁ → J₁.det ≠ 0 →
      ∃ (Z : Spc F E n₁) (r₁ s₁ : ℕ), Z.J = J₁ ∧ Z.IsSkew σ B r₁ s₁ := by
  first | exact @GlobalTheory.PlaneCompl.complement_skew | exact GlobalTheory.PlaneCompl.complement_skew | (intros; apply GlobalTheory.PlaneCompl.complement_skew <;> assumption)
end _root_.GlobalTheory.T
