-- Prove2me | solution 1 for GlobalTheory.ThK.ComplPair.isPair_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:19:05.151817+00:00
-- url     : https://prove2.me/submissions/be7bf64f-a18d-4428-818f-0fc6a0aabb47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_4b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverseExists
import Definitions.hex_cd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSkewHermitian
import Definitions.hex_ba.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSignature
import Definitions.hex_df.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementLattice
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLattice
import Definitions.hex_7e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementCartan
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
import Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicGoodModelDescent
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c6.hex_27.Thm_GlobalTheory_AdaptedPlaneBasis_isSplitBasis_of_isAdapted
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_AdaptedPlaneDual_dual_complement
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_91.hex_3f.Thm_GlobalTheory_SkewPlaneSig_hasSig_skew_complement
import Theorems.hex_bb.hex_97.Thm_GlobalTheory_SkewPlane_cartan_compl
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_55.hex_91.Thm_GlobalTheory_ThK_Check_isPair_of_isTriple
import Theorems.hex_32.hex_c2.Thm_GlobalTheory_isLattice_complement_of_adapted_plane
import Theorems.hex_07.hex_de.Thm_GlobalTheory_plane_compl_skew
import Theorems.hex_7e.hex_65.Thm_GlobalTheory_plane_iota_leftInverse
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ComplPair
namespace GlobalTheory.ThK.ComplPair
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → G.q = 0 → 1 ≤ G.p →
      ∀ (M₁ : Model σ G.V W₁) (om₁ : Rep σ G.V W₁), M₁.IsGood B.ψ → M₁.IsWeil B.ψ X.β (X.β / X.α) om₁ →
        IsPair B M₁ X.β (X.β / X.α) om₁ (a - G.p) G.p (a + a' - G.p - 1) (G.p - 1) := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH' hq _ M₁ om₁ hM₁ hom₁
  have hP := (Check.isPair_of_isTriple hT).1
  have hW : G.W.IsSkew σ B (a + a' - G.p) G.p := by
    have h := hT.geo.hW
    rwa [hq, add_zero] at h
  obtain ⟨P, hPι⟩ := GlobalTheory.plane_iota_leftInverse F E σ B hT.base _ _ G.W W₁ H' i₀ i₁ _ _ hW hH'
  have hW₁ : W₁.IsSkew σ B (a + a' - G.p - 1) (G.p - 1) :=
    ⟨GlobalTheory.plane_compl_skew F E σ B hT.base _ _ G.W W₁ H' i₀ i₁ _ _ hW hH',
      GlobalTheory.SkewPlaneSig.hasSig_skew_complement F E σ B hT.base _ _ G.W W₁ H' i₀ i₁ _ _ hW hH' P hPι,
      GlobalTheory.isLattice_complement_of_adapted_plane F E σ B hT.base _ _ G.W W₁ H' i₀ i₁ _ _ hW hH' P hPι,
      GlobalTheory.AdaptedPlaneDual.dual_complement F E σ B hT.base _ _ G.W W₁ H' i₀ i₁ _ _ hW hH',
      GlobalTheory.SkewPlane.cartan_compl F E σ B hT.base _ _ G.W W₁ H' i₀ i₁ _ _ hW hH' P hPι,
      GlobalTheory.AdaptedPlaneBasis.isSplitBasis_of_isAdapted F E σ B hT.base _ _ G.W W₁ H' i₀ i₁ _ _ hW hH'⟩
  have hres₁ : ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range (X.β / X.α) d₁ := by
    intro u
    rw [hP.resW u, hH'.rank, pow_add, neg_one_sq, mul_one]
  exact ⟨hT.base, hT.geo.hV, hW₁, hM₁, hP.hX, hP.hW, hP.resX, hres₁, hom₁⟩
end GlobalTheory.ThK.ComplPair
