-- Prove2me | solution 1 for GlobalTheory.ThK.EvFactor.unique_isoA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:17:24.743403+00:00
-- url     : https://prove2.me/submissions/c0104145-25ba-42c5-a74d-20d7c8bb5394

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRelG
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_e7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlane
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_3e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceMemSpanPureTensorsStatement
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedModelCompatibleStatement
import Definitions.hex_f8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianDimStatement
import Definitions.hex_de.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelFunctionalEvalStatement
import Definitions.hex_4a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAEigen
import Theorems.hex_68.hex_c8.Thm_GlobalTheory_ThK_EvFactor_finRelG_of_isEv
import Theorems.hex_17.hex_64.Thm_GlobalTheory_ThK_EvFactor_infRelG_of_isEv
import Theorems.hex_33.hex_17.Thm_GlobalTheory_ThK_EvFactor_eq_smul_of_loc
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_a0.hex_c9.Thm_GlobalTheory_T_double_adapted_lagrangian_dim
import Theorems.hex_72.hex_ea.Thm_GlobalTheory_T_double_adapted_model_compatible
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvFactor
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.EvFactor
theorem _root_.solution (hP : GlobalTheory.FunPr.Hypotheses₂) {B : Base F E} {n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ : ℕ} {X : Spc F E n}
    {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {H : Plane E n n₁} {H' : Plane E d d₁} {M : Model σ X W}
    {M₁ : Model σ X₁ W₁} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s') (hM : M.IsGood B.ψ)
    (hH : H.IsAdapted σ B X X₁ j₀ j₁) (hH' : H'.IsAdapted σ B W W₁ i₀ i₁) (hM₁ : M₁.IsGood B.ψ)
    {e e' : Fn F n d →ₗ[ℂ] Fn F n₁ d₁} (he : IsEv B M M₁ H.ι H'.ι (isoA H H') e)
    (he' : IsEv B M M₁ H.ι H'.ι (isoA H H') e') :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ Ψ ∈ schA F (Fin n × Fin d), e' Ψ = c • e Ψ := by
  obtain ⟨ei, ev, hei, hev, hloc⟩ := he.loc
  obtain ⟨ei', ev', hei', hev', hloc'⟩ := he'.loc
  have hfin : ∀ v, ∀ φ ∈ SB (Fin n × Fin d → Fv F v), ev' v φ = ev v φ := fun v φ hφ =>
    GlobalTheory.T.double_adapted_model_compatible hP F E σ B n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ X W X₁ W₁ H H' M M₁ hB hX hW hM hH hH' hM₁ v (ev v) (ev' v)
      (finRelG_of_isEv hM hM₁ he ei ev hei hev hloc v) (finRelG_of_isEv hM hM₁ he' ei' ev' hei' hev' hloc' v)
      (hev v).2 (hev' v).2 (hev v).1 (hev' v).1 φ hφ
  obtain ⟨c, hc⟩ := GlobalTheory.T.double_adapted_lagrangian_dim hP F E σ B n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ X W X₁ W₁ H H' M M₁ hB hX hW hM hH hH' hM₁ ei ei' hei
    (infRelG_of_isEv hM hM₁ he ei ev hev hloc) (infRelG_of_isEv hM hM₁ he' ei' ev' hev' hloc')
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hei' (by rw [hc, zero_smul])
  exact ⟨c, hc0, eq_smul_of_loc hM hloc hloc' hc hfin⟩
end GlobalTheory.ThK.EvFactor
