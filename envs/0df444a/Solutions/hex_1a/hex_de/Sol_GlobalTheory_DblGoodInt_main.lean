-- Prove2me | solution 1 for GlobalTheory.DblGoodInt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:35:17.061584+00:00
-- url     : https://prove2.me/submissions/f16d2c7c-b36c-43c1-98a7-97b72985c41f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_7c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapPartRightEquivariant
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_25.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwineStatement
import Definitions.hex_c8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameConjMapStatement
import Definitions.hex_bd.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRightStatement
import Definitions.hex_6f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartLeftStatement
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartzStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectivePairStatement
import Definitions.hex_2a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierRightIsometryL2Statement
import Definitions.hex_d7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierLeftIsometryL2Statement
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationAutomorphismCommutesSchwartzStatement
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectivePairedModels
import Theorems.hex_16.hex_04.Thm_GlobalTheory_DblGoodInt_hasDbl_of
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_a7.hex_69.Thm_GlobalTheory_StdCharFromIsStd_norm_psi
import Theorems.hex_96.hex_8f.Thm_GlobalTheory_StdCharWeilDatum_norm_psi
import Theorems.hex_fc.hex_82.Thm_GlobalTheory_T_evaluation_automorphism_commutes_schwartz
import Theorems.hex_d5.hex_c6.Thm_GlobalTheory_T_evaluation_good_models_intertwine
import Theorems.hex_32.hex_5b.Thm_GlobalTheory_T_schroedinger_preserves_adelic_schwartz
import Theorems.hex_49.hex_94.Thm_GlobalTheory_T_weil_eigen_bijective_pair
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open GlobalTheory.DoublingEv
open scoped Matrix ENNReal
noncomputable section
open GlobalTheory GlobalTheory.DblGoodInt
namespace GlobalTheory.DblGoodInt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ M₁ : Model σ X W, M₁.IsGood B.ψ → ∀ e : Fn F n d →ₗ[ℂ] Fn F n d, IsEv B M M₁ 1 1 ∅ e → Set.BijOn e (schA F (Fin n × Fin d) : Set _) (schA F (Fin n × Fin d) : Set _) →
    ∀ T : Fn F n d ≃ₗ[ℂ] Fn F n d, (∀ Φ ∈ schA F (Fin n × Fin d), T Φ = e Φ) →
      HasDbl (cA σ) (adeleClass F) B.ψ (-1) (incM F X.J) (incM F W.J) M.co M₁.co T := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hpair M₁ hM₁ e hev hbij T hTe
  have h1 : incM F (1 : Matrix (Fin n) (Fin n) E) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have h1' : incM F (1 : Matrix (Fin d) (Fin d) E) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hTame : IsTame F T.toLinearMap := by
    intro g hg
    obtain ⟨ι, _, P, g', hg', hP⟩ :=
      GlobalTheory.T.evaluation_good_models_intertwine F E σ B n d n d X W X W M M₁ 1 1 _ e hpair.good hM₁ hev g hg
    exact ⟨ι, inferInstance, P, g', hg', fun f => by
      rw [LinearEquiv.coe_coe, hTe _ (Submodule.subset_span ⟨f, g, hg, rfl⟩)]
      exact hP f⟩
  refine hasDbl_of B.ψ (GlobalTheory.StdCharFromIsStd.norm_psi hpair.base.std) M.co M₁.co T hTame
    (GlobalTheory.T.evaluation_automorphism_commutes_schwartz F E σ B n d X W M M₁ hpair.good hM₁ e hev hbij T hTe) (fun w Φ hΦ => ?_) (fun μ hμ => ?_)
  · have hm : M.co.rho B.ψ w Φ ∈ schA F (Fin n × Fin d) := GlobalTheory.T.schroedinger_preserves_adelic_schwartz F B.ψ hpair.base.std _ (M.co.e w) Φ hΦ
    have := hev.Heisenberg₂ w Φ hΦ
    rw [h1, h1', Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at this
    rw [hTe _ hm, hTe _ hΦ, this]
  · obtain ⟨k, hk⟩ := GlobalTheory.T.weil_eigen_bijective_pair F E σ B n d X W M χX χW om r s r' s' hpair M₁ hM₁ e hev hbij μ hμ
    exact ⟨k, fun Φ hΦ => by rw [hTe Φ hΦ]; exact hk Φ hΦ⟩
end GlobalTheory.DblGoodInt
