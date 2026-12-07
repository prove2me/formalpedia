-- Prove2me | solution 1 for GlobalTheory.DoubledFlatDiag.flatOf_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:34.386097+00:00
-- url     : https://prove2.me/submissions/cc58a377-1969-4d1b-850c-f3acc2b42b49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_ee.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarScalingLinearEquivUnit
import Definitions.hex_ad.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterAndTranslationCoordsSurjectiv
import Definitions.hex_44.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfDiag
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_75.hex_4d.Thm_GlobalTheory_Doubling_IsIwasawa_indLaw_flatSec
import Theorems.hex_46.hex_af.Thm_GlobalTheory_Doubling_keepsDiag_blkMat
import Theorems.hex_61.hex_f2.Thm_GlobalTheory_Doubling_mem_degPSOf
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_33.hex_1e.Thm_GlobalTheory_FlipOnto_det_ne_zero_of_isSkew
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_8b.hex_c5.Thm_GlobalTheory_LeviModulus_CharVec_absE_det_eq_one
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.val_aOf



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DoubledFlatDiag
namespace GlobalTheory.DoubledFlatDiag
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (Xs : Spc F E n) (W : Spc F E d) (M : Model σ Xs W) (χX χW : Chr F E) (om : Rep σ Xs W) (r s' r₁ s₁ : ℕ),
    IsPair B M χX χW om r s' r₁ s₁ → 1 ≤ d →
    ∀ W₂ : Spc F E (d + d), W₂.J = dblGram finSumFinEquiv W.J → W₂.L = sumLat finSumFinEquiv W.L W.L →
    (∀ w, W₂.θ w = blkMat finSumFinEquiv (W.θ w) (-W.θ w)) →
    ∀ i : UA σ W.J × UA σ W.J →* UA σ W₂.J, (∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h')) →
    ∀ K : Subgroup (UA σ W₂.J), IsStab B K → IwasawaOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K →
    ∀ φ₀ ∈ degPSOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K χX (((n : ℂ) - (d : ℂ)) / 2),
    (∀ s : ℂ, (d : ℝ) / 2 < s.re →
        GlobalTheory.AutomorphicL2Unitary.LeftInv ((siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) ⊓ ratU σ W₂.J) (flatOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K φ₀ (((n : ℂ) - (d : ℂ)) / 2) s) ∧
        ∀ g, GlobalTheory.Eis.CosetConv (siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) (ratU σ W₂.J) (flatOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K φ₀ (((n : ℂ) - (d : ℂ)) / 2) s) g) →
    ∀ μ : Measure (UA σ W.J), μ.IsHaarMeasure →
    ∀ (s : ℂ) (h : UA σ W.J) (y : UA σ W₂.J),
      (flatOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K φ₀ (((n : ℂ) - (d : ℂ)) / 2) s) (i (h, h) * y) = ((χX (Matrix.GeneralLinearGroup.det h.1) : Circle) : ℂ) * (flatOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K φ₀ (((n : ℂ) - (d : ℂ)) / 2) s) y := by
  intro _ F E _ _ _ _ _ σ B n d Xs W M χX χW om r s' r₁ s₁ hP _ W₂ _ _ _ i hi K _ hIw φ₀ hφ₀ _ μ _ s h y
  have hJ : W.J.det ≠ 0 := GlobalTheory.FlipOnto.det_ne_zero_of_isSkew hP.skew
  have hiP : ∀ h : UA σ W.J, i (h, h) ∈ siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype := fun h => by
    rw [mem_siegelOf]
    change KeepsDiag finSumFinEquiv (mat (i (h, h)))
    rw [hi]
    exact (keepsDiag_blkMat finSumFinEquiv).2 rfl
  have haOf : ∀ h : UA σ W.J, aOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype ⟨i (h, h), hiP h⟩ =
      Matrix.GeneralLinearGroup.det h.1 := fun h => by
    apply Units.ext
    rw [val_aOf]
    change (leviMat finSumFinEquiv (mat (i (h, h)))).det = _
    rw [hi, leviMat_blkMat]
    rfl
  have hδ1 : ∀ h : UA σ W.J,
      absAOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) ⟨i (h, h), hiP h⟩ = 1 := fun h => by
    change absE F E (aOf _ _ _) = 1
    rw [haOf]
    exact GlobalTheory.LeviModulus.CharVec.absE_det_eq_one σ hJ h
  have hl : IndLaw (absAOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E))
      (χX.comp (aOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype))
      (((n : ℂ) - (d : ℂ)) / 2 + (Fintype.card (Fin d) : ℂ) / 2) φ₀ := ((mem_degPSOf).1 hφ₀).1
  have := (IsIwasawa.indLaw_flatSec hIw hl s) ⟨i (h, h), hiP h⟩ y
  rw [hδ1, GlobalTheory.Doubling.npow, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow, mul_one] at this
  change flatSec _ _ _ _ _ _ = _ * flatSec _ _ _ _ _ _
  rw [this, MonoidHom.comp_apply, haOf]
end GlobalTheory.DoubledFlatDiag
