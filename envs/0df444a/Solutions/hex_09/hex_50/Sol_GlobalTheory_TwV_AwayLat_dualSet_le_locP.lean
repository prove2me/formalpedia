-- Prove2me | solution 1 for GlobalTheory.TwV.AwayLat.dualSet_le_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:49.908019+00:00
-- url     : https://prove2.me/submissions/3270ed82-90ed-44bc-b600-05072e4c3b27

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_3f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsTer
import Definitions.hex_00.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDecorationAgreeBelow
import Theorems.hex_12.hex_42.Thm_GlobalTheory_TwV_AwayLat_hform_smul_right
import Theorems.hex_1d.hex_bd.Thm_GlobalTheory_TwV_AwayLat_hform_smul_left
import Theorems.hex_c5.hex_58.Thm_GlobalTheory_TwV_AwayLat_hform_add_left
import Theorems.hex_df.hex_39.Thm_GlobalTheory_TwV_AwayLat_hform_zero_left
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_e6.hex_77.Thm_Formalism_L2_Col_DecoSet_SameOn_smul
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Ker_IntOff_add
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_77.hex_1d.Thm_Formalism_L2_Ker_TorS_add
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5e.hex_30.Thm_GlobalTheory_LatticeStabLocal_IsComb_add
import Theorems.hex_dd.hex_cd.Thm_GlobalTheory_LatticeStabLocal_IsComb_smul
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_TwU_DatLoc_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AwayLat
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TwV.AwayLat
theorem _root_.solution {n : ℕ} (σ : E →+* E) (e : 𝓞 E ≃+* 𝓞 E)
    (he : ∀ t : 𝓞 E, σ (algebraMap (𝓞 E) E t) = algebraMap (𝓞 E) E (e t))
    (J : Matrix (Fin n) (Fin n) E) {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} (hf : Module.Finite (𝓞 E) Λ')
    (I I' : Ideal (𝓞 E)) [I.IsPrime] [I'.IsPrime] (hI : ∀ t, t ∉ I' → e t ∉ I) (h : Λ' ≤ Formalism.HermitianLatticesTheory.localization₂ I' Λ) :
    Formalism.BasicNotions.dualSet σ J Λ ⊆ Formalism.HermitianLatticesTheory.localization₂ I (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet σ J Λ')) := by
  classical
  intro y hy
  obtain ⟨G, hG⟩ := Module.Finite.iff_fg.1 hf
  have ht : ∀ g ∈ G, ∃ t : 𝓞 E, t ∉ I' ∧ t • g ∈ Λ := fun g hg => by
    obtain ⟨t, ht, htg⟩ := h (hG ▸ Submodule.subset_span hg)
    exact ⟨t, ht, htg⟩
  choose! t ht1 ht2 using ht
  refine ⟨∏ g ∈ G, e (t g), fun hmem => ?_, Submodule.subset_span ?_⟩
  · obtain ⟨g, hg, hgI⟩ := (Ideal.IsPrime.prod_mem_iff (p := I)).1 hmem
    exact hI _ (ht1 g hg) hgI
  · intro z hz
    rw [← hG] at hz
    induction hz using Submodule.span_induction with
    | mem g hg =>
      rw [hform_smul_right, ← Finset.mul_prod_erase G _ hg, map_mul, mul_assoc, ← he, mul_left_comm, ← hform_smul_left]
      obtain ⟨r, hr⟩ := hy _ (ht2 g hg)
      rw [← hr, ← map_mul]
      exact ⟨_, rfl⟩
    | zero => rw [hform_zero_left]; exact ⟨0, map_zero _⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨r', hr'⟩ := hx'
      rw [hform_add_left, ← hr, ← hr', ← map_add]
      exact ⟨_, rfl⟩
    | smul c x _ hx =>
      obtain ⟨r, hr⟩ := hx
      rw [hform_smul_left, he, ← hr, ← map_mul]
      exact ⟨_, rfl⟩
end GlobalTheory.TwV.AwayLat
