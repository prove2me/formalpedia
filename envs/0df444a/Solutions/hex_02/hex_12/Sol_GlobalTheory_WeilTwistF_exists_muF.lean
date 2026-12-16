-- Prove2me | solution 1 for GlobalTheory.WeilTwistF.exists_muF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:45:41.80783+00:00
-- url     : https://prove2.me/submissions/3d550dd4-f401-453d-a320-10670704e1eb

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjStabilizersSelfDualLatticesUnramified
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTwistByHeckeCharactersTrivialBase
import Theorems.hex_2b.hex_0a.Thm_GlobalTheory_WeilTwistF_det_norm
import Theorems.hex_cc.hex_e1.Thm_GlobalTheory_WeilTwistF_exists_root
import Theorems.hex_95.hex_b3.Thm_GlobalTheory_WeilTwistF_root_uniq
import Theorems.hex_94.hex_f5.Thm_GlobalTheory_WeilTwistF_root_mul
import Theorems.hex_c3.hex_75.Thm_GlobalTheory_WeilTwistF_root_rat
import Theorems.hex_84.hex_d0.Thm_GlobalTheory_WeilTwistF_root_near
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_5c.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_isTopRing
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_b0.hex_a8.Thm_GlobalTheory_Mem_LevFin_root_mul
import Theorems.hex_79.hex_92.Thm_GlobalTheory_Published_Landherr_det_norm
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_51.Thm_GlobalTheory_SplitPlace_exists_root
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.WeilTwistF
open MeasureTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.WeilTwistF
theorem _root_.solution (hcm : IsCMExt F E σ) (hun : Algebra.Unramified (𝓞 F) (𝓞 E)) (hJ : J.det ≠ 0)
    (ν : (AEF F E)ˣ →* Circle) (hν : IsHeckeCharF ν) (hF : ∀ a, ν (idFF F E a) = 1) :
    ∃ m : GAF σ J →* Circle, (∀ g x, IsRootF σ J g x → m g = ν x) ∧ (∀ γ ∈ GQF σ J, m γ = 1) ∧ Continuous m := by
  choose r hr using fun g : GAF σ J => exists_root hcm hJ g
  have hval : ∀ g x, IsRootF σ J g x → ν (r g) = ν x := by
    intro g x hx
    obtain ⟨a, ha⟩ := root_uniq hcm (hr g) hx
    rw [ha, map_mul, hF, mul_one]
  have hm : ∀ g g', ν (r (g * g')) = ν (r g) * ν (r g') := by
    intro g g'
    rw [hval _ _ (root_mul (hr g) (hr g')), map_mul]
  let m : GAF σ J →* Circle := MonoidHom.mk' (fun g => ν (r g)) hm
  have hmv : ∀ g x, IsRootF σ J g x → m g = ν x := hval
  have hcont : Continuous m := by
    haveI := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA σ J
    haveI := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.isTopRing (F := F) (E := E)
    refine continuous_of_continuousAt_one m ?_
    intro U hU
    rw [map_one] at hU
    have hW : ν ⁻¹' U ∈ 𝓝 (1 : (AEF F E)ˣ) := hν.1.continuousAt.preimage_mem_nhds (by rwa [map_one])
    obtain ⟨N, hN, hNW⟩ := root_near (σ := σ) hcm hun _ hW
    have hdc : Continuous fun g : GAF σ J => Matrix.GeneralLinearGroup.det (matHomF σ J g) :=
      Matrix.GeneralLinearGroup.continuous_det.comp continuous_subtype_val
    have hN' : (fun g : GAF σ J => Matrix.GeneralLinearGroup.det (matHomF σ J g)) ⁻¹' N ∈ 𝓝 (1 : GAF σ J) :=
      hdc.continuousAt.preimage_mem_nhds (by rwa [map_one, map_one])
    refine Filter.mem_map.2 (Filter.mem_of_superset hN' ?_)
    intro g hg
    obtain ⟨x, hxW, hx⟩ := hNW _ hg (det_norm hJ g)
    show m g ∈ U
    rw [hmv g x hx]
    exact hxW
  refine ⟨m, hmv, fun γ hγ => ?_, hcont⟩
  obtain ⟨x, hx⟩ := root_rat hcm hJ γ hγ
  exact (hmv γ _ hx).trans (hν.2 x)
end GlobalTheory.WeilTwistF
