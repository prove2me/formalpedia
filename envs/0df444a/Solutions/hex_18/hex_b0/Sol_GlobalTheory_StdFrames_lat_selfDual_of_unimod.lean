-- Prove2me | solution 1 for GlobalTheory.StdFrames.lat_selfDual_of_unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:55:53.054712+00:00
-- url     : https://prove2.me/submissions/5f402583-382c-4626-83ca-a09bb0b53ad5

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameIntegralGramMatrix
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_95.hex_cf.Thm_Formalism_UG_P_csDual_hform_incl
import Theorems.hex_2d.hex_d5.Thm_Formalism_UG_P_csDual_sig_mem
import Theorems.hex_d8.hex_c4.Thm_Formalism_UG_P_csDual_span
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_40.hex_9d.Thm_Formalism_UG_P_sf_single
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_HyperbolicCusp_mem_lat
import Theorems.hex_dc.hex_32.Thm_GlobalTheory_NormSum_AdLattice_incl_mem_iff
import Theorems.hex_1c.hex_da.Thm_GlobalTheory_NormSum_AdLattice_lat_span
import Theorems.hex_26.hex_6f.Thm_GlobalTheory_NormSum_AdLattice_mem_lat
import Theorems.hex_d8.hex_ab.Thm_GlobalTheory_NormSum_AdLattice_mulVec_int
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG Formalism.UG.P GlobalTheory.NormSum.AdLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.StdFrames
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (g : GL (Fin n) 𝒜)
    (hg : Unimod 𝒮 (cT (sigR σ (FiniteAdeleRing (𝓞 F) F)) g.val * J.map ι * g.val)) (y : Fin n → E) :
    y ∈ lat g ↔ ∀ x ∈ lat g, hform (σ : E →+* E) J x y ∈ (algebraMap (𝓞 E) E).range := by
  obtain ⟨hi, U', hi', hU⟩ := hg
  have hback : ∀ v : Fin n → 𝒜, g.val *ᵥ ((g⁻¹).val *ᵥ v) = v := by
    intro v; rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  constructor
  · intro hy x hx
    rw [mem_lat] at hx hy
    have h1 := csDual_hform_incl σ J x y
    rw [← hback (fun i => ι (x i)), ← hback (fun i => ι (y i)), hform_mulVec] at h1
    rw [← incl_mem_iff (F := F), ← h1]
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (mul_mem (csDual_sig_mem σ (hx i)) (hi i j)) (hy j)
  · intro hy
    rw [mem_lat]
    have key : ∀ j, ((cT (sigR σ (FiniteAdeleRing (𝓞 F) F)) g.val * J.map ι * g.val) *ᵥ
        ((g⁻¹).val *ᵥ fun i => ι (y i))) j ∈ 𝒮 := by
      intro j
      have h1 := (lat_span g (g.val *ᵥ Pi.single j 1)).2 (by
        intro k
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec, Pi.single_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _)
      have h2 := csDual_span σ J (lat g) y hy _ h1
      rwa [← hback (fun i => ι (y i)), hform_mulVec, sf_single] at h2
    intro j
    have := mulVec_int hi' key j
    rwa [mulVec_mulVec, hU, one_mulVec] at this
end GlobalTheory.StdFrames
