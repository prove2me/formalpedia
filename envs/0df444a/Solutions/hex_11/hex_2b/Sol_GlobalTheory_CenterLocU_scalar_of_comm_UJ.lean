-- Prove2me | solution 1 for GlobalTheory.CenterLocU.scalar_of_comm_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:15:06.198055+00:00
-- url     : https://prove2.me/submissions/68fe8f06-bb0b-4a7a-9b10-15c6c004f18c

import Mathlib
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Placed
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_6f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterLocalUnitaryGroupFinitePlaceScalar
import Theorems.hex_39.hex_12.Thm_GlobalTheory_CenterLocU_cayley_unitary
import Theorems.hex_fb.hex_d9.Thm_GlobalTheory_CenterLocU_comm_of_comm_cayley
import Theorems.hex_c1.hex_09.Thm_GlobalTheory_CenterLocU_comm_of_comm_skew
import Theorems.hex_5c.hex_13.Thm_GlobalTheory_CenterLocU_exists_nat_isUnit_sub
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.CenterLocU
open Matrix Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CenterLocU
theorem _root_.solution (K : Type) [Field K] [CharZero K] [Algebra K A] [FiniteDimensional K A]
    (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) (J : Matrix n n A) (hJ : cT σ J = J) (hJu : IsUnit J.det)
    (δ : A) (hδ : IsUnit δ) (hδσ : σ δ = -δ) (g : Matrix n n A)
    (hg : ∀ h ∈ UJ σ J, g * (h : Matrix n n A) = (h : Matrix n n A) * g) :
    ∃ c : A, g = c • (1 : Matrix n n A) := by
  have h2 : IsUnit (2 : A) := by
    have : (2 : A) = algebraMap K A 2 := (map_ofNat (algebraMap K A) 2).symm
    rw [this]; exact (IsUnit.mk0 (2 : K) two_ne_zero).map _
  have hskew : ∀ B : Matrix n n A, cT σ B * J + J * B = 0 → g * B = B * g := by
    intro B hB
    obtain ⟨m, hm, hU⟩ := exists_nat_isUnit_sub K B
    have hUd := (Matrix.isUnit_iff_isUnit_det _).1 hU
    have hV1 : ((m : A) • (1 : Matrix n n A) - B) * ((m : A) • (1 : Matrix n n A) - B)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hUd
    have hV2 : ((m : A) • (1 : Matrix n n A) - B)⁻¹ * ((m : A) • (1 : Matrix n n A) - B) = 1 :=
      Matrix.nonsing_inv_mul _ hUd
    have hC := cayley_unitary σ J B _ (m : A) (map_natCast σ m) hB hV1
    have hWC : (J⁻¹ * cT σ (((m : A) • (1 : Matrix n n A) + B) * ((m : A) • (1 : Matrix n n A) - B)⁻¹) * J) *
        (((m : A) • (1 : Matrix n n A) + B) * ((m : A) • (1 : Matrix n n A) - B)⁻¹) = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (cT σ _), hC, Matrix.nonsing_inv_mul J hJu]
    let Cu : GL n A := ⟨_, _, mul_eq_one_comm.1 hWC, hWC⟩
    have hCm : Cu ∈ UJ σ J := hC
    have h2m : IsUnit (2 * (m : A)) := by
      have : (2 * (m : A)) = algebraMap K A (2 * m) := by rw [map_mul, map_ofNat, map_natCast]
      rw [this]; exact (IsUnit.mk0 _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hm))).map _
    exact comm_of_comm_cayley g B _ (m : A) h2m hV1 hV2 (hg Cu hCm)
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := g)
    (fun i j _ => (comm_of_comm_skew σ hσ J hJ hJu h2 δ hδ hδσ g hskew _).symm)
  exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
end GlobalTheory.CenterLocU
