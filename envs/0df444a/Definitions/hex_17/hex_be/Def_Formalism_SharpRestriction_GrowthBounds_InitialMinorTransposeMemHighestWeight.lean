-- Prove2me | Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
-- name    : Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:18.838212+00:00
-- url     : https://prove2.me/theorems/17be93d1-9b4b-5bf3-8337-04808caf1c9a
-- title:
--   Initial Minor Transpose Mem Highest Weight
-- statement:
--   Definitions and structural lemmas for Initial Minor Transpose Mem Highest Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/InitialMinorTransposeMemHighestWeight.lean

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_b0.hex_cb.Thm_Formalism_GM_ProgressionMeanBounds_swap
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.Joints.F6
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
end Formalism.MainNotions.G.Joints.F6
end
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
namespace Formalism.MainNotions.G.Joints.F7
open Formalism.MainNotions.G.Joints Formalism.MainNotions.G.GLWeightTheory
section Abstract
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
end Abstract
section Pol
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n] (LL : Letters ι)
end Pol
section Clauses
variable (D : Formalism.BasicNotions.D7) (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (S0 : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] (LL : Letters ι) (N : ℕ)
  (Ss : Fin N → Set ι) (hmono : Monotone Ss)
  (ee : Fin N → (Fin n → ℤ) → Module.End (KK O) (MvPolynomial (ι × Fin n) (KK O)))
  (hee : ∀ i lam, IsIsoProj (glOps (KK O) n LL (Ss i)) lam (ee i lam))
include D S0 hG hmono hee
end Clauses
end Formalism.MainNotions.G.Joints.F7
end
section
open Filter Topology Finset
namespace Formalism.MainNotions.G.Joints.F1
variable (p : ℕ) [Fact p.Prime]
noncomputable def L (u : ℚ_[p]) : ℚ_[p] := ∑' k : ℕ, (-1 : ℚ_[p]) ^ k * u ^ (k + 1) / ((k : ℚ_[p]) + 1)
end Formalism.MainNotions.G.Joints.F1
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.F2
open Formalism.MainNotions.G Formalism.MainNotions.tableLineDegreeFive Finset
end Formalism.MainNotions.G.Joints.F2
end
noncomputable section
open Finset
namespace Formalism.MainNotions.G.Joints.F3
open Formalism.MainNotions.tableLineDegreeFive
end Formalism.MainNotions.G.Joints.F3
end
noncomputable section
open Finset
namespace Formalism.MainNotions.G.Joints.F4
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.tableLineDegreeFive Formalism.MainNotions.G.GLWeightTheory
end Formalism.MainNotions.G.Joints.F4
end
noncomputable section
open Finset
namespace Formalism.MainNotions.G.Joints.F5
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.tableLineDegreeFive
end Formalism.MainNotions.G.Joints.F5
end
namespace Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G
end Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G Formalism.MainNotions.tableLineDegreeFive
end Formalism.MainNotions.G.Joints
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
section GlobalTheory
variable {A A' : Type} [CommRing A] [CommRing A'] {n : ℕ}
def kr_blk (W : Fin n → A) (Dm : Matrix (Fin n) (Fin n) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
  fun i j => Fin.cases (motive := fun _ => A) (Fin.cases (motive := fun _ => A) 1 W j)
    (fun i' => Fin.cases (motive := fun _ => A) 0 (fun j' => Dm i' j') j) i
def kr_lowM (γ : A) (v : Fin n → A) (b' : Matrix (Fin n) (Fin n) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
  fun i j => Fin.cases (motive := fun _ => A) (Fin.cases (motive := fun _ => A) γ (fun _ => 0) j)
    (fun i' => Fin.cases (motive := fun _ => A) (v i') (fun j' => b' i' j') j) i
variable (W : Fin n → A) (Dm : Matrix (Fin n) (Fin n) A) (γ : A) (v : Fin n → A) (b' : Matrix (Fin n) (Fin n) A)
@[simp] theorem blk_00 : kr_blk W Dm 0 0 = 1 := rfl
@[simp] theorem blk_0s (j : Fin n) : kr_blk W Dm 0 j.succ = W j := rfl
@[simp] theorem cornerScalarBlockMatrix_apply_succ_zero (i : Fin n) : kr_blk W Dm i.succ 0 = 0 := rfl
@[simp] theorem blk_ss (i j : Fin n) : kr_blk W Dm i.succ j.succ = Dm i j := rfl
@[simp] theorem lowM_00 : kr_lowM γ v b' 0 0 = γ := rfl
@[simp] theorem lowM_0s (j : Fin n) : kr_lowM γ v b' 0 j.succ = 0 := rfl
@[simp] theorem lowerMatrix_succ_zero (i : Fin n) : kr_lowM γ v b' i.succ 0 = v i := rfl
@[simp] theorem lowM_ss (i j : Fin n) : kr_lowM γ v b' i.succ j.succ = b' i j := rfl
end GlobalTheory
def kr_genD (O : Type) [CommRing O] (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1))) :=
  (genMat O (r + 1)).map ((C : GLCoord O (r + 1) →+* MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1))).comp
    (algebraMap (MvPolynomial (Fin (r + 1) × Fin (r + 1)) O) (GLCoord O (r + 1))))
section Eval
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A]
theorem kr_evalG_algebraMap {n : ℕ} (g : Matrix (Fin n) (Fin n) A)
    (hg : IsUnit (aeval (fun x : Fin n × Fin n => g x.1 x.2) (genMat O n).det)) (c : O) :
    evalG (R := O) g hg (algebraMap O (GLCoord O n) c) = algebraMap O A c := by
  rw [IsScalarTower.algebraMap_apply O (MvPolynomial (Fin n × Fin n) O) (GLCoord O n), evalG_alg, AlgHom.commutes]
variable {r : ℕ}
def kr_resEv (W : Fin (r + 1) → A) (Dm : Matrix (Fin (r + 1)) (Fin (r + 1)) A)
    (hD : IsUnit (aeval (fun x : Fin (r + 1) × Fin (r + 1) => Dm x.1 x.2) (genMat O (r + 1)).det)) :
    MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1)) →ₐ[O] A :=
  { eval₂Hom (evalG (R := O) Dm hD) W with
    commutes' := fun c => by
      show eval₂Hom (evalG (R := O) Dm hD) W (algebraMap O _ c) = algebraMap O A c
      rw [MvPolynomial.algebraMap_apply, eval₂Hom_C, kr_evalG_algebraMap] }
def kr_cellW {n : ℕ} (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (γ : Aˣ) : Fin n → A :=
  fun j => ((γ⁻¹ : Aˣ) : A) * g 0 j.succ
def kr_cellD {n : ℕ} (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (γ : Aˣ) : Matrix (Fin n) (Fin n) A :=
  fun i j => g i.succ j.succ - g i.succ 0 * kr_cellW g γ j
end Eval
section Generic
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)
theorem kr_genMat_det_ne : (genMat O n).det ≠ 0 := Matrix.det_mvPolynomialX_ne_zero (Fin n) O
instance kr_instDomGL : IsDomain (GLCoord O n) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (kr_genMat_det_ne O n))
theorem kr_GL_inj : Function.Injective (algebraMap (MvPolynomial (Fin n × Fin n) O) (GLCoord O n)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (kr_genMat_det_ne O n))
def kr_genG : Matrix (Fin n) (Fin n) (GLCoord O n) :=
  (genMat O n).map (algebraMap (MvPolynomial (Fin n × Fin n) O) (GLCoord O n))
def topLeftCoordinate : GLCoord O (n + 1) := algebraMap (MvPolynomial (Fin (n + 1) × Fin (n + 1)) O) (GLCoord O (n + 1)) (X (0, 0))
theorem corner_entry_ne_zero_alt : topLeftCoordinate O n ≠ 0 := by
  intro h
  exact X_ne_zero (R := O) _ (kr_GL_inj O (n + 1) (h.trans (map_zero _).symm))
abbrev kr_CA := Localization.Away (topLeftCoordinate O n)
instance kr_instDomCA : IsDomain (kr_CA O n) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (corner_entry_ne_zero_alt O n))
def kr_iotaA : GLCoord O (n + 1) →ₐ[O] kr_CA O n := IsScalarTower.toAlgHom O (GLCoord O (n + 1)) (kr_CA O n)
def kr_genA : Matrix (Fin (n + 1)) (Fin (n + 1)) (kr_CA O n) := (kr_genG O (n + 1)).map (kr_iotaA O n)
def kr_gam : (kr_CA O n)ˣ := (IsLocalization.Away.algebraMap_isUnit (S := kr_CA O n) (topLeftCoordinate O n)).unit
def kr_cW : Fin n → kr_CA O n := kr_cellW (kr_genA O n) (kr_gam O n)
def kr_cD : Matrix (Fin n) (Fin n) (kr_CA O n) := kr_cellD (kr_genA O n) (kr_gam O n)
end Generic
section Loc
variable {R : Type} [CommRing R] [IsDomain R]
end Loc
section Primes
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)
def kr_evOne : MvPolynomial (Fin n × Fin n) O →ₐ[O] O := aeval (fun x : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) O) x.1 x.2)
end Primes
section Coeff
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {r : ℕ}
def kr_cAlg (O : Type) [CommRing O] (A : Type) [CommRing A] [Algebra O A] (σ : Type) : A →ₐ[O] MvPolynomial σ A :=
  IsScalarTower.toAlgHom O A (MvPolynomial σ A)
end Coeff
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
def tr (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R →ₐ[R] MvPolynomial (Fin n × Fin n) R := rename Prod.swap
abbrev io (R : Type) [CommRing R] (n : ℕ) : MvPolynomial (Fin n × Fin n) R →+* GLCoord R n :=
  algebraMap (MvPolynomial (Fin n × Fin n) R) (GLCoord R n)
theorem map_genMat_det {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    MvPolynomial.map φ (genMat R n).det = (genMat S n).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [genMat]
def redG {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) : GLCoord R n →+* GLCoord S n :=
  IsLocalization.Away.lift (genMat R n).det (g := (io S n).comp (MvPolynomial.map φ))
    (by
      rw [RingHom.comp_apply, map_genMat_det]
      exact IsLocalization.Away.algebraMap_isUnit _)
def detU (R : Type) [CommRing R] (n : ℕ) : (GLCoord R n)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := GLCoord R n) (genMat R n).det).unit
def PolyHB : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (r : ℕ) (ν : Fin (r + 1) → ℕ)
    (P : MvPolynomial (Fin (r + 1) × Fin (r + 1)) R),
    io R (r + 1) P ∈ HB R r (ν 0) (fun i => ν i.succ) → tr R (r + 1) P ∈ dualWeyl R (r + 1) (r + 1) ν
def BideterminantInHighestWeight : Prop :=
  ∀ (R : Type) [CommRing R] (r K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ r + 1)
    (I : ∀ k, Fin (sz k) → Fin (r + 1)),
    io R (r + 1) (tr R (r + 1) (bideterminant R sz hsz I)) ∈
      HB R r (shapeDeg (n := r + 1) sz 0) (fun i => shapeDeg (n := r + 1) sz i.succ)
def HBLin : Prop :=
  ∀ (R : Type) [CommRing R] (r : ℕ) (c : ℤ) (ka : Fin r → ℤ),
    (0 : GLCoord R (r + 1)) ∈ HB R r c ka ∧
    (∀ f ∈ HB R r c ka, ∀ f' ∈ HB R r c ka, f + f' ∈ HB R r c ka) ∧
    (∀ (a : R), ∀ f ∈ HB R r c ka, algebraMap R (GLCoord R (r + 1)) a * f ∈ HB R r c ka)
def HBMul : Prop :=
  ∀ (R : Type) [CommRing R] (r : ℕ) (c c' : ℤ) (ka ka' : Fin r → ℤ),
    ∀ f ∈ HB R r c ka, ∀ f' ∈ HB R r c' ka', f * f' ∈ HB R r (c + c') (ka + ka')
def HBDet : Prop :=
  ∀ (R : Type) [CommRing R] (r : ℕ),
    (∀ N : ℤ, ((detU R (r + 1) ^ N : (GLCoord R (r + 1))ˣ) : GLCoord R (r + 1)) ∈ HB R r N (fun _ => N)) ∧
    g0r R r ∈ HB R r 1 (fun _ => 0)
def RedBasic : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ),
    (∀ P, redG φ n (io R n P) = io S n (MvPolynomial.map φ P)) ∧
    (∀ N : ℤ, redG φ n ((detU R n ^ N : (GLCoord R n)ˣ) : GLCoord R n) = ((detU S n ^ N : (GLCoord S n)ˣ) : GLCoord S n))
def RedHB : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ) (c : ℤ) (ka : Fin r → ℤ),
    ∀ f ∈ HB R r c ka, redG φ (r + 1) f ∈ HB S r c ka
def RedKer : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (w : O), Irreducible w → ∀ (n : ℕ)
    (x : GLCoord O n), redG (IsLocalRing.residue O) n x = 0 → ∃ y, x = algebraMap O (GLCoord O n) w * y
def TopRightDivisionDomain : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (r : ℕ) (c : ℤ) (ka : Fin r → ℤ) (f : GLCoord R (r + 1)), 1 ≤ r →
    f ∈ HB R r c ka → g0r R r ∣ f → ∃ f₁ ∈ HB R r (c - 1) ka, f = g0r R r * f₁
def TopRightCancelConstant : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (r : ℕ) (a : R) (y : GLCoord R (r + 1)), 1 ≤ r → a ≠ 0 →
    g0r R r ∣ algebraMap R (GLCoord R (r + 1)) a * y → g0r R r ∣ y
def Lift : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (r : ℕ) (c : ℤ) (ka : Fin r → ℤ),
    ∀ k ∈ HB (IsLocalRing.ResidueField O) r c ka, ∃ f ∈ HB O r c ka, redG (IsLocalRing.residue O) (r + 1) f = k
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
section Tools
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
end Tools
def initialMinorWeight (r s : ℕ) : Fin (r + 1) → ℤ := fun i => if i.val < s then 1 else 0
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
section Red
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
end Red
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
def sC (k n : ℕ) (ν : Fin n → ℕ) : ℕ := Nat.card (ssIdx k n ν)
def BR : Prop :=
  ∀ (r : ℕ) (ν : Fin (r + 1) → ℕ),
    sC (r + 1) (r + 1) ν =
      ∑ μ ∈ Fintype.piFinset (fun t : Fin r => Finset.Icc (ν t.succ) (ν t.castSucc)), sC r r μ
def Shift : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℕ) (N : ℕ), sC n n (fun t => ν t + N) = sC n n ν
def Diff : Prop :=
  ∀ (r c : ℕ) (κ : Fin (r + 1) → ℕ), κ 0 ≤ c + 1 →
    sC (r + 2) (r + 2) (Fin.cons (c + 1) κ : Fin (r + 2) → ℕ) =
      sC (r + 2) (r + 2) (Fin.cons c κ : Fin (r + 2) → ℕ) +
        ∑ μ ∈ Fintype.piFinset (fun t : Fin r => Finset.Icc (κ t.succ) (κ t.castSucc)),
          sC (r + 1) (r + 1) (Fin.cons (c + 1) μ : Fin (r + 1) → ℕ)
def FinrankHB : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (c : ℤ) (ka : Fin r → ℤ) (ν : Fin (r + 1) → ℕ) (N : ℤ),
    (ν 0 : ℤ) = c + N → (∀ i : Fin r, (ν i.succ : ℤ) = ka i + N) →
    Module.Finite K (Submodule.span K (HB K r c ka)) ∧
      Module.finrank K (Submodule.span K (HB K r c ka)) = sC (r + 1) (r + 1) ν
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open Formalism.GradedWeylDivisibility Finset
def k5aMu {r : ℕ} (m : Fin (r + 1) × Fin (r + 1) →₀ ℕ) : Fin r → ℕ :=
  fun t => ∑ a : Fin r, m (a.castSucc, t.castSucc)
def k5aDown {r : ℕ} (m : Fin (r + 1) × Fin (r + 1) →₀ ℕ) : Fin r × Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => m (x.1.castSucc, x.2.castSucc)
def k5aUpF {r : ℕ} (ν : Fin (r + 1) → ℕ) (μ : Fin r → ℕ) (m' : Fin r × Fin r →₀ ℕ) :
    Fin (r + 1) × Fin (r + 1) → ℕ :=
  fun x => Fin.lastCases (motive := fun _ => ℕ)
    (Fin.lastCases (motive := fun _ => ℕ) (ν (Fin.last r)) (fun t' => ν t'.castSucc - μ t') x.2)
    (fun a' => Fin.lastCases (motive := fun _ => ℕ) 0 (fun t' => m' (a', t')) x.2) x.1
def k5aUp {r : ℕ} (ν : Fin (r + 1) → ℕ) (μ : Fin r → ℕ) (m' : Fin r × Fin r →₀ ℕ) :
    Fin (r + 1) × Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (k5aUpF ν μ m')
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open Formalism.GradedWeylDivisibility
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
section
variable (K : Type) [Field K]
def transposeInclusion (n : ℕ) : MvPolynomial (Fin n × Fin n) K →ₗ[K] GLCoord K n :=
  (IsScalarTower.toAlgHom K (MvPolynomial (Fin n × Fin n) K) (GLCoord K n)).toLinearMap ∘ₗ (tr K n).toLinearMap
def dualWeylImage (n : ℕ) (ν : Fin n → ℕ) : Submodule K (GLCoord K n) := (dualWeyl K n n ν).map (transposeInclusion K n)
def highestWeightSubmodule (hB2 : HBLin) (r : ℕ) (c : ℤ) (ka : Fin r → ℤ) : Submodule K (GLCoord K (r + 1)) where
  carrier := HB K r c ka
  add_mem' := fun {a b} ha hb => (hB2 K r c ka).2.1 a ha b hb
  zero_mem' := (hB2 K r c ka).1
  smul_mem' := fun a f hf => by
    rw [Algebra.smul_def]
    exact (hB2 K r c ka).2.2 a f hf
end
end Formalism.MainNotions.G.Joints.KP
end
noncomputable section
namespace Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
end Formalism.MainNotions.G.Joints.KP
end
namespace Formalism.MainNotions.G.Joints.KP
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
end Formalism.MainNotions.G.Joints.KP
namespace Formalism.MainNotions.G.Joints
open KP
end Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
open KP
end Formalism.MainNotions.G.Joints


