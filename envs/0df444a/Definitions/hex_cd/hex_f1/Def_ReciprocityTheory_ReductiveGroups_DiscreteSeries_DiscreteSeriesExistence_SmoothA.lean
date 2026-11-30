-- Prove2me | Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T13:51:17.608427+00:00
-- url     : https://prove2.me/theorems/cdf1c042-af01-5cf0-8335-5439ed3c8674
-- title:
--   Smooth A
-- statement:
--   Definitions and structural lemmas for Smooth A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_08.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_dS_add_smul
import Theorems.hex_96.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_dS_add_vec
import Theorems.hex_d2.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_dS_smul_vec
import Theorems.hex_f8.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_dS
import Theorems.hex_7d.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_isSmoothVecU_zero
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS
namespace SmDerA
variable {n : ℕ}
theorem Jm_mul_Jm (ε : Fin n → Bool) : Jm ε * Jm ε = 1 := by
  first
    | (unfold Jm
       rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
       congr 1
       funext a
       split_ifs <;> norm_num)
    | (ext i j
       by_cases h : i = j <;> by_cases hε : ε i <;> simp [Jm, Matrix.one_apply, h, hε])
theorem Jm_conjTranspose (ε : Fin n → Bool) : (Jm ε)ᴴ = Jm ε := by
  first
    | (unfold Jm
       rw [Matrix.diagonal_conjTranspose]
       congr 1
       funext a
       simp only [Pi.star_apply]
       split_ifs <;> simp)
    | (ext i j
       by_cases h : i = j <;> by_cases hε : ε i <;> simp [Jm, Matrix.diagonal_apply, h, hε])
theorem Jm_mul_Jm_mulDiscreteSeriesExistence (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ) :
    Jm ε * (Jm ε * A) = A := by
  rw [← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul]
theorem J_conj_J_of_inG {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) :
    Jm ε * Xᴴ * Jm ε = -X := by
  have hX' : Xᴴ * Jm ε + Jm ε * X = 0 := hX
  have h : Xᴴ * Jm ε = -(Jm ε * X) := eq_neg_of_add_eq_zero_left hX'
  rw [Matrix.mul_assoc, h, Matrix.mul_neg, ← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul]
theorem inG_of_J {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (h : Jm ε * Xᴴ * Jm ε = -X) :
    inG ε X := by
  show Xᴴ * Jm ε + Jm ε * X = 0
  have e : Xᴴ * Jm ε = Jm ε * (Jm ε * Xᴴ * Jm ε) := by
    simp only [← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul]
  rw [e, h, Matrix.mul_neg, neg_add_cancel]
theorem inG_add {ε : Fin n → Bool} {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (hY : inG ε Y) :
    inG ε (X + Y) := by
  show (X + Y)ᴴ * Jm ε + Jm ε * (X + Y) = 0
  have hX' : Xᴴ * Jm ε + Jm ε * X = 0 := hX
  have hY' : Yᴴ * Jm ε + Jm ε * Y = 0 := hY
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
  calc _ = (Xᴴ * Jm ε + Jm ε * X) + (Yᴴ * Jm ε + Jm ε * Y) := by abel
    _ = 0 := by rw [hX', hY', add_zero]
theorem inG_neg {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) : inG ε (-X) := by
  show (-X)ᴴ * Jm ε + Jm ε * (-X) = 0
  have hX' : Xᴴ * Jm ε + Jm ε * X = 0 := hX
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, hX', neg_zero]
theorem inG_sub {ε : Fin n → Bool} {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (hY : inG ε Y) :
    inG ε (X - Y) := by
  rw [sub_eq_add_neg]
  exact inG_add hX (inG_neg hY)
theorem inG_rsmul {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (r : ℝ) :
    inG ε ((r : ℂ) • X) := by
  show ((r : ℂ) • X)ᴴ * Jm ε + Jm ε * ((r : ℂ) • X) = 0
  have hX' : Xᴴ * Jm ε + Jm ε * X = 0 := hX
  have hs : star (r : ℂ) = r := Complex.conj_ofReal r
  rw [Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX', smul_zero]
theorem inG_cpart1 (ε : Fin n → Bool) (Z : Matrix (Fin n) (Fin n) ℂ) : inG ε (S7.cpart1 ε Z) := by
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by
    first | (rw [one_div, star_inv₀, star_ofNat]) | simp
  apply inG_of_J
  unfold S7.cpart1
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Jm_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Jm_mul_Jm, Matrix.mul_one, Jm_mul_Jm_mulDiscreteSeriesExistence, hs]
  module
theorem inG_cpart2 (ε : Fin n → Bool) (Z : Matrix (Fin n) (Fin n) ℂ) : inG ε (S7.cpart2 ε Z) := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hs : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
    first
      | (rw [one_div, star_inv₀, star_mul', hI, star_ofNat, mul_neg, inv_neg])
      | simp [hI]
  apply inG_of_J
  unfold S7.cpart2
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Jm_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Jm_mul_Jm, Matrix.mul_one, Jm_mul_Jm_mulDiscreteSeriesExistence, hs]
  module
theorem cpart_decomp (ε : Fin n → Bool) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Z = S7.cpart1 ε Z + Complex.I • S7.cpart2 ε Z := by
  unfold S7.cpart1 S7.cpart2
  rw [smul_smul]
  have h : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by
    first | (field_simp; done) | (field_simp; ring)
  rw [h]
  module
theorem cpart1_of {ε : Fin n → Bool} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : inG ε A) (hB : inG ε B) :
    S7.cpart1 ε (A + Complex.I • B) = A := by
  have eA := J_conj_J_of_inG hA
  have eB := J_conj_J_of_inG hB
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have e : Jm ε * (A + Complex.I • B)ᴴ * Jm ε = -A + Complex.I • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hI, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, eA, eB]
    module
  unfold S7.cpart1
  rw [e]
  module
theorem cpart2_of {ε : Fin n → Bool} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : inG ε A) (hB : inG ε B) :
    S7.cpart2 ε (A + Complex.I • B) = B := by
  have eA := J_conj_J_of_inG hA
  have eB := J_conj_J_of_inG hB
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have e : Jm ε * (A + Complex.I • B)ᴴ * Jm ε = -A + Complex.I • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hI, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, eA, eB]
    module
  unfold S7.cpart2
  rw [e]
  have h2 : (A + Complex.I • B) + (-A + Complex.I • B) = (2 * Complex.I) • B := by module
  rw [h2, smul_smul, one_div_mul_cancel (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]
section ActM
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M)
end ActM
section Op
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable (ε σ) in

def smSub : Submodule ℂ H where
  carrier := {v | IsSmoothVecU ε σ v}
  add_mem' hv hw := IsSmoothVecU.add hv hw
  zero_mem' := isSmoothVecU_zero
  smul_mem' c _ hv := IsSmoothVecU.smul c hv
def dSlin (hσ : IsURepOn (UJset ε) σ) (X : Matrix (Fin n) (Fin n) ℂ) (hX : inG ε X) :
    Module.End ℂ (smSub ε σ) where
  toFun v := ⟨dS σ X v, IsSmoothVecU.dS hσ hX v.2⟩
  map_add' v w := Subtype.ext (dS_add_vec hσ hX v.2 w.2)
  map_smul' c v := Subtype.ext (dS_smul_vec (σ := σ) c X (v : H))
open Classical in

def Tm (hσ : IsURepOn (UJset ε) σ) (X : Matrix (Fin n) (Fin n) ℂ) : Module.End ℂ (smSub ε σ) :=
  if h : inG ε X then dSlin hσ X h else 0
theorem Tm_apply (hσ : IsURepOn (UJset ε) σ) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    (v : smSub ε σ) : ((Tm hσ X v : smSub ε σ) : H) = dS σ X v := by
  first
    | (simp only [Tm, dif_pos hX]; done)
    | (simp only [Tm, dif_pos hX]; rfl)
    | (rw [Tm, dif_pos hX]; rfl)
theorem Tm_add (hσ : IsURepOn (UJset ε) σ) {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    (hY : inG ε Y) : Tm hσ (X + Y) = Tm hσ X + Tm hσ Y := by
  ext v
  rw [LinearMap.add_apply, Submodule.coe_add, Tm_apply hσ (inG_add hX hY), Tm_apply hσ hX, Tm_apply hσ hY]
  have := dS_add_smul hσ hX hY 1 v.2
  simpa using this
theorem dS_real_smul (hσ : IsURepOn (UJset ε) σ) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : inG ε X) {v : H} (hv : IsSmoothVecU ε σ v) (r : ℝ) :
    dS σ ((r : ℂ) • X) v = (r : ℂ) • dS σ X v := by
  have hg' : HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) v) (dS σ X v) (r * 0) := by
    rw [mul_zero]
    exact hasDerivAt_dS hσ hX hv
  have hh : HasDerivAt (fun t : ℝ => r * t) r 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
  have hc : HasDerivAt ((fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) v) ∘ (fun t : ℝ => r * t))
      (r • dS σ X v) 0 := by
    first | exact HasDerivAt.scomp (0 : ℝ) hg' hh | exact hg'.scomp hh | exact hg'.scomp (0 : ℝ) hh
  have e : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • ((r : ℂ) • X))) v) =
      (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) v) ∘ (fun t : ℝ => r * t) := by
    funext t
    simp only [Function.comp_apply]
    rw [smul_smul, mul_comm (t : ℂ), Complex.ofReal_mul]
  show deriv (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • ((r : ℂ) • X))) v) 0 = _
  rw [e, hc.deriv]
  first
    | exact (Complex.coe_smul r _).symm
    | exact RCLike.real_smul_eq_coe_smul (K := ℂ) r _
    | simp
theorem Tm_rsmul (hσ : IsURepOn (UJset ε) σ) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (r : ℝ) :
    Tm hσ ((r : ℂ) • X) = (r : ℂ) • Tm hσ X := by
  have hrX := inG_rsmul hX r
  refine LinearMap.ext fun v => Subtype.ext ?_
  exact (Tm_apply hσ hrX v).trans ((dS_real_smul hσ hX v.2 r).trans
    (congrArg (fun w => (r : ℂ) • w) (Tm_apply hσ hX v).symm))
theorem Tm_sub (hσ : IsURepOn (UJset ε) σ) {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    (hY : inG ε Y) : Tm hσ (X - Y) = Tm hσ X - Tm hσ Y := by
  have hY' : inG ε (((-1 : ℝ) : ℂ) • Y) := inG_rsmul hY (-1)
  have e : X - Y = X + ((-1 : ℝ) : ℂ) • Y := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_eq_add_neg]
  rw [e, Tm_add hσ hX hY', Tm_rsmul hσ hY, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
    sub_eq_add_neg]
end Op
section Ec
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
def EcL (hσ : IsURepOn (UJset ε) σ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smSub ε σ) where
  toFun Z := Tm hσ (S7.cpart1 ε Z) + Complex.I • Tm hσ (S7.cpart2 ε Z)
  map_add' Z W := by
    have e : Z + W = (S7.cpart1 ε Z + S7.cpart1 ε W) + Complex.I • (S7.cpart2 ε Z + S7.cpart2 ε W) := by
      conv_lhs => rw [cpart_decomp ε Z, cpart_decomp ε W]
      module
    rw [e, cpart1_of (inG_add (inG_cpart1 ε Z) (inG_cpart1 ε W)) (inG_add (inG_cpart2 ε Z) (inG_cpart2 ε W)),
      cpart2_of (inG_add (inG_cpart1 ε Z) (inG_cpart1 ε W)) (inG_add (inG_cpart2 ε Z) (inG_cpart2 ε W)),
      Tm_add hσ (inG_cpart1 ε Z) (inG_cpart1 ε W), Tm_add hσ (inG_cpart2 ε Z) (inG_cpart2 ε W)]
    module
  map_smul' c Z := by
    obtain ⟨A, hA, B, hB, rfl⟩ : ∃ A, inG ε A ∧ ∃ B, inG ε B ∧ Z = A + Complex.I • B :=
      ⟨_, inG_cpart1 ε Z, _, inG_cpart2 ε Z, cpart_decomp ε Z⟩
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have e : c • (A + Complex.I • B) =
        ((c.re : ℂ) • A - (c.im : ℂ) • B) + Complex.I • ((c.im : ℂ) • A + (c.re : ℂ) • B) := by
      conv_lhs => rw [hc]
      simp only [add_smul, smul_add, smul_smul, add_mul, mul_assoc, Complex.I_mul_I]
      module
    have h1 : inG ε ((c.re : ℂ) • A - (c.im : ℂ) • B) := inG_sub (inG_rsmul hA _) (inG_rsmul hB _)
    have h2 : inG ε ((c.im : ℂ) • A + (c.re : ℂ) • B) := inG_add (inG_rsmul hA _) (inG_rsmul hB _)
    simp only [RingHom.id_apply]
    rw [e, cpart1_of h1 h2, cpart2_of h1 h2, cpart1_of hA hB, cpart2_of hA hB,
      Tm_sub hσ (inG_rsmul hA _) (inG_rsmul hB _),
      Tm_add hσ (inG_rsmul hA _) (inG_rsmul hB _), Tm_rsmul hσ hA, Tm_rsmul hσ hB, Tm_rsmul hσ hA,
      Tm_rsmul hσ hB]
    conv_rhs => rw [hc]
    simp only [add_smul, smul_add, smul_smul, add_mul, mul_assoc, Complex.I_mul_I]
    module
end Ec
section Cas
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M)
end Cas
end SmDerA
end ReciprocityTheory.ChartRestriction.DS


