-- Prove2me | Definitions.hex_76.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentRadicalFormsUnitSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentRadicalFormsUnitSubgroup
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:21.328737+00:00
-- url     : https://prove2.me/theorems/7686a161-9066-50e4-81de-5cb635110b7a
-- title:
--   Integral Unipotent Radical Forms Unit Subgroup
-- statement:
--   Definitions and structural lemmas for Integral Unipotent Radical Forms Unit Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentRadicalFormsUnitSubgroup.lean

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
namespace GlobalTheory.SnMass.VolN.GNGroup
variable {E : Type} [Field E]
local notation:70 A:70 " ⬝ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
theorem cT_mul (σ : E →+* E) {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) :
    cT σ (A * B) = cT σ B * cT σ A := by
  simp only [cT, Matrix.map_mul, Matrix.transpose_mul]
theorem cT_mul' (σ : E →+* E) {n a : ℕ} (A : Matrix (Fin n) (Fin n) E) (B : Matrix (Fin n) (Fin a) E) :
    cT σ (A ⬝ B) = cT σ B ⬝ cT σ A := by
  simp only [cT, Matrix.map_mul, Matrix.transpose_mul]
theorem cT_mul'' (σ : E →+* E) {n a : ℕ} (A : Matrix (Fin n) (Fin a) E) (B : Matrix (Fin a) (Fin a) E) :
    cT σ (A ⬝ B) = cT σ B ⬝ cT σ A := by
  simp only [cT, Matrix.map_mul, Matrix.transpose_mul]
theorem cT_one (σ : E →+* E) {n : ℕ} : cT σ (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  simp [cT]
theorem isUp_iff_bt {m : ℕ} (u : Matrix (Fin m) (Fin m) E) :
    IsUp u ↔ u.BlockTriangular id ∧ ∀ i, u i i = 1 := by
  constructor
  · intro h
    exact ⟨fun i j hij => (h i j).1 hij, fun i => (h i i).2 rfl⟩
  · rintro ⟨h1, h2⟩ i j
    exact ⟨fun hij => h1 hij, fun hij => hij ▸ h2 i⟩
theorem diag_mul_of_bt {m : ℕ} {A B : Matrix (Fin m) (Fin m) E} (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (i : Fin m) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with hl | hl
    · rw [hA hl, zero_mul]
    · rw [hB hl, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
theorem isUp_mul {m : ℕ} {u u' : Matrix (Fin m) (Fin m) E} (h : IsUp u) (h' : IsUp u') : IsUp (u * u') := by
  rw [isUp_iff_bt] at h h' ⊢
  refine ⟨h.1.mul h'.1, fun i => ?_⟩
  rw [diag_mul_of_bt h.1 h'.1, h.2, h'.2, one_mul]
theorem isUp_inv {m : ℕ} {u : Matrix (Fin m) (Fin m) E} (h : IsUp u) : IsUp u⁻¹ ∧ u * u⁻¹ = 1 := by
  rw [isUp_iff_bt] at h
  have hdet : u.det = 1 := by
    rw [Matrix.det_of_upperTriangular h.1]
    exact Finset.prod_eq_one fun i _ => h.2 i
  letI : Invertible u.det := { invOf := 1, invOf_mul_self := by simp [hdet], mul_invOf_self := by simp [hdet] }
  letI : Invertible u := Matrix.invertibleOfDetInvertible u
  have hbt : u⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular h.1
  have hui : u⁻¹ * u = 1 := Matrix.nonsing_inv_mul u (by rw [hdet]; exact isUnit_one)
  refine ⟨(isUp_iff_bt _).2 ⟨hbt, fun i => ?_⟩, Matrix.mul_nonsing_inv u (by rw [hdet]; exact isUnit_one)⟩
  have := congrFun (congrFun hui i) i
  rw [diag_mul_of_bt hbt h.1, h.2, mul_one] at this
  simpa using this
variable [NumberField E]
theorem latMap_mul {n : ℕ} (g g' : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E)) :
    latMap (g * g') Λ = latMap g (latMap g' Λ) := by
  ext x
  simp only [latMap, Submodule.mem_map, LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g' *ᵥ y, ⟨y, hy, rfl⟩, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by rw [Matrix.mulVec_mulVec]⟩
theorem latMap_one {n : ℕ} (Λ : Submodule (𝓞 E) (Fin n → E)) : latMap 1 Λ = Λ := by
  ext x
  simp [latMap, Submodule.mem_map]
omit [NumberField E] in
theorem isUn_mul (σ : E →+* E) {n : ℕ} {J g g' : Matrix (Fin n) (Fin n) E} (h : IsUn σ J g)
    (h' : IsUn σ J g') : IsUn σ J (g * g') := by
  unfold IsUn at *
  calc cT σ (g * g') * J * (g * g') = cT σ g' * (cT σ g * J * g) * g' := by
        rw [cT_mul]; simp only [Matrix.mul_assoc]
    _ = J := by rw [h, h']
omit [NumberField E] in
theorem isUn_inv (σ : E →+* E) {n : ℕ} {J a b : Matrix (Fin n) (Fin n) E} (h : IsUn σ J a)
    (hab : a * b = 1) : IsUn σ J b := by
  unfold IsUn at *
  calc cT σ b * J * b = cT σ b * (cT σ a * J * a) * b := by rw [h]
    _ = cT σ (a * b) * J * (a * b) := by rw [cT_mul]; simp only [Matrix.mul_assoc]
    _ = J := by rw [hab, cT_one, Matrix.one_mul, Matrix.mul_one]
omit [NumberField E] in
theorem inN_one (σ : E →+* E) {n r : ℕ} (J : Matrix (Fin n) (Fin n) E) (P : Matrix (Fin n) (Fin (r + 1)) E) :
    InN σ J P 1 := by
  refine ⟨by simp [IsUn, cT_one], ⟨1, ?_, ?_⟩, fun v _ => ⟨0, by simp⟩⟩
  · intro i j
    exact ⟨fun h => Matrix.one_apply_ne (ne_of_lt h).symm, fun h => by subst h; exact Matrix.one_apply_eq i⟩
  · have key : (1 : Matrix (Fin n) (Fin n) E) ⬝ eOf P = eOf P ⬝ (1 : Matrix (Fin r) (Fin r) E) := by
      rw [Matrix.one_mul, Matrix.mul_one]
    exact key
omit [NumberField E] in
theorem inN_mul (σ : E →+* E) {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {P : Matrix (Fin n) (Fin (r + 1)) E}
    {g g' : Matrix (Fin n) (Fin n) E} (h : InN σ J P g) (h' : InN σ J P g') : InN σ J P (g * g') := by
  obtain ⟨hu, ⟨ν, hν, he⟩, hp⟩ := h
  obtain ⟨hu', ⟨ν', hν', he'⟩, hp'⟩ := h'
  replace he : g ⬝ eOf P = eOf P ⬝ ν := he
  replace he' : g' ⬝ eOf P = eOf P ⬝ ν' := he'
  refine ⟨isUn_mul σ hu hu', ⟨ν * ν', isUp_mul hν hν', ?_⟩, fun v hv => ?_⟩
  · have key : (g * g') ⬝ eOf P = eOf P ⬝ (ν * ν') := by
      rw [Matrix.mul_assoc, he', ← Matrix.mul_assoc, he, Matrix.mul_assoc]
    exact key
  · obtain ⟨c, hc⟩ := hp v hv
    obtain ⟨c', hc'⟩ := hp' v hv
    refine ⟨ν *ᵥ c' + c, ?_⟩
    have e1 : (g * g') *ᵥ v - v = g *ᵥ (g' *ᵥ v - v) + (g *ᵥ v - v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
    rw [e1, hc', hc, Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
omit [NumberField E] in
theorem inN_inv (σ : E →+* E) {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {P : Matrix (Fin n) (Fin (r + 1)) E}
    {a b : Matrix (Fin n) (Fin n) E} (h : InN σ J P a) (hab : a * b = 1) (hba : b * a = 1) :
    InN σ J P b := by
  obtain ⟨hu, ⟨ν, hν, he⟩, hp⟩ := h
  replace he : a ⬝ eOf P = eOf P ⬝ ν := he
  obtain ⟨hνi, hνν⟩ := isUp_inv hν
  have hJ : cT σ a * J = J * b := by
    calc cT σ a * J = cT σ a * J * (a * b) := by rw [hab, Matrix.mul_one]
      _ = J * b := by rw [← Matrix.mul_assoc, hu]
  refine ⟨isUn_inv σ hu hab, ⟨ν⁻¹, hνi, ?_⟩, fun v hv => ?_⟩
  · have key : b ⬝ eOf P = eOf P ⬝ ν⁻¹ := by
      calc b ⬝ eOf P = (b ⬝ (eOf P ⬝ ν)) ⬝ ν⁻¹ := by
            rw [Matrix.mul_assoc b, Matrix.mul_assoc, hνν, Matrix.mul_one]
        _ = (b ⬝ (a ⬝ eOf P)) ⬝ ν⁻¹ := by rw [he]
        _ = eOf P ⬝ ν⁻¹ := by rw [← Matrix.mul_assoc b, hba, Matrix.one_mul]
    exact key
  · have e2 : cT σ (eOf P) ⬝ J ⬝ b = cT σ ν ⬝ (cT σ (eOf P) ⬝ J) := by
      rw [Matrix.mul_assoc, ← hJ, ← Matrix.mul_assoc, ← cT_mul', he, cT_mul'', Matrix.mul_assoc]
    have hw : (cT σ (eOf P) ⬝ J) *ᵥ (b *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, e2, ← Matrix.mulVec_mulVec]
      have hv' : (cT σ (eOf P) ⬝ J) *ᵥ v = 0 := hv
      rw [hv', Matrix.mulVec_zero]
    obtain ⟨c, hc⟩ := hp _ hw
    refine ⟨-c, ?_⟩
    rw [Matrix.mulVec_mulVec, hab, Matrix.one_mulVec] at hc
    rw [Matrix.mulVec_neg, ← hc]
    abel
end GlobalTheory.SnMass.VolN.GNGroup
namespace GlobalTheory.SnMass.VolN
variable {E : Type} [Field E] [NumberField E]
def gNUnits (σ : E →+* E) {n r : ℕ} (J : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E))
    (P : Matrix (Fin n) (Fin (r + 1)) E) : Subgroup (Matrix (Fin n) (Fin n) E)ˣ where
  carrier := {u | (u : Matrix (Fin n) (Fin n) E) ∈ GN σ J Λ P}
  one_mem' := by
    show ((1 : (Matrix (Fin n) (Fin n) E)ˣ) : Matrix (Fin n) (Fin n) E) ∈ GN σ J Λ P
    rw [Units.val_one]
    exact ⟨GNGroup.inN_one _ J P, GNGroup.latMap_one Λ⟩
  mul_mem' := by
    intro a b ha hb
    show ((a * b : (Matrix (Fin n) (Fin n) E)ˣ) : Matrix (Fin n) (Fin n) E) ∈ GN σ J Λ P
    rw [Units.val_mul]
    exact ⟨GNGroup.inN_mul _ ha.1 hb.1, by rw [GNGroup.latMap_mul, hb.2, ha.2]⟩
  inv_mem' := by
    intro a ha
    show ((a⁻¹ : (Matrix (Fin n) (Fin n) E)ˣ) : Matrix (Fin n) (Fin n) E) ∈ GN σ J Λ P
    refine ⟨GNGroup.inN_inv _ ha.1 a.mul_inv a.inv_mul, ?_⟩
    calc latMap ((a⁻¹ : (Matrix (Fin n) (Fin n) E)ˣ) : Matrix (Fin n) (Fin n) E) Λ
        = latMap ((a⁻¹ : (Matrix (Fin n) (Fin n) E)ˣ) : Matrix (Fin n) (Fin n) E)
            (latMap (a : Matrix (Fin n) (Fin n) E) Λ) := by rw [ha.2]
      _ = Λ := by rw [← GNGroup.latMap_mul, a.inv_mul, GNGroup.latMap_one]
end GlobalTheory.SnMass.VolN


