-- Prove2me | Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:17:27.594684+00:00
-- url     : https://prove2.me/theorems/3433795f-2983-4dc6-a835-924c8ea38a7a
-- title:
--   In HHAlg
-- statement:
--   Definitions and structural lemmas for In HHAlg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
namespace Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem fmat_mul (a b : X.B.I.Gf) : X.B.I.fmat (a * b) = X.B.I.fmat a * X.B.I.fmat b := by
  simp [AutInst.fmat]
theorem fmat_inv_mul (a : X.B.I.Gf) : X.B.I.fmat a⁻¹ * X.B.I.fmat a = 1 := by
  simp [AutInst.fmat]
section KuK0
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end KuK0
section NGroup
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def hAlin (x : VA X.B.I) : VA X.B.I →ₗ[X.B.I.E ⊗[X.B.I.F] Af X.B.I.F] X.B.I.E ⊗[X.B.I.F] Af X.B.I.F where
  toFun := hA X.B.I x
  map_add' y z := by
    simp only [hA, Formalism.UG.hform, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [hA, Formalism.UG.hform, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
def Usp (m : ℕ) : Submodule (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (VA X.B.I) :=
  Submodule.span (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) ((fun b => incl X.B.I (X.eR b)) '' {b : Fin D.R.rS | b.1 < m})
variable {X u}
end NGroup
section Level
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def KsetSplit : Prop :=
  ∀ n ∈ X.NfinU u, ∀ h : Hfin X u, n * (h : X.B.I.Gf) ∈ X.B.I.Kset → (h : X.B.I.Gf) ∈ X.B.I.Kset
def UnipotentConjugateInLevel : Prop :=
  ∀ n ∈ X.NfinU u, n ∈ X.B.I.Kset →
    (X.xu u)⁻¹ * n * X.xu u ∈ X.K2 ∧ X.chi2 ((X.xu u)⁻¹ * n * X.xu u) = X.psiFinU u n
end Level
section SpL
variable {R : Type} [CommRing R] {n r : ℕ} (e : Fin r → Fin n → R)
def SpL (m : ℕ) : Submodule R (Fin n → R) := Submodule.span R (e '' {b | b.1 < m})
theorem spL_mono {m m' : ℕ} (h : m ≤ m') : SpL e m ≤ SpL e m' := by
  unfold SpL
  exact Submodule.span_mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, by simp only [Set.mem_setOf_eq] at hb ⊢; omega, rfl⟩)
theorem spL_range : Submodule.span R (Set.range e) = SpL e r := by
  unfold SpL
  congr 1
  ext v
  simp
theorem spL_zero : SpL e 0 = ⊥ := by
  simp [SpL]
def C1 (M : Matrix (Fin n) (Fin n) R) : Prop := ∀ a : Fin r, (M - 1) *ᵥ e a ∈ SpL e a.1
variable {e}
theorem sub_one_mulVec_mem_SpL_pred_of_C1 {M : Matrix (Fin n) (Fin n) R} (hM : C1 e M) (m : ℕ) :
    ∀ y ∈ SpL e m, (M - 1) *ᵥ y ∈ SpL e (m - 1) := by
  intro y hy
  have key : SpL e m ≤ (SpL e (m - 1)).comap (M - 1).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    simp only [Set.mem_setOf_eq] at hb
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact spL_mono e (show b.1 ≤ m - 1 by omega) (hM b)
  simpa only [Submodule.mem_comap, Matrix.mulVecLin_apply] using key hy
theorem mulVec_mem_SpL_of_C1 {M : Matrix (Fin n) (Fin n) R} (hM : C1 e M) (m : ℕ) : ∀ y ∈ SpL e m, M *ᵥ y ∈ SpL e m := by
  intro y hy
  have h1 : M *ᵥ y = (M - 1) *ᵥ y + y := by rw [sub_mulVec, one_mulVec, sub_add_cancel]
  rw [h1]
  exact add_mem (spL_mono e (Nat.sub_le m 1) (sub_one_mulVec_mem_SpL_pred_of_C1 hM m y hy)) hy
theorem mulVec_inverse_mem_SpL_of_C1 {M M' : Matrix (Fin n) (Fin n) R} (hM : C1 e M) (hMM : M' * M = 1) :
    ∀ m, ∀ y ∈ SpL e m, M' *ᵥ y ∈ SpL e m := by
  intro m
  induction m with
  | zero =>
    intro y hy
    rw [spL_zero, Submodule.mem_bot] at hy
    subst hy
    rw [mulVec_zero]
    exact zero_mem _
  | succ k ih =>
    intro y hy
    have h1 : M' *ᵥ y = y - M' *ᵥ ((M - 1) *ᵥ y) := by
      rw [mulVec_mulVec, Matrix.mul_sub, hMM, Matrix.mul_one, sub_mulVec, one_mulVec, sub_sub_cancel]
    rw [h1]
    exact sub_mem hy (spL_mono e (Nat.le_succ k) (ih _ (by simpa using sub_one_mulVec_mem_SpL_pred_of_C1 hM (k + 1) y hy)))
theorem mul_sub_one_mulVec' (M N : Matrix (Fin n) (Fin n) R) (y : Fin n → R) :
    (M * N - 1) *ᵥ y = M *ᵥ ((N - 1) *ᵥ y) + (M - 1) *ᵥ y := by
  simp only [sub_mulVec, mulVec_sub, mulVec_mulVec, one_mulVec, Matrix.mul_sub, Matrix.mul_one]
  abel
theorem inv_sub_one_mulVec' (M M' : Matrix (Fin n) (Fin n) R) (hMM : M' * M = 1) (y : Fin n → R) :
    (M' - 1) *ᵥ y = -(M' *ᵥ ((M - 1) *ᵥ y)) := by
  rw [mulVec_mulVec, Matrix.mul_sub, hMM, Matrix.mul_one, sub_mulVec, sub_mulVec, one_mulVec, neg_sub]
theorem C1_mul {M N : Matrix (Fin n) (Fin n) R} (hM : C1 e M) (hN : C1 e N) : C1 e (M * N) := by
  intro a
  rw [mul_sub_one_mulVec']
  exact add_mem (mulVec_mem_SpL_of_C1 hM a.1 _ (hN a)) (hM a)
theorem C1_of_left_inverse {M M' : Matrix (Fin n) (Fin n) R} (hM : C1 e M) (hMM : M' * M = 1) : C1 e M' := by
  intro a
  rw [inv_sub_one_mulVec' M M' hMM]
  exact neg_mem (mulVec_inverse_mem_SpL_of_C1 hM hMM a.1 _ (hM a))
theorem C1_one_matrix : C1 e (1 : Matrix (Fin n) (Fin n) R) := by
  intro a
  rw [sub_self, zero_mulVec]
  exact zero_mem _
theorem mul_sub_one_mulVec_mem_spL {M N : Matrix (Fin n) (Fin n) R} (hM : C1 e M) (z : Fin n → R)
    (hMz : (M - 1) *ᵥ z ∈ SpL e r) (hNz : (N - 1) *ᵥ z ∈ SpL e r) : (M * N - 1) *ᵥ z ∈ SpL e r := by
  rw [mul_sub_one_mulVec']
  exact add_mem (mulVec_mem_SpL_of_C1 hM r _ hNz) hMz
theorem inverse_sub_one_mulVec_mem_SpL_of_C1 {M M' : Matrix (Fin n) (Fin n) R} (hM : C1 e M) (hMM : M' * M = 1) (z : Fin n → R)
    (hMz : (M - 1) *ᵥ z ∈ SpL e r) : (M' - 1) *ᵥ z ∈ SpL e r := by
  rw [inv_sub_one_mulVec' M M' hMM]
  exact neg_mem (mulVec_inverse_mem_SpL_of_C1 hM hMM r _ hMz)
end SpL
section SGrp
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem uMat_mul {m : ℕ} {ε : Fin m → Bool} (a b : Formalism.REAL.UJ ε) : uMat (a * b) = uMat a * uMat b := by
  simp [uMat]
theorem uMat_inv_mul {m : ℕ} {ε : Fin m → Bool} (a : Formalism.REAL.UJ ε) : uMat a⁻¹ * uMat a = 1 := by
  simp [uMat]
theorem sfin_iff (x : X.B.I.Gf) : x ∈ SfinU X u ↔
    C1 (fun b => incl X.B.I (X.eR b)) (X.B.I.fmat x) ∧
      (X.B.I.fmat x - 1) *ᵥ incl X.B.I (X.zR u) ∈ SpL (fun b => incl X.B.I (X.eR b)) D.R.rS := by
  rw [← spL_range]
  rfl
theorem sinf_iff (s : X.B.I.Ginf) : s ∈ X.SinfU u ↔ ∀ v,
    C1 (fun a => rv X.B.I v (X.eR a)) (uMat (s v)) ∧
      (uMat (s v) - 1) *ᵥ rv X.B.I v (X.zR u) ∈ SpL (fun a => rv X.B.I v (X.eR a)) D.R.rS := by rfl
def SSub : Subgroup X.B.I.GA where
  carrier := {y | y.1 ∈ X.SinfU u ∧ y.2 ∈ SfinU X u}
  one_mem' := by
    refine ⟨(sinf_iff X u 1).2 fun v => ?_, (sfin_iff X u 1).2 ?_⟩
    · have : uMat ((1 : X.B.I.Ginf) v) = 1 := by simp [uMat]
      rw [this]; exact ⟨C1_one_matrix, by simp⟩
    · have : X.B.I.fmat 1 = 1 := by simp [AutInst.fmat]
      rw [this]; exact ⟨C1_one_matrix, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨(sinf_iff X u _).2 fun v => ?_, (sfin_iff X u _).2 ?_⟩
    · obtain ⟨hc, hz⟩ := (sinf_iff X u _).1 ha1 v
      obtain ⟨hc', hz'⟩ := (sinf_iff X u _).1 hb1 v
      have e1 : uMat ((a * b).1 v) = uMat (a.1 v) * uMat (b.1 v) := by
        rw [Prod.fst_mul, Pi.mul_apply, uMat_mul]
      rw [e1]
      exact ⟨C1_mul hc hc', mul_sub_one_mulVec_mem_spL hc _ hz hz'⟩
    · obtain ⟨hc, hz⟩ := (sfin_iff X u _).1 ha2
      obtain ⟨hc', hz'⟩ := (sfin_iff X u _).1 hb2
      rw [Prod.snd_mul, fmat_mul]
      exact ⟨C1_mul hc hc', mul_sub_one_mulVec_mem_spL hc _ hz hz'⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨(sinf_iff X u _).2 fun v => ?_, (sfin_iff X u _).2 ?_⟩
    · obtain ⟨hc, hz⟩ := (sinf_iff X u _).1 ha1 v
      have e1 : uMat ((a⁻¹).1 v) = uMat ((a.1 v)⁻¹) := by rw [Prod.fst_inv, Pi.inv_apply]
      rw [e1]
      exact ⟨C1_of_left_inverse hc (uMat_inv_mul _), inverse_sub_one_mulVec_mem_SpL_of_C1 hc (uMat_inv_mul _) _ hz⟩
    · obtain ⟨hc, hz⟩ := (sfin_iff X u _).1 ha2
      rw [Prod.snd_inv]
      exact ⟨C1_of_left_inverse hc (fmat_inv_mul X _), inverse_sub_one_mulVec_mem_SpL_of_C1 hc (fmat_inv_mul X _) _ hz⟩
def SratComp : Prop := ∀ γ ∈ Srat X u, γ.1 ∈ X.SinfU u ∧ γ.2 ∈ SfinU X u
end SGrp
section LeftInv
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def RatLevi : Prop :=
  ∀ γ ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I, γ.1 ∈ X.SinfU u → γ.2 ∈ SfinU X u →
    ∃ ν η : X.B.I.GA, γ = ν * η ∧ ν ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I ∧ ν.1 ∈ X.NinfU u ∧
      ν.2 ∈ X.NfinU u ∧ η ∈ Gam X u
def PsiProd : Prop :=
  ∀ ν ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I, ν.1 ∈ X.NinfU u → ν.2 ∈ X.NfinU u →
    X.psiInfU u ν.1 * X.psiFinU u ν.2 = 1
end LeftInv
section Reprod
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Reprod
section Meas
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Meas
section Final
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Final
section Cols
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def BaseLevelSetClosed : Prop := ∀ h ∈ K0 X u, h ∈ HaarTransversal X u
def GamFinOrd : Prop :=
  ∀ (r : Hfin X u) (γ : Gam X u),
    (∀ y ∈ frameOrthogonalLattice X u, X.B.I.fmat ((r : X.B.I.Gf)⁻¹ * (iotaF X u γ : X.B.I.Gf) * r) *ᵥ y ∈ frameOrthogonalLattice X u) →
      IsOfFinOrder γ
def GamUnip : Prop :=
  ∀ (r : Hfin X u) (γ : Gam X u), (r⁻¹ * iotaF X u γ * r) ∈ HaarTransversal X u → IsOfFinOrder γ → γ = 1
def ClassFin (hK : X.LevelSubgroupCharacter) : Prop := Finite (Formalism.L2.SG.ColsDim.Classes (iotaF X u) (Ku X u hK))
end Cols
section ClassIn
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def WuDefinite : Prop :=
  ∀ ι : X.B.I.F →+* ℝ,
    (∀ x : Fin X.B.I.n → X.B.I.E, x ≠ 0 → (∀ s ∈ fixSet X u, Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J s x = 0) →
      ∃ a : X.B.I.F, algebraMap X.B.I.F X.B.I.E a = Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J x x ∧ 0 < ι a) ∨
    (∀ x : Fin X.B.I.n → X.B.I.E, x ≠ 0 → (∀ s ∈ fixSet X u, Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J s x = 0) →
      ∃ a : X.B.I.F, algebraMap X.B.I.F X.B.I.E a = Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J x x ∧ ι a < 0)
end ClassIn
end Formalism.L2.SG.PoincareInHH.Cut


