-- Prove2me | Definitions.hex_56.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoboundaryOfInvariantUnitaryStepConstants
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoboundaryOfInvariantUnitaryStepConstants
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T00:12:04.446008+00:00
-- url     : https://prove2.me/theorems/565760dd-c993-5a09-a09c-045f42f99a30
-- title:
--   Exists Coboundary Of Invariant Unitary Step Constants
-- statement:
--   Definitions and structural lemmas for Exists Coboundary Of Invariant Unitary Step Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
namespace GlobalTheory.GaugeAlg
open Matrix Formalism.UG
section Lin
variable {E : Type} [Field E] (s : E →+* E)
def HN {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Prop := (∀ i j, s (J j i) = J i j) ∧ J.det ≠ 0
def blk {n : ℕ} (a : E) (J : Matrix (Fin n) (Fin n) E) : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → E) (Fin.cons (α := fun _ => E) a 0)
    fun i => Fin.cons (α := fun _ => E) 0 (J i))
def two {n : ℕ} (p q r u : E) : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) E :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1 + 1) → E)
    (Fin.cons (α := fun _ => E) p (Fin.cons (α := fun _ => E) q 0))
    (Fin.cons (α := fun _ => Fin (n + 1 + 1) → E)
      (Fin.cons (α := fun _ => E) r (Fin.cons (α := fun _ => E) u 0))
      fun i => Fin.cons (α := fun _ => E) 0 (Fin.cons (α := fun _ => E) 0
        ((1 : Matrix (Fin n) (Fin n) E) i))))
def Cong {n : ℕ} (J K : Matrix (Fin n) (Fin n) E) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) E, P.det ≠ 0 ∧ cT s P * J * P = K
def Bin (a b a' b' : E) : Prop :=
  ∃ p q r u : E, s p * a * p + s r * b * r = a' ∧ s p * a * q + s r * b * u = 0 ∧
    s q * a * p + s u * b * r = 0 ∧ s q * a * q + s u * b * u = b'
section
variable {n : ℕ} (a b : E) (J K : Matrix (Fin n) (Fin n) E)
@[simp] theorem blk_00 : blk a J 0 0 = a := rfl
@[simp] theorem blk_0s (j : Fin n) : blk a J 0 j.succ = 0 := rfl
@[simp] theorem cornerScalarBlockMatrix_apply_succ_zero (i : Fin n) : blk a J i.succ 0 = 0 := rfl
@[simp] theorem blk_ss (i j : Fin n) : blk a J i.succ j.succ = J i j := rfl
theorem blk_mul : blk a J * blk b K = blk (a * b) (J * K) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
theorem cT_blk : cT s (blk a J) = blk (s a) (cT s J) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [cT]
theorem det_blk : (blk a J).det = a * J.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have : (blk a J).submatrix Fin.succ Fin.succ = J := by
    ext i j; simp
  simp [this]
end
variable {s}
theorem Cong.blk {n : ℕ} {J K : Matrix (Fin n) (Fin n) E} (h : Cong s J K) (a : E) :
    Cong s (blk a J) (blk a K) := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨GlobalTheory.GaugeAlg.blk 1 P, by simp [det_blk, hP], by simp [cT_blk, blk_mul]⟩
end Lin
section Chain
variable {E : Type} [Field E] [CharZero E] {s : E →+* E}
def Quad {V : Type} [AddCommGroup V] [Module E V] (g : V → E) : Prop :=
  ∀ u v : V, ∃ b : E, ∀ t : ℕ, g (u + (t : E) • v) = g u + b * t + g v * t ^ 2
def Adj (s : E →+* E) {n : ℕ} (a : E) (J₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (a' : E)
    (J₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : Prop :=
  ∃ (b b' : E) (J₀ : Matrix (Fin n) (Fin n) E), Cong s J₁ (blk b J₀) ∧ Cong s J₂ (blk b' J₀) ∧
    Bin s a b a' b'
end Chain
section Cob
variable {E : Type} [Field E] {s : E →+* E} {Γ : Type} [CommGroup Γ]
open Classical in

def pot (s : E →+* E) (C : ∀ n : ℕ, E → Matrix (Fin n) (Fin n) E → Γ) :
    ∀ n : ℕ, Matrix (Fin n) (Fin n) E → Γ :=
  fun n => Nat.rec (motive := fun n => Matrix (Fin n) (Fin n) E → Γ) (fun _ => 1)
    (fun n A J => if h : ∃ p : E × Matrix (Fin n) (Fin n) E, Cong s J (blk p.1 p.2) then
      C n h.choose.1 h.choose.2 * A h.choose.2 else 1) n
end Cob
section Main
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
def incl (E : Type) [Field E] (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) E :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E).submatrix id Fin.succ
def e0 (E : Type) [Field E] (n : ℕ) : Fin 1 → Fin (n + 1) → E := fun _ => Pi.single 0 1
end Main
end GlobalTheory.GaugeAlg


