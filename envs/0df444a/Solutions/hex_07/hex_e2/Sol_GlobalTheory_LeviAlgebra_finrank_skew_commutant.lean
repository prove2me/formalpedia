-- Prove2me | solution 1 for GlobalTheory.LeviAlgebra.finrank_skew_commutant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:44:01.152431+00:00
-- url     : https://prove2.me/submissions/3a3d8666-4d88-43de-9f8a-09945fc4e0d4

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLevi
import Theorems.hex_34.hex_b9.Thm_GlobalTheory_LeviAlgebra_finrank_commutant
import Theorems.hex_bd.hex_8d.Thm_GlobalTheory_LeviAlgebra_trace_of_proj
import Theorems.hex_3a.hex_7f.Thm_GlobalTheory_LeviAlgebra_finrank_real_form
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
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
open scoped ComplexOrder
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.LeviAlgebra
variable {n : ℕ}
namespace GlobalTheory.LeviAlgebra
theorem _root_.solution (ε : Fin n → Bool) {a : ℕ} (j : Fin a → ℕ)
    (u : Fin a → Matrix (Fin n) (Fin n) ℂ) (hu : OrthogonalIdempotents u) (hH : ∀ i, (u i)ᴴ = u i)
    (hiso : ∀ i k, u i * Formalism.REAL.Jm ε * u k = 0) (htr : ∀ i, (u i).trace = j i)
    (G : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hG : ∀ X, X ∈ G ↔ (∀ i, X * u i = u i * X) ∧ Formalism.REAL.inG ε X) :
    Module.finrank ℝ G = (n - 2 * ∑ i, j i) ^ 2 + 2 * ∑ i, j i ^ 2 := by
  set J := Formalism.REAL.Jm ε with hJ
  have hJJ : J * J = 1 := Formalism.REAL.Jm_mul_self ε
  have hJH : Jᴴ = J := Formalism.REAL.Jm_conjTranspose ε
  have hJJ' : ∀ X : Matrix (Fin n) (Fin n) ℂ, J * (J * X) = X := fun X => by rw [← mul_assoc, hJJ, one_mul]
  have hiso' : ∀ i k (X : Matrix (Fin n) (Fin n) ℂ), u i * (J * (u k * X)) = 0 := fun i k X => by
    rw [← mul_assoc, ← mul_assoc, hiso, zero_mul]
  let e : Fin a ⊕ Fin a → Matrix (Fin n) (Fin n) ℂ := Sum.elim u fun i => J * u i * J
  have he : OrthogonalIdempotents e := by
    constructor
    · rintro (i | i)
      · exact hu.idem i
      · change J * u i * J * (J * u i * J) = J * u i * J
        simp only [mul_assoc, hJJ']
        rw [← mul_assoc (u i) (u i), (hu.idem i).eq]
    · rintro (i | i) (k | k) hik
      · exact hu.ortho fun h => hik (by rw [h])
      · change u i * (J * u k * J) = 0
        simp only [mul_assoc, hiso']
      · change J * u i * J * u k = 0
        rw [mul_assoc J, mul_assoc J, hiso, mul_zero]
      · change J * u i * J * (J * u k * J) = 0
        simp only [mul_assoc, hJJ']
        rw [← mul_assoc (u i) (u k), hu.ortho fun h => hik (by rw [h])]
        simp
  have hc := CompleteOrthogonalIdempotents.option he
  have hmem : ∀ X, X ∈ commutant (fun x : Option (Fin a ⊕ Fin a) => x.elim (1 - ∑ i, e i) e) ↔
      (∀ i, X * u i = u i * X) ∧ ∀ i, X * (J * u i * J) = J * u i * J * X := by
    intro X
    constructor
    · intro h
      exact ⟨fun i => h (some (Sum.inl i)), fun i => h (some (Sum.inr i))⟩
    · intro h
      have h' : ∀ k, X * e k = e k * X := by
        rintro (i | i)
        exacts [h.1 i, h.2 i]
      rintro (_ | k)
      · change X * (1 - ∑ i, e i) = (1 - ∑ i, e i) * X
        simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, h', mul_one, one_mul]
      · exact h' k
  have hadj : ∀ (X p : Matrix (Fin n) (Fin n) ℂ), pᴴ = p → X * p = p * X →
      J * Xᴴ * J * (J * p * J) = J * p * J * (J * Xᴴ * J) := by
    intro X p hp h
    have a3 := congrArg Matrix.conjTranspose h
    simp only [Matrix.conjTranspose_mul, hp] at a3
    simp only [mul_assoc, hJJ']
    rw [← mul_assoc Xᴴ, ← a3, mul_assoc]
  have h1 := finrank_real_form ε (commutant (fun x : Option (Fin a ⊕ Fin a) => x.elim (1 - ∑ i, e i) e))
    (by
      intro X hX
      rw [hmem] at hX ⊢
      refine ⟨fun i => ?_, fun i => hadj X _ (hH i) (hX.1 i)⟩
      have := hadj X (J * u i * J) (by simp only [Matrix.conjTranspose_mul, hJH, hH, mul_assoc]) (hX.2 i)
      rwa [show J * (J * u i * J) * J = u i by simp only [mul_assoc, hJJ', hJJ, mul_one]] at this) G
    (by
      intro X
      rw [hG, hmem]
      refine ⟨fun h => ⟨⟨h.1, fun i => ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      have hX : Xᴴ * J = -(J * X) := eq_neg_of_add_eq_zero_left h.2
      have := hadj X _ (hH i) (h.1 i)
      rw [show J * Xᴴ * J = -X by rw [mul_assoc, hX, mul_neg, hJJ']] at this
      simpa using this)
  have h2 := finrank_commutant _ hc
  have htr' : ∀ i, (J * u i * J).trace = j i := fun i => by
    rw [Matrix.trace_mul_cycle, hJJ, one_mul, htr]
  have h3 : (1 - ∑ i, e i).trace = (n : ℂ) - 2 * ∑ i, (j i : ℂ) := by
    rw [Matrix.trace_sub, Matrix.trace_sum, Fintype.sum_sum_type]
    simp only [e, Sum.elim_inl, Sum.elim_inr, htr, htr', Matrix.trace_one, Fintype.card_fin]
    ring
  have h4 := trace_of_proj (1 - ∑ i, e i) (LinearMap.range (Matrix.toLin' (1 - ∑ i, e i)))
    (fun y => ⟨y, rfl⟩) (by
      rintro _ ⟨y, rfl⟩
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
      congr 1
      exact (hc.idem none).eq)
  generalize Module.finrank ℂ (LinearMap.range (Matrix.toLin' (1 - ∑ i, e i))) = r at h4
  have h5 : n = r + 2 * ∑ i, j i := by
    have : (n : ℂ) = r + 2 * ∑ i, (j i : ℂ) := by rw [← h4, h3]; ring
    exact_mod_cast this
  have h6 : n - 2 * ∑ i, j i = r := by omega
  rw [h1, h6]
  generalize Module.finrank ℂ (commutant (fun x : Option (Fin a ⊕ Fin a) => x.elim (1 - ∑ i, e i) e)) = d at h2 ⊢
  rw [Fintype.sum_option] at h2
  simp only [Option.elim_none, Option.elim_some, h4] at h2
  rw [Fintype.sum_sum_type] at h2
  simp only [e, Sum.elim_inl, Sum.elim_inr, htr, htr'] at h2
  apply Nat.cast_injective (R := ℂ)
  refine h2.trans ?_
  push_cast
  ring
end GlobalTheory.LeviAlgebra
