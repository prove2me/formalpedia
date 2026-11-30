-- Prove2me | solution 1 for GlobalTheory.JointHarm.lowering_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:56:06.739175+00:00
-- url     : https://prove2.me/submissions/2e6b7140-cd18-47a5-91d5-d776dbc39327

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5e.hex_5a.Thm_GlobalTheory_Capelli_pderiv_swap
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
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
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {p q r s : ℕ}
variable {e : Ln p q r s → σ} (he : Function.Injective e)
include he
omit he
variable {act : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
namespace GlobalTheory.JointHarm
theorem _root_.solution (e : Ln p q r s → σ) (P : MvPolynomial σ ℂ) :
    (∀ Z : Mat r s, IsPC Z → (∑ a, ∑ c, ∑ d, if linePos ((a, c) : Ln p q r s) then 0 else
      -Z c d • pderiv (e (a, c)) (pderiv (e (a, d)) P)) = 0) ↔
    P ∈ harmSub (zA e) (zB e) ⊓ harmSub (zC e) (zD e) := by
  have key : ∀ (c₀ d₀ : Ix r s) (F : Ix p q → Ix r s → Ix r s → MvPolynomial σ ℂ),
      (∑ a, ∑ c, ∑ d, if linePos ((a, c) : Ln p q r s) then 0 else -Eab c₀ d₀ c d • F a c d) =
        -∑ a, if linePos ((a, c₀) : Ln p q r s) then 0 else F a c₀ d₀ := by
    intro c₀ d₀ F
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single c₀, Finset.sum_eq_single d₀]
    · split_ifs <;> simp [Eab]
    · intro d _ hd; simp [Eab, Matrix.single_apply, hd.symm]
    · simp
    · intro c _ hc; simp [Eab, Matrix.single_apply, hc.symm]
    · simp
  have pc : ∀ c₀ d₀ : Ix r s, ¬ sameBlock c₀ d₀ → IsPC (Eab c₀ d₀) := by
    intro c₀ d₀ h a b hab
    rw [Eab, Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h hab
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have := h _ (pc (.inr j) (.inl i) id)
      rw [key, neg_eq_zero, Fintype.sum_sum_type] at this
      simp only [linePos, if_true, Bool.false_eq_true, if_false, Finset.sum_const_zero,
        add_zero] at this
      exact (Finset.sum_congr rfl fun _ _ => pderiv_swap _ _ _).trans this
    · have := h _ (pc (.inl j) (.inr i) id)
      rw [key, neg_eq_zero, Fintype.sum_sum_type] at this
      simp only [linePos, if_true, Bool.false_eq_true, if_false, Finset.sum_const_zero,
        zero_add] at this
      exact (Finset.sum_congr rfl fun _ _ => pderiv_swap _ _ _).trans this
  · rintro ⟨h1, h2⟩ Z hZ
    have z1 : ∀ c d, Z (.inl c) (.inl d) = 0 := fun c d => hZ _ _ trivial
    have z2 : ∀ c d, Z (.inr c) (.inr d) = 0 := fun c d => hZ _ _ trivial
    have g1 : ∀ c d, ∑ a : Fin p, pderiv (e (.inl a, .inr c)) (pderiv (e (.inl a, .inl d)) P) = 0 :=
      fun c d => (Finset.sum_congr rfl fun _ _ => pderiv_swap _ _ _).trans (h1 d c)
    have g2 : ∀ c d, ∑ a : Fin q, pderiv (e (.inr a, .inl c)) (pderiv (e (.inr a, .inr d)) P) = 0 :=
      fun c d => (Finset.sum_congr rfl fun _ _ => pderiv_swap _ _ _).trans (h2 d c)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ => ?_
    rcases c with c | c <;> rcases d with d | d <;>
      simp [linePos, z1, z2, ← Finset.smul_sum, g1, g2]
end GlobalTheory.JointHarm
