-- Prove2me | Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:36:52.363944+00:00
-- url     : https://prove2.me/theorems/9986fc51-703a-442b-a6f7-6ba0f2b985a8
-- title:
--   Unitary Stabiliser Embedding Norm Laws
-- statement:
--   Definitions and structural lemmas for Unitary Stabiliser Embedding Norm Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryStabiliserEmbeddingNormLaws.lean

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e1.hex_d4.Thm_GlobalTheory_SepReal_embH_mul
import Theorems.hex_65.hex_f1.Thm_GlobalTheory_SepReal_embH_one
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
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
namespace GlobalTheory.SepReal
variable {n : ℕ}
section Entries
variable (e : Option (Fin n) ≃ Fin (n + 1))
@[simp] theorem embH_ss (h : Mat n) (i j : Fin n) : embH e h (e (some i)) (e (some j)) = h i j := by
  simp only [embH, Equiv.symm_apply_apply]
@[simp] theorem embH_nn (h : Mat n) : embH e h (e none) (e none) = 1 := by
  simp only [embH, Equiv.symm_apply_apply]
@[simp] theorem embH_ns (h : Mat n) (j : Fin n) : embH e h (e none) (e (some j)) = 0 := by
  simp only [embH, Equiv.symm_apply_apply]
@[simp] theorem embH_sn (h : Mat n) (i : Fin n) : embH e h (e (some i)) (e none) = 0 := by
  simp only [embH, Equiv.symm_apply_apply]
@[simp] theorem embL_ss (h : Mat n) (i j : Fin n) : embL e h (e (some i)) (e (some j)) = h i j := by
  simp only [embL, Equiv.symm_apply_apply]
@[simp] theorem embL_nn (h : Mat n) : embL e h (e none) (e none) = 0 := by
  simp only [embL, Equiv.symm_apply_apply]
@[simp] theorem embL_ns (h : Mat n) (j : Fin n) : embL e h (e none) (e (some j)) = 0 := by
  simp only [embL, Equiv.symm_apply_apply]
@[simp] theorem embL_sn (h : Mat n) (i : Fin n) : embL e h (e (some i)) (e none) = 0 := by
  simp only [embL, Equiv.symm_apply_apply]
theorem sum_e {M : Type} [AddCommMonoid M] (f : Fin (n + 1) → M) : ∑ a, f a = f (e none) + ∑ i, f (e (some i)) := by
  rw [← e.sum_comp, Fintype.sum_option]
theorem ext_e {A B : Mat (n + 1)} (h : ∀ x y, A (e x) (e y) = B (e x) (e y)) : A = B := by
  ext a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  exact h a b
theorem embH_eq (h : Mat n) : embH e h = embL e h + embH e 0 := by
  refine ext_e e fun x y => ?_
  cases x <;> cases y <;> simp
theorem embL_mul (a b : Mat n) : embL e (a * b) = embL e a * embL e b := by
  refine ext_e e fun x y => ?_
  cases x <;> cases y <;> simp [Matrix.mul_apply, sum_e e]
theorem embL_mul_q (a : Mat n) : embL e a * embH e 0 = 0 := by
  refine ext_e e fun x y => ?_
  cases x <;> cases y <;> simp [Matrix.mul_apply, sum_e e]
theorem q_mul_embL (a : Mat n) : embH e 0 * embL e a = 0 := by
  refine ext_e e fun x y => ?_
  cases x <;> cases y <;> simp [Matrix.mul_apply, sum_e e]
def embLₗ : Mat n →ₗ[ℂ] Mat (n + 1) where
  toFun := embL e
  map_add' a b := by
    refine ext_e e fun x y => ?_
    cases x <;> cases y <;> simp
  map_smul' c a := by
    refine ext_e e fun x y => ?_
    cases x <;> cases y <;> simp
end Entries
section Group
variable (e : Option (Fin n) ≃ Fin (n + 1)) {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool}
end Group
section Norms
variable (e : Option (Fin n) ≃ Fin (n + 1))
def blkH : Mat n × ℂ →+* Mat (n + 1) where
  toFun p := embL e p.1 + p.2 • embH e 0
  map_one' := by
    show embL e 1 + (1 : ℂ) • embH e 0 = 1
    rw [one_smul, ← embH_eq, embH_one]
  map_mul' p q := by
    show embL e (p.1 * q.1) + (p.2 * q.2) • embH e 0 = (embL e p.1 + p.2 • embH e 0) * (embL e q.1 + q.2 • embH e 0)
    have qq : embH e 0 * embH e 0 = embH e 0 := by rw [← embH_mul, mul_zero]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, embL_mul, embL_mul_q, q_mul_embL, qq,
      smul_zero, add_zero, zero_add, smul_smul, mul_comm]
  map_zero' := by
    show embL e 0 + (0 : ℂ) • embH e 0 = 0
    rw [zero_smul, add_zero]
    exact (embLₗ e).map_zero
  map_add' p q := by
    show embL e (p.1 + q.1) + (p.2 + q.2) • embH e 0 = (embL e p.1 + p.2 • embH e 0) + (embL e q.1 + q.2 • embH e 0)
    rw [show embL e (p.1 + q.1) = embL e p.1 + embL e q.1 from (embLₗ e).map_add _ _, add_smul]
    abel
end Norms
end GlobalTheory.SepReal


