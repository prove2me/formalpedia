-- Prove2me | Definitions.hex_8f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:30:42.258155+00:00
-- url     : https://prove2.me/theorems/8ffe0995-2c7e-4c92-a478-653762dd0bdd
-- title:
--   Unitary Iwasawa Bruhat Decomposition
-- statement:
--   Definitions and structural lemmas for Unitary Iwasawa Bruhat Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwasawaBruhatDecomposition.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
namespace GlobalTheory.CompanionTheory.BruhatIw
section Mat
variable {L : Type} [Field L] {σ : L →+* L} {n : ℕ}
abbrev mat (g : GU σ n) : Matrix (Fin n) (Fin n) L := ((g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)
theorem mat_mul_apply (g h : GU σ n) (i j : Fin n) :
    mat (g * h) i j = ∑ l, mat g i l * mat h l j := by
  show ((mat g) * (mat h)) i j = _
  rw [Matrix.mul_apply]
theorem mat_one_apply (i j : Fin n) : mat (1 : GU σ n) i j = if i = j then 1 else 0 := by
  show (1 : Matrix (Fin n) (Fin n) L) i j = _
  rw [Matrix.one_apply]
theorem mat_inv_apply (g : GU σ n) (i j : Fin n) : mat g⁻¹ i j = σ (mat g j.rev i.rev) :=
  (GlobalTheory.LGrp.mem_GU_iff σ n g.1).1 g.2 i j
theorem sum_mul_inv (g : GU σ n) (i j : Fin n) :
    ∑ l, mat g i l * mat g⁻¹ l j = if i = j then 1 else 0 := by
  rw [← mat_mul_apply, mul_inv_cancel, mat_one_apply]
theorem sum_inv_mul (g : GU σ n) (i j : Fin n) :
    ∑ l, mat g⁻¹ i l * mat g l j = if i = j then 1 else 0 := by
  rw [← mat_mul_apply, inv_mul_cancel, mat_one_apply]
def trU (g : GU σ n) : GU σ n :=
  ⟨⟨(mat g).transpose, (mat g⁻¹).transpose,
    by rw [← Matrix.transpose_mul]
       show (mat (g⁻¹ * g)).transpose = 1
       rw [inv_mul_cancel]; exact Matrix.transpose_one,
    by rw [← Matrix.transpose_mul]
       show (mat (g * g⁻¹)).transpose = 1
       rw [mul_inv_cancel]; exact Matrix.transpose_one⟩,
   (GlobalTheory.LGrp.mem_GU_iff σ n _).2 fun i j => mat_inv_apply g j i⟩
def eichM (σ : L →+* L) (p : Fin n) (z : Fin n → L) : Matrix (Fin n) (Fin n) L := fun i j =>
  if i = p then z j
  else if j = p.rev then (if i = p.rev then 1 else - σ (z i.rev))
  else if i = j then 1 else 0
def IsoAt (M : Matrix (Fin n) (Fin n) L) (a c : Fin n) : Prop :=
  M a c ≠ 0 ∧ (∀ j, j ≠ c → M a j = 0) ∧ ∀ i, i ≠ a → M i c = 0
theorem IsoAt.rev {g : GU σ n} {a c : Fin n} (h : IsoAt (mat g) a c) : IsoAt (mat g) a.rev c.rev := by
  have e1 : ∀ y, mat g⁻¹ y a * mat g a c = if y = c then 1 else 0 := by
    intro y
    rw [← sum_inv_mul g y c, Finset.sum_eq_single a]
    · intro l _ hl; rw [h.2.2 l hl, mul_zero]
    · simp
  have e2 : ∀ x, mat g a c * mat g⁻¹ c x = if a = x then 1 else 0 := by
    intro x
    rw [← sum_mul_inv g a x, Finset.sum_eq_single c]
    · intro l _ hl; rw [h.2.1 l hl, zero_mul]
    · simp
  have e3 : ∀ j, σ (mat g a.rev j) = mat g⁻¹ j.rev a := by
    intro j; rw [mat_inv_apply, Fin.rev_rev]
  have e4 : ∀ i, σ (mat g i c.rev) = mat g⁻¹ c i.rev := by
    intro i; rw [mat_inv_apply, Fin.rev_rev]
  refine ⟨fun h0 => ?_, fun j hj => ?_, fun i hi => ?_⟩
  · have h1 := e3 c.rev
    rw [Fin.rev_rev, h0, map_zero] at h1
    have h2 := e1 c
    rw [← h1, zero_mul, if_pos rfl] at h2
    exact zero_ne_one h2
  · have h2 := e1 j.rev
    have hne : j.rev ≠ c := fun hh => hj (by rw [← hh, Fin.rev_rev])
    rw [if_neg hne] at h2
    have h3 : mat g⁻¹ j.rev a = 0 := (mul_eq_zero.1 h2).resolve_right h.1
    rw [← e3] at h3
    exact (map_eq_zero σ).1 h3
  · have h2 := e2 i.rev
    have hne : a ≠ i.rev := fun hh => hi (by rw [hh, Fin.rev_rev])
    rw [if_neg hne] at h2
    have h3 : mat g⁻¹ c i.rev = 0 := (mul_eq_zero.1 h2).resolve_left h.1
    rw [← e4] at h3
    exact (map_eq_zero σ).1 h3
def RedU (g : GU σ n) (k : ℕ) : Prop :=
  ∀ b : Fin n, (b.val < k ∨ n ≤ b.val + k) → ∃ c, IsoAt (mat g) b c
end Mat
section Val
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
end Val
end GlobalTheory.CompanionTheory.BruhatIw
end


