-- Prove2me | solution 1 for GlobalTheory.SkewBasis.exists_orthonormal_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:30.790951+00:00
-- url     : https://prove2.me/submissions/f3b78c37-d06d-445f-96fd-8e66de1ca6f9

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Definitions.hex_03.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltration
import Theorems.hex_4a.hex_fe.Thm_GlobalTheory_SkewBasis_exists_orthonormal_on
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.SkewBasis
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.SkewBasis
theorem _root_.solution {d m : ℕ} (P : ℕ → Submodule ℝ V) (deg : Fin d → ℕ)
    (hP : ∀ c, P (c + 1) ≤ P c) (hm : P m = ⊥)
    (hd : ∀ c, Module.finrank ℝ (P c) =
      Module.finrank ℝ (P (c + 1)) + Fintype.card {i : Fin d // deg i = c}) :
    ∃ b : Fin d → V, (∀ i k, inner ℝ (b i) (b k) = if i = k then 1 else 0) ∧
      ∀ c, P c = Submodule.span ℝ (b '' {i | c ≤ deg i}) := by
  classical

  have hQ : ∀ c, Module.finrank ℝ ((P (c + 1))ᗮ ⊓ P c : Submodule ℝ V) =
      Fintype.card {i : Fin d // deg i = c} := fun c =>
    Submodule.finrank_add_inf_finrank_orthogonal' (hP c) (hd c).symm
  have hf : ∀ c, ∃ f : Fin d → V,
      (∀ i k, deg i = c → deg k = c → inner ℝ (f i) (f k) = if i = k then 1 else 0) ∧
      ((P (c + 1))ᗮ ⊓ P c : Submodule ℝ V) = Submodule.span ℝ (f '' {i | deg i = c}) :=
    fun c => exists_orthonormal_on (fun i => deg i = c) _ (hQ c)
  choose f hfo hfs using hf
  have hanti : Antitone P := antitone_nat_of_succ_le hP
  have hbQ : ∀ i, f (deg i) i ∈ ((P (deg i + 1))ᗮ ⊓ P (deg i) : Submodule ℝ V) := by
    intro i
    rw [hfs (deg i)]
    exact Submodule.subset_span ⟨i, (rfl : deg i = deg i), rfl⟩

  have horth : ∀ c c', c < c' → ∀ x ∈ ((P (c + 1))ᗮ ⊓ P c : Submodule ℝ V),
      ∀ y ∈ ((P (c' + 1))ᗮ ⊓ P c' : Submodule ℝ V), inner ℝ x y = 0 := by
    intro c c' hcc x hx y hy
    have hy' : y ∈ P (c + 1) := hanti (Nat.succ_le_of_lt hcc) hy.2
    exact Submodule.inner_left_of_mem_orthogonal hy' hx.1
  have hbot : ∀ c, m ≤ c → P c = ⊥ := fun c hc => le_bot_iff.mp ((hanti hc).trans hm.le)
  have hdeg : ∀ i, deg i < m := by
    intro i
    by_contra h'
    have h : m ≤ deg i := not_lt.mp h'
    have h1 := hd (deg i)
    rw [hbot _ h, hbot _ (by omega)] at h1
    simp only [finrank_bot, zero_add] at h1
    exact (Fintype.card_eq_zero_iff.mp h1.symm).false ⟨i, rfl⟩
  refine ⟨fun i => f (deg i) i, ?_, ?_⟩
  · intro i k
    rcases lt_trichotomy (deg i) (deg k) with h | h | h
    · have hik : i ≠ k := fun e => by subst e; exact lt_irrefl _ h
      rw [if_neg hik]
      exact horth _ _ h _ (hbQ i) _ (hbQ k)
    · show inner ℝ (f (deg i) i) (f (deg k) k) = _
      rw [← h]
      exact hfo (deg i) i k rfl h.symm
    · have hik : i ≠ k := fun e => by subst e; exact lt_irrefl _ h
      rw [if_neg hik, real_inner_comm]
      exact horth _ _ h _ (hbQ k) _ (hbQ i)
  ·
    have key : ∀ j c, m ≤ c + j → P c = Submodule.span ℝ ((fun i => f (deg i) i) '' {i | c ≤ deg i}) := by
      intro j
      induction j with
      | zero =>
        intro c hc
        have hempty : {i | c ≤ deg i} = (∅ : Set (Fin d)) := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          have := hdeg i
          omega
        rw [hbot c (by omega), hempty, Set.image_empty, Submodule.span_empty]
      | succ j ih =>
        intro c hc
        have h1 := ih (c + 1) (by omega)
        have hsplit : {i | c ≤ deg i} = {i | c + 1 ≤ deg i} ∪ {i | deg i = c} := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          omega
        have himg : (fun i => f (deg i) i) '' {i | deg i = c} = f c '' {i | deg i = c} := by
          apply Set.image_congr
          intro i hi
          have hi' : deg i = c := hi
          simp only [hi']
        rw [hsplit, Set.image_union, Submodule.span_union, ← h1, himg, ← hfs c]
        exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hP c)).symm
    intro c
    exact key m c (by omega)
end GlobalTheory.SkewBasis
