-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.det_xm_nzd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:03.122204+00:00
-- url     : https://prove2.me/submissions/ea837d99-8c7d-4b9c-920b-a3961cf9ddd4

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_WeightOrderLemmas_exists_order
import Theorems.hex_99.hex_7e.Thm_GlobalTheory_WeightOrderLemmas_nzd_of_groebner
import Theorems.hex_13.hex_fb.Thm_GlobalTheory_WeightOrderLemmas_degree_qf
import Theorems.hex_dc.hex_e3.Thm_GlobalTheory_WeightOrderLemmas_degree_det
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
include h
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (t : Ix) (g : MvPolynomial (Lt Ix p q n) K) (hg : (xm p q n K t).det * g ∈ II Ix p q n K) :
    g ∈ II Ix p q n K := by
  obtain ⟨m, hm⟩ := exists_order (wt (Ix := Ix) (p := p) (q := q) (n := n))
  refine nzd_of_groebner m _ (fun i => (degree_qf h m hm i).1) ?_ _ (degree_det m hm t).1 ?_ g hg
  · rintro ⟨s, i, j⟩ ⟨s', i', j'⟩ hne v
    rw [(degree_qf h m hm _).2, (degree_qf h m hm _).2]
    by_contra hc
    apply hne
    have key : ∀ i : Ix × Fin p × Fin q, ¬ (Finsupp.single (xl i (lead h i)) 1 + Finsupp.single (yl i (lead h i)) 1 :
        Lt Ix p q n →₀ ℕ) v = 0 → v = xl i (lead h i) ∨ v = yl i (lead h i) := by
      intro i hi
      by_contra h3
      rw [not_or] at h3
      exact hi (by simp [Finsupp.single_eq_of_ne h3.1, Finsupp.single_eq_of_ne h3.2])
    rw [not_or] at hc
    rcases key _ hc.1 with h1 | h1 <;> rcases key _ hc.2 with h2 | h2 <;> rw [h1] at h2 <;>
      simp only [xl, yl, lead, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq, and_false,
        false_and] at h2 ⊢
    · exact ⟨h2.1.1, h2.1.2, by omega⟩
    · exact ⟨h2.1.1, by omega, h2.1.2⟩
  · rintro ⟨s, i, j⟩ v
    rw [(degree_qf h m hm _).2, (degree_det m hm _).2]
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    rw [Finsupp.finset_sum_apply] at h2
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    split_ifs at hk with hk'
    · rw [Finsupp.single_apply_ne_zero] at hk
      obtain ⟨rfl, -⟩ := hk
      apply h1
      simp only [Finsupp.add_apply, Finsupp.single_apply, xl, yl, lead, Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff]
      rw [if_neg (by omega), if_neg (by simp), add_zero]
    · simp at hk
end GlobalTheory.WeightOrderLemmas
