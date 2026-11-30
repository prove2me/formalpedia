-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.dirac_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:29.57996+00:00
-- url     : https://prove2.me/submissions/072f71cc-7c87-4f76-a9b7-ed4548ca7802

import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_98.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FockWeightWedgeLowerModes
import Theorems.hex_52.hex_80.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gb_rhoN_eq
import Theorems.hex_21.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gb_rhoC_ge
import Theorems.hex_28.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gb_phSum_le
import Theorems.hex_02.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gb_phSum_ge
import Theorems.hex_52.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kIrrHW_int
import Theorems.hex_0b.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_oppCount_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hg : Gap3 ε lam)
    {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E)
    {Ph : Finset (Fin n × Fin n)} (hPh : IsPosNC ε Ph) {W : Submodule ℂ M}
    (hW : IsKIrrHW ε E (lowK ε lam - phSum Ph) W) : BlockAnti ε (lam - phSum Ph) := by
  classical
  obtain ⟨hmono, h, hh, hn⟩ := hg
  have hF : Formalism.REAL.KRel ε E := fun a b c d _ _ => hE a b c d
  have hnc : ∀ x ∈ Ph, ε x.1 ≠ ε x.2 := fun x hx => (hPh x hx).2
  have hW' : IsKIrrHW ε E (lowK ε (lam - phSum Ph)) W := by
    have : lowK ε (lam - phSum Ph) = lowK ε lam - phSum Ph := by unfold lowK; abel
    rw [this]; exact hW
  intro a b hab he
  simp only [Pi.sub_apply]
  by_cases hc : ∃ c, a < c ∧ c < b ∧ ε c ≠ ε a
  · obtain ⟨c, hac, hcb, hce⟩ := hc
    have g1 := hh a c (Ne.symm hce)
    have g2 := hh c b (by rw [← he]; exact hce)
    rw [abs_of_pos (sub_pos.mpr (hmono hac))] at g1
    rw [abs_of_pos (sub_pos.mpr (hmono hcb))] at g2
    have pa := gb_phSum_le ε hnc a
    have pb := gb_phSum_ge ε hnc b
    have ob : oppCount ε b = oppCount ε a := by unfold oppCount; rw [he]
    rw [ob] at pb
    have oc : 2 ≤ oppCount ε c := by
      unfold oppCount
      have hsub : ({a, b} : Finset (Fin n)) ⊆ univ.filter fun x => ε x ≠ ε c := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        simp only [mem_filter, mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact Ne.symm hce
        · rw [← he]; exact Ne.symm hce
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hab.ne] at this
    have hsum := oppCount_add ε (Ne.symm hce)
    have oc' : (2:ℝ) ≤ oppCount ε c := by exact_mod_cast oc
    linarith
  · push Not at hc
    obtain ⟨N, hN⟩ := HW.kIrrHW_int ε hF hW' a b hab he
    have hC := gb_rhoC_ge ε hab he
    have hR := gb_rhoN_eq ε hab he hc
    simp only [lowK, Pi.add_apply, Pi.sub_apply] at hN
    have : (0:ℝ) ≤ N := Nat.cast_nonneg _
    linarith
end ReciprocityTheory.ChartRestriction.DS.TRGap
