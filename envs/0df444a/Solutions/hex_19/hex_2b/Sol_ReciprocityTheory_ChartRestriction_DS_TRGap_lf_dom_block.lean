-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.lf_dom_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:33:39.841905+00:00
-- url     : https://prove2.me/submissions/3fb1ec5f-6595-4e90-b08c-366994b07369

import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Theorems.hex_e4.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_HW_rhoC_consec
import Theorems.hex_7e.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_lf_rhoHol_eq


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
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : BlockAnti ε lam) :
    ∀ a b : Fin n, a < b → ε a = ε b →
      (lowK ε lam + (rhoHol ε - rhoN ε)) b ≤ (lowK ε lam + (rhoHol ε - rhoN ε)) a := by
  have key : ∀ d : ℕ, ∀ a b : Fin n, b.val - a.val = d → a < b → ε a = ε b →
      rhoC ε a - rhoC ε b ≤ lam a - lam b := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a b hd hab he
      by_cases hc : ∃ c, a < c ∧ c < b ∧ ε c = ε a
      · obtain ⟨c, hac, hcb, hce⟩ := hc
        have hac' := Fin.lt_def.mp hac
        have hcb' := Fin.lt_def.mp hcb
        have e1 := ih (c.val - a.val) (by omega) a c rfl hac hce.symm
        have e2 := ih (b.val - c.val) (by omega) c b rfl hcb (hce.trans he)
        linarith
      · simp only [not_exists, not_and] at hc
        have h1 := HW.rhoC_consec ε hab he hc
        have h2 := hlam a b hab he
        linarith
  intro a b hab he
  have e := key _ a b rfl hab he
  have hh := lf_rhoHol_eq ε he
  simp only [lowK, Pi.add_apply, Pi.sub_apply]
  linarith
end ReciprocityTheory.ChartRestriction.DS.TRGap
