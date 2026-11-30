-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.tie_TTwVals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:17:09.307471+00:00
-- url     : https://prove2.me/submissions/a9d4a479-d2b9-4054-8077-ad71780db0b7

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_0e.hex_5e.Thm_Formalism_MainNotions_Inhab_tie_TTwVals_of_mem
import Theorems.hex_7e.hex_04.Thm_Formalism_MainNotions_Inhab_exists_place_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (dr : Set ℕ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
open Classical
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (p : ℕ) (hp : p.Prime) :
    TTwVals (tieWeightData L0 X0 K dr len hw hg hu) p =
      if UnderSupp L0 p then {(G.TTP X0 K (G.aL L0) (G.bL L0) p).image Formalism.HC.Frame.A.val} else ∅ := by
  by_cases h : UnderSupp L0 p
  · rw [if_pos h]
    have hex : ∃ w0, w0 ∈ suppAt (tieWeightData L0 X0 K dr len hw hg hu) p := by
      rcases h with h | h | ⟨w, hw', hwp⟩
      · obtain ⟨w0, h0⟩ := exists_place_over D p hp
        exact ⟨w0, Finset.mem_filter.2 ⟨(mem_tieSupp L0 w0).2 (Or.inl (by rw [h0]; exact h)), h0⟩⟩
      · obtain ⟨w0, h0⟩ := exists_place_over D p hp
        exact ⟨w0, Finset.mem_filter.2 ⟨(mem_tieSupp L0 w0).2 (Or.inr (Or.inl (by rw [h0]; exact h))), h0⟩⟩
      · exact ⟨w, Finset.mem_filter.2 ⟨(mem_tieSupp L0 w).2 (Or.inr (Or.inr hw')), hwp⟩⟩
    obtain ⟨w0, h0⟩ := hex
    exact tie_TTwVals_of_mem L0 X0 K dr len hw hg hu p w0 h0
  · rw [if_neg h]
    unfold TTwVals
    rw [Finset.image_eq_empty]
    unfold suppAt
    rw [Finset.filter_eq_empty_iff]
    intro w hw' hwp
    apply h
    rcases (mem_tieSupp L0 w).1 hw' with h1 | h1 | h1
    · exact Or.inl (by rw [← hwp]; exact h1)
    · exact Or.inr (Or.inl (by rw [← hwp]; exact h1))
    · exact Or.inr (Or.inr ⟨w, h1, hwp⟩)
end Formalism.MainNotions.Inhab
