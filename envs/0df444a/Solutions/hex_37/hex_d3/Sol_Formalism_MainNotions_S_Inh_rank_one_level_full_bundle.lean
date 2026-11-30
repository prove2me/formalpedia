-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.rank_one_level_full_bundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:19.941216+00:00
-- url     : https://prove2.me/submissions/c523ab03-6b51-4298-90ad-5088eb2c25a5

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_ca.hex_8d.Thm_Formalism_MainNotions_S_Inh_size_condition_exists
import Theorems.hex_cd.hex_d5.Thm_Formalism_MainNotions_S_Inh_hyp_rank_one_level
import Theorems.hex_12.hex_4a.Thm_Formalism_MainNotions_S_Inh_haar_measure_ok_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (r : ℕ) (C : ℝ) (N : ℕ) :
    ∃ (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ) (h : L.Haar) (A : ℝ) (mm : ℕ),
      L.r = r ∧ HypC L u u' I ∧ h.Ok ∧ Big C L N A mm := by
  obtain ⟨h, hh⟩ := haar_measure_ok_exists (rankOneLevel r 0 4)
  obtain ⟨A, mm, hB⟩ := size_condition_exists C (rankOneLevel r 0 4) N
  exact ⟨_, _, _, _, h, A, mm, rfl, hyp_rank_one_level r, hh, hB⟩
end Formalism.MainNotions.S.Inh
