-- Prove2me | solution 1 for GlobalTheory.SWACase.all_of_ranges
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:56:37.558033+00:00
-- url     : https://prove2.me/submissions/49ad1aa4-a0ad-43fe-a304-6e0c8ba3e88d

import Mathlib
import Definitions.hex_22.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicWitt_981ed1485b636a38
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WeilRangeOfAll
import Theorems.hex_18.hex_ec.Thm_GlobalTheory_SWACase_range_cases
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWACase
open GlobalTheory.SWLit
namespace GlobalTheory.SWACase
theorem _root_.solution (h₁ : WeilRange) (h₂ : MidRange) (h₃ : LowRange) : GlobalTheory.Published.SiegelWeilAnisotropicWitt := by
  intro F E _ _ _ _ _ σ hCM hU ψ hψ n m hn hm
  rcases range_cases n m with h | h | h
  · exact h₁ F E σ hCM hU ψ hψ n m hn hm h
  · exact h₂ F E σ hCM hU ψ hψ n m hn hm h
  · exact h₃ F E σ hCM hU ψ hψ n m hn hm h
end GlobalTheory.SWACase
