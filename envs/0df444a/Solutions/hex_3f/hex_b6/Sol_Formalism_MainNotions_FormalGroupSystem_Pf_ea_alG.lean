-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_alG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:52:52.168452+00:00
-- url     : https://prove2.me/submissions/36a2d3af-64ff-42d0-8538-95f3035d805b

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
import Theorems.hex_12.hex_3e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_card_fin
import Theorems.hex_f8.hex_c0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_mem_tT
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_71.hex_a9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_card_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ} {ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
variable (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m)
include h hJ1 hJ
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (s : ZMod (2 * ν)) :
    ((Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s : ℕ) : ℤ) =
      al TT lam0 ((ea_eS hn).symm s) := by
  unfold Formalism.InvariantFactorPaths.G7.alG al
  by_cases hs : (ea_eS hn).symm s ∈ TT
  · rw [if_pos ((ea_mem_tT hn s).2 hs), if_pos hs]
    have e := ea_card_fin (ea_cN hn t lam0 w J s) (fun x => ea_colH t lam0 w J ((ea_eS hn).symm s) x = 1)
    unfold ea_hT
    rw [e]
    exact ea_card_one h hJ1 hJ _
  · rw [if_neg (fun h' => hs ((ea_mem_tT hn s).1 h')), if_neg hs]
    rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
