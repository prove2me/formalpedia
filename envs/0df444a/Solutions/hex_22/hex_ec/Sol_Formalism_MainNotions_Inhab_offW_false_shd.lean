-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.offW_false_shd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:41:36.410135+00:00
-- url     : https://prove2.me/submissions/9059f35c-a799-4bdb-8f00-62ec630ccbcc

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
import Theorems.hex_c8.hex_60.Thm_Formalism_MainNotions_Inhab_mem_TT_iff_image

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
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D : D7} (L : SizeData₂ D) (offS : ℕ → ℕ → ℝ)
    (hS : ∀ j ∈ SizeData₂.lifts D, ∀ t : G.HH D, wj D j (tauOf D (false, t)) - (G.bL L t : ℝ) = offS j t.val)
    (j t : ℕ) :
    offW L j (false, D.R.ofNat t) = offShd D.R (D.host.TT.image Formalism.HC.Frame.A.val) L.sc offS j t := by
  unfold offW offShd
  have hv : (D.R.ofNat t).val = t % D.R.n := D.R.val_ofNat t
  by_cases hj : j ∈ SizeData₂.lifts D
  · have hj' : j ∈ Finset.Icc 1 D.R.m := hj
    rw [if_pos hj, if_pos hj', ← hv, ← hS j hj]
    by_cases h : (D.R.ofNat t) ∈ D.host.TT
    · rw [if_pos ⟨rfl, h⟩]
    · rw [if_neg (fun h' => h h'.2)]
      have e : G.bL L (D.R.ofNat t) = 0 := by unfold G.bL; rw [dif_neg h]
      rw [e, Int.cast_zero]
  · have hj' : j ∉ Finset.Icc 1 D.R.m := hj
    rw [if_neg hj, if_neg hj']
    unfold offC
    have h2 : ¬ G.IsThickPl D (false, (D.R.ofNat t)) := fun h => Bool.noConfusion h.1
    rw [if_neg h2, ← hv]
    by_cases h : (D.R.ofNat t) ∈ D.host.TT
    · rw [if_pos (show G.IsTopPl D (false, (D.R.ofNat t)) from ⟨rfl, h⟩), if_pos ((mem_TT_iff_image _).1 h)]
    · rw [if_neg (fun h' : G.IsTopPl D (false, (D.R.ofNat t)) => h h'.2),
        if_neg (fun h' => h ((mem_TT_iff_image _).2 h'))]
end Formalism.MainNotions.Inhab
