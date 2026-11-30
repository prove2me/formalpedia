-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_capG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:33.560247+00:00
-- url     : https://prove2.me/submissions/be9262a6-30ea-48ea-9281-9cd67071cbce

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
import Theorems.hex_f8.hex_c0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_mem_tT
import Theorems.hex_3f.hex_b6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_alG
import Theorems.hex_0c.hex_fa.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_cN_cast
import Theorems.hex_0f.hex_ce.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_al_eq
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_65.hex_37.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_nu_nonneg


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
    ((Formalism.InvariantFactorPaths.G7.capG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s : ℕ) : ℤ) =
      cap t TT lam0 w J ((ea_eS hn).symm s) := by
  have hA := ea_alG hn h hJ1 hJ s
  have hC := ea_cN_cast hn h hJ1 hJ s
  unfold Formalism.InvariantFactorPaths.G7.capG cap
  by_cases hs : (ea_eS hn).symm s ∈ TT
  · rw [if_pos hs]
    have hal := ea_al_eq h hJ1 hJ _ hs
    have h2 := ea_nu_nonneg h hJ1 hJ ((ea_eS hn).symm s) 2
    have hle : Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s ≤
        ea_cN hn t lam0 w J s := by
      have : ((Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s : ℕ) : ℤ) ≤
          ((ea_cN hn t lam0 w J s : ℕ) : ℤ) := by rw [hA, hC, hal]; omega
      exact_mod_cast this
    rw [Nat.cast_sub hle, hA, hC, hal]
    ring
  · rw [if_neg hs]
    have h0 : Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s = 0 := by
      unfold Formalism.InvariantFactorPaths.G7.alG
      rw [if_neg (mt (ea_mem_tT hn s).1 hs)]
    rw [h0, Nat.sub_zero, hC]
end Formalism.MainNotions.FormalGroupSystem.Pf
