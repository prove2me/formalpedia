-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_cN_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:35:05.206749+00:00
-- url     : https://prove2.me/submissions/6a55b991-c538-4881-b9e3-ac2da1e67e03

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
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
    ((ea_cN hn t lam0 w J s : ℕ) : ℤ) = nu t lam0 w J ((ea_eS hn).symm s) 1 :=
  Int.toNat_of_nonneg (ea_nu_nonneg h hJ1 hJ _ 1)
end Formalism.MainNotions.FormalGroupSystem.Pf
