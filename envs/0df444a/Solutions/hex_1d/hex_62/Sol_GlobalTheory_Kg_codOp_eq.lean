-- Prove2me | solution 1 for GlobalTheory.Kg.codOp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:09:12.373399+00:00
-- url     : https://prove2.me/submissions/e1c16a6a-28c1-4e5c-b1e3-278186405a33

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {M : Type} [AddCommGroup M] [Module ℂ M] {d : ℕ}
namespace GlobalTheory.Kg
theorem _root_.solution {ε : T → Fin n → Bool} (E : T → Fin n → Fin n → Module.End ℂ M)
    (ξ : T → Fin n → Fin n → Matrix (Fin d) (Fin d) ℂ) :
    codOp (ε := ε) E ξ = fun x => trOp (famB M ξ) x - trOp (famA d E) x := rfl
end GlobalTheory.Kg
