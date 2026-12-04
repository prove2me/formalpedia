-- Prove2me | solution 1 for VeinottNoDiscount.Overtake.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T07:56:34.290486+00:00
-- url     : https://prove2.me/submissions/2c8823dc-befa-4877-afe0-acca56ffce3e

import Mathlib
import Definitions.hex_44.hex_8c.Def_BlackwellDiscreteDP_NearOne_LimitMatrix
import Definitions.hex_a2.hex_2c.Def_BlackwellDiscreteDP_NearOne_Model
import Definitions.hex_8e.hex_ad.Def_BlackwellDiscreteDP_NearOne_GainBias
import Definitions.hex_aa.hex_42.Def_VeinottNoDiscount_Overtake_Criteria
import Theorems.hex_9c.hex_75.Thm_VeinottNoDiscount_Improve_theorem_4
open Filter Topology Matrix BlackwellDiscreteDP.NearOne
namespace VeinottNoDiscount.Overtake

/-- **Theorem 4 (Blackwell).** `F″` is the (nonempty) set of all `f ε F` for which `f^∞` is
1-optimal.

Veinott, On Finding Optimal Policies in Discrete Dynamic Programming with No Discounting,
Ann. Math. Statist. 37(5):1284–1294 (1966), DOI 10.1214/aoms/1177699272, p. 1286, Theorem 4.

**Formalization Note.** 1-optimal (p. 1285: `lim_{β↗1}[V_β(π*) − U(β)] = 0` with `U(β)` the
value of a β-optimal policy) is the published `IsNearlyOptimal` (Veinott's footnote 2:
Blackwell's "nearly optimal"), encoded without `U` and comparing against every policy, not only
stationary ones. `F″` is `Fdprime M`. -/
theorem _root_.solution {St Act : Type*} [Fintype St] [DecidableEq St] [Nonempty St]
    [Fintype Act] [Nonempty Act] (M : Model St Act) :
    (VeinottNoDiscount.Improve.Fdprime M).Nonempty ∧
      ∀ f : St → Act, f ∈ VeinottNoDiscount.Improve.Fdprime M ↔ M.IsNearlyOptimal (Policy.stationary f) := by
  first
  | exact ⟨((VeinottNoDiscount.Improve.theorem_4 M)).1, (fun f => ⟨(fun hh1 => (((((VeinottNoDiscount.Improve.theorem_4 M)).2 f)).mp hh1)), (fun hh2 => hh1)⟩)⟩
  | (intros; exact ⟨((VeinottNoDiscount.Improve.theorem_4 M)).1, (fun f => ⟨(fun hh1 => (((((VeinottNoDiscount.Improve.theorem_4 M)).2 f)).mp hh1)), (fun hh2 => hh1)⟩)⟩)
  | (apply VeinottNoDiscount.Improve.theorem_4 <;> first | assumption | infer_instance)

end VeinottNoDiscount.Overtake
