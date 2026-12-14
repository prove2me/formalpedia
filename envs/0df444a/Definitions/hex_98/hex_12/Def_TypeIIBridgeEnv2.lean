-- Prove2me | Definitions.hex_98.hex_12.Def_TypeIIBridgeEnv2
-- name    : TypeIIBridgeEnv2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T14:40:56.0464+00:00
-- url     : https://prove2.me/theorems/9812a1d9-d5cd-5b2a-a3cc-a080824117c4
-- title:
--   typeII bridge environment
-- statement:
--   AddCircle typeII in an environment that also has the TG family (no typeILog clash).
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_5e.hex_b6.Def_TG27C3Pub
open MeasureTheory Real Finset
open scoped BigOperators Classical

namespace Helfgott

/-- AddCircle form of typeII, mirroring `Helfgott.typeII` but usable without MinorArcTypeSums. -/
noncomputable def typeIIH (a : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, (if Odd m then
    (∑ d ∈ m.divisors.filter (U < ·), ((ArithmeticFunction.moebius d : ℝ) : ℂ)) *
      expSum (fun n => if Odd n ∧ V < n then
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
        ((m : ℕ) • a)
  else 0)

theorem probe_env_ok : (1 : ℝ) = 1 := rfl

end Helfgott


