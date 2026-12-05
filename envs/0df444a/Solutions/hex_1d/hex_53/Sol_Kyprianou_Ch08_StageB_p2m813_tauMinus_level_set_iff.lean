-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m813_tauMinus_level_set_iff
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:47:14.371299+00:00
-- url     : https://prove2.me/submissions/62309f37-28cf-4928-8dc6-592f34a59e12

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_07.hex_bd.Thm_Kyprianou_Ch08_StageB_p2m813_firstPassage_ge_iff

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-! **The family, instantiated: `tauMinus`.**

For a path `g : ℝ≥0 → ℝ`, a level `a` and a time `c`:

```
tauMinus (fun s (_ : Unit) => g s) a () ≥ (c : WithTop ℝ≥0)
    ⟺  ∀ u : ℝ≥0, 0 < u → u < c → a ≤ g u
```

**Why it matters.**  This is the platform's own first-passage clock `tauMinus` — the first time
the path dips below `a` — read off as a level-set statement.  It is the `P = (· < a)` instance of
the generic characterisation `p2m813_firstPassage_ge_iff`, which covers all four first-passage
clocks at once.  The four instances are:

```
tauPlus      : P := fun x => a < x        (first time above a)
tauMinus     : P := fun x => x < a        (first time below a)
tauWeakAbove : P := fun x => a ≤ x        (first time at or above a)
tauWeakBelow : P := fun x => x ≤ a        (first time at or below a)
```

and each of them is now a two-line corollary of the generic theorem.

**The proof.**  Instantiate `P := fun x : ℝ => x < a` in the generic characterisation; the
right-hand side becomes "for every time before `c` the path is not below `a`", i.e.
`a ≤ g u`. -/

theorem solution (g : ℝ≥0 → ℝ) (a : ℝ) (c : ℝ≥0) :
    tauMinus (fun s (_ : Unit) => g s) a () ≥ (c : WithTop ℝ≥0) ↔
      ∀ u : ℝ≥0, 0 < u → u < c → a ≤ g u := by
  have h := p2m813_firstPassage_ge_iff (X := fun s (_ : Unit) => g s) (ω := ())
    (P := fun x : ℝ => x < a) (c := c)
  constructor
  · intro h' u hu huc
    have hh : ¬ g u < a := h.mp h' u hu huc
    exact not_lt.mp hh
  · intro h'
    apply h.mpr
    intro u hu huc
    exact not_lt_of_ge (h' u hu huc)
