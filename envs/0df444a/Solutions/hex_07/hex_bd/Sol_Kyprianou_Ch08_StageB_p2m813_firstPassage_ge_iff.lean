-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m813_firstPassage_ge_iff
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:45:24.85961+00:00
-- url     : https://prove2.me/submissions/d996acb3-3275-4fee-994b-af85347982ab

import Definitions.hex_2c.hex_fc.Def_Kyprianou_Ch08_BorelRestartLaw
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-! **The generic first-passage characterisation.**

Fix a path `X : ℝ≥0 → Ω → ℝ`, a sample point `ω`, a predicate `P : ℝ → Prop` on the values of
the path, and a level `c ≥ 0`.  Let

```
S = { t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ P (X u ω) }
```

be the set of times at which the predicate holds.  Then

```
sInf S ≥ (c : WithTop ℝ≥0)  ⟺  ∀ u : ℝ≥0, 0 < u → u < c → ¬ P (X u ω)
```

that is: **the first passage is at least `c` exactly when the path has not yet passed the level
before `c`.**

**Why it is stated generically.**  The platform's four first-passage clocks `tauPlus`, `tauMinus`,
`tauWeakAbove` and `tauWeakBelow` are *all* of this shape: each is the `sInf` of a set of
times carrying one predicate on the path.  So one characterisation, with `P` instantiated, covers
the whole family; `p2m813_tauMinus_level_set_iff` is the `tauMinus` instance and every other
clock is a two-line corollary of this theorem.

**The asymmetry with the last exit.**  Round 12's primitive
`p2m812_last_negative_visit_le_iff` characterises the *last exit* (a supremum) in the direction
`≤ c ↔ ∀ u, c < u → ...`: for a supremum, being at most `c` forces every member of the set to
be at most `c`.  Here the characterisation is in the direction `≥ c ↔ ∀ u, u < c → ...`: for an
**infimum**, being at least `c` forces every member of the set to be at least `c`, and the
converse (`sInf S ≤ c ↔ ∃ u ∈ S, u ≤ c`) is **false** in general, because an infimum need not be
attained.  The two clocks are dual, but the dual of a supremum is not the same shape as the dual
of an infimum: one is a statement about all members, the other only about the ones below the level.

**The proof.**  `S` is bounded below by `0`, so `csInf_le` applies at each member; and when
`S` is nonempty, `le_csInf` turns "every member is at least `c`" into "the infimum is at least
`c`".  The empty case is the platform's own convention: `sInf ∅ = ⊤` on `WithTop ℝ≥0`, so an
empty set of passage times has infimum `⊤` and the characterisation holds vacuously. -/

theorem solution {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {P : ℝ → Prop} {c : ℝ≥0} :
    sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ P (X u ω)} ≥ (c : WithTop ℝ≥0) ↔
      ∀ u : ℝ≥0, 0 < u → u < c → ¬ P (X u ω) := by
  classical
  set S : Set (WithTop ℝ≥0) :=
    {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ P (X u ω)} with hSdef
  have hbb : BddBelow S := by
    refine ⟨(0 : WithTop ℝ≥0), ?_⟩
    intro t ht
    rw [hSdef, Set.mem_ofPred_eq] at ht
    obtain ⟨u, hu, hut, hP⟩ := ht
    subst hut
    exact WithTop.coe_le_coe.mpr (bot_le : (0 : ℝ≥0) ≤ u)
  constructor
  · intro h u hu huc hP
    have hmem : (u : WithTop ℝ≥0) ∈ S := by
      rw [hSdef, Set.mem_ofPred_eq]
      exact ⟨u, hu, rfl, hP⟩
    have hle : sInf S ≤ (u : WithTop ℝ≥0) := csInf_le hbb hmem
    have hle' : (c : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) := h.trans hle
    have hcu : c ≤ u := WithTop.coe_le_coe.mp hle'
    exact absurd hcu (not_le_of_gt huc)
  · intro h
    by_cases hempty : S = ∅
    · rw [hempty, WithTop.sInf_empty]
      exact le_top
    · refine le_csInf (Set.nonempty_iff_ne_empty.mpr hempty) ?_
      intro t ht
      rw [hSdef, Set.mem_ofPred_eq] at ht
      obtain ⟨u, hu, hut, hP⟩ := ht
      subst hut
      have hcu : c ≤ u := by
        by_contra hcu
        exact absurd hP (h u hu (lt_of_not_ge hcu))
      exact WithTop.coe_le_coe.mpr hcu
