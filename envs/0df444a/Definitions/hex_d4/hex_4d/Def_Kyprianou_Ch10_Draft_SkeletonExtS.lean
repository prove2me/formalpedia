-- Prove2me | Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
-- name    : Kyprianou_Ch10_Draft_SkeletonExtS
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T07:29:33.497923+00:00
-- url     : https://prove2.me/theorems/d44dd8e0-cf48-5dd7-b572-78953e1b8110
-- title:
--   Ch10 Draft (R2' S-side): rational sequence, extension maps, modification process
-- statement:
--   Shared definitions for the R2' S-side C/D blocks of the R1 cadlag-modification build: the fixed rational sequence $q(t,n)$ decreasing to $t$, the liminf extension map, the rational skeleton map $\Phi$, the modification process $Y'$, and the disagreement set. This is a verbatim mirror of the SkeletonExt bundle with S-suffixed names, except that the predicate $cadlagSkeleton$ is NOT redefined here: it is the constant of the SBorelTC definition, whose S-Borel lemma states the set $S$ of cadlag skeletons is Borel. The mirror exists because SBorelTC and SkeletonExt both define $cadlagSkeleton$, so no single file can import both; moving C/D to the S-side lets the assembly import SBorelTC only.
-- source:
--   Ch10 BUILD 8, R2' fallback (block-g/DESIGN.md); mirrors Kyprianou_Ch10_Draft_SkeletonExt (block-cd)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_58.hex_0a.Def_Kyprianou_Ch10_SBorelTC
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

namespace Kyprianou.Ch10.Draft

/-!
# R2' shared definitions (Ch10 BUILD 8, R1 Lean build — S-side C/D)

Verbatim mirror of `Kyprianou_Ch10_Draft_SkeletonExt` (block-cd,
31f5a016) with S-suffix names — EXCEPT `cadlagSkeleton`, which is NOT
redefined here: it resolves to the constant of
`Kyprianou_Ch10_SBorelTC` (580aafaf), whose `Draft.cadlagSkeleton_borel`
(fb851571, live Proved) discharges `hS` directly via `.2`.

Why this file exists (block-g/DESIGN.md): SBorelTC and SkeletonExt both
define `Kyprianou.Ch10.Draft.cadlagSkeleton` with identical bodies, so no
single file can import both (environment-import clash, confirmed by the
Block G twin test). Moving C/D to the S-side — this Def plus the D2'/D3'/D4'
renames — lets the G1 assembly import SBorelTC only. NEVER import
`Def_Kyprianou_Ch10_Draft_SkeletonExt` (31f5a016) or F4's deprecated
`Def_Kyprianou_Ch10_DraftCadlagSkeleton` (4b805147) alongside this module.

Exact rational sequence (CONVENTIONS.md): for each `t : Time` and `n : ℕ`,
`ratSeqS t n : ℚ≥0` is a rational with

  `(t : ℝ) < (ratSeqS t n : ℝ) < (t : ℝ) + 2 / (n + 1)`.

It is defined by `Classical.choose` from `ratSeqS_exists`; the explicit floor
witness `q(t,n) = (⌊t·(n+1)⌋ + 2) / (n+1)` satisfies the same spec (see
`block-cd/falsify.py`, which checks the construction scheme against it).
In particular `ratSeqS t n > t` for every `n` and `ratSeqS t n → t`.

`extS t a` is the liminf of `a` along this sequence: always defined, Borel
everywhere, and equal to the cadlag extension's value at `t` whenever
`cadlagSkeleton a` (C1/C2). `skeletonS Y ω` is the rational skeleton `Φ ω`
(D1) and `modProcessS Y t ω` is the modification `Y'.process t ω` (D2):
`extS t (Φ ω)` on `S`, `0` off `S`.
-/

/-- For every `t` and `n` there is a nonnegative rational strictly between
`t` and `t + 2/(n+1)`. (Verbatim copy of `ratSeq_exists`, S-suffixed.) -/
theorem ratSeqS_exists (t : Time) (n : ℕ) :
    ∃ q : ℚ≥0, (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) + 2 / (n + 1 : ℝ) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hpos : (0 : ℝ) < 2 / ((n : ℝ) + 1) := div_pos (by norm_num) hn1
  have hlt : (t : ℝ) < (t : ℝ) + 2 / ((n : ℝ) + 1) := by linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq0 : (0 : ℚ) ≤ q := by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
    exact_mod_cast le_trans ht0 (le_of_lt hq1)
  refine ⟨⟨q, hq0⟩, ?_, ?_⟩
  · exact_mod_cast hq1
  · exact_mod_cast hq2

/-- The fixed rational sequence `q t n ↓ t` (see header). -/
noncomputable def ratSeqS (t : Time) (n : ℕ) : ℚ≥0 :=
  Classical.choose (ratSeqS_exists t n)

/-- Defining spec of `ratSeqS`. -/
theorem ratSeqS_spec (t : Time) (n : ℕ) :
    (t : ℝ) < (ratSeqS t n : ℝ) ∧ (ratSeqS t n : ℝ) < (t : ℝ) + 2 / (n + 1 : ℝ) :=
  Classical.choose_spec (ratSeqS_exists t n)

/-- `ratSeqS t n`, read in `Time`, tends to `t`. -/
theorem ratSeqS_tendsto (t : Time) :
    Tendsto (fun n => ((ratSeqS t n : ℚ≥0) : Time)) atTop (𝓝 t) := by
  have hReal : Tendsto (fun n => ((ratSeqS t n : ℚ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul h1
      rw [mul_zero] at h
      exact h.congr (fun n => mul_one_div 2 ((n : ℝ) + 1))
    have hUp : Tendsto (fun n : ℕ => (t : ℝ) + 2 / (n + 1 : ℝ)) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
      (fun n => le_of_lt (ratSeqS_spec t n).1) (fun n => le_of_lt (ratSeqS_spec t n).2)
  exact NNReal.tendsto_coe.mp hReal

/-- The extension map: liminf of `a` along `ratSeqS t`. -/
noncomputable def extS (t : Time) (a : ℚ≥0 → Mass) : Mass :=
  liminf (fun n => a (ratSeqS t n)) atTop

/-- The rational skeleton map `Φ` (D1). -/
noncomputable def skeletonS {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω) (ω : Ω) : ℚ≥0 → Mass :=
  fun q => Y.process q ω

/-- The modification process `Y'.process` (D2, verbatim from SCOPE.md).
`cadlagSkeleton` here is SBorelTC's constant (imported, not redefined). -/
noncomputable def modProcessS {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω) (t : Time) (ω : Ω) : Mass :=
  if cadlagSkeleton (skeletonS Y ω) then extS t (skeletonS Y ω) else 0

/-- The disagreement set `D_disagree` (Block E form, SCOPE.md §2). -/
def disagreeSetS {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω) : Set Ω :=
  {ω | ∃ t : Time, modProcessS Y t ω ≠ Y.process t ω}

end Kyprianou.Ch10.Draft


