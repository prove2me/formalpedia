-- Prove2me | Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
-- name    : Kyprianou_Ch10_Draft_SkeletonExt
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T02:39:08.594971+00:00
-- url     : https://prove2.me/theorems/31f5a016-6407-53de-992c-6d6f360ccaff
-- title:
--   Ch10 Draft: cadlag skeletons, rational sequence, extension maps, modification process
-- statement:
--   Shared definitions for Blocks C and D of the R1 cadlag-modification build: the set $S$ of rational skeletons extending to a cadlag function, the fixed rational sequence $q(t,n)$ decreasing to $t$, the liminf extension map, the rational skeleton map $\Phi$, the modification process $Y'$, and the disagreement set.
-- source:
--   Ch10 BUILD 6, R1 Lean build (CONVENTIONS.md; spike Lemma 1, lamperti-r1r2/r1-spike/VERDICT.md §3)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

namespace Kyprianou.Ch10.Draft

/-!
# Block C+D shared definitions (Ch10 BUILD 6, R1 Lean build)

Exact rational sequence (CONVENTIONS.md): for each `t : Time` and `n : ℕ`,
`ratSeq t n : ℚ≥0` is a rational with

  `(t : ℝ) < (ratSeq t n : ℝ) < (t : ℝ) + 2 / (n + 1)`.

It is defined by `Classical.choose` from `ratSeq_exists`; the explicit floor
witness `q(t,n) = (⌊t·(n+1)⌋ + 2) / (n+1)` satisfies the same spec (see
`block-cd/falsify.py`, which checks the construction scheme against it).
In particular `ratSeq t n > t` for every `n` and `ratSeq t n → t`.

`ext t a` is the liminf of `a` along this sequence: always defined, Borel
everywhere, and equal to the cadlag extension's value at `t` whenever
`cadlagSkeleton a` (C1/C2). `skeleton Y ω` is the rational skeleton `Φ ω`
(D1) and `modProcess Y t ω` is the modification `Y'.process t ω` (D2):
`ext t (Φ ω)` on `S`, `0` off `S`.
-/

/-- The set `S` of rational skeletons extending to a cadlag function
(D-free form, CONVENTIONS.md). -/
def cadlagSkeleton (a : ℚ≥0 → Mass) : Prop :=
  ∃ g : Time → Mass, ProbabilityTheory.IsCadlag g ∧ ∀ q : ℚ≥0, g q = a q

/-- For every `t` and `n` there is a nonnegative rational strictly between
`t` and `t + 2/(n+1)`. -/
theorem ratSeq_exists (t : Time) (n : ℕ) :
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
noncomputable def ratSeq (t : Time) (n : ℕ) : ℚ≥0 :=
  Classical.choose (ratSeq_exists t n)

/-- Defining spec of `ratSeq`. -/
theorem ratSeq_spec (t : Time) (n : ℕ) :
    (t : ℝ) < (ratSeq t n : ℝ) ∧ (ratSeq t n : ℝ) < (t : ℝ) + 2 / (n + 1 : ℝ) :=
  Classical.choose_spec (ratSeq_exists t n)

/-- `ratSeq t n`, read in `Time`, tends to `t`. -/
theorem ratSeq_tendsto (t : Time) :
    Tendsto (fun n => ((ratSeq t n : ℚ≥0) : Time)) atTop (𝓝 t) := by
  have hReal : Tendsto (fun n => ((ratSeq t n : ℚ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul h1
      rw [mul_zero] at h
      exact h.congr (fun n => mul_one_div 2 ((n : ℝ) + 1))
    have hUp : Tendsto (fun n : ℕ => (t : ℝ) + 2 / (n + 1 : ℝ)) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
      (fun n => le_of_lt (ratSeq_spec t n).1) (fun n => le_of_lt (ratSeq_spec t n).2)
  exact NNReal.tendsto_coe.mp hReal

/-- The extension map: liminf of `a` along `ratSeq t`. -/
noncomputable def ext (t : Time) (a : ℚ≥0 → Mass) : Mass :=
  liminf (fun n => a (ratSeq t n)) atTop

/-- The rational skeleton map `Φ` (D1). -/
noncomputable def skeleton {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω) (ω : Ω) : ℚ≥0 → Mass :=
  fun q => Y.process q ω

/-- The modification process `Y'.process` (D2, verbatim from SCOPE.md). -/
noncomputable def modProcess {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω) (t : Time) (ω : Ω) : Mass :=
  if cadlagSkeleton (skeleton Y ω) then ext t (skeleton Y ω) else 0

/-- The disagreement set `D_disagree` (Block E form, SCOPE.md §2). -/
def disagreeSet {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω) : Set Ω :=
  {ω | ∃ t : Time, modProcess Y t ω ≠ Y.process t ω}

end Kyprianou.Ch10.Draft


