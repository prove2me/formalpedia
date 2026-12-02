-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_query_to_batch
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-01T23:31:38.836668+00:00
-- url     : https://prove2.me/submissions/36510163-cf80-40d9-b9a5-aed26306135c

import Mathlib
import Definitions.hex_5a.hex_ac.Def_QED_M032_DS
import Theorems.hex_72.hex_04.Thm_OpenProblems_QEDM032_thin_query_batch_budget
import Theorems.hex_f4.hex_73.Thm_OpenProblems_QEDM032_thin_query_phase_simulation

/-!
QED-M032: from the data-structure form to the prescribed-entries form.

The proof combines two inputs.

* `thin_query_batch_budget` (proved): the arithmetic comparison showing that
  `N^2/D^γp + |W| D^γq + O(N D + |W|)` is dominated by `N^2/D^γ + 1`, where
  `γ = min γp (1/2 - γq)`.
* `thin_query_phase_simulation` (open): the program-level simulation turning one run of the
  online data structure into one batch run, with the same asymptotic budget.

Given a thin-product data structure with parameters `ε, γp, γq`, the simulation produces, for
every entry-size exponent `K`, a batch algorithm, and the budget comparison converts its running
time into `O(N^2/D^γ)`.  Hence `ε` is good.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- A halted configuration is a fixed point of `wrStep`. -/
lemma wrStep_halted (prog : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg)
    (hs : WRHalted prog s) : wrStep prog w tape s = s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only [wrStep, WRHalted] at hs ⊢
  rw [List.getElem?_eq_none hs]

/-- `RunsWithin` is monotone in the step budget. -/
lemma RunsWithin.mono {prog : List WRInstr} {w : ℕ} {input : List ℕ} {t₁ t₂ : ℕ} {out : List ℕ}
    (h : RunsWithin prog w input t₁ out) (ht : t₁ ≤ t₂) :
    RunsWithin prog w input t₂ out := by
  obtain ⟨hhalt, hout⟩ := h
  have hstep : ∀ k, (wrStep prog w (fun _ => 0))^[k] ((wrStep prog w (fun _ => 0))^[t₁] (wrInit w input))
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, wrStep_halted prog w (fun _ => 0) _ hhalt]
  have hEq : (wrStep prog w (fun _ => 0))^[t₂] (wrInit w input)
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [Function.iterate_add_apply, hstep]
  constructor
  · rw [hEq]; exact hhalt
  · rw [hEq]; exact hout

lemma wrPairs_length (l : List (ℕ × ℕ)) : (wrPairs l).length = 2 * l.length := by
  induction l with
  | nil => simp [wrPairs]
  | cons p l ih => simp [wrPairs, ih]; omega

end

end OpenProblems.QEDM032

open OpenProblems.QEDM032

theorem solution (ε γp γq : ℝ) (hε : ε < 1 / 2) (h : ThinQueryDS ε γp γq) :
    Good ε := by
  obtain ⟨hγp, hγq, hγq', hK⟩ := h
  obtain ⟨C2, hC2pos, hC2⟩ := thin_query_batch_budget ε γp γq hε hγp hγq hγq'
  refine ⟨min γp (1 / 2 - γq), lt_min hγp (by linarith), ?_⟩
  intro K
  obtain ⟨A, C, hC4, hmem, hph⟩ := hK K
  obtain ⟨A', C', hC'pos, hA'⟩ := thin_query_phase_simulation ε γp γq K A C hC4 hmem hph
  refine ⟨A', C' * C2 + C' + 1, ?_⟩
  intro x w hw
  obtain ⟨out, hrun, hout⟩ := hA' x w hw
  refine ⟨out, ?_, hout⟩
  have hT_nonneg : 0 ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (min γp (1 / 2 - γq)) := by positivity
  have hbudget : (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp
      + (x.pairs.length : ℝ) * (x.D : ℝ) ^ γq
      + ((x.enc.length : ℕ) : ℝ) + (x.pairs.length : ℝ) + 1
      ≤ C2 * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (min γp (1 / 2 - γq)) + 1) := by
    have henc : x.enc.length = 3 + 2 * x.N * x.D + 2 * x.pairs.length := by
      simp [ThinInst.enc, wrPairs_length]
      ring
    rw [henc]
    exact hC2 x.N x.D x.pairs.length x.hD.1 x.hD.2 x.hP.2
  have hmono : wrBudget C' ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp
      + (x.pairs.length : ℝ) * (x.D : ℝ) ^ γq
      + ((x.enc.length : ℕ) : ℝ) + (x.pairs.length : ℝ) + 1)
      ≤ wrBudget (C' * C2 + C' + 1) ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (min γp (1 / 2 - γq))) := by
    unfold wrBudget
    apply Nat.le_floor
    have hbase_nonneg : 0 ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp
        + (x.pairs.length : ℝ) * (x.D : ℝ) ^ γq
        + ((x.enc.length : ℕ) : ℝ) + (x.pairs.length : ℝ) + 1 := by positivity
    have hC'nn : 0 ≤ C' := le_of_lt hC'pos
    have hC2nn : 0 ≤ C2 := le_of_lt hC2pos
    calc ((⌊C' * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp
          + (x.pairs.length : ℝ) * (x.D : ℝ) ^ γq
          + ((x.enc.length : ℕ) : ℝ) + (x.pairs.length : ℝ) + 1) + C'⌋₊ : ℝ))
        ≤ C' * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp
          + (x.pairs.length : ℝ) * (x.D : ℝ) ^ γq
          + ((x.enc.length : ℕ) : ℝ) + (x.pairs.length : ℝ) + 1) + C' :=
          Nat.floor_le (by nlinarith)
      _ ≤ (C' * C2 + C' + 1) * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ (min γp (1 / 2 - γq)))
          + (C' * C2 + C' + 1) := by nlinarith [hbudget, hT_nonneg, hC'nn, hC2nn]
  exact RunsWithin.mono hrun hmono
