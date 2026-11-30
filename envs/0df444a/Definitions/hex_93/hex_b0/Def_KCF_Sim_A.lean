-- Prove2me | Definitions.hex_93.hex_b0.Def_KCF_Sim_A
-- name    : KCF_Sim_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:36:29.077568+00:00
-- url     : https://prove2.me/theorems/93b0baff-2da1-43fc-92b0-7e00c0a15a5a
-- title:
--   Runs of the RAM: halting, budgets, and derandomizing deterministic programs
-- statement:
--   Generic facts about runs of the integer RAM of the mission: once halted the state is fixed, the cost grows by at least one per non-halted step, and a run that halts within cost $B$ is already in its final state at step $B$. A program is *de-coined* by replacing every coin instruction with the constant $0$; on a deterministic program this changes nothing.
--
--   As a consequence, a deterministic polynomial-time decision procedure is a randomized one for every running-time bound $T\ge 1$ and every pair of nonnegative error bounds:
--
--   $$\mathrm{DetPolyDecides}(\mathrm{enc},D,Y)\ \Longrightarrow\ \mathrm{RandDecides}(\mathrm{enc},n,D,Y,T,\eta_Y,\eta_N).$$
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, O*(T) running time and one-/two-sided error), p. 8; used in the proof of Theorem 5.2, p. 26.

import Mathlib
import Definitions.hex_fd.hex_7c.Def_KCF_RAM_Prob
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms

open Classical

/-! # Generic facts about runs of the RAM: halting, budgets, and erasing coins -/

namespace KColoringFaster.RAM
open CongruencyTU

theorem run_succ (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) (t : ℕ) :
    run P O c I (t + 1) = step P O c (run P O c I t) := rfl

theorem run_halted_add (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) (t : ℕ)
    (h : isHalted P (run P O c I t) = true) (m : ℕ) : run P O c I (t + m) = run P O c I t := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, run_succ, ih, step_halted P O c _ h]

theorem step_cost (P : Program) (O : Oracle) (c : ℕ → Bool) (s : State) (h : isHalted P s = false) :
    s.cost + 1 ≤ (step P O c s).cost := by
  unfold isHalted at h; unfold step
  split <;> simp_all [State.setNext] <;> omega

/-- Either the run has halted by time `t`, or it has paid at least `t`. -/
theorem halted_or_cost (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) :
    ∀ t, (∃ t' ≤ t, isHalted P (run P O c I t') = true) ∨ t ≤ (run P O c I t).cost
  | 0 => Or.inr (Nat.zero_le _)
  | t + 1 => by
    rcases halted_or_cost P O c I t with ⟨t', ht', h⟩ | h
    · exact Or.inl ⟨t', by omega, h⟩
    · by_cases hh : isHalted P (run P O c I t) = true
      · exact Or.inl ⟨t, by omega, hh⟩
      · right; rw [run_succ]
        have := step_cost P O c _ (by simpa using hh); omega

theorem cost_mono (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) :
    ∀ t m, (run P O c I t).cost ≤ (run P O c I (t + m)).cost
  | t, 0 => le_rfl
  | t, m + 1 => by
    rw [← add_assoc, run_succ]
    refine le_trans (cost_mono P O c I t m) ?_
    by_cases hh : isHalted P (run P O c I (t + m)) = true
    · rw [step_halted P O c _ hh]
    · have := step_cost P O c _ (by simpa using hh); omega

/-- If the run halts with cost at most `B`, then it is already halted at step `B`, in the same
state. -/
theorem run_at_budget (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) (t B : ℕ)
    (h : isHalted P (run P O c I t) = true) (hB : (run P O c I t).cost ≤ B) :
    run P O c I B = run P O c I t := by
  rcases le_total t B with htB | hBt
  · rw [show B = t + (B - t) by omega, run_halted_add P O c I t h]
  by_cases hh : isHalted P (run P O c I B) = true
  · rw [show t = B + (t - B) by omega, run_halted_add P O c I B hh]
  exfalso
  have hcB : B ≤ (run P O c I B).cost := by
    rcases halted_or_cost P O c I B with ⟨t'', ht'', h''⟩ | h''
    · exfalso; apply hh
      rw [show B = t'' + (B - t'') by omega, run_halted_add P O c I t'' h'']; exact h''
    · exact h''
  rcases Nat.lt_or_ge B t with hlt | hge
  · have h1 := step_cost P O c _ (by simpa using hh)
    rw [← run_succ] at h1
    have h2 := cost_mono P O c I (B + 1) (t - (B + 1))
    rw [show B + 1 + (t - (B + 1)) = t by omega] at h2
    omega
  · exact hh (by rw [show B = t by omega]; exact h)

theorem outputAfter_eq (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) (B B' : ℕ) (q : Polynomial ℕ)
    (e : ℕ) (h : RunBounded P O c I B q e) (hB : B ≤ B') :
    outputAfter P O c I B' = outputAfter P O c I B := by
  obtain ⟨⟨t, ht, hc⟩, _⟩ := h
  unfold outputAfter
  rw [run_at_budget P O c I t B' ht (by omega), run_at_budget P O c I t B ht hc]

theorem RunBounded_mono (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) (B B' : ℕ)
    (q q' : Polynomial ℕ) (e : ℕ) (h : RunBounded P O c I B q e) (hB : B ≤ B')
    (hq : ∀ x, q.eval x ≤ q'.eval x) : RunBounded P O c I B' q' e := by
  obtain ⟨⟨t, ht, hc⟩, hb⟩ := h
  exact ⟨⟨t, ht, by omega⟩, fun t j => (hb t j).trans (hq _)⟩

/-! ## Erasing coins -/

def deCoinI : Instr → Instr
  | .coin d => .const d 0
  | i => i

/-- Replace every coin instruction by writing `0`. -/
def deCoin (P : Program) : Program := P.map deCoinI

/-- Two states agree up to the number of coins read. -/
def EqM (s s' : State) : Prop :=
  s.pc = s'.pc ∧ s.reg = s'.reg ∧ s.cost = s'.cost ∧ s.queries = s'.queries ∧ s.ansBits = s'.ansBits

theorem deCoin_get (P : Program) (i : ℕ) : (deCoin P)[i]? = (P[i]?).map deCoinI := by
  simp [deCoin]

theorem isHalted_deCoin (P : Program) (s s' : State) (h : EqM s s') :
    isHalted (deCoin P) s = isHalted P s' := by
  unfold isHalted; rw [deCoin_get, h.1]
  rcases P[s'.pc]? with _ | i
  · rfl
  · cases i <;> rfl

theorem step_deCoin (P : Program) (O : Oracle) (c c' : ℕ → Bool) (s s' : State) (h : EqM s s') :
    EqM (step (deCoin P) O c s) (step P O noCoins s') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold step; rw [deCoin_get, h1]
  rcases P[s'.pc]? with _ | i
  · exact ⟨h1, h2, h3, h4, h5⟩
  · cases i <;> simp only [Option.map_some, deCoinI] <;>
      simp only [State.setNext, EqM, h1, h2, h3, h4, h5, noCoins] <;> simp

theorem run_deCoin (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) :
    ∀ t, EqM (run (deCoin P) O c I t) (run P O noCoins I t)
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | t + 1 => step_deCoin P O c noCoins _ _ (run_deCoin P O c I t)

theorem RunBounded_deCoin (P : Program) (c : ℕ → Bool) (I : List ℤ) (B : ℕ) (q : Polynomial ℕ) (e : ℕ)
    (h : RunBounded P noOracle noCoins I B q e) : RunBounded (deCoin P) noOracle c I B q e := by
  obtain ⟨⟨t, ht, hc⟩, hb⟩ := h
  refine ⟨⟨t, ?_, ?_⟩, fun t j => ?_⟩
  · rw [isHalted_deCoin P _ _ (run_deCoin P noOracle c I t)]; exact ht
  · rw [(run_deCoin P noOracle c I t).2.2.1]; exact hc
  · have h' := run_deCoin P noOracle c I t
    rw [h'.2.1, h'.2.2.2.2]; exact hb t j

theorem outputAfter_deCoin (P : Program) (c : ℕ → Bool) (I : List ℤ) (B : ℕ) :
    outputAfter (deCoin P) noOracle c I B = outputAfter P noOracle noCoins I B := by
  unfold outputAfter outputOf; rw [(run_deCoin P noOracle c I B).2.1]

end KColoringFaster.RAM

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM

theorem coinFrac_all (P : Program) (x : List ℤ) (B : ℕ) (Good : List ℤ → Prop)
    (h : ∀ c : Fin B → Bool, Good (outputAfter P noOracle (extendCoins c) x B)) :
    coinFrac P x B Good = 1 := by
  unfold coinFrac
  rw [Finset.filter_true_of_mem (fun c _ => h c), Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  push_cast
  exact div_self (by positivity)

/-- A deterministic polynomial-time decision procedure is a randomized one, for any running time
`T ≥ 1` and any nonnegative error bounds. -/
theorem randDecides_of_detPoly {α : Type*} (enc : α → List ℤ) (nv : α → ℕ) (Dom Yes : α → Prop)
    (T : α → ℝ) (ηY ηN : ℕ → ℝ) (h : DetPolyDecides enc Dom Yes) (hT : ∀ a, 1 ≤ T a)
    (hY : ∀ n, 0 ≤ ηY n) (hN : ∀ n, 0 ≤ ηN n) : RandDecides enc nv Dom Yes T ηY ηN := by
  obtain ⟨P, p, q, hP⟩ := h
  refine ⟨deCoin P, p, q, fun a ha => ?_⟩
  obtain ⟨hR, hG⟩ := hP a ha
  have hB : p.eval (bitSize (enc a)) ≤ budget p (enc a) (T a) := by
    unfold budget
    have h1 : ((p.eval (bitSize (enc a)) : ℕ) : ℝ) ≤ ((p.eval (bitSize (enc a)) : ℕ) : ℝ) * T a :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (hT a)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hall : ∀ c : Fin (budget p (enc a) (T a)) → Bool,
      outputAfter (deCoin P) noOracle (extendCoins c) (enc a) (budget p (enc a) (T a)) =
        if Yes a then [1] else [0] := by
    intro c
    rw [outputAfter_deCoin, outputAfter_eq P noOracle noCoins (enc a) _ _ q 0 hR hB]; exact hG
  refine ⟨fun c => RunBounded_mono _ _ _ _ _ _ q q 0 (RunBounded_deCoin P _ _ _ q 0 hR) hB
    (fun _ => le_rfl), fun hy => ?_, fun hn => ?_⟩
  · rw [coinFrac_all _ _ _ _ (fun c => by rw [hall c, if_pos hy])]; linarith [hY (nv a)]
  · rw [coinFrac_all _ _ _ _ (fun c => by rw [hall c, if_neg hn])]; linarith [hN (nv a)]

end KColoringFaster.ListBootstrap


