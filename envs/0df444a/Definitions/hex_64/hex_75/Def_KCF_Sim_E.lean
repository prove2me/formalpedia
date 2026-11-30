-- Prove2me | Definitions.hex_64.hex_75.Def_KCF_Sim_E
-- name    : KCF_Sim_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:51:45.137406+00:00
-- url     : https://prove2.me/theorems/64755add-9c03-41a2-bbe8-34165714b494
-- title:
--   Coin locality of RAM runs; monotonicity of randomized decision in time and error
-- statement:
--   A run of the RAM depends only on the coins it has read so far: if two coin strings agree on the first $(\text{coins read})$ positions, the runs coincide. In particular a run that halts within cost $B$ is determined by the first $B$ coins, since at most one coin is read per unit of cost.
--
--   Consequently, enlarging the budget $B\le B'$ keeps every run bounded and does not change the fraction of coin strings with a good output. This yields monotonicity of randomized decision: if $\mathrm{RandDecides}(\mathrm{enc},n,D,Y,T,\eta_Y,\eta_N)$ holds, then so does $\mathrm{RandDecides}(\mathrm{enc},n,D',Y,T',\eta_Y',\eta_N')$ whenever $D'\subseteq D$, $T\le T'$ on $D'$, $\eta_Y\le\eta_Y'$ and $\eta_N\le\eta_N'$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, O*(T) running time and one-/two-sided error), p. 8; used in the proof of Theorem 5.2, p. 26.

import Mathlib
import Definitions.hex_93.hex_b0.Def_KCF_Sim_A

open Classical

/-! # Coin locality of runs and monotonicity of the running-time bound -/

namespace KColoringFaster.RAM
open CongruencyTU

theorem step_mono (P : Program) (O : Oracle) (c : ℕ → Bool) (s : State) :
    s.coinsRead ≤ (step P O c s).coinsRead ∧ s.cost ≤ (step P O c s).cost ∧
      (step P O c s).coinsRead + s.cost ≤ s.coinsRead + (step P O c s).cost := by
  unfold step
  split <;> simp_all [State.setNext] <;> omega

theorem step_congr_coins (P : Program) (O : Oracle) (c c' : ℕ → Bool) (s : State)
    (h : (step P O c s).coinsRead ≤ s.coinsRead ∨ c s.coinsRead = c' s.coinsRead) :
    step P O c' s = step P O c s := by
  unfold step at h ⊢
  split at h <;> simp_all [State.setNext]

theorem run_coins_le_cost (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) :
    ∀ t, (run P O c I t).coinsRead ≤ (run P O c I t).cost
  | 0 => by simp [run, initState]
  | t + 1 => by
    have := run_coins_le_cost P O c I t
    have := step_mono P O c (run P O c I t)
    rw [run_succ]; omega

theorem run_coins_mono (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) :
    ∀ t m, (run P O c I t).coinsRead ≤ (run P O c I (t + m)).coinsRead
  | t, 0 => le_rfl
  | t, m + 1 => by
    have := run_coins_mono P O c I t m
    have := (step_mono P O c (run P O c I (t + m))).1
    rw [← Nat.add_assoc, run_succ]; omega

/-- Two coin strings agreeing on the coins read so far give the same run. -/
theorem run_congr_coins (P : Program) (O : Oracle) (c c' : ℕ → Bool) (I : List ℤ) :
    ∀ t, (∀ i, i < (run P O c I t).coinsRead → c i = c' i) → run P O c' I t = run P O c I t
  | 0, _ => rfl
  | t + 1, h => by
    have hm := step_mono P O c (run P O c I t)
    have ih := run_congr_coins P O c c' I t (fun i hi => h i (by rw [run_succ]; omega))
    rw [run_succ, run_succ, ih]
    apply step_congr_coins
    by_cases hc : (step P O c (run P O c I t)).coinsRead ≤ (run P O c I t).coinsRead
    · exact Or.inl hc
    · exact Or.inr (h _ (by rw [run_succ]; omega))

/-- A run that halts within `B` (cost) is determined by the first `B` coins. -/
theorem run_eq_of_bounded (P : Program) (O : Oracle) (c c' : ℕ → Bool) (I : List ℤ) (B : ℕ)
    (q : Polynomial ℕ) (e : ℕ) (hR : RunBounded P O c I B q e) (hc : ∀ i, i < B → c i = c' i) :
    ∀ t, run P O c' I t = run P O c I t := by
  obtain ⟨⟨t0, h0, k0⟩, _⟩ := hR
  have hle : ∀ t, t ≤ t0 → run P O c' I t = run P O c I t := by
    intro t ht
    apply run_congr_coins
    intro i hi
    apply hc
    have h1 := run_coins_mono P O c I t (t0 - t)
    rw [show t + (t0 - t) = t0 by omega] at h1
    have h2 := run_coins_le_cost P O c I t0
    omega
  intro t
  rcases le_total t t0 with ht | ht
  · exact hle t ht
  · obtain ⟨m, rfl⟩ : ∃ m, t = t0 + m := ⟨t - t0, by omega⟩
    have e0 := hle t0 le_rfl
    have h0' : isHalted P (run P O c' I t0) = true := by rw [e0]; exact h0
    rw [run_halted_add P O c' I t0 h0' m, run_halted_add P O c I t0 h0 m, e0]

/-- `ex` of a function depending only on the first `r` coins does not depend on the length. -/
theorem ex_depBelow (r N : ℕ) (hr : r ≤ N) (A : (ℕ → Bool) → ℝ) (hA : DepBelow r A) :
    ex N A = ex r A := by
  obtain ⟨s, rfl⟩ : ∃ s, N = r + s := ⟨N - r, by omega⟩
  have hAe : ∀ u (v : Fin s → Bool), A (extendCoins (Fin.append u v)) = A (extendCoins u) :=
    fun u v => hA _ _ fun i hi => extendCoins_append_lt u v i hi
  unfold ex
  rw [sum_split]
  simp only [hAe]
  have e2 : ∑ u : Fin r → Bool, ∑ _v : Fin s → Bool, A (extendCoins u) =
      2 ^ s * ∑ u : Fin r → Bool, A (extendCoins u) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    push_cast; rfl
  rw [e2, pow_add]
  field_simp

/-- The first `B` coins of a coin string. -/
def restrictCoins (B : ℕ) (c : ℕ → Bool) : Fin B → Bool := fun i => c i

theorem extendCoins_restrict (B : ℕ) (c : ℕ → Bool) (i : ℕ) (hi : i < B) :
    extendCoins (restrictCoins B c) i = c i := by
  simp [extendCoins, restrictCoins, hi]

theorem restrict_extendCoins {B : ℕ} (d : Fin B → Bool) : restrictCoins B (extendCoins d) = d := by
  funext i; simp [restrictCoins, extendCoins, i.isLt]

end KColoringFaster.RAM

namespace KColoringFaster.ListBootstrap
open CongruencyTU KColoringFaster.RAM

theorem coinFrac_eq_pr (P : Program) (x : List ℤ) (B : ℕ) (Good : List ℤ → Prop) :
    coinFrac P x B Good = pr B (fun c => Good (outputAfter P noOracle c x B)) := by
  rw [pr_eq_frac]; rfl

/-- Enlarging the budget keeps all runs bounded and does not change the success probability. -/
theorem allRuns_extend (P : Program) (q : Polynomial ℕ) (x : List ℤ) (B B' : ℕ) (hB : B ≤ B')
    (h : AllRunsBounded P q x B) (Good : List ℤ → Prop) :
    AllRunsBounded P q x B' ∧ coinFrac P x B' Good = coinFrac P x B Good := by
  have key : ∀ c' : ℕ → Bool, ∀ t, run P noOracle c' x t =
      run P noOracle (extendCoins (restrictCoins B c')) x t := fun c' =>
    run_eq_of_bounded P noOracle _ c' x B q 0 (h _)
      (fun i hi => extendCoins_restrict B c' i hi)
  refine ⟨fun c' => ?_, ?_⟩
  · have hb := RunBounded_mono _ _ _ _ _ _ q q 0 (h (restrictCoins B (extendCoins c'))) hB
      (fun _ => le_rfl)
    obtain ⟨⟨t, ht, hc⟩, hbd⟩ := hb
    refine ⟨⟨t, by rw [key]; exact ht, by rw [key]; exact hc⟩, fun t j => ?_⟩
    rw [key]; exact hbd t j
  · rw [coinFrac_eq_pr, coinFrac_eq_pr]
    have e1 : pr B' (fun c => Good (outputAfter P noOracle c x B')) =
        pr B' (fun c => Good (outputAfter P noOracle (extendCoins (restrictCoins B c)) x B)) := by
      unfold pr
      apply ex_congr
      intro c'
      simp only []
      have : outputAfter P noOracle (extendCoins c') x B' =
          outputAfter P noOracle (extendCoins (restrictCoins B (extendCoins c'))) x B := by
        unfold outputAfter
        rw [key, ← outputAfter.eq_def, ← outputAfter.eq_def]
        exact outputAfter_eq P noOracle _ x B B' q 0 (h _) hB
      simp only [this]
    rw [e1]
    unfold pr
    rw [ex_depBelow B B' hB]
    · apply ex_congr; intro d; simp only [restrict_extendCoins]
    · intro c c' hcc
      have : restrictCoins B c = restrictCoins B c' := by
        funext i; exact hcc i i.isLt
      simp only [this]

/-- A larger running-time bound is a weaker requirement. -/
theorem RandDecidesBy.mono_T {α : Type*} {P : Program} {p q : Polynomial ℕ} {enc : α → List ℤ}
    {nv : α → ℕ} {Dom Yes : α → Prop} {T T' : α → ℝ} {ηY ηN : ℕ → ℝ}
    (h : RandDecidesBy P p q enc nv Dom Yes T ηY ηN) (hT : ∀ a, Dom a → T a ≤ T' a) :
    RandDecidesBy P p q enc nv Dom Yes T' ηY ηN := by
  intro a ha
  obtain ⟨hR, hY, hN⟩ := h a ha
  have hB : budget p (enc a) (T a) ≤ budget p (enc a) (T' a) := by
    unfold budget
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (hT a ha) (Nat.cast_nonneg _))
  refine ⟨(allRuns_extend P q (enc a) _ _ hB hR (· = [1])).1, fun hy => ?_, fun hn => ?_⟩
  · rw [(allRuns_extend P q (enc a) _ _ hB hR (· = [1])).2]; exact hY hy
  · rw [(allRuns_extend P q (enc a) _ _ hB hR (· = [0])).2]; exact hN hn

theorem RandDecides.mono {α : Type*} {enc : α → List ℤ} {nv : α → ℕ} {Dom Dom' Yes : α → Prop}
    {T T' : α → ℝ} {ηY ηN ηY' ηN' : ℕ → ℝ}
    (h : RandDecides enc nv Dom Yes T ηY ηN) (hD : ∀ a, Dom' a → Dom a)
    (hT : ∀ a, Dom' a → T a ≤ T' a) (hY : ∀ n, ηY n ≤ ηY' n) (hN : ∀ n, ηN n ≤ ηN' n) :
    RandDecides enc nv Dom' Yes T' ηY' ηN' := by
  obtain ⟨P, p, q, hP⟩ := h
  have hP' : RandDecidesBy P p q enc nv Dom' Yes T ηY ηN := fun a ha => hP a (hD a ha)
  refine ⟨P, p, q, fun a ha => ?_⟩
  obtain ⟨hR, h1, h2⟩ := hP'.mono_T hT a ha
  exact ⟨hR, fun hy => (by linarith [h1 hy, hY (nv a)]), fun hn => (by linarith [h2 hn, hN (nv a)])⟩

end KColoringFaster.ListBootstrap


