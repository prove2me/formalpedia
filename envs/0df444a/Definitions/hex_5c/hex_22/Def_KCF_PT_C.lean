-- Prove2me | Definitions.hex_5c.hex_22.Def_KCF_PT_C
-- name    : KCF_PT_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:02:23.255637+00:00
-- url     : https://prove2.me/theorems/5c220713-5be7-48c1-a0e6-5444c40cac85
-- title:
--   Calling a randomized subroutine
-- statement:
--   Specification of a subroutine call: running a fixed randomized RAM program $P$ for $B$ steps on an input $y$ written in memory. The expected value of any function of the output is the average over the $2^B$ coin strings of the program's output, as in the definition of success probability $\mathrm{coinFrac}$ of Section 3.2.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_ac.hex_42.Def_KCF_PT_B

open Classical

namespace KColoringFaster.RAM
open CongruencyTU

theorem ex_shift (k0 B : ℕ) (Y : (ℕ → Bool) → ℝ) (hY : DepBelow B Y) :
    ex (k0 + B) (fun c => Y (cs c k0)) = ex B Y := by
  unfold ex
  rw [sum_split k0 B]
  have e : ∀ (u : Fin k0 → Bool) (v : Fin B → Bool),
      Y (cs (extendCoins (Fin.append u v)) k0) = Y (extendCoins v) := by
    intro u v
    apply hY
    intro i hi
    simp only [cs, extendCoins, show k0 + i < k0 + B by omega, hi, dif_pos]
    have := Fin.append_right u v ⟨i, hi⟩
    simpa [Fin.natAdd] using this
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [pow_add]
  field_simp

theorem step_reg_same (P : Program) (c : ℕ → Bool) (s : State) (j : ℕ)
    (hj1 : ∀ ins ∈ P, insMax ins < j) (hj2 : ∀ a, (s.reg a).natAbs < j) :
    (step P noOracle c s).reg j = s.reg j := by
  unfold step
  rcases hP : P[s.pc]? with _ | ins
  · rfl
  · have hm : ins ∈ P := List.mem_of_getElem? hP
    have hi := hj1 ins hm
    cases ins with
    | halt => rfl
    | jle a b t => rfl
    | store a v =>
      simp only [State.setNext]
      have := hj2 a
      rw [Function.update_of_ne (by omega)]
    | query a =>
      simp only [insMax] at hi
      simp only [writeBlock, noOracle]
      split_ifs <;> simp_all <;> omega
    | const d v =>
      simp only [insMax] at hi
      simp only [State.setNext]; rw [Function.update_of_ne (by omega)]
    | copy d a =>
      simp only [insMax] at hi
      simp only [State.setNext]; rw [Function.update_of_ne (by omega)]
    | add d a b =>
      simp only [insMax] at hi
      simp only [State.setNext]; rw [Function.update_of_ne (by omega)]
    | sub d a b =>
      simp only [insMax] at hi
      simp only [State.setNext]; rw [Function.update_of_ne (by omega)]
    | mul d a b =>
      simp only [insMax] at hi
      simp only [State.setNext]; rw [Function.update_of_ne (by omega)]
    | div d a b =>
      simp only [insMax] at hi
      simp only [State.setNext]; rw [Function.update_of_ne (by omega)]
    | mod d a b =>
      simp only [insMax] at hi
      simp only [State.setNext]; rw [Function.update_of_ne (by omega)]
    | load d a =>
      simp only [insMax] at hi
      simp only [State.setNext]; rw [Function.update_of_ne (by omega)]
    | coin d =>
      simp only [insMax] at hi
      simp only [State.setNext]; rw [Function.update_of_ne (by omega)]

theorem run_reg_zero (P : Program) (c : ℕ → Bool) (y : List ℤ) (B : ℕ) (q : Polynomial ℕ)
    (hR : RunBounded P noOracle c y B q 0) (Z : ℕ) (hZ1 : ∀ ins ∈ P, insMax ins < Z)
    (hZ2 : 2 ^ q.eval (bitSize y) ≤ Z) (hZ3 : y.length < Z) :
    ∀ t j, Z ≤ j → (run P noOracle c y t).reg j = 0 := by
  intro t
  induction t with
  | zero =>
    intro j hj
    simp only [run, initState]
    rw [if_neg (by omega), List.getD_eq_default _ _ (by omega)]
  | succ t ih =>
    intro j hj
    simp only [run]
    rw [step_reg_same P c _ j (fun ins h => lt_of_lt_of_le (hZ1 ins h) hj) (fun a => ?_)]
    · exact ih j hj
    · have h1 := hR.2 t a
      rw [run_ansBits] at h1
      simp only [Nat.add_zero] at h1
      have h2 := (Nat.lt_size_self ((run P noOracle c y t).reg a).natAbs).trans_le
        (Nat.pow_le_pow_right (by norm_num) h1)
      omega

def CPof (P : Program) : ℕ := P.length + (P.map insMax).sum + 110

theorem insMax_le_CP (P : Program) (ins : Instr) (h : ins ∈ P) : insMax ins + 110 ≤ CPof P := by
  have : insMax ins ≤ (P.map insMax).sum := List.le_sum_of_mem (List.mem_map_of_mem h)
  unfold CPof; omega

theorem call_run (W : ℕ) (P : Program) (y : List ℤ) (B base : ℕ) (q : Polynomial ℕ)
    (hR : ListBootstrap.AllRunsBounded P q y B) (hb : 26 ≤ base)
    (hW : 4 * (2 ^ q.eval (bitSize y) + base + CPof P) + 4 < 2 ^ W)
    (c : ℕ → Bool) (m : MS) (hpre : BuildPost y base m.reg) :
    ∃ m', Exec W c (PS.call P).code m m' ∧
      (∀ j, 9 ≤ j → j < base → j ≠ 1 → j ≠ 2 → j ≠ 3 → m'.reg j = m.reg j) ∧
      (∀ j, m'.reg (base + j) =
        (run P noOracle (extendCoins (restrictCoins B (cs c m.coinsRead))) y B).reg j) ∧
      m'.cost ≤ m.cost + (3 + (3 * P.length + 40) * (B + 1)) ∧
      m'.coinsRead ≤ m.coinsRead + B := by
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = 2 ^ q.eval (bitSize y) := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ n : ℕ, n = E + base + CPof P := ⟨_, rfl⟩
  rw [← hE, ← hMe] at hW
  have hiM : ∀ ins ∈ P, insMax ins ≤ M := fun ins h => by
    have := insMax_le_CP P ins h; omega
  have hPM : P.length + 1 ≤ M := by unfold CPof at hMe; omega
  obtain ⟨b20, b0, b1, bz⟩ := hpre
  obtain ⟨m2, e2, ⟨r21, r22, r23, r2o⟩, k2, c2⟩ :=
    simInit_ht W P m.reg (by omega) c m rfl
  obtain ⟨k0, hk0⟩ : ∃ k, k = m.coinsRead := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = restrictCoins B (cs c k0) := ⟨_, rfl⟩
  have hRd : RunBounded P noOracle (extendCoins d) y B q 0 := hR d
  have key := run_eq_of_bounded P noOracle (extendCoins d) (cs c k0) y B q 0 hRd
    (fun i hi => by rw [hd]; exact extendCoins_restrict B _ i hi)
  have hit : ∀ u, (step P noOracle (cs c k0))^[u] (initState y) =
      run P noOracle (extendCoins d) y u := by
    intro u; rw [← run_eq_iterate, key]
  obtain ⟨⟨t0, h0, kt0⟩, hbits⟩ := hRd
  have hB0 := run_at_budget P noOracle (extendCoins d) y t0 B h0 kt0
  have hh : isHalted P ((step P noOracle (cs c k0))^[B] (initState y)) = true := by
    rw [hit, hB0]; exact h0
  have hbd : ∀ u ≤ B, ∀ j,
      (((step P noOracle (cs c k0))^[u] (initState y)).reg j).natAbs ≤ M := by
    intro u _ j
    rw [hit]
    have h1 := hbits u j
    rw [run_ansBits] at h1
    simp only [Nat.add_zero] at h1
    have h2 := (Nat.lt_size_self ((run P noOracle (extendCoins d) y u).reg j).natAbs).trans_le
      (Nat.pow_le_pow_right (by norm_num) h1)
    rw [← hE] at h2
    omega
  have hR' : SimR P base (initState y) m2.reg := by
    refine ⟨by rw [r21]; rfl, r22, by rw [r23, b20], fun j => ?_⟩
    rw [r2o _ (by omega) (by omega) (by omega)]
    simp only [initState]
    by_cases j0 : j = 0
    · subst j0; simpa using b0
    · rw [if_neg j0]
      by_cases hj : j - 1 < y.length
      · have := b1 (j - 1) hj; rw [show base + 1 + (j - 1) = base + j by omega] at this; exact this
      · rw [List.getD_eq_default _ _ (by omega)]; exact bz j (by omega)
  have hc2 : m2.coinsRead = k0 + (initState y).coinsRead := by rw [c2, hk0]; rfl
  obtain ⟨m3, e3, ⟨f2, f3, fv⟩, c3, k3, fr3⟩ :=
    SIM_run (W := W) P base k0 M c hiM hPM (by omega) (by omega) hW B (initState y) m2 hh hbd hR' hc2
  refine ⟨m3, .seq _ _ _ _ _ e2 e3, fun j h9 hjb h1 h2 h3 => ?_, fun j => ?_, by omega, ?_⟩
  · rw [fr3 j h9 hjb, r2o j h1 h2 h3]
  · rw [fv j, hit, hd, hk0]
  · rw [c3, hit, hB0, ← hk0]
    have := run_coins_le_cost P noOracle (extendCoins d) y t0
    omega

theorem PSHT.call {W : ℕ} (P : Program) (y : List ℤ) (B base : ℕ) (q : Polynomial ℕ)
    (σ0 : ℕ → ℤ) (Q : (ℕ → ℤ) → Prop) (f : (ℕ → ℤ) → ℝ) (F : List ℤ → ℝ)
    (hR : ListBootstrap.AllRunsBounded P q y B) (hpre : BuildPost y base σ0) (hb : 26 ≤ base)
    (hW : 4 * (2 ^ q.eval (bitSize y) + base + CPof P) + 4 < 2 ^ W)
    (hQ : ∀ σ' (d : Fin B → Bool), (∀ j, 16 ≤ j → j < base → σ' j = σ0 j) →
      (∀ j, σ' (base + j) = (run P noOracle (extendCoins d) y B).reg j) →
      Q σ' ∧ F (outputAfter P noOracle (extendCoins d) y B) ≤ f σ') :
    PSHT W (.call P) (· = σ0) Q f (fun _ => ex B (fun d => F (outputAfter P noOracle d y B))) B
      (3 + (3 * P.length + 40) * (B + 1)) := by
  rintro m ⟨σ, rfl, hA⟩
  have hpre' : BuildPost y base m.reg := by
    obtain ⟨b20, b0, b1, bz⟩ := hpre
    refine ⟨by rw [← hA 20 (by norm_num), b20], by rw [← hA base (by omega), b0],
      fun j hj => by rw [← hA _ (by omega), b1 j hj], fun j hj => by rw [← hA _ (by omega), bz j hj]⟩
  have post : ∀ (c : ℕ → Bool) (m' : MS), (∀ j, 9 ≤ j → j < base → j ≠ 1 → j ≠ 2 → j ≠ 3 → m'.reg j = m.reg j) →
      (∀ j, m'.reg (base + j) =
        (run P noOracle (extendCoins (restrictCoins B (cs c m.coinsRead))) y B).reg j) →
      Q m'.reg ∧ F (outputAfter P noOracle (extendCoins (restrictCoins B (cs c m.coinsRead))) y B)
        ≤ f m'.reg := by
    intro c m' hfr hv
    exact hQ m'.reg _ (fun j h16 hjb => by
      rw [hfr j (by omega) hjb (by omega) (by omega) (by omega), hA j h16]) hv
  refine ⟨fun c => ?_, fun F' hF' => ?_⟩
  · obtain ⟨m', e, hfr, hv, hc, hk⟩ := call_run W P y B base q hR hb hW c m hpre'
    exact ⟨m', e, ⟨m'.reg, (post c m' hfr hv).1, fun _ _ => rfl⟩, hc, hk⟩
  · have hle : ∀ c, F (outputAfter P noOracle (extendCoins (restrictCoins B (cs c m.coinsRead))) y B)
        ≤ f (F' c).reg := by
      intro c
      obtain ⟨m', e, hfr, hv, _, _⟩ := call_run W P y B base q hR hb hW c m hpre'
      rw [Exec.det (hF' c) e]
      exact (post c m' hfr hv).2
    have e1 := ex_shift m.coinsRead B
      (fun c => F (outputAfter P noOracle (extendCoins (restrictCoins B c)) y B))
      (fun c c' hcc => by
        have : restrictCoins B c = restrictCoins B c' := by funext i; exact hcc i i.isLt
        simp only [this])
    have e2 : ex B (fun c => F (outputAfter P noOracle (extendCoins (restrictCoins B c)) y B)) =
        ex B (fun d => F (outputAfter P noOracle d y B)) := by
      apply ex_congr; intro d; simp only [restrict_extendCoins]
    rw [← e2, ← e1]
    exact ex_mono fun c => hle _

end KColoringFaster.RAM


