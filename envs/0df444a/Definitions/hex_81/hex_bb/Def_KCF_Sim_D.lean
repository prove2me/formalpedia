-- Prove2me | Definitions.hex_81.hex_bb.Def_KCF_Sim_D
-- name    : KCF_Sim_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:20:01.175711+00:00
-- url     : https://prove2.me/theorems/81bbbb6b-df8e-5026-98ef-194c6df7ba2d
-- title:
--   Interpreter: dispatch and the main loop
-- statement:
--   The dispatch chain finds the block of the current instruction in $O(|P|)$ steps, and the interpreter loop simulates the whole run: if the simulated program halts after $t$ steps and all its registers stay below $M$ in absolute value, then the interpreter halts with the final simulated registers at $b$, the same number of coins read, and cost at most
--
--   $$(3|P|+40)(t+1)$$
--
--   above the starting cost, provided $4M+4<2^W$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, running time O*(T)), p. 8; used in the proof of Theorem 5.2 (k-coloring as a special case of k-list-coloring), p. 26.

import Mathlib
import Definitions.hex_cd.hex_ef.Def_KCF_Sim_C

open Classical

/-! # The interpreter: dispatch and the main loop -/

namespace KColoringFaster.RAM
open CongruencyTU

section disp
variable {W : ℕ} (P : Program) (base k0 M : ℕ) (c : ℕ → Bool)

theorem StepHyp.congr {s : State} {m m' : MS} (H : StepHyp (W := W) P base k0 M c s m)
    (h1 : m'.reg 1 = m.reg 1) (h2 : m'.reg 2 = m.reg 2) (h3 : m'.reg 3 = m.reg 3)
    (hv : ∀ j, m'.reg (base + j) = m.reg (base + j)) (hco : m'.coinsRead = m.coinsRead) :
    StepHyp (W := W) P base k0 M c s m' := by
  obtain ⟨⟨r1, r2, r3, rv⟩, hc, hb, hbM, hpc, hs, hs', hW⟩ := H
  exact ⟨⟨by rw [h1, r1], by rw [h2, r2], by rw [h3, r3], fun j => by rw [hv, rv]⟩, by rw [hco, hc],
    hb, hbM, hpc, hs, hs', hW⟩

theorem getElem?_of_drop {L : List Instr} {i : ℕ} {ins : Instr} (hL : ins :: L = P.drop i) :
    P[i]? = some ins := by
  have : (P.drop i)[0]? = some ins := by rw [← hL]; rfl
  simpa using this

theorem drop_succ_of {L : List Instr} {i : ℕ} {ins : Instr} (hL : ins :: L = P.drop i) :
    L = P.drop (i + 1) := by
  rw [← List.tail_drop, ← hL]; rfl

theorem DISP_step (s : State) (hpcl : s.pc < P.length) (hnh : P[s.pc]? ≠ some .halt)
    (hiM : ∀ ins ∈ P, insMax ins ≤ M) :
    ∀ (L : List Instr) (i : ℕ) (m : MS), L = P.drop i → i ≤ s.pc →
      StepHyp (W := W) P base k0 M c s m →
    ∃ m', Exec W c (DISP P.length L i) m m' ∧ SimR P base (step P noOracle (cs c k0) s) m'.reg ∧
      m'.coinsRead = k0 + (step P noOracle (cs c k0) s).coinsRead ∧
      m'.cost ≤ m.cost + 3 * (P.length - i) + 30 ∧ ∀ j, 9 ≤ j → j < base → m'.reg j = m.reg j := by
  intro L
  induction L with
  | nil =>
    intro i m hL hi H
    have : P.length ≤ i := by have := congrArg List.length hL; simp at this; omega
    omega
  | cons ins L ih =>
    intro i m hL hi H
    have hPi := getElem?_of_drop P hL
    have hW := H.hW
    have hpcM := H.hpc
    have e1 := OP_ex (W := W) c (.const 8 i) rfl m (StepsOK.val W _ _ _ (by simp; omega))
    set m1 : MS := ⟨HT.regOp (.const 8 i) m.reg, m.coinsRead, m.cost + 1⟩ with hm1
    have r18 : m1.reg 8 = i := by simp [hm1, HT.regOp]
    have r1o : ∀ j, j ≠ 8 → m1.reg j = m.reg j := by
      intro j hj; simp [hm1, HT.regOp, Function.update_of_ne hj]
    have H1 : StepHyp (W := W) P base k0 M c s m1.tick :=
      H.congr P base k0 M c (r1o 1 (by norm_num)) (r1o 2 (by norm_num)) (r1o 3 (by norm_num))
        (fun j => r1o _ (by have := H.hb; omega)) rfl
    have r11 : m1.reg 1 = s.pc := by rw [r1o 1 (by norm_num)]; exact H.hR.1
    by_cases hc : s.pc ≤ i
    · have hpi : i = s.pc := by omega
      rw [hpi] at hPi
      obtain ⟨m', e', hR, hco, hk, hfr⟩ := BLK_step P base k0 M c s m1.tick ins hPi
        (fun h => hnh (h ▸ hPi)) (hiM ins (List.mem_of_getElem? hPi)) H1
      refine ⟨m', .seq _ _ _ _ _ e1 (.iteT 1 8 _ _ _ _ (by rw [r11, r18]; exact_mod_cast hc) e'),
        hR, hco, ?_, fun j hj1 hj2 => ?_⟩
      · simp only [MS.tick, hm1] at hk; omega
      · rw [hfr j hj1 hj2]; simp only [MS.tick]; exact r1o j (by omega)
    · obtain ⟨m', e', hR, hco, hk, hfr⟩ := ih (i + 1) m1.tick (drop_succ_of P hL) (by omega) H1
      refine ⟨m'.tick, .seq _ _ _ _ _ e1 (.iteF 1 8 _ _ _ _ (by rw [r11, r18]; exact_mod_cast hc) e'),
        hR, hco, ?_, fun j hj1 hj2 => ?_⟩
      · simp only [MS.tick, hm1] at hk ⊢
        have : P.length - i = P.length - (i + 1) + 1 := by omega
        omega
      · simp only [MS.tick]; rw [hfr j hj1 hj2]; simp only [MS.tick]; exact r1o j (by omega)

theorem DISP_halt (pc : ℕ) (hpcl : pc < P.length) (hh : P[pc]? = some .halt)
    (hW : P.length + 1 < 2 ^ W) :
    ∀ (L : List Instr) (i : ℕ) (m : MS), L = P.drop i → i ≤ pc → m.reg 1 = pc →
    ∃ m', Exec W c (DISP P.length L i) m m' ∧ m'.reg 1 = P.length ∧
      (∀ j, j ≠ 1 → j ≠ 8 → m'.reg j = m.reg j) ∧ m'.coinsRead = m.coinsRead ∧
      m'.cost ≤ m.cost + 3 * (P.length - i) + 2 := by
  intro L
  induction L with
  | nil =>
    intro i m hL hi _
    have : P.length ≤ i := by have := congrArg List.length hL; simp at this; omega
    omega
  | cons ins L ih =>
    intro i m hL hi h1
    have hPi := getElem?_of_drop P hL
    have e1 := OP_ex (W := W) c (.const 8 i) rfl m (StepsOK.val W _ _ _ (by simp; omega))
    set m1 : MS := ⟨HT.regOp (.const 8 i) m.reg, m.coinsRead, m.cost + 1⟩ with hm1
    have r18 : m1.reg 8 = i := by simp [hm1, HT.regOp]
    have r1o : ∀ j, j ≠ 8 → m1.reg j = m.reg j := by
      intro j hj; simp [hm1, HT.regOp, Function.update_of_ne hj]
    have r11 : m1.reg 1 = pc := by rw [r1o 1 (by norm_num)]; exact h1
    by_cases hc : pc ≤ i
    · have hpi : i = pc := by omega
      rw [hpi, hh] at hPi
      cases hPi
      have e2 := OP_ex (W := W) c (.const 1 P.length) rfl m1.tick (StepsOK.val W _ _ _ (by simp; omega))
      refine ⟨_, .seq _ _ _ _ _ e1 (.iteT 1 8 _ _ _ _ (by rw [r11, r18]; exact_mod_cast hc) e2), ?_,
        fun j j1 j8 => ?_, rfl, ?_⟩
      · simp [HT.regOp]
      · simp only [HT.regOp, MS.tick]; rw [Function.update_of_ne j1, r1o j j8]
      · simp only [MS.tick, hm1]; omega
    · obtain ⟨m', e', hR1, hfr, hco, hk⟩ := ih (i + 1) m1.tick (drop_succ_of P hL) (by omega)
        (by simp only [MS.tick]; exact r11)
      refine ⟨m'.tick, .seq _ _ _ _ _ e1 (.iteF 1 8 _ _ _ _ (by rw [r11, r18]; exact_mod_cast hc) e'),
        hR1, fun j j1 j8 => ?_, hco, ?_⟩
      · simp only [MS.tick]; rw [hfr j j1 j8]; simp only [MS.tick]; exact r1o j j8
      · simp only [MS.tick, hm1] at hk ⊢
        have : P.length - i = P.length - (i + 1) + 1 := by omega
        omega

/-- The final relation: the simulated registers sit at `base`. -/
def SimF (s : State) (r : ℕ → ℤ) : Prop :=
  r 2 = (P.length : ℤ) - 1 ∧ r 3 = base ∧ ∀ j, r (base + j) = s.reg j

theorem SIM_halted (s : State) (m : MS) (hh : isHalted P s = true) (hR : SimR P base s m.reg)
    (hb : 16 ≤ base) (hW : P.length + 1 < 2 ^ W) :
    ∃ m', Exec W c (SIM P) m m' ∧ SimF P base s m'.reg ∧ m'.coinsRead = m.coinsRead ∧
      m'.cost ≤ m.cost + 3 * P.length + 6 ∧ ∀ j, 9 ≤ j → j < base → m'.reg j = m.reg j := by
  obtain ⟨h1, h2, h3, hv⟩ := hR
  unfold isHalted at hh
  cases hP : P[s.pc]? with
  | none =>
    have hl : P.length ≤ s.pc := by rw [List.getElem?_eq_none_iff] at hP; exact hP
    refine ⟨_, .loopF 1 2 _ m (by rw [h1, h2]; omega), ⟨h2, h3, hv⟩, rfl, ?_, fun _ _ _ => rfl⟩
    simp only [MS.tick]; omega
  | some ins =>
    rw [hP] at hh
    have hins : ins = .halt := by cases ins <;> simp_all
    subst hins
    have hpl : s.pc < P.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hP; cases hP
    obtain ⟨m1, e1, r11, r1o, c1, k1⟩ := DISP_halt P c s.pc hpl hP hW P 0 m.tick (by simp) (by omega)
      (by simp only [MS.tick]; exact h1)
    have r12 : m1.reg 2 = (P.length : ℤ) - 1 := by rw [r1o 2 (by norm_num) (by norm_num)]; exact h2
    refine ⟨_, .loopT 1 2 _ m m1 _ (by rw [h1, h2]; omega) e1
      (.loopF 1 2 _ m1.tick (by simp only [MS.tick]; rw [r11, r12]; omega)), ⟨?_, ?_, fun j => ?_⟩, ?_, ?_,
      fun j hj1 hj2 => ?_⟩
    · simp only [MS.tick]; exact r12
    · simp only [MS.tick]; rw [r1o 3 (by norm_num) (by norm_num)]; exact h3
    · simp only [MS.tick]; rw [r1o _ (by omega) (by omega)]; exact hv j
    · simp only [MS.tick]; exact c1
    · simp only [MS.tick] at k1 ⊢; omega
    · simp only [MS.tick]; rw [r1o j (by omega) (by omega)]; rfl

/-- The interpreter simulates `t` steps of `P` (until a halted state) at cost `O(|P|)` per step. -/
theorem SIM_run (hiM : ∀ ins ∈ P, insMax ins ≤ M) (hPM : P.length + 1 ≤ M) (hb : 16 ≤ base)
    (hbM : base ≤ M) (hW : 4 * M + 4 < 2 ^ W) :
    ∀ (t : ℕ) (s : State) (m : MS), isHalted P ((step P noOracle (cs c k0))^[t] s) = true →
      (∀ u ≤ t, ∀ j, (((step P noOracle (cs c k0))^[u] s).reg j).natAbs ≤ M) →
      SimR P base s m.reg → m.coinsRead = k0 + s.coinsRead →
    ∃ m', Exec W c (SIM P) m m' ∧ SimF P base ((step P noOracle (cs c k0))^[t] s) m'.reg ∧
      m'.coinsRead = k0 + ((step P noOracle (cs c k0))^[t] s).coinsRead ∧
      m'.cost ≤ m.cost + (3 * P.length + 40) * (t + 1) ∧
      ∀ j, 9 ≤ j → j < base → m'.reg j = m.reg j := by
  intro t
  induction t with
  | zero =>
    intro s m hh _ hR hco
    obtain ⟨m', e, hF, hc, hk, hfr⟩ := SIM_halted (W := W) P base c s m hh hR hb (by omega)
    exact ⟨m', e, hF, by rw [hc, hco]; rfl, by omega, hfr⟩
  | succ t ih =>
    intro s m hh hbd hR hco
    by_cases hs : isHalted P s = true
    · rw [iterate_halted _ _ _ _ hs] at hh ⊢
      obtain ⟨m', e, hF, hc, hk, hfr⟩ := SIM_halted (W := W) P base c s m hs hR hb (by omega)
      refine ⟨m', e, hF, by rw [hc, hco], ?_, hfr⟩
      have : 3 * P.length + 6 ≤ (3 * P.length + 40) * (t + 1 + 1) := by nlinarith
      omega
    · have hpl : s.pc < P.length := by
        by_contra hc
        apply hs; unfold isHalted; rw [List.getElem?_eq_none (by omega)]
      have hnh : P[s.pc]? ≠ some .halt := by
        intro h; apply hs; unfold isHalted; rw [h]
      have H : StepHyp (W := W) P base k0 M c s m :=
        ⟨hR, hco, hb, hbM, by omega, fun j => by simpa using hbd 0 (by omega) j,
          fun j => by simpa using hbd 1 (by omega) j, hW⟩
      obtain ⟨m1, e1, hR1, hc1, hk1, hfr1⟩ := DISP_step P base k0 M c s hpl hnh hiM P 0 m.tick (by simp)
        (by omega) (H.congr P base k0 M c rfl rfl rfl (fun _ => rfl) rfl)
      rw [Function.iterate_succ_apply] at hh ⊢
      obtain ⟨m2, e2, hF2, hc2, hk2, hfr2⟩ := ih (step P noOracle (cs c k0) s) m1.tick hh
        (fun u hu j => by rw [← Function.iterate_succ_apply]; exact hbd (u + 1) (by omega) j) hR1 hc1
      refine ⟨m2, .loopT 1 2 _ m m1 m2 (by rw [hR.1, hR.2.1]; omega) e1 e2, hF2, hc2, ?_,
        fun j hj1 hj2 => ?_⟩
      · simp only [MS.tick] at hk1 hk2
        have : (3 * P.length + 40) * (t + 1 + 1) = (3 * P.length + 40) * (t + 1) + (3 * P.length + 40) := by
          ring
        omega
      · rw [hfr2 j hj1 hj2]; simp only [MS.tick]; rw [hfr1 j hj1 hj2]; rfl

end disp

end KColoringFaster.RAM


