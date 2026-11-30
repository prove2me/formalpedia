-- Prove2me | Definitions.hex_3f.hex_46.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Table
-- name    : SubsetSumPartialMatch_SubsetSum_RAMLib_Table
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:36.025079+00:00
-- url     : https://prove2.me/theorems/3f467d5b-9729-4578-9df5-ecc78c6e147e
-- title:
--   RAM library V: direct-address tables
-- statement:
--   Direct-address tables with a list of touched keys for the logarithmic-cost RAM.
--
--   A table with base address $T$ stores the value of a key $k \ge 0$ in cell $T+k$; the value $0$ means that the key is absent, and stored values are positive. Since memory is unbounded and an access is charged the bit length of its address, a key of $b$ bits costs $O(b + \log T)$ per access, so neither hashing nor sorting is needed. To iterate over the stored keys, the keys are additionally appended, on first insertion, to a list stored from address $L$ whose current length $\mathrm{cnt}$ is kept in a counter cell.
--
--   **Insertion.** The block `tabInsert` performs $\mathrm{table}[k] := v$. Suppose its registers hold $T, L, \mathrm{cnt}, k, v$ and $1$, the cell $T+k$ holds a nonnegative value $\mathrm{old}$, and the registers, the two temporaries and the cells $T+k$, $L+\mathrm{cnt}$ are suitably distinct (`TabOK`). Then afterwards
--
--   1. $\mathrm{mem}'(T+k) = v$;
--   2. if $\mathrm{old} = 0$, then $\mathrm{mem}'(L+\mathrm{cnt}) = k$ and the counter is $\mathrm{cnt}+1$;
--   3. if $\mathrm{old} > 0$, then the cell $L+\mathrm{cnt}$ and the counter are unchanged;
--   4. every cell other than the two temporaries, the counter, $T+k$ and $L+\mathrm{cnt}$ is unchanged;
--   5. no coins are used, and the charged cost is at most
--   $$4\big(\textstyle\sum \lambda(\text{registers}) + \lambda(T)+\lambda(L)+\lambda(\mathrm{cnt})+\lambda(k)+\lambda(T+k)+\lambda(L+\mathrm{cnt})+\lambda(v)+\lambda(\mathrm{old})\big)+20,$$
--   where $\lambda$ denotes bit length.
--
--   Such tables implement counters indexed by names, deduplication, and grouping of records by key in RAM algorithms.
-- source:
--   Library for the logarithmic-cost random access machine defined in the platform definition SubsetSumPartialMatch_SubsetSum_RAM (mission 'Subset Sum via Partial Match'). Cost model: S. A. Cook and R. A. Reckhow, Time bounded random access machines, J. Comput. System Sci. 7 (1973) 354-375, Section 2 (logarithmic cost criterion); Hoare-style program reasoning after C. A. R. Hoare, An axiomatic basis for computer programming, CACM 12 (1969) 576-580.

import Mathlib
import Definitions.hex_c6.hex_59.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Util

/-!
# RAM library, part 5: direct-address tables

A table with base `T` stores the value of key `k ≥ 0` at address `T + k`; value `0` means
"absent", stored values are positive. Inserting a key that was absent appends it to a list of
touched keys stored from address `L`, whose length is kept in a counter cell. Memory is
unbounded and the cost of an address is its bit length, so no hashing or sorting is needed.
-/

namespace SubsetSumPartialMatch.SubsetSum

/-- `table[k] := v`, appending `k` to the touched list `L` (length in `rc`) if `table[k]` was `0`.
Registers: `rT = T`, `rL = L`, `rc = count`, `rk = k`, `rv = v`, `r1 = 1`; temporaries `t1 t2`. -/
def tabInsert (rT rL rc rk rv r1 t1 t2 : ℕ) : Block :=
  (Block.straight [Instr.add t1 rT rk, Instr.load t2 t1]).seq
    ((Block.ite t2 Block.skip
      (Block.straight [Instr.add t2 rL rc, Instr.store t2 rk, Instr.add rc rc r1])).seq
      (Block.straight [Instr.store t1 rv]))

theorem tabInsert_noRand (rT rL rc rk rv r1 t1 t2 : ℕ) :
    (tabInsert rT rL rc rk rv r1 t1 t2).NoRand :=
  (Block.noRand_straight (by simp)).seq
    ((Block.noRand_skip.ite (Block.noRand_straight (by simp))).seq
      (Block.noRand_straight (by simp)))

/-- Admissible registers and cells for `tabInsert`. -/
def TabOK (rT rL rc rk rv r1 t1 t2 T L cnt k : ℕ) : Prop :=
  t1 ≠ rT ∧ t1 ≠ rL ∧ t1 ≠ rc ∧ t1 ≠ rk ∧ t1 ≠ rv ∧ t1 ≠ r1 ∧ t1 ≠ t2 ∧
  t2 ≠ rL ∧ t2 ≠ rc ∧ t2 ≠ rk ∧ t2 ≠ rv ∧ t2 ≠ r1 ∧
  rc ≠ rk ∧ rc ≠ rv ∧ rc ≠ r1 ∧
  T + k ≠ t1 ∧ T + k ≠ t2 ∧ T + k ≠ rc ∧ T + k ≠ rk ∧ T + k ≠ rv ∧
  L + cnt ≠ t1 ∧ L + cnt ≠ t2 ∧ L + cnt ≠ rc ∧ L + cnt ≠ rk ∧ L + cnt ≠ rv ∧ L + cnt ≠ r1 ∧
  T + k ≠ L + cnt

theorem natAbs_add_natCast (a b : ℕ) : ((a : ℤ) + (b : ℤ)).natAbs = a + b := by
  rw [← Nat.cast_add, Int.natAbs_natCast]

/-- Cost bound of `tabInsert`. -/
def tabCost (rT rL rc rk rv r1 t1 t2 T L cnt k : ℕ) (v old : ℤ) : ℕ :=
  4 * (adrLen rT + adrLen rL + adrLen rc + adrLen rk + adrLen rv + adrLen r1 + adrLen t1 +
    adrLen t2 + wordLen (T : ℤ) + wordLen (L : ℤ) + wordLen (cnt : ℤ) + wordLen (k : ℤ) +
    wordLen ((T + k : ℕ) : ℤ) + wordLen ((L + cnt : ℕ) : ℤ) + wordLen v + wordLen old) + 20

/-- **Table insertion.** Afterwards `table[k] = v`; if `table[k]` was `0`, the key `k` has been
written at `L + cnt` and the counter is `cnt + 1`, otherwise the counter and `L + cnt` are
unchanged; all cells other than `t1, t2, rc, T + k, L + cnt` are unchanged. -/
theorem spec_tabInsert (ω : ℕ → Bool) {rT rL rc rk rv r1 t1 t2 T L cnt k : ℕ} {v : ℤ}
    (h : TabOK rT rL rc rk rv r1 t1 t2 T L cnt k) :
    Spec ω (tabInsert rT rL rc rk rv r1 t1 t2)
      (fun c => c.mem rT = T ∧ c.mem rL = L ∧ c.mem rc = cnt ∧ c.mem rk = k ∧ c.mem rv = v ∧
        c.mem r1 = 1 ∧ 0 ≤ c.mem (T + k))
      (fun c c' => c'.mem (T + k) = v ∧
        (c.mem (T + k) = 0 → c'.mem (L + cnt) = k ∧ c'.mem rc = (cnt + 1 : ℕ)) ∧
        (0 < c.mem (T + k) → c'.mem (L + cnt) = c.mem (L + cnt) ∧ c'.mem rc = cnt) ∧
        (∀ a, a ≠ t1 → a ≠ t2 → a ≠ rc → a ≠ T + k → a ≠ L + cnt → c'.mem a = c.mem a) ∧
        c'.coins = c.coins ∧
        c'.cost ≤ c.cost + tabCost rT rL rc rk rv r1 t1 t2 T L cnt k v (c.mem (T + k))) := by
  obtain ⟨h1T, h1L, h1c, h1k, h1v, h11, h12, h2L, h2c, h2k, h2v, h21, hck, hcv, hc1,
    hT1, hT2, hTc, hTk, hTv, hL1, hL2, hLc, hLk, hLv, hL1', hTL⟩ := h
  have hs := spec_seq (spec_straight ω [Instr.add t1 rT rk, Instr.load t2 t1]
      (by simp [Instr.NonJump]))
    (spec_seq (spec_ite (r := t2) (pre := fun _ => True) (spec_skip ω)
        (spec_straight ω [Instr.add t2 rL rc, Instr.store t2 rk, Instr.add rc rc r1]
          (by simp [Instr.NonJump]))
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
      (spec_straight ω [Instr.store t1 rv] (by simp [Instr.NonJump]))
      (fun _ _ _ _ _ _ => trivial))
    (fun _ _ _ _ _ _ => trivial)
  refine hs.conseq (fun _ _ _ => trivial) ?_
  rintro c c' _ _ ⟨hT, hL, hc, hk, hv, h1, hold⟩ ⟨c1, _, rfl, c2, _, hite, rfl⟩
  set old := c.mem (T + k) with hold_def
  have m1 : ({ execs [Instr.add t1 rT rk, Instr.load t2 t1] ω c with pc := 0 } : Config).mem =
      Function.update (Function.update c.mem t1 ((T : ℤ) + k)) t2 old := by
    simp only [execs, exec, Config.write, hT, hk, natAbs_add_natCast, Function.update_self,
      Function.update_of_ne hT1, old]
  have cost1 : ({ execs [Instr.add t1 rT rk, Instr.load t2 t1] ω c with pc := 0 } : Config).cost =
      c.cost + (1 + adrLen t1 + adrLen rT + adrLen rk + wordLen (T : ℤ) + wordLen (k : ℤ)) +
      (1 + adrLen t2 + adrLen t1 + wordLen ((T : ℤ) + k) + wordLen old) := by
    simp only [execs, exec, Config.write, hT, hk, natAbs_add_natCast, Function.update_self,
      Function.update_of_ne hT1, old]
  have coins1 : ({ execs [Instr.add t1 rT rk, Instr.load t2 t1] ω c with pc := 0 } :
      Config).coins = c.coins := by simp [execs, exec, Config.write]
  set c1 := ({ execs [Instr.add t1 rT rk, Instr.load t2 t1] ω c with pc := 0 } : Config)
    with hc1
  have r1t2 : c1.mem t2 = old := by rw [m1, Function.update_self]
  have r1t1 : c1.mem t1 = (T : ℤ) + k := by rw [m1, Function.update_of_ne h12, Function.update_self]
  have hTk' : ((T + k : ℕ) : ℤ) = (T : ℤ) + k := by push_cast; ring
  have hw : wordLen ((T : ℤ) + k) = wordLen ((T + k : ℕ) : ℤ) := by rw [hTk']
  have hLc' : ((L + cnt : ℕ) : ℤ) = (L : ℤ) + cnt := by push_cast; ring
  have r1v : c1.mem rv = v := by
    rw [m1, Function.update_of_ne h2v.symm, Function.update_of_ne h1v.symm, hv]
  have r1L : c1.mem rL = L := by
    rw [m1, Function.update_of_ne h2L.symm, Function.update_of_ne h1L.symm, hL]
  have r1c : c1.mem rc = cnt := by
    rw [m1, Function.update_of_ne h2c.symm, Function.update_of_ne h1c.symm, hc]
  have r1k : c1.mem rk = k := by
    rw [m1, Function.update_of_ne h2k.symm, Function.update_of_ne h1k.symm, hk]
  have r11 : c1.mem r1 = 1 := by
    rw [m1, Function.update_of_ne h21.symm, Function.update_of_ne h11.symm, h1]
  have r1o : ∀ a, a ≠ t1 → a ≠ t2 → c1.mem a = c.mem a := by
    intro a ha1 ha2; rw [m1, Function.update_of_ne ha2, Function.update_of_ne ha1]
  have hW : ∀ x y : ℕ, x ≤ x + y := fun _ _ => Nat.le_add_right _ _
  rcases hite with ⟨hpos, rfl⟩ | ⟨hneg, c3, _, rfl, rfl⟩
  · -- the key was present
    rw [r1t2] at hpos
    have mf : ({ execs [Instr.store t1 rv] ω (c1.tick (testCost t2 c1)) with pc := 0 } :
        Config).mem = Function.update c1.mem (T + k) v := by
      simp only [execs, exec, Config.write, Config.tick_mem, r1t1, r1v, natAbs_add_natCast]
    have cf : ({ execs [Instr.store t1 rv] ω (c1.tick (testCost t2 c1)) with pc := 0 } :
        Config).cost = c1.cost + testCost t2 c1 + (1 + adrLen t1 + adrLen rv +
          wordLen ((T : ℤ) + k) + wordLen v) := by
      simp only [execs, exec, Config.write, Config.tick_mem, Config.tick_cost, r1t1, r1v,
        natAbs_add_natCast]
    refine ⟨?_, fun h0 => absurd h0 (ne_of_gt hpos), fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [mf, Function.update_self]
    · rw [mf, Function.update_of_ne hTL.symm, r1o _ hL1 hL2]
    · rw [mf, Function.update_of_ne hTc.symm, r1c]
    · intro a ha1 ha2 _ ha4 _
      rw [mf, Function.update_of_ne ha4, r1o a ha1 ha2]
    · simp [execs, exec, Config.write, Config.tick, coins1]
    · rw [cf, cost1]
      simp only [testCost, r1t2, hw]
      unfold tabCost
      omega
  · -- the key was absent
    rw [r1t2] at hneg
    have hold0 : old = 0 := le_antisymm hneg hold
    set c1' := c1.tick (testCost t2 c1) with hc1'
    have m3 : ({ execs [Instr.add t2 rL rc, Instr.store t2 rk, Instr.add rc rc r1] ω c1' with
        pc := 0 } : Config).mem = Function.update (Function.update (Function.update c1.mem t2
          ((L : ℤ) + cnt)) (L + cnt) k) rc ((cnt : ℤ) + 1) := by
      simp only [hc1', execs, exec, Config.write, Config.tick_mem, r1L, r1c, Function.update_self,
        natAbs_add_natCast, Function.update_of_ne h2k.symm, r1k,
        Function.update_of_ne hLc.symm, Function.update_of_ne h2c.symm,
        Function.update_of_ne hL1'.symm, Function.update_of_ne h21.symm, r11]
    have cost3 : ({ execs [Instr.add t2 rL rc, Instr.store t2 rk, Instr.add rc rc r1] ω c1' with
        pc := 0 } : Config).cost = c1'.cost + (1 + adrLen t2 + adrLen rL + adrLen rc +
          wordLen (L : ℤ) + wordLen (cnt : ℤ)) + (1 + adrLen t2 + adrLen rk +
          wordLen ((L : ℤ) + cnt) + wordLen (k : ℤ)) + (1 + adrLen rc + adrLen rc + adrLen r1 +
          wordLen (cnt : ℤ) + 2) := by
      simp only [hc1', execs, exec, Config.write, Config.tick_mem, r1L, r1c, Function.update_self,
        natAbs_add_natCast, Function.update_of_ne h2k.symm, r1k,
        Function.update_of_ne hLc.symm, Function.update_of_ne h2c.symm,
        Function.update_of_ne hL1'.symm, Function.update_of_ne h21.symm, r11, wordLen_one]
    have coins3 : ({ execs [Instr.add t2 rL rc, Instr.store t2 rk, Instr.add rc rc r1] ω c1' with
        pc := 0 } : Config).coins = c1.coins := by simp [hc1', execs, exec, Config.write]
    set c3 := ({ execs [Instr.add t2 rL rc, Instr.store t2 rk, Instr.add rc rc r1] ω c1' with
        pc := 0 } : Config) with hc3
    have r3t1 : c3.mem t1 = (T : ℤ) + k := by
      rw [m3, Function.update_of_ne h1c, Function.update_of_ne hL1.symm,
        Function.update_of_ne h12, r1t1]
    have r3v : c3.mem rv = v := by
      rw [m3, Function.update_of_ne hcv.symm, Function.update_of_ne hLv.symm,
        Function.update_of_ne h2v.symm, r1v]
    have mf : ({ execs [Instr.store t1 rv] ω (c3.tick 1) with pc := 0 } : Config).mem =
        Function.update c3.mem (T + k) v := by
      simp only [execs, exec, Config.write, Config.tick_mem, r3t1, r3v, natAbs_add_natCast]
    have cf : ({ execs [Instr.store t1 rv] ω (c3.tick 1) with pc := 0 } : Config).cost =
        c3.cost + 1 + (1 + adrLen t1 + adrLen rv + wordLen ((T : ℤ) + k) + wordLen v) := by
      simp only [execs, exec, Config.write, Config.tick_mem, Config.tick_cost, r3t1, r3v,
        natAbs_add_natCast]
    refine ⟨?_, fun _ => ⟨?_, ?_⟩, fun h0 => absurd (hold0 ▸ h0) (lt_irrefl 0), ?_, ?_, ?_⟩
    · rw [mf, Function.update_self]
    · rw [mf, Function.update_of_ne hTL.symm, m3, Function.update_of_ne hLc,
        Function.update_self]
    · rw [mf, Function.update_of_ne hTc.symm, m3, Function.update_self]; push_cast; ring
    · intro a ha1 ha2 ha3 ha4 ha5
      rw [mf, Function.update_of_ne ha4, m3, Function.update_of_ne ha3,
        Function.update_of_ne ha5, Function.update_of_ne ha2, r1o a ha1 ha2]
    · simp [execs, exec, Config.write, Config.tick, coins3, coins1]
    · rw [cf, cost3, hc1', Config.tick_cost, cost1]
      simp only [testCost, r1t2, hw, ← hLc']
      unfold tabCost
      omega

end SubsetSumPartialMatch.SubsetSum


