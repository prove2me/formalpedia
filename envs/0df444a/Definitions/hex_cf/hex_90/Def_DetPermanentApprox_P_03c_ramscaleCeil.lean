-- Prove2me | Definitions.hex_cf.hex_90.Def_DetPermanentApprox_P_03c_ramscaleCeil
-- name    : DetPermanentApprox_P_03c_ramscaleCeil
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:41:57.057571+00:00
-- url     : https://prove2.me/theorems/cf908715-3cb7-4e52-bf64-802089ed4feb
-- title:
--   Phase A on the real RAM: ceiling by doubling and bisection
-- statement:
--   A verified real-RAM program computing $\lceil y\rceil$ for a real $y\ge0$ by doubling followed by bisection, with cost $O(\log(y+2))$, used for the dyadic rounding of phase A.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_d2.hex_42.Def_DetPermanentApprox_P_02_ramscaleA

-- ===== Sol_RAMSCALE_ceil =====
section

/-!
RAMSCALE: `MR := max ⌈y⌉ 1` for a real `y = regs YR`, by exponential search for the least power
`2^k ≥ y` followed by a greedy bit-by-bit computation of `⌈y⌉ - 1`; cost `O(k)`,
`k = clog 2 ⌈y⌉₊`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

abbrev YR : ℕ := 250
abbrev MR : ℕ := 251
abbrev HH : ℕ := 252
abbrev LL : ℕ := 253
abbrev DF : ℕ := 254
abbrev TT : ℕ := 255
abbrev HALF : ℕ := 256
/-- Real register holding `1` (same number as in `Sol_RAMSCALE_macros`). -/
abbrev ONE' : ℕ := 200

/-! ### Arithmetic -/

theorem greedy_step (q t : ℕ) :
    (if q / 2 ^ (t + 1) * 2 ^ (t + 1) + 2 ^ t ≤ q then q / 2 ^ (t + 1) * 2 ^ (t + 1) + 2 ^ t
      else q / 2 ^ (t + 1) * 2 ^ (t + 1)) = q / 2 ^ t * 2 ^ t := by
  have hb : 0 < 2 ^ t := by positivity
  set u := q / 2 ^ t with hu
  have h1 : q / 2 ^ (t + 1) = u / 2 := by
    rw [hu, Nat.div_div_eq_div_mul, pow_succ]
  rw [h1, pow_succ]
  have key : u / 2 * 2 + 1 ≤ u ↔ (u / 2 * 2 + 1) * 2 ^ t ≤ q := by
    rw [hu]; exact Nat.le_div_iff_mul_le hb
  have hm := Nat.div_add_mod u 2
  have hm2 := Nat.mod_lt u (show 0 < 2 by norm_num)
  by_cases h : u / 2 * (2 ^ t * 2) + 2 ^ t ≤ q
  · rw [if_pos h]
    have : u / 2 * 2 + 1 ≤ u := key.2 (by nlinarith)
    have : u = u / 2 * 2 + 1 := by omega
    calc u / 2 * (2 ^ t * 2) + 2 ^ t = (u / 2 * 2 + 1) * 2 ^ t := by ring
      _ = u * 2 ^ t := by rw [← this]
  · rw [if_neg h]
    have : ¬ (u / 2 * 2 + 1 ≤ u) := fun h' => h (by have := key.1 h'; nlinarith)
    have : u = u / 2 * 2 := by omega
    calc u / 2 * (2 ^ t * 2) = (u / 2 * 2) * 2 ^ t := by ring
      _ = u * 2 ^ t := by rw [← this]

/-! ### Code -/

def expBody : Stmt := seq (op (.add HH HH HH)) (op (.sub DF YR HH))

noncomputable def bitBody : Stmt :=
  seqs [op (.mul HH HH HALF), op (.add TT LL HH), op (.sub DF YR TT),
    ifle DF .skip (op (.mul LL TT ONE')), op (.const TT 0), op (.sub DF HH ONE')]

noncomputable def posCode : Stmt :=
  seqs [op (.const HALF (1 / 2)), op (.const HH 1), op (.sub DF YR HH), whileGt DF expBody,
    op (.const LL 0), op (.const TT 0), op (.sub DF HH ONE'), whileGt DF bitBody,
    op (.add MR LL ONE')]

noncomputable def ceilCode : Stmt := ifle YR (op (.const MR 1)) posCode

/-- Value hypotheses for the ceiling of `y` with exponent `k`. -/
structure CeilOK (okR : ℝ → Prop) (y : ℝ) (k : ℕ) : Prop where
  nat : ∀ m : ℕ, m ≤ 2 ^ k + 1 → okR (m : ℝ)
  sub : ∀ m : ℕ, m ≤ 2 ^ k → okR (y - m)
  half : okR (1 / 2)

noncomputable def ceilExp (y : ℝ) : ℕ := Nat.clog 2 ⌈y⌉₊

def ceilCost (k : ℕ) : ℕ := 20 * k + 30

theorem upd_swap4 {α : Type} (R : ℕ → α) {a b : ℕ} (h : a ≠ b) (x y x' y' : α) :
    update (update (update (update R a x) b y) a x') b y' = update (update R a x') b y' := by
  funext r; simp only [update_apply]; split_ifs <;> simp_all


theorem nat_lt_iff_le_pred {y : ℝ} (hy : 0 < y) (m : ℕ) : (m : ℝ) < y ↔ m ≤ ⌈y⌉₊ - 1 := by
  have := Nat.ceil_pos.2 hy
  rw [← Nat.lt_ceil]; omega

theorem mult_le (q t k : ℕ) (hq : q < 2 ^ k) (ht : t ≤ k) : q / 2 ^ t * 2 ^ t + 2 ^ t ≤ 2 ^ k := by
  have h1 : 2 ^ k = 2 ^ (k - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
  have h2 : q / 2 ^ t < 2 ^ (k - t) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [← h1]; exact hq
  rw [h1]
  calc q / 2 ^ t * 2 ^ t + 2 ^ t = (q / 2 ^ t + 1) * 2 ^ t := by ring
    _ ≤ 2 ^ (k - t) * 2 ^ t := Nat.mul_le_mul_right _ h2

set_option maxHeartbeats 1000000 in
theorem ceilCode_spec {σ : St} (hone : σ.regs ONE' = 1)
    (hok : CeilOK okR (σ.regs YR) (ceilExp (σ.regs YR))) :
    ∃ σ', Runs okR okP ceilCode σ σ' (ceilCost (ceilExp (σ.regs YR))) ∧
      Fr [MR, HH, LL, DF, TT, HALF] [] [] σ σ' ∧
      σ'.regs MR = ((max ⌈σ.regs YR⌉ 1 : ℤ) : ℝ) := by
  set y := σ.regs YR with hy
  have hkdef : Nat.clog 2 ⌈y⌉₊ = ceilExp y := rfl
  generalize hk : ceilExp y = k at hok ⊢
  rw [hk] at hkdef
  have hpk : ∀ j, j ≤ k → 2 ^ j ≤ 2 ^ k := fun j hj => Nat.pow_le_pow_right (by norm_num) hj
  have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : okR 1 := by simpa using hok.nat 1 (by omega)
  have h0 : okR 0 := by simpa using hok.nat 0 (by omega)
  by_cases hpos : y ≤ 0
  · have r := Runs.const (okR := okR) (okP := okP) (d := MR) (c := 1) (σ := σ) h1
    refine ⟨_, (Runs.ifleT (b := posCode) hpos r).mono (by unfold ceilCost; omega),
      (Fr.setReg σ MR 1).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
    have : ⌈y⌉ ≤ 0 := Int.ceil_le.2 (by simpa using hpos)
    simp [max_eq_right (by omega : ⌈y⌉ ≤ 1)]
  have hy0 : 0 < y := lt_of_not_ge hpos
  set q := ⌈y⌉₊ - 1 with hq
  have hc1 := Nat.ceil_pos.2 hy0
  have hk2 : ⌈y⌉₊ ≤ 2 ^ k := hkdef ▸ Nat.le_pow_clog (by norm_num) _
  have hqk : q < 2 ^ k := by omega
  have hyk : y ≤ 2 ^ k := by
    have := Nat.le_ceil y; have : (⌈y⌉₊ : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast hk2
    push_cast at this; linarith
  have hjk : ∀ j < k, (2 : ℝ) ^ j < y := fun j hj => by
    have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).1 (hkdef ▸ hj)
    have := (Nat.lt_ceil (a := y)).1 this; exact_mod_cast this
  -- phase 1
  have r1 := Runs.const (okR := okR) (okP := okP) (d := HALF) (c := 1 / 2) (σ := σ) hok.half
  set R : ℕ → ℝ := update σ.regs HALF (1 / 2)
  have r2 := Runs.const (okR := okR) (okP := okP) (d := HH) (c := 1)
    (σ := ⟨R, σ.ptrs, σ.mem⟩) h1
  have r3 := Runs.sub (okR := okR) (okP := okP) (d := DF) (i := YR) (j := HH)
    (σ := ⟨update R HH 1, σ.ptrs, σ.mem⟩) (by simpa [R] using hok.sub 1 h1k)
  let x : ℕ → St := fun j => ⟨update (update R HH (2 ^ j)) DF (y - 2 ^ j), σ.ptrs, σ.mem⟩
  have hx0 : (⟨update (update R HH 1) DF ((update R HH 1) YR - (update R HH 1) HH), σ.ptrs, σ.mem⟩ : St)
      = x 0 := by simp [x, R]; rfl
  have r4 := Runs.whileGt_family (okR := okR) (okP := okP) (r := DF) (body := expBody) k 4 x
    (fun j hj => ⟨by simp [x]; exact hjk j hj, by
      have ra := Runs.add (okR := okR) (okP := okP) (d := HH) (i := HH) (j := HH) (σ := x j)
        (by simp [x]; rw [← two_mul, ← pow_succ']
            exact_mod_cast hok.nat (2 ^ (j + 1)) (by have := hpk (j + 1) (by omega); omega))
      have rb := Runs.sub (okR := okR) (okP := okP) (d := DF) (i := YR) (j := HH)
        (σ := ⟨update (x j).regs HH ((x j).regs HH + (x j).regs HH), (x j).ptrs, (x j).mem⟩)
        (by
          simp [x, R]; rw [← two_mul, ← pow_succ']
          exact_mod_cast hok.sub (2 ^ (j + 1)) (hpk (j + 1) (by omega)))
      refine (Runs.seq ra rb).of_eq ?_ |>.mono (by omega)
      simp only [x]; congr 1; rw [upd_swap4 _ (by decide)]; congr 1
      · simp [R]; ring
      · simp [R]; ring⟩)
    (by simp [x]; exact hyk)
  -- phase 2
  have hxk : ∀ r, r ≠ HH → r ≠ DF → (x k).regs r = R r := fun r h1 h2 => by
    simp [x, update_of_ne h1, update_of_ne h2]
  set R1 := (x k).regs with hR1
  have r5 := Runs.const (okR := okR) (okP := okP) (d := LL) (c := 0) (σ := x k) h0
  have r6 := Runs.const (okR := okR) (okP := okP) (d := TT) (c := 0)
    (σ := ⟨update R1 LL 0, σ.ptrs, σ.mem⟩) h0
  have r7 := Runs.sub (okR := okR) (okP := okP) (d := DF) (i := HH) (j := ONE')
    (σ := ⟨update (update R1 LL 0) TT 0, σ.ptrs, σ.mem⟩) (by
      simp [R1, x, R, hone]
      have := hok.nat (2 ^ k - 1) (by omega); push_cast [Nat.cast_sub h1k] at this; exact this)
  let L : ℕ → ℝ := fun j => ((q / 2 ^ (k - j) * 2 ^ (k - j) : ℕ) : ℝ)
  let z : ℕ → St := fun j => ⟨update (update (update (update R1 HH (2 ^ (k - j))) LL (L j))
    DF (2 ^ (k - j) - 1)) TT 0, σ.ptrs, σ.mem⟩
  have hz0 : (⟨update (update (update R1 LL 0) TT 0) DF
      ((update (update R1 LL 0) TT 0) HH - (update (update R1 LL 0) TT 0) ONE'), σ.ptrs, σ.mem⟩ : St)
      = z 0 := by
    have hL0 : L 0 = 0 := by
      simp only [L, Nat.sub_zero]; rw [Nat.div_eq_of_lt hqk]; simp
    simp only [z, hL0]; congr 1; funext r; simp only [update_apply]
    split_ifs <;> simp_all [R1, x, R, hone]
  have hR1' : ∀ r, r ≠ HH → r ≠ DF → R1 r = R r := hxk
  have r8 := Runs.whileGt_family (okR := okR) (okP := okP) (r := DF) (body := bitBody) k 10 z
    (fun j hj => by
      obtain ⟨t, ht⟩ : ∃ t, k - j = t + 1 := ⟨k - j - 1, by omega⟩
      have ht' : k - (j + 1) = t := by omega
      have h2t : (2 : ℝ) ≤ 2 ^ (t + 1) := by
        have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ t + 1 by omega); simpa using this
      refine ⟨by simp [z, ht]; linarith, ?_⟩
      have eHH : (z j).regs HH = 2 ^ (t + 1) := by simp [z, ht]
      have eLL : (z j).regs LL = L j := by simp [z]
      have eHALF : (z j).regs HALF = 1 / 2 := by
        simp [z, hR1' HALF (by decide) (by decide), R]
      have eONE : (z j).regs ONE' = 1 := by
        simp [z, hR1' ONE' (by decide) (by decide), R, update_of_ne (show ONE' ≠ HALF by decide), hone]
      have eY : (z j).regs YR = y := by
        simp [z, hR1' YR (by decide) (by decide), R, update_of_ne (show YR ≠ HALF by decide)]; try rfl
      set Lj : ℕ := q / 2 ^ (t + 1) * 2 ^ (t + 1) with hLj
      have hLjr : L j = (Lj : ℝ) := by simp only [L, ht, Lj]
      have hbound : Lj + 2 ^ t ≤ 2 ^ k := by
        have := mult_le q (t + 1) k hqk (by omega)
        have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        rw [hLj]; omega
      have ra := Runs.mul (okR := okR) (okP := okP) (d := HH) (i := HH) (j := HALF) (σ := z j) (by
        rw [eHH, eHALF, show (2 : ℝ) ^ (t + 1) * (1 / 2) = ((2 ^ t : ℕ) : ℝ) by push_cast; ring]
        exact hok.nat _ (by omega))
      set sa : St := ⟨update (z j).regs HH ((z j).regs HH * (z j).regs HALF), (z j).ptrs, (z j).mem⟩
      have saHH : sa.regs HH = 2 ^ t := by simp [sa, eHH, eHALF]; ring
      have rb := Runs.add (okR := okR) (okP := okP) (d := TT) (i := LL) (j := HH) (σ := sa) (by
        rw [saHH, show sa.regs LL = L j by simp [sa, eLL], hLjr]
        exact_mod_cast hok.nat (Lj + 2 ^ t) (by omega))
      set sb : St := ⟨update sa.regs TT (sa.regs LL + sa.regs HH), sa.ptrs, sa.mem⟩
      have sbTT : sb.regs TT = (Lj : ℝ) + 2 ^ t := by simp [sb, sa, eLL, hLjr, eHH, eHALF]; ring
      have rc := Runs.sub (okR := okR) (okP := okP) (d := DF) (i := YR) (j := TT) (σ := sb) (by
        rw [sbTT, show sb.regs YR = y by simp [sb, sa, eY]]
        exact_mod_cast hok.sub (Lj + 2 ^ t) (by omega))
      set sc : St := ⟨update sb.regs DF (sb.regs YR - sb.regs TT), sb.ptrs, sb.mem⟩
      have scDF : sc.regs DF = y - ((Lj : ℝ) + 2 ^ t) := by
        simp [sc, sbTT]; simp [sb, sa, eY]
      set newL : ℝ := if Lj + 2 ^ t ≤ q then ((Lj + 2 ^ t : ℕ) : ℝ) else (Lj : ℝ) with hnewL
      have rd : Runs okR okP (ifle DF .skip (op (.mul LL TT ONE'))) sc
          ⟨update sc.regs LL newL, sc.ptrs, sc.mem⟩ 3 := by
        by_cases hc : Lj + 2 ^ t ≤ q
        · have hlt : ((Lj + 2 ^ t : ℕ) : ℝ) < y := (nat_lt_iff_le_pred hy0 _).2 hc
          push_cast at hlt
          have c1 : ¬ sc.regs DF ≤ 0 := by rw [scDF]; linarith
          have hm := Runs.mul (okR := okR) (okP := okP) (d := LL) (i := TT) (j := ONE') (σ := sc) (by
            rw [show sc.regs TT = (Lj : ℝ) + 2 ^ t by simp [sc, sbTT],
              show sc.regs ONE' = 1 by simp [sc, sb, sa, eONE], mul_one]
            exact_mod_cast hok.nat (Lj + 2 ^ t) (by omega))
          refine (Runs.ifleF (a := .skip) c1 hm).of_eq ?_ |>.mono (by omega)
          rw [hnewL, if_pos hc]; congr 2
          simp [sc, sb, sa, eLL, hLjr, eHH, eHALF, eONE]; ring
        · have hlt : ¬ ((Lj + 2 ^ t : ℕ) : ℝ) < y := fun h => hc ((nat_lt_iff_le_pred hy0 _).1 h)
          push_cast at hlt
          have c1 : sc.regs DF ≤ 0 := by rw [scDF]; linarith
          refine (Runs.ifleT (b := op (.mul LL TT ONE')) c1 Runs.skip).of_eq ?_ |>.mono (by omega)
          rw [hnewL, if_neg hc]
          have : sc.regs LL = (Lj : ℝ) := by simp [sc, sb, sa, eLL, hLjr]
          congr 1; rw [← this, update_eq_self]
      set sd : St := ⟨update sc.regs LL newL, sc.ptrs, sc.mem⟩
      have re := Runs.const (okR := okR) (okP := okP) (d := TT) (c := 0) (σ := sd) h0
      set se : St := ⟨update sd.regs TT 0, sd.ptrs, sd.mem⟩
      have rf := Runs.sub (okR := okR) (okP := okP) (d := DF) (i := HH) (j := ONE') (σ := se) (by
        rw [show se.regs HH = 2 ^ t by simp [se, sd, sc, sb, saHH],
          show se.regs ONE' = 1 by simp [se, sd, sc, sb, sa, eONE]]
        have := hok.nat (2 ^ t - 1) (by have := Nat.one_le_two_pow (n := t); omega)
        rw [Nat.cast_sub Nat.one_le_two_pow] at this; push_cast at this; exact this)
      have hLn : L (j + 1) = newL := by
        simp only [L, ht', hnewL]
        rw [← greedy_step q t]; split_ifs <;> simp [Lj]
      refine (Runs.seqs_cons ra (Runs.seqs_cons rb (Runs.seqs_cons rc (Runs.seqs_cons rd
        (Runs.seqs_cons re (Runs.seqs_cons rf Runs.seqs_nil)))))).of_eq ?_ |>.mono (by omega)
      simp only [z, ht', hLn]; congr 1; funext r; simp only [update_apply]
      split_ifs <;> simp_all [se, sd, sc, sb, sa]
      simp only [z, hR1, x, update_of_ne (show r ≠ TT by assumption),
        update_of_ne (show r ≠ DF by assumption), update_of_ne (show r ≠ LL by assumption),
        update_of_ne (show r ≠ HH by assumption)])
    (by simp [z])
  have zLL : (z k).regs LL = (q : ℝ) := by simp [z, L]
  have zONE : (z k).regs ONE' = 1 := by
    simp [z, hR1' ONE' (by decide) (by decide), R, update_of_ne (show ONE' ≠ HALF by decide), hone]
  have r9 := Runs.add (okR := okR) (okP := okP) (d := MR) (i := LL) (j := ONE') (σ := z k) (by
    rw [zLL, zONE]; exact_mod_cast hok.nat (q + 1) (by omega))
  have hall := Runs.ifleF (a := op (.const MR 1)) hpos (Runs.seqs_cons r1 (Runs.seqs_cons r2
    (Runs.seqs_cons (r3.of_eq hx0) (Runs.seqs_cons r4 (Runs.seqs_cons r5 (Runs.seqs_cons r6
    (Runs.seqs_cons (r7.of_eq hz0) (Runs.seqs_cons r8 (Runs.seqs_cons r9 Runs.seqs_nil)))))))))
  refine ⟨_, hall.mono (by unfold ceilCost; nlinarith), ⟨fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
    simp only [z, hR1, x, R, update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4,
      update_of_ne h5, update_of_ne h6]
  · simp only [update_self]
    rw [zLL, zONE]
    have hceil : (⌈y⌉₊ : ℤ) = ⌈y⌉ := by
      rw [← Int.ceil_toNat, Int.toNat_of_nonneg (Int.ceil_nonneg hy0.le)]
    have : 1 ≤ ⌈y⌉ := by rw [← hceil]; exact_mod_cast hc1
    rw [max_eq_left this, ← hceil]; push_cast [hq, Nat.cast_sub hc1]; ring

end SC
end DetPermanentApprox.RAM

end


