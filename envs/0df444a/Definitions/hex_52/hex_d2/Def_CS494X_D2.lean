-- Prove2me | Definitions.hex_52.hex_d2.Def_CS494X_D2
-- name    : CS494X_D2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:49:52.237058+00:00
-- url     : https://prove2.me/theorems/52d2e5ea-ee8c-5a29-93c6-49f640b7c9c1
-- title:
--   Catalytic sorting machine library, part D2
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_86.hex_52.Def_CS494X_D1

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def tV : ℕ → ℕ
  | 0 => 1
  | 1 | 2 | 7 | 8 | 9 | 26 => 2
  | 3 | 4 | 6 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => 3
  | 5 | 17 | 18 | 24 | 25 => 4
  | 19 | 20 | 21 | 22 | 23 => 5
  | _ => 0
def tG : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 7 | 8 => 7 | 9 => 7
  | 10 => 8 | 11 => 8 | 12 => 8 | 13 => 5 | 14 => 7 | 15 => 7 | 16 => 7 | 17 => 8 | 18 => 8
  | 19 => 0 | 20 => 0 | 21 => 9 | 22 => 7 | 23 => 7 | 24 => 10 | 25 => 11 | 26 => 7
  | _ => 0
def vF (p : Prm) (v b x : ℕ) : Bool :=
  match v with
  | 1 => b == 0 && decide (x < p.P)
  | 2 => decide (x < p.P)
  | 3 => decide (x < p.Q)
  | 4 => x == 0
  | 5 => decide (x < p.W)
  | _ => false
theorem validB_eq (p : Prm) (kd b x : ℕ) : p.validB kd b x = vF p (tV kd) b x := by
  rcases Nat.lt_or_ge kd 27 with h | h
  · interval_cases kd <;> rfl
  · obtain ⟨k, rfl⟩ : ∃ k, kd = k + 27 := ⟨kd - 27, by omega⟩
    rfl
theorem stg_big (k : ℕ) : stg (k + 27) = 0 := rfl
theorem rk_big (k : ℕ) : rk (k + 27) = 0 := rfl
theorem tV_big (k : ℕ) : tV (k + 27) = 0 := rfl
theorem tG_big (k : ℕ) : tG (k + 27) = 0 := rfl
def gP (p : Prm) (c t x a b : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match c with
  | 1 => if t = 1 then (1, 2, 1, 0) else (p.g, 2, 1, 0)
  | 2 => (2, 2, 1, 0)
  | 3 => (1, p.MW, 0, 1)
  | 4 => (p.Q, 2 * p.Q, 0, 1)
  | 5 => (p.Q - 1 - x, 2 * p.Q, 0, 0)
  | 6 => (p.Q, 2 * p.Q, 0, 0)
  | 7 => (2, 4, 2, 0)
  | 8 => (p.Q, 2, 1, 0)
  | 9 => (p.W - 1 - x, p.MW, 0, 0)
  | 10 => (p.W, 2, 1, 0)
  | 11 => (p.g + a, 2 * p.g, b, 0)
  | _ => (1, 2, 1, 0)
def flds (g : Gt) : ℕ × ℕ × ℕ × ℕ := (g.fanin, g.md, g.ex, g.pol.toNat)
theorem compGate_flds (p : Prm) (j t kd G a b x : ℕ) :
    flds (p.compGate j t kd G a b x) = gP p (tG kd) t x a b := by
  rcases Nat.lt_or_ge kd 27 with h | h
  · interval_cases kd <;> simp [Prm.compGate, flds, gP, tG, copyG, xorG, norG, orG, orSumG, andG,
      laneG, exactG] <;> split_ifs <;> rfl
  · obtain ⟨k, rfl⟩ : ∃ k, kd = k + 27 := ⟨kd - 27, by omega⟩
    rfl
theorem copyG_flds (j : ℕ) : flds (copyG j) = (1, 2, 1, 0) := rfl
theorem gate_flds (p : Prm) (ℓ i : ℕ) (h1 : 1 ≤ ℓ) :
    flds (p.gate ℓ i) =
      if ℓ ≤ 19 * 4 ^ p.K ∧ Prm.isComp ((ℓ - 1) % 19 + 1) (p.kOf i) = true ∧
          vF p (tV (p.kOf i)) (p.bOf i) (p.xOf i) = true then
        gP p (tG (p.kOf i)) ((ℓ - 1) % 19 + 1) (p.xOf i) (p.aOf i) (p.bOf i)
      else (1, 2, 1, 0) := by
  unfold Prm.gate
  rw [if_neg (by omega)]
  by_cases h2 : ℓ ≤ 19 * 4 ^ p.K
  · rw [if_pos h2]
    by_cases h3 : (Prm.isComp ((ℓ - 1) % 19 + 1) (p.kOf i) &&
        p.validB (p.kOf i) (p.bOf i) (p.xOf i)) = true
    · rw [if_pos h3]
      simp only [Bool.and_eq_true, validB_eq] at h3
      rw [if_pos ⟨h2, h3⟩, compGate_flds]
    · rw [if_neg h3]
      simp only [Bool.and_eq_true, validB_eq] at h3
      rw [if_neg (fun h => h3 h.2)]
      rfl
  · have e : (if ℓ ≤ 19 * 4 ^ p.K ∧ Prm.isComp ((ℓ - 1) % 19 + 1) (p.kOf i) = true ∧
          vF p (tV (p.kOf i)) (p.bOf i) (p.xOf i) = true then
        gP p (tG (p.kOf i)) ((ℓ - 1) % 19 + 1) (p.xOf i) (p.aOf i) (p.bOf i)
      else (1, 2, 1, 0)) = (1, 2, 1, 0) := if_neg (fun h => h2 h.1)
    rw [e, if_neg h2]
    split_ifs <;> rfl
theorem isVec_big (k : ℕ) : isVec (k + 27) = false := by
  simp only [isVec]
  have : ∀ m, k + 27 ≠ m → (k + 27 == m) = false := fun m h => by simp [h]
  rw [this 0 (by omega), this 1 (by omega), this 8 (by omega), this 9 (by omega),
    this 11 (by omega), this 12 (by omega), this 15 (by omega), this 16 (by omega),
    this 17 (by omega), this 18 (by omega), this 26 (by omega)]
  rfl
theorem vecMask_bit (kd : ℕ) : vecMask / 2 ^ kd % 2 = (isVec kd).toNat := by
  have e : vecMask = DX.bitsum 32 isVec := rfl
  have h := DX.bitsum_testBit 32 isVec kd
  rw [← e] at h
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  rcases Nat.lt_or_ge kd 32 with hk | hk
  · simp only [hk, decide_true, Bool.true_and] at h
    cases hv : isVec kd <;> rw [hv] at h <;> simp at h <;> simp <;> omega
  · simp only [show ¬ kd < 32 by omega, decide_false, Bool.false_and] at h
    obtain ⟨k, rfl⟩ : ∃ k, kd = k + 27 := ⟨kd - 27, by omega⟩
    rw [isVec_big]; simp at h; simp; omega
def lXs (p : Prm) : ℕ → ℕ
  | 1 => p.lx | 2 | 3 | 4 | 5 => p.lq | 6 => Nat.log 2 p.W + 1 | _ => 0
def lMs (p : Prm) : ℕ → ℕ
  | 0 => 2 | 1 => Nat.log 2 p.W + 1 | 2 | 3 | 4 | 5 => p.lq + 1 | 6 => Nat.log 2 p.W + 1
  | _ => p.c0 + 1
theorem Xs_eq (p : Prm) (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : p.Xs r = 2 ^ lXs p r := by
  interval_cases r <;> rfl
theorem Ms_eq (p : Prm) (r : ℕ) (h7 : r ≤ 7) : p.Ms r = 2 ^ lMs p r := by
  interval_cases r <;> simp [Prm.Ms, lMs, Prm.MW, Prm.Q, Prm.g, pow_succ] <;> ring
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def modLoop : Prog :=
  .loop 48 (seqs [opsP [.lt 47 44 45, .eqz 47 47],
    .ite 47 (opsP [.sub 44 44 45]) (opsP [.copy 44 44]),
    opsP [.shr 45 45, .dec 46, .nez 48 46]])
def ModW (j : Wd) : Prop := 44 ≤ j.val ∧ j.val ≤ 48
theorem modLoop_fw {x : List Bool} {W S : ℕ} (s : St) (r0 : ℕ) (hW : 1 ≤ W)
    (hr : s.w 44 < 19 * 2 ^ s.w 46) (hd : 1 ≤ s.w 46 → s.w 45 = 19 * 2 ^ (s.w 46 - 1))
    (hm : s.w 44 % 19 = r0 % 19) (h48 : s.w 48 = if s.w 46 = 0 then 0 else 1)
    (hb : 19 * 2 ^ s.w 46 ≤ 2 ^ W) :
    Fw x W S modLoop s (fun s' => Fr ModW s s' ∧ s'.w 44 = r0 % 19)
      ((s.w 46 + 1) * (6 * opCost W S + 2 * ctlCost)) := by
  let I : St → Prop := fun u => Fr ModW s u ∧ u.w 44 < 19 * 2 ^ u.w 46 ∧
    (1 ≤ u.w 46 → u.w 45 = 19 * 2 ^ (u.w 46 - 1)) ∧ u.w 44 % 19 = r0 % 19 ∧
    u.w 48 = (if u.w 46 = 0 then 0 else 1) ∧ u.w 46 ≤ s.w 46
  have hI0 : I s := ⟨Fr.refl _ _, hr, hd, hm, h48, le_rfl⟩
  refine fw_mono (fw_loop (k := 48) I (fun u => u.w 46) (6 * opCost W S + ctlCost) hI0 ?_) ?_
    (by nlinarith)
  · intro u ⟨hf, hr', hd', hm', h48', hle⟩ hodd
    have hc : 1 ≤ u.w 46 := by
      by_contra hc; rw [h48', if_pos (by omega)] at hodd; simp at hodd
    have hd2 := hd' hc
    have hpow : 2 ^ u.w 46 = 2 * 2 ^ (u.w 46 - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpw : 2 ^ u.w 46 ≤ 2 ^ s.w 46 := Nat.pow_le_pow_right (by norm_num) hle
    have hu44 : u.w 44 < 2 ^ W := by omega
    have hu45 : u.w 45 < 2 ^ W := by omega
    have hu46 : u.w 46 < 2 ^ W := by
      have := Nat.lt_two_pow_self (n := u.w 46)
      have : 2 ^ u.w 46 ≤ 2 ^ W := by omega
      omega
    have e : 6 * opCost W S + ctlCost = 2 * opCost W S + ((opCost W S + ctlCost) +
      3 * opCost W S) := by ring
    rw [e]
    refine fw_seq (fw_ops [.lt 47 44 45, .eqz 47 47] rfl (by simp) u) ?_
    rintro u1 rfl
    have v47 : (applyAll x W [.lt 47 44 45, .eqz 47 47] u).w 47 =
        if u.w 45 ≤ u.w 44 then 1 else 0 := by
      simp [applyAll_cons, Op.apply]
    have w1 : ∀ j : Wd, j ≠ 47 → (applyAll x W [.lt 47 44 45, .eqz 47 47] u).w j = u.w j := by
      intro j hj; simp [applyAll_cons, Op.apply, hj]
    set u1 := applyAll x W [.lt 47 44 45, .eqz 47 47] u with hu1
    have hu1d : u1.dirty = u.dirty ∧ u1.stk = u.stk := by
      simp [hu1, applyAll_cons, Op.apply]
    refine fw_seq (Q1 := fun u2 => u2 = u1.set 44 (if u.w 45 ≤ u.w 44 then u.w 44 - u.w 45
      else u.w 44)) (fw_ite (c := opCost W S) (fun h => ?_) (fun h => ?_)) ?_
    · have hge : u.w 45 ≤ u.w 44 := by
        rw [v47] at h; by_contra hc; rw [if_neg hc] at h; simp at h
      refine fw_mono (fw_ops [.sub 44 44 45] rfl (by simp) u1) ?_ (by simp)
      rintro u2 rfl
      simp only [applyAll_cons, applyAll_nil, Op.apply, if_pos hge]
      rw [w1 44 (by decide), w1 45 (by decide), sub_mod_eq hge hu44]
    · have hge : ¬ u.w 45 ≤ u.w 44 := by
        intro hc; rw [v47, if_pos hc] at h; simp at h
      refine fw_mono (fw_ops [.copy 44 44] rfl (by simp) u1) ?_ (by simp)
      rintro u2 rfl
      simp only [applyAll_cons, applyAll_nil, Op.apply, if_neg hge]
      rw [w1 44 (by decide)]
    rintro u2 rfl
    refine fw_mono (fw_ops [.shr 45 45, .dec 46, .nez 48 46] rfl (by simp) _) ?_ (by simp)
    rintro u3 rfl
    set r' := (if u.w 45 ≤ u.w 44 then u.w 44 - u.w 45 else u.w 44) with hr'
    have e46 : u1.w 46 = u.w 46 := w1 46 (by decide)
    have e45 : u1.w 45 = u.w 45 := w1 45 (by decide)
    have hdec : (u.w 46 + (2 ^ W - 1)) % 2 ^ W = u.w 46 - 1 := dec_mod hc hu46
    have W46 : (applyAll x W [.shr 45 45, .dec 46, .nez 48 46] (u1.set 44 r')).w 46 =
        u.w 46 - 1 := by simp [applyAll_cons, Op.apply, e46, hdec]
    have W45 : (applyAll x W [.shr 45 45, .dec 46, .nez 48 46] (u1.set 44 r')).w 45 =
        u.w 45 / 2 := by simp [applyAll_cons, Op.apply, e45]
    have W44 : (applyAll x W [.shr 45 45, .dec 46, .nez 48 46] (u1.set 44 r')).w 44 = r' := by
      simp [applyAll_cons, Op.apply]
    have W48 : (applyAll x W [.shr 45 45, .dec 46, .nez 48 46] (u1.set 44 r')).w 48 =
        if u.w 46 - 1 = 0 then 0 else 1 := by
      simp [applyAll_cons, Op.apply, e46, hdec]
    have hr'lt : r' < 19 * 2 ^ (u.w 46 - 1) := by
      rw [hr']; split_ifs with h1 <;> omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine hf.trans ⟨fun j hj => ?_, ?_, ?_⟩
      · have h1 : j ≠ 44 := fun e => hj (by subst e; unfold ModW; decide)
        have h2 : j ≠ 45 := fun e => hj (by subst e; unfold ModW; decide)
        have h3 : j ≠ 46 := fun e => hj (by subst e; unfold ModW; decide)
        have h4 : j ≠ 47 := fun e => hj (by subst e; unfold ModW; decide)
        have h5 : j ≠ 48 := fun e => hj (by subst e; unfold ModW; decide)
        simp [applyAll_cons, Op.apply, h1, h2, h3, h5, w1 j h4]
      · simp [applyAll_cons, Op.apply, hu1d.1]
      · simp [applyAll_cons, Op.apply, hu1d.2]
    · rw [W44, W46]; exact hr'lt
    · intro h1; rw [W45, W46, hd2]
      obtain ⟨k, hk⟩ : ∃ k, u.w 46 - 1 = k + 1 := ⟨u.w 46 - 1 - 1, by omega⟩
      rw [hk, show k + 1 - 1 = k by omega, pow_succ]
      omega
    · rw [W44, hr']; split_ifs with h1
      · rw [← hm']
        have : u.w 45 % 19 = 0 := by rw [hd2]; simp [Nat.mul_mod_right]
        omega
      · exact hm'
    · rw [W48, W46]
    · rw [W46]; omega
    · rw [W46]; omega
  · rintro u ⟨⟨hf, hr', _, hm', h48', _⟩, h0⟩
    refine ⟨hf, ?_⟩
    have hz : u.w 46 = 0 := by
      by_contra hc; rw [h48', if_neg hc] at h0; simp at h0
    rw [hz] at hr'
    simp at hr'
    rw [← hm', Nat.mod_eq_of_lt hr']
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
section
variable {x : List Bool} {W S : ℕ}
theorem cadd {a b c : ℕ} (h : a + b ≤ c) (y : ℕ) : a * y + b * y ≤ c * y := by
  rw [← add_mul]; exact Nat.mul_le_mul_right _ h
theorem fw_seq_le {p q : Prog} {st : St} {Q1 Q2 : St → Prop} {c1 c2 c : ℕ}
    (h1 : Fw x W S p st Q1 c1) (h2 : ∀ s, Q1 s → Fw x W S q s Q2 c2) (hc : c1 + c2 ≤ c) :
    Fw x W S (.seq p q) st Q2 c := fw_mono (fw_seq h1 h2) (fun _ h => h) hc
theorem fw_ite_le {k : Wd} {p q : Prog} {st : St} {Q : St → Prop} {c1 c2 c : ℕ}
    (hp : st.w k % 2 = 1 → Fw x W S p st Q c1) (hq : st.w k % 2 = 0 → Fw x W S q st Q c2)
    (h1 : c1 + ctlCost ≤ c) (h2 : c2 + ctlCost ≤ c) :
    Fw x W S (.ite k p q) st Q c :=
  fw_mono (fw_ite (c := max c1 c2) (fun h => fw_mono (hp h) (fun _ h => h) (le_max_left _ _))
    (fun h => fw_mono (hq h) (fun _ h => h) (le_max_right _ _))) (fun _ h => h)
    (by rcases le_total c1 c2 with h | h
        · rw [max_eq_right h]; exact h2
        · rw [max_eq_left h]; exact h1)
theorem ctl_le_op (W S : ℕ) : ctlCost ≤ opCost W S := by unfold ctlCost opCost; omega
theorem fw_ite_op {k : Wd} {p q : Prog} {st : St} {Q : St → Prop} {c1 c : ℕ}
    (hp : st.w k % 2 = 1 → Fw x W S p st Q c1) (hq : st.w k % 2 = 0 → Fw x W S q st Q c1)
    (h : c1 + opCost W S ≤ c) : Fw x W S (.ite k p q) st Q c :=
  fw_ite_le hp hq (le_trans (Nat.add_le_add_left (ctl_le_op W S) _) h)
    (le_trans (Nat.add_le_add_left (ctl_le_op W S) _) h)
def GoodL (D : Wd → Prop) (m : ℕ) (l : List Op) : Prop :=
  (∀ o ∈ l, OkOp D o) ∧ l.all (fun o => !isStk o) = true ∧ l ≠ [] ∧ l.length ≤ m
theorem ops_fw_le (D : Wd → Prop) (m : ℕ) (l : List Op) (hl : GoodL D m l) (st : St) :
    Fw x W S (opsP l) st (fun s => s = applyAll x W l st ∧ Fr D st s) (m * opCost W S) :=
  fw_mono (ops_fr D l hl.1 hl.2.1 hl.2.2.1 st) (fun _ h => h)
    (Nat.mul_le_mul_right _ hl.2.2.2)
theorem disp_ops_fw (c t : Wd) (hct : t ≠ c) (D : Wd → Prop) (hc : D c) (ht : D t) (m : ℕ)
    (ls : List (List Op)) (dl : List Op) (hg : ∀ l ∈ dl :: ls, GoodL D m l) (s : St)
    (hW : s.w c < 2 ^ W) :
    Fw x W S (disp c t (ls.map opsP) (opsP dl)) s
      (fun s' => Fr D s s' ∧ ∃ s1, Fr (fun j => j = c ∨ j = t) s s1 ∧
        s' = applyAll x W (ls.getD (s.w c) dl) s1)
      (m * opCost W S + ls.length * (2 * opCost W S + ctlCost)) := by
  have H := disp_fw (x := x) (S := S) c t hct (fun j => j = c ∨ j = t) (Or.inl rfl) (Or.inr rfl) s
    (fun s' => Fr D s s' ∧ ∃ s1, Fr (fun j => j = c ∨ j = t) s s1 ∧
        s' = applyAll x W (ls.getD (s.w c) dl) s1) (m * opCost W S) (opsP dl) (ls.map opsP)
    (s.w c) s (Fr.refl _ _) rfl hW ?_ ?_
  · simpa using H
  · intro k hk hv s' hs'
    simp only [List.length_map] at hk
    simp only [List.getElem_map]
    have hl := hg ls[k] (by simp)
    refine fw_mono (ops_fw_le D m _ hl s') ?_ le_rfl
    rintro s'' ⟨rfl, hf⟩
    refine ⟨(hs'.mono (fun j hj => by rcases hj with rfl | rfl <;> assumption)).trans hf,
      s', hs', ?_⟩
    rw [hv, List.getD_eq_getElem _ _ hk]
  · intro hk s' hs'
    simp only [List.length_map] at hk
    have hl := hg dl (by simp)
    refine fw_mono (ops_fw_le D m _ hl s') ?_ le_rfl
    rintro s'' ⟨rfl, hf⟩
    refine ⟨(hs'.mono (fun j hj => by rcases hj with rfl | rfl <;> assumption)).trans hf,
      s', hs', ?_⟩
    rw [List.getD_eq_default _ _ hk]
end
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def nA1 : Prog := seqs [decP, dshr 43 32 50, opsP [.zero 58, .inc 58, .band 43 43 58],
  dshl 54 54 8, opsP [.add 54 54 53], dshl 54 54 8, opsP [.add 54 54 52]]
theorem kk_of {n b : ℕ} {s s' : St} (h : Fr ScD s s') (j : Wd) (hj : j.val < 43) :
    s'.w j = s.w j := h.w j (by unfold ScD; omega)
theorem TS_sub_ScD (d : Wd) (hd : ScD d) : ∀ j, (j = d ∨ TS j) → ScD j := by
  intro j hj; rcases hj with rfl | h
  · exact hd
  · exact TS_ScD j h
theorem TM_sub_ScD (d : Wd) (hd : ScD d) : ∀ j, (j = d ∨ TM j) → ScD j := by
  intro j hj; rcases hj with rfl | h
  · exact hd
  · exact TM_ScD j h
theorem W16 (n b : ℕ) : 16 ≤ Wof n b := by unfold Wof Lof; omega
theorem nA1_fw {x : List Bool} {n b : ℕ} (s : St) (hI : InvC n b s) (hi : s.w 41 < (prmOf n b).sz)
    (h32 : s.w 32 < 2 ^ Wof n b) :
    Fw x (Wof n b) (Sof n) nA1 s (fun s' => Fr ScD s s' ∧
      s'.w 43 = (isVec ((prmOf n b).kOf (s.w 41))).toNat ∧ s'.w 49 = (prmOf n b).xOf (s.w 41) ∧
      s'.w 50 = (prmOf n b).kOf (s.w 41) ∧ s'.w 52 = (prmOf n b).bOf (s.w 41) ∧
      s'.w 53 = (prmOf n b).aOf (s.w 41) ∧ s'.w 54 = (prmOf n b).pidx (s.w 41))
      (200 * opCost (Wof n b) (Sof n)) := by
  obtain ⟨hok, hcap, hroom, hszc, hhpc, -⟩ := hI.bnds
  have hlen : s.dirty.length = capC n b := hI.dlen
  have hW16 := W16 n b
  set p := prmOf n b with hp
  set W := Wof n b with hW
  set S := Sof n with hS
  set i := s.w 41 with hi_def
  have hsz : p.sz = 2 ^ p.LS := Prm.sz_eq p hok.c0_le
  have hszW : p.sz < 2 ^ W := by omega
  have hc0 : p.c0 < W := by
    have := hok.eMax_le; unfold Prm.eMax at this; have : p.W = W := rfl; omega
  have hg : p.g = 2 ^ p.c0 := rfl
  have hk := Prm.kOf_lt p i
  have hpid := Prm.pidx_lt p i hi
  have hNPsz : p.NP ≤ p.sz := by
    unfold Prm.NP Prm.sz
    have := Prm.X_pos p
    calc p.NGr * p.g * p.g = p.NGr * (p.g * p.g) * 1 := by ring
      _ ≤ p.NGr * (p.g * p.g) * (32 * p.X) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hpidW : p.pidx i < 2 ^ W := by omega
  have hGga : (p.GOf i * p.g + p.aOf i) * p.g ≤ p.pidx i := by unfold Prm.pidx; omega
  have hGg : p.GOf i * p.g ≤ (p.GOf i * p.g + p.aOf i) * p.g := by
    have := Prm.g_pos p
    calc p.GOf i * p.g ≤ p.GOf i * p.g + p.aOf i := by omega
      _ = (p.GOf i * p.g + p.aOf i) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have e8 : ∀ s' : St, Fr ScD s s' → s'.w 8 = p.c0 := fun s' h => by
    rw [kk_of (n := n) (b := b) h 8 (by decide), hI.w8]; rfl
  have e20 : ∀ s' : St, Fr ScD s s' → s'.w 20 = baseOf n b := fun s' h => by
    rw [kk_of (n := n) (b := b) h 20 (by decide), hI.w20]
  have el : ∀ s' : St, Fr ScD s s' → s'.dirty.length = capC n b := fun s' h => by
    rw [h.2.1, hlen]
  refine fw_seq_le (c2 := 120 * opCost W S) (decP_fw s hI hi) ?_ (cadd (by norm_num) _)
  rintro s1 ⟨hf1, hda1, v49, v50, v52, v53, v54⟩
  rw [← hp, ← hi_def] at v49 v50 v52 v53 v54
  have F1 : Fr ScD s s1 := hf1.mono DecW_ScD
  refine fw_seq_le (c2 := 104 * opCost W S) (dshr_fr 43 32 50 (by unfold TS; decide)
    (by unfold TS; decide) s1 (by rw [kk_of (n := n) (b := b) F1 32 (by decide)]; exact h32)
    (by rw [e20 s1 F1, v50, el s1 F1]; omega) (by rw [el s1 F1]; exact hcap)) ?_ (cadd (by norm_num) _)
  rintro s2 ⟨hf2, v2, -⟩
  rw [kk_of (n := n) (b := b) F1 32 (by decide), hI.w32, v50] at v2
  have F2 : Fr ScD s s2 := F1.trans (hf2.mono (TS_sub_ScD 43 (by unfold ScD; decide)))
  have c2 : ∀ j : Wd, ¬ (j = 43 ∨ TS j) → s2.w j = s1.w j := hf2.1
  refine fw_seq_le (c2 := 101 * opCost W S) (ops_fw_le ScD 3 [.zero 58, .inc 58, .band 43 43 58]
    ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> simp [OkOp, ScD],
      rfl, by simp, le_rfl⟩ s2) ?_ (cadd (by norm_num) _)
  rintro s3 ⟨rfl, hf3⟩
  have v43 : (applyAll x W [.zero 58, .inc 58, .band 43 43 58] s2).w 43 =
      (isVec (p.kOf i)).toNat := by
    simp [applyAll_cons, Op.apply, v2]
    rw [Nat.one_mod_two_pow (by omega), Nat.and_one_is_mod, vecMask_bit]
  set s3 := applyAll x W [.zero 58, .inc 58, .band 43 43 58] s2 with hs3
  have c3 : ∀ j : Wd, j ≠ 43 → j ≠ 58 → s3.w j = s2.w j := fun j h1 h2 => by
    rw [hs3]; simp [applyAll_cons, Op.apply, h1, h2]
  have F3 : Fr ScD s s3 := F2.trans hf3
  have g54 : s3.w 54 = p.GOf i := by
    rw [c3 54 (by decide) (by decide), c2 54 (by unfold TS; decide), v54]
  refine fw_seq_le (c2 := 85 * opCost W S) (dshl_fr 54 54 8 (by unfold TS; decide)
    (by unfold TS; decide) s3 (by rw [e20 s3 F3, e8 s3 F3, el s3 F3]; omega)
    (by rw [el s3 F3]; exact hcap) (by rw [g54, e8 s3 F3, ← hg]; omega)) ?_ (cadd (by norm_num) _)
  rintro s4 ⟨hf4, v4, -⟩
  rw [g54, e8 s3 F3, ← hg] at v4
  have F4 : Fr ScD s s4 := F3.trans (hf4.mono (TS_sub_ScD 54 (by unfold ScD; decide)))
  have c4 : ∀ j : Wd, ¬ (j = 54 ∨ TS j) → s4.w j = s3.w j := hf4.1
  have g53 : s4.w 53 = p.aOf i := by
    rw [c4 53 (by unfold TS; decide), c3 53 (by decide) (by decide), c2 53 (by unfold TS; decide),
      v53]
  refine fw_seq_le (c2 := 84 * opCost W S) (ops_fw_le ScD 1 [.add 54 54 53]
    ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, ScD], rfl, by simp, le_rfl⟩ s4) ?_
    (cadd (by norm_num) _)
  rintro s5 ⟨rfl, hf5⟩
  have v5 : (applyAll x W [.add 54 54 53] s4).w 54 = p.GOf i * p.g + p.aOf i := by
    simp [applyAll_cons, Op.apply, v4, g53]
    exact Nat.mod_eq_of_lt (by
      have := Prm.g_pos p
      have : p.GOf i * p.g + p.aOf i ≤ (p.GOf i * p.g + p.aOf i) * p.g := Nat.le_mul_of_pos_right _ this
      omega)
  set s5 := applyAll x W [.add 54 54 53] s4 with hs5
  have c5 : ∀ j : Wd, j ≠ 54 → s5.w j = s4.w j := fun j h1 => by
    rw [hs5]; simp [applyAll_cons, Op.apply, h1]
  have F5 : Fr ScD s s5 := F4.trans hf5
  refine fw_seq_le (c2 := 68 * opCost W S) (dshl_fr 54 54 8 (by unfold TS; decide)
    (by unfold TS; decide) s5 (by rw [e20 s5 F5, e8 s5 F5, el s5 F5]; omega)
    (by rw [el s5 F5]; exact hcap) (by rw [v5, e8 s5 F5, ← hg]; omega)) ?_ (cadd (by norm_num) _)
  rintro s6 ⟨hf6, v6, -⟩
  rw [v5, e8 s5 F5, ← hg] at v6
  have F6 : Fr ScD s s6 := F5.trans (hf6.mono (TS_sub_ScD 54 (by unfold ScD; decide)))
  have c6 : ∀ j : Wd, ¬ (j = 54 ∨ TS j) → s6.w j = s5.w j := hf6.1
  have g52 : s6.w 52 = p.bOf i := by
    rw [c6 52 (by unfold TS; decide), c5 52 (by decide), c4 52 (by unfold TS; decide),
      c3 52 (by decide) (by decide), c2 52 (by unfold TS; decide), v52]
  refine fw_mono (ops_fw_le ScD 1 [.add 54 54 52]
    ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, ScD], rfl, by simp, le_rfl⟩ s6) ?_
    (Nat.mul_le_mul_right _ (by norm_num))
  rintro s7 ⟨rfl, hf7⟩
  have q : ∀ j : Wd, j ≠ 54 → (applyAll x W [.add 54 54 52] s6).w j = s6.w j := fun j h1 => by
    simp [applyAll_cons, Op.apply, h1]
  have r6 : ∀ j : Wd, j ≠ 54 → ¬ TS j → j ≠ 43 → j ≠ 58 → (applyAll x W [.add 54 54 52] s6).w j =
      s2.w j := fun j h1 h2 h3 h4 => by
    rw [q j h1, c6 j (fun h => h.elim h1 h2), c5 j h1, c4 j (fun h => h.elim h1 h2), c3 j h3 h4]
  refine ⟨F6.trans hf7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q 43 (by decide), c6 43 (by unfold TS; decide), c5 43 (by decide),
      c4 43 (by unfold TS; decide), v43]
  · rw [r6 49 (by decide) (by unfold TS; decide) (by decide) (by decide),
      c2 49 (by unfold TS; decide), v49]
  · rw [r6 50 (by decide) (by unfold TS; decide) (by decide) (by decide),
      c2 50 (by unfold TS; decide), v50]
  · rw [r6 52 (by decide) (by unfold TS; decide) (by decide) (by decide),
      c2 52 (by unfold TS; decide), v52]
  · rw [r6 53 (by decide) (by unfold TS; decide) (by decide) (by decide),
      c2 53 (by unfold TS; decide), v53]
  · simp [applyAll_cons, Op.apply, v6, g52]
    exact Nat.mod_eq_of_lt (by unfold Prm.pidx at hpidW; exact hpidW)
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
theorem HPL_parts (p : Prm) : 4 * p.sz ≤ p.HPL ∧
    p.NP * (p.X * p.MW + 8 * (p.Q * p.Q) + p.MW * p.MW + 2 * p.g) ≤ p.HPL := by
  unfold Prm.HPL; omega
theorem NP_pos (p : Prm) : 1 ≤ p.NP := by
  unfold Prm.NP
  have := Prm.NGr_pos p; have := Prm.g_pos p
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
theorem small_HPL (p : Prm) : p.X * p.MW + 8 * (p.Q * p.Q) + p.MW * p.MW + 2 * p.g ≤ p.HPL := by
  have h := (HPL_parts p).2
  have := NP_pos p
  calc _ = 1 * (p.X * p.MW + 8 * (p.Q * p.Q) + p.MW * p.MW + 2 * p.g) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ this
    _ ≤ _ := h
theorem HPL_HP (p : Prm) : (p.depth + 1) * p.HPL = p.HP := rfl
theorem sz_pos (p : Prm) (hc : p.c0 ≤ p.lN) : 1 ≤ p.sz := by
  rw [Prm.sz_eq p hc]; exact Nat.one_le_two_pow
theorem depth_HP (p : Prm) (hc : p.c0 ≤ p.lN) : 4 * (p.depth + 1) ≤ p.HP := by
  rw [← HPL_HP]
  have h := (HPL_parts p).1
  have := sz_pos p hc
  calc 4 * (p.depth + 1) = (p.depth + 1) * 4 := by ring
    _ ≤ (p.depth + 1) * p.HPL := Nat.mul_le_mul_left _ (by omega)
theorem HPL_le_HP (p : Prm) : p.HPL ≤ p.HP := by
  rw [← HPL_HP]; exact Nat.le_mul_of_pos_left _ (by omega)
def nA2 : Prog := seqs [opsP [.nez 51 40, .lt 58 30 40, .eqz 58 58, .band 51 51 58],
  .ite 51 (opsP [.copy 44 40, .dec 44]) (opsP [.zero 44]),
  opsP [.copy 45 30, .copy 46 31, .inc 46, .nez 48 46],
  modLoop, opsP [.inc 44]]
def NW2 (j : Wd) : Prop := (44 ≤ j.val ∧ j.val ≤ 48) ∨ j = 51 ∨ j = 58
theorem NW2_ScD : ∀ j, NW2 j → ScD j := by unfold NW2 ScD; decide
theorem NW2_lt : ∀ j : Wd, j.val < 43 → ¬ NW2 j := by unfold NW2; decide
theorem nA2_fw {x : List Bool} {n b : ℕ} (s : St) (hI : InvC n b s)
    (hl : s.w 40 ≤ (prmOf n b).depth) :
    Fw x (Wof n b) (Sof n) nA2 s (fun s' => Fr NW2 s s' ∧
      s'.w 51 = (if 1 ≤ s.w 40 ∧ s.w 40 ≤ 19 * 4 ^ Kof n then 1 else 0) ∧
      s'.w 44 = (if 1 ≤ s.w 40 ∧ s.w 40 ≤ 19 * 4 ^ Kof n then s.w 40 - 1 else 0) % 19 + 1)
      ((16 * Kof n + 30) * opCost (Wof n b) (Sof n)) := by
  obtain ⟨hok, hcap, hroom, hszc, hhpc, -⟩ := hI.bnds
  have hdep := depth_HP (prmOf n b) hok.c0_le
  have hdd : (prmOf n b).depth = 19 * 4 ^ Kof n + 1 := rfl
  have h30 : s.w 30 = 19 * 4 ^ Kof n := hI.w30
  have h31 : s.w 31 = 2 * Kof n := hI.w31
  have hW16 : 16 ≤ Wof n b := W16 n b
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, s.w 40 = ℓ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, Kof n = K := ⟨_, rfl⟩
  rw [hℓ, hK]
  rw [hℓ] at hl
  rw [hK] at hdd h30 h31
  set W := Wof n b with hW
  set S := Sof n with hS
  have hb2 : 19 * 2 ^ (2 * K + 1) ≤ 2 ^ W := by
    rw [pow_succ, pow_mul]; norm_num; omega
  have hℓW : ℓ < 2 ^ W := by omega
  have h2K : 2 * K + 1 < 2 ^ W := by
    have := Nat.lt_two_pow_self (n := 2 * K + 1)
    have : 2 ^ (2 * K + 1) ≤ 19 * 2 ^ (2 * K + 1) := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  refine fw_seq_le (c2 := (16 * K + 26) * opCost W S) (ops_fw_le NW2 4
    [.nez 51 40, .lt 58 30 40, .eqz 58 58, .band 51 51 58]
    ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;> simp [OkOp, NW2],
      rfl, by simp, le_rfl⟩ s) ?_ (cadd (by omega) _)
  rintro s1 ⟨rfl, hf1⟩
  have v51 : (applyAll x W [.nez 51 40, .lt 58 30 40, .eqz 58 58, .band 51 51 58] s).w 51 =
      if 1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ K then 1 else 0 := by
    simp [applyAll_cons, Op.apply, h30, hℓ]
    by_cases h1 : ℓ = 0 <;> by_cases h2 : ℓ ≤ 19 * 4 ^ K <;> simp [h1, h2] <;> omega
  set s1 := applyAll x W [.nez 51 40, .lt 58 30 40, .eqz 58 58, .band 51 51 58] s with hs1
  have e40 : s1.w 40 = ℓ := by rw [hs1]; simp [applyAll_cons, Op.apply, hℓ]
  refine fw_seq_le (c2 := (16 * K + 23) * opCost W S)
    (Q1 := fun s2 => Fr NW2 s s2 ∧ s2.w 51 = (if 1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ K then 1 else 0) ∧
      s2.w 44 = if 1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ K then ℓ - 1 else 0)
    (fw_ite_op (c1 := 2 * opCost W S) (fun h => ?_) (fun h => ?_) le_rfl) ?_
    (by have := cadd (show 3 + (16 * K + 23) ≤ 16 * K + 26 by omega) (opCost W S)
        have e : 3 * opCost W S = 2 * opCost W S + opCost W S := by ring
        omega)
  · have hin : 1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ K := by
      rw [v51] at h; by_contra hc; rw [if_neg hc] at h; simp at h
    refine fw_mono (ops_fw_le NW2 2 [.copy 44 40, .dec 44]
      ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl <;> simp [OkOp, NW2],
        rfl, by simp, le_rfl⟩ s1) ?_ le_rfl
    rintro s2 ⟨rfl, hf2⟩
    refine ⟨hf1.trans hf2, ?_, ?_⟩
    · simp [applyAll_cons, Op.apply]; exact v51
    · rw [if_pos hin]
      simp [applyAll_cons, Op.apply, e40]
      exact dec_mod hin.1 hℓW
  · have hin : ¬ (1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ K) := by
      intro hc; rw [v51, if_pos hc] at h; simp at h
    refine fw_mono (ops_fw_le NW2 2 [.zero 44]
      ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, NW2], rfl, by simp, by simp⟩ s1) ?_ le_rfl
    rintro s2 ⟨rfl, hf2⟩
    refine ⟨hf1.trans hf2, ?_, ?_⟩
    · simp [applyAll_cons, Op.apply]; exact v51
    · rw [if_neg hin]; simp [applyAll_cons, Op.apply]
  rintro s2 ⟨hf2, v2_51, v2_44⟩
  obtain ⟨r, hr⟩ : ∃ r, (if 1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ K then ℓ - 1 else 0) = r := ⟨_, rfl⟩
  have hp4 : 0 < 4 ^ K := pow_pos (by norm_num) K
  have hrlt : r < 19 * 4 ^ K := by rw [← hr]; split_ifs with h <;> omega
  rw [hr] at v2_44
  rw [hr]
  have k2 : ∀ j : Wd, j.val < 43 → s2.w j = s.w j := fun j hj => hf2.w j (NW2_lt j hj)
  refine fw_seq_le (c2 := (16 * K + 19) * opCost W S) (ops_fw_le NW2 4
    [.copy 45 30, .copy 46 31, .inc 46, .nez 48 46]
    ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;> simp [OkOp, NW2],
      rfl, by simp, le_rfl⟩ s2) ?_ (cadd (by omega) _)
  rintro s3 ⟨rfl, hf3⟩
  have e30 : s2.w 30 = 19 * 4 ^ K := by rw [k2 30 (by decide), h30]
  have e31 : s2.w 31 = 2 * K := by rw [k2 31 (by decide), h31]
  have g46 : (applyAll x W [.copy 45 30, .copy 46 31, .inc 46, .nez 48 46] s2).w 46 = 2 * K + 1 := by
    simp [applyAll_cons, Op.apply, e31]; exact Nat.mod_eq_of_lt h2K
  have g45 : (applyAll x W [.copy 45 30, .copy 46 31, .inc 46, .nez 48 46] s2).w 45 =
      19 * 4 ^ K := by simp [applyAll_cons, Op.apply, e30]
  have g48 : (applyAll x W [.copy 45 30, .copy 46 31, .inc 46, .nez 48 46] s2).w 48 = 1 := by
    simp [applyAll_cons, Op.apply, e31]; rw [Nat.mod_eq_of_lt h2K]; simp
  have g44 : (applyAll x W [.copy 45 30, .copy 46 31, .inc 46, .nez 48 46] s2).w 44 = r := by
    simp [applyAll_cons, Op.apply, v2_44]
  have g51 : (applyAll x W [.copy 45 30, .copy 46 31, .inc 46, .nez 48 46] s2).w 51 =
      if 1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ K then 1 else 0 := by simp [applyAll_cons, Op.apply, v2_51]
  set s3 := applyAll x W [.copy 45 30, .copy 46 31, .inc 46, .nez 48 46] s2 with hs3
  have h4K : 4 ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
  have hL := modLoop_fw (x := x) (W := W) (S := S) s3 r (by omega)
    (by rw [g44, g46, pow_succ, ← h4K]; omega)
    (by intro _; rw [g45, g46, show 2 * K + 1 - 1 = 2 * K by omega, h4K])
    (by rw [g44]) (by rw [g48, g46]; simp) (by rw [g46]; exact hb2)
  rw [g46] at hL
  have hc8 : (2 * K + 1 + 1) * (6 * opCost W S + 2 * ctlCost) ≤ (16 * K + 16) * opCost W S := by
    have h1 := ctl_le_op W S
    have : (2 * K + 1 + 1) * (6 * opCost W S + 2 * ctlCost) ≤ (2 * K + 2) * (8 * opCost W S) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : (2 * K + 2) * (8 * opCost W S) = (16 * K + 16) * opCost W S := by ring
    omega
  refine fw_seq_le (c2 := 3 * opCost W S) (fw_mono hL (fun _ h => h) hc8) ?_ (cadd (by omega) _)
  rintro s4 ⟨hf4, v4⟩
  refine fw_mono (ops_fw_le NW2 1 [.inc 44]
    ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, NW2], rfl, by simp, le_rfl⟩ s4) ?_
    (Nat.mul_le_mul_right _ (by norm_num))
  rintro s5 ⟨rfl, hf5⟩
  have hF : Fr NW2 s s4 := (hf2.trans hf3).trans (hf4.mono (fun j hj => by
    unfold NW2; unfold ModW at hj; omega))
  refine ⟨hF.trans hf5, ?_, ?_⟩
  · have : s4.w 51 = s3.w 51 := hf4.w 51 (by unfold ModW; decide)
    simp [applyAll_cons, Op.apply, this, g51]
  · simp [applyAll_cons, Op.apply, v4]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt r (show 19 > 0 by norm_num); omega)
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def tblE (k : ℕ) : List Op := ldcL 45 (stg k) ++ ldcL 46 (tV k) ++ ldcL 47 (tG k) ++ ldcL 48 (rk k)
def tblL : List (List Op) := (List.range 27).map tblE
def tblD : List Op := [.zero 45, .zero 46, .zero 47, .zero 48]
def vL : List (List Op) := [[.zero 46], [.lt 46 49 34, .eqz 57 52, .band 46 46 57], [.lt 46 49 34],
  [.lt 46 49 12], [.eqz 46 49], [.lt 46 49 5]]
def compL : List Op := [.bxor 45 45 44, .eqz 45 45] ++ ldcL 56 19 ++
  [.bxor 56 56 44, .eqz 56 56, .eqz 57 50, .band 56 56 57, .bor 57 45 56, .band 51 51 57,
    .band 51 51 46]
def nB : Prog := seqs [opsP [.copy 58 50], disp 58 55 (tblL.map opsP) (opsP tblD),
  disp 46 55 (vL.map opsP) (opsP [.zero 46]), opsP [.bxor 45 45 44, .eqz 45 45], opsP (ldcL 56 19),
  opsP [.bxor 56 56 44, .eqz 56 56, .eqz 57 50, .band 56 56 57, .bor 57 45 56, .band 51 51 57,
    .band 51 51 46],
  .ite 51 (opsP [.copy 48 48]) (opsP [.zero 48])]
def NB (j : Wd) : Prop := (45 ≤ j.val ∧ j.val ≤ 48) ∨ j = 51 ∨ (55 ≤ j.val ∧ j.val ≤ 58)
theorem NB_ScD : ∀ j, NB j → ScD j := by unfold NB ScD; decide
theorem NB_lt : ∀ j : Wd, j.val < 43 → ¬ NB j := by unfold NB; decide
theorem tbl_small : ∀ k < 27, stg k + tV k + tG k + rk k + 4 ≤ 50 := by decide
theorem tbl_good : ∀ l ∈ tblD :: tblL, GoodL NB 50 l := by
  intro l hl
  simp only [tblL, List.mem_cons, List.mem_map, List.mem_range] at hl
  rcases hl with rfl | ⟨k, hk, rfl⟩
  · refine ⟨?_, rfl, by simp [tblD], by simp [tblD]⟩
    intro o ho; simp [tblD] at ho; rcases ho with rfl | rfl | rfl | rfl <;> simp [OkOp, NB]
  · refine ⟨?_, ?_, by simp [tblE, ldcL], ?_⟩
    · intro o ho
      simp only [tblE, List.mem_append] at ho
      rcases ho with ((h | h) | h) | h
      · exact ldcL_ok NB 45 (by unfold NB; decide) _ o h
      · exact ldcL_ok NB 46 (by unfold NB; decide) _ o h
      · exact ldcL_ok NB 47 (by unfold NB; decide) _ o h
      · exact ldcL_ok NB 48 (by unfold NB; decide) _ o h
    · simp [tblE, ldcL, isStk]
    · simp only [tblE, List.length_append, ldcL_length]
      have := tbl_small k hk; omega
theorem tbl_vals {x : List Bool} {W : ℕ} (hW : 6 ≤ W) (v : ℕ) (s : St) :
    (applyAll x W (tblL.getD v tblD) s).w 45 = stg v ∧
    (applyAll x W (tblL.getD v tblD) s).w 46 = tV v ∧
    (applyAll x W (tblL.getD v tblD) s).w 47 = tG v ∧
    (applyAll x W (tblL.getD v tblD) s).w 48 = rk v ∧
    ∀ j : Wd, ¬ (45 ≤ j.val ∧ j.val ≤ 48) → (applyAll x W (tblL.getD v tblD) s).w j = s.w j := by
  have h32 : (64 : ℕ) ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  by_cases hv : v < 27
  · have hl : tblL.getD v tblD = tblE v := by
      rw [List.getD_eq_getElem _ _ (by simp [tblL]; exact hv)]; simp [tblL]
    rw [hl]
    have hs := tbl_small v hv
    simp only [tblE, applyAll_app]
    rw [applyAll_ldc _ _ _ (by omega), applyAll_ldc _ _ _ (by omega), applyAll_ldc _ _ _ (by omega),
      applyAll_ldc _ _ _ (by omega)]
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro j hj
    have h1 : j ≠ 45 := fun e => hj (by subst e; decide)
    have h2 : j ≠ 46 := fun e => hj (by subst e; decide)
    have h3 : j ≠ 47 := fun e => hj (by subst e; decide)
    have h4 : j ≠ 48 := fun e => hj (by subst e; decide)
    simp [h1, h2, h3, h4]
  · rw [List.getD_eq_default _ _ (by simp [tblL]; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 27 := ⟨v - 27, by omega⟩
    rw [stg_big, tV_big, tG_big, rk_big]
    refine ⟨by simp [tblD, applyAll_cons, Op.apply], by simp [tblD, applyAll_cons, Op.apply],
      by simp [tblD, applyAll_cons, Op.apply], by simp [tblD, applyAll_cons, Op.apply], ?_⟩
    intro j hj
    have h1 : j ≠ 45 := fun e => hj (by subst e; decide)
    have h2 : j ≠ 46 := fun e => hj (by subst e; decide)
    have h3 : j ≠ 47 := fun e => hj (by subst e; decide)
    have h4 : j ≠ 48 := fun e => hj (by subst e; decide)
    simp [tblD, applyAll_cons, Op.apply, h1, h2, h3, h4]
theorem tV_le (k : ℕ) : tV k ≤ 5 := by
  rcases Nat.lt_or_ge k 27 with h | h
  · interval_cases k <;> decide
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 27 := ⟨k - 27, by omega⟩
    rw [tV_big]; omega
theorem v_good : ∀ l ∈ [.zero 46] :: vL, GoodL NB 3 l := by
  intro l hl
  simp only [vL, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, rfl, by simp, by simp⟩ <;> intro o ho <;> simp at ho <;>
    (try rcases ho with rfl | rfl | rfl) <;> (try subst ho) <;> simp [OkOp, NB]
theorem flagcalc (R A B C V : Prop) [Decidable R] [Decidable A] [Decidable B] [Decidable C]
    [Decidable V] : ((if R then 1 else 0) &&& ((if A then 1 else 0) |||
      ((if B then 1 else 0) &&& (if C then 1 else 0)))) &&& (if V then 1 else 0) =
      if R ∧ (A ∨ B ∧ C) ∧ V then (1 : ℕ) else 0 := by
  by_cases hR : R <;> by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;>
    by_cases hV : V <;> simp [hR, hA, hB, hC, hV]
theorem nB_fw {x : List Bool} {n b : ℕ} (s : St) (hI : InvC n b s) (kd xx bb t : ℕ)
    (R : Prop) [Decidable R] (h50 : s.w 50 = kd) (hkd : kd < 32) (h49 : s.w 49 = xx)
    (h52 : s.w 52 = bb) (h44 : s.w 44 = t) (h51 : s.w 51 = if R then 1 else 0) :
    Fw x (Wof n b) (Sof n) nB s (fun s' => Fr NB s s' ∧
      s'.w 51 = (if R ∧ Prm.isComp t kd = true ∧ vF (prmOf n b) (tV kd) bb xx = true then 1 else 0) ∧
      s'.w 48 = (if R ∧ Prm.isComp t kd = true ∧ vF (prmOf n b) (tV kd) bb xx = true then rk kd
        else 0) ∧ s'.w 47 = tG kd)
      (200 * opCost (Wof n b) (Sof n)) := by
  have hW16 : 16 ≤ Wof n b := W16 n b
  have h34 : s.w 34 = (prmOf n b).P := hI.w34
  have h12 : s.w 12 = (prmOf n b).Q := hI.w12
  have h5 : s.w 5 = (prmOf n b).W := hI.w5
  set W := Wof n b with hW
  set S := Sof n with hS
  have h32 : (32 : ℕ) ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 5 ≤ W by omega))
  refine fw_seq_le (c2 := 199 * opCost W S) (ops_fw_le NB 1 [.copy 58 50]
    ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, NB], rfl, by simp, le_rfl⟩ s) ?_
    (cadd (by norm_num) _)
  rintro s1 ⟨rfl, hf1⟩
  have e58 : (applyAll x W [.copy 58 50] s).w 58 = kd := by simp [applyAll_cons, Op.apply, h50]
  set s1 := applyAll x W [.copy 58 50] s with hs1
  have hD := disp_ops_fw (x := x) (W := W) (S := S) 58 55 (by decide) NB (by unfold NB; decide)
    (by unfold NB; decide) 50 tblL tblD tbl_good s1 (by rw [e58]; omega)
  have hlen : tblL.length = 27 := by simp [tblL]
  rw [hlen] at hD
  refine fw_seq_le (c2 := 60 * opCost W S) hD ?_ (by
    have e : 50 * opCost W S + 27 * (2 * opCost W S + ctlCost) + 60 * opCost W S ≤
        199 * opCost W S := by have := ctl_le_op W S; omega
    exact e)
  rintro s2 ⟨hf2, s1', hf1', rfl⟩
  rw [e58] at hf2 ⊢
  obtain ⟨t45, t46, t47, t48, tfr⟩ := tbl_vals (x := x) (show 6 ≤ W by omega) kd s1'
  have u2 : ∀ j : Wd, ¬ (45 ≤ j.val ∧ j.val ≤ 48) → j ≠ 58 → j ≠ 55 →
      (applyAll x W (tblL.getD kd tblD) s1').w j = s.w j := fun j hj h1 h2 => by
    rw [tfr j hj, hf1'.w j (fun h => h.elim h1 h2)]
    rw [hs1]; simp [applyAll_cons, Op.apply, h1]
  set s2 := applyAll x W (tblL.getD kd tblD) s1' with hs2
  have F2 : Fr NB s s2 := hf1.trans hf2
  have hD2 := disp_ops_fw (x := x) (W := W) (S := S) 46 55 (by decide) NB (by unfold NB; decide)
    (by unfold NB; decide) 3 vL [.zero 46] v_good s2 (by rw [t46]; have := tV_le kd; omega)
  have hlen2 : vL.length = 6 := rfl
  rw [hlen2, t46] at hD2
  refine fw_seq_le (c2 := 39 * opCost W S) hD2 ?_ (by
    have e : 3 * opCost W S + 6 * (2 * opCost W S + ctlCost) + 39 * opCost W S ≤
        60 * opCost W S := by have := ctl_le_op W S; omega
    exact e)
  rintro s3 ⟨hf3, s2', hf2', rfl⟩
  have w2 : ∀ j : Wd, j ≠ 46 → j ≠ 55 → s2'.w j = s2.w j := fun j h1 h2 =>
    hf2'.w j (fun h => h.elim h1 h2)
  have g49 : s2'.w 49 = xx := by
    rw [w2 49 (by decide) (by decide), u2 49 (by decide) (by decide) (by decide), h49]
  have g52 : s2'.w 52 = bb := by
    rw [w2 52 (by decide) (by decide), u2 52 (by decide) (by decide) (by decide), h52]
  have g34 : s2'.w 34 = (prmOf n b).P := by
    rw [w2 34 (by decide) (by decide), u2 34 (by decide) (by decide) (by decide), h34]
  have g12 : s2'.w 12 = (prmOf n b).Q := by
    rw [w2 12 (by decide) (by decide), u2 12 (by decide) (by decide) (by decide), h12]
  have g5 : s2'.w 5 = (prmOf n b).W := by
    rw [w2 5 (by decide) (by decide), u2 5 (by decide) (by decide) (by decide), h5]
  have v46 : (applyAll x W (vL.getD (tV kd) [.zero 46]) s2').w 46 =
      if vF (prmOf n b) (tV kd) bb xx = true then 1 else 0 := by
    have hv := tV_le kd
    generalize tV kd = v at hv ⊢
    interval_cases v <;> simp [vL, vF, applyAll_cons, Op.apply, g49, g52, g34, g12, g5]
    by_cases h1 : xx < (prmOf n b).P <;> by_cases h2 : bb = 0 <;> simp [h1, h2]
  have w3 : ∀ j : Wd, j ≠ 46 → j ≠ 55 → j ≠ 57 →
      (applyAll x W (vL.getD (tV kd) [.zero 46]) s2').w j = s2.w j := by
    intro j h1 h2 h3
    rw [← w2 j h1 h2]
    have hv := tV_le kd
    generalize tV kd = v at hv ⊢
    interval_cases v <;> simp [vL, applyAll_cons, Op.apply, h1, h3]
  set s3 := applyAll x W (vL.getD (tV kd) [.zero 46]) s2' with hs3
  have F3 : Fr NB s s3 := F2.trans hf3
  have q : ∀ j : Wd, ¬ (45 ≤ j.val ∧ j.val ≤ 48) → j ≠ 46 → j ≠ 55 → j ≠ 57 → j ≠ 58 →
      s3.w j = s.w j := fun j h0 h1 h2 h3 h4 => by
    rw [w3 j h1 h2 h3, u2 j h0 h4 h2]
  have g44 : s3.w 44 = t := by
    rw [q 44 (by decide) (by decide) (by decide) (by decide) (by decide), h44]
  have g50 : s3.w 50 = kd := by
    rw [q 50 (by decide) (by decide) (by decide) (by decide) (by decide), h50]
  have g51 : s3.w 51 = if R then 1 else 0 := by
    rw [q 51 (by decide) (by decide) (by decide) (by decide) (by decide), h51]
  have g45 : s3.w 45 = stg kd := by rw [w3 45 (by decide) (by decide) (by decide), t45]
  have g48 : s3.w 48 = rk kd := by rw [w3 48 (by decide) (by decide) (by decide), t48]
  have g47 : s3.w 47 = tG kd := by rw [w3 47 (by decide) (by decide) (by decide), t47]
  refine fw_seq_le (c2 := 35 * opCost W S) (ops_fw_le NB 2 [.bxor 45 45 44, .eqz 45 45]
    ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl <;> simp [OkOp, NB], rfl, by simp,
      le_rfl⟩ s3) ?_ (cadd (by norm_num) _)
  rintro s4 ⟨rfl, hf4⟩
  have a45 : (applyAll x W [.bxor 45 45 44, .eqz 45 45] s3).w 45 =
      if stg kd = t then 1 else 0 := by
    simp [applyAll_cons, Op.apply, g45, g44, Nat.xor_eq_zero_iff]
  have b4 : ∀ j : Wd, j ≠ 45 → (applyAll x W [.bxor 45 45 44, .eqz 45 45] s3).w j = s3.w j :=
    fun j h1 => by simp [applyAll_cons, Op.apply, h1]
  set s4 := applyAll x W [.bxor 45 45 44, .eqz 45 45] s3 with hs4
  refine fw_seq_le (c2 := 9 * opCost W S) (ops_fw_le NB 20 (ldcL 56 19)
    ⟨ldcL_ok NB 56 (by unfold NB; decide) 19, ldcL_noStk _ _, by simp [ldcL],
      by rw [ldcL_length]⟩ s4) ?_ (cadd (by norm_num) _)
  rintro s5 ⟨rfl, hf5⟩
  rw [applyAll_ldc _ _ _ (by omega)] at hf5 ⊢
  have L3ok : ∀ o ∈ [Op.bxor 56 56 44, .eqz 56 56, .eqz 57 50, .band 56 56 57, .bor 57 45 56,
      .band 51 51 57, .band 51 51 46], OkOp NB o := by
    intro o ho; simp at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [OkOp, NB]
  refine fw_seq_le (c2 := 2 * opCost W S) (ops_fw_le NB 7 _ ⟨L3ok, rfl, by simp, le_rfl⟩ _) ?_
    (cadd (by norm_num) _)
  rintro s6 ⟨rfl, hf6⟩
  have g46' : s4.w 46 = if vF (prmOf n b) (tV kd) bb xx = true then 1 else 0 := by
    rw [b4 46 (by decide)]; exact v46
  have v51 : (applyAll x W [Op.bxor 56 56 44, .eqz 56 56, .eqz 57 50, .band 56 56 57,
      .bor 57 45 56, .band 51 51 57, .band 51 51 46] (s4.set 56 19)).w 51 =
      if R ∧ Prm.isComp t kd = true ∧ vF (prmOf n b) (tV kd) bb xx = true then 1 else 0 := by
    simp only [applyAll_cons, applyAll_nil, Op.apply, set_w]
    simp only [show (51 : Wd) ≠ 57 by decide, show (51 : Wd) ≠ 56 by decide,
      show (57 : Wd) ≠ 56 by decide, show (56 : Wd) ≠ 57 by decide, show (45 : Wd) ≠ 56 by decide,
      show (45 : Wd) ≠ 57 by decide, show (44 : Wd) ≠ 56 by decide, show (50 : Wd) ≠ 56 by decide,
      show (50 : Wd) ≠ 57 by decide, show (46 : Wd) ≠ 51 by decide, show (46 : Wd) ≠ 57 by decide,
      show (46 : Wd) ≠ 56 by decide, show (51 : Wd) ≠ 56 by decide, if_true, if_false]
    rw [b4 44 (by decide), b4 50 (by decide), b4 51 (by decide), g44, g50, g51, a45, g46']
    simp only [↓reduceIte, Nat.xor_eq_zero_iff]
    rw [flagcalc]
    apply if_congr _ rfl rfl
    simp only [Prm.isComp, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
  have v48 : (applyAll x W [Op.bxor 56 56 44, .eqz 56 56, .eqz 57 50, .band 56 56 57,
      .bor 57 45 56, .band 51 51 57, .band 51 51 46] (s4.set 56 19)).w 48 = rk kd := by
    simp [applyAll_cons, Op.apply, b4 48 (by decide), g48]
  have v47 : (applyAll x W [Op.bxor 56 56 44, .eqz 56 56, .eqz 57 50, .band 56 56 57,
      .bor 57 45 56, .band 51 51 57, .band 51 51 46] (s4.set 56 19)).w 47 = tG kd := by
    simp [applyAll_cons, Op.apply, b4 47 (by decide), g47]
  set s6 := applyAll x W [Op.bxor 56 56 44, .eqz 56 56, .eqz 57 50, .band 56 56 57,
      .bor 57 45 56, .band 51 51 57, .band 51 51 46] (s4.set 56 19) with hs6
  have F4 : Fr NB s s6 := ((F3.trans hf4).trans hf5).trans hf6
  refine fw_ite_op (c1 := opCost W S) (fun h => ?_) (fun h => ?_) (by omega)
  · have hc : R ∧ Prm.isComp t kd = true ∧ vF (prmOf n b) (tV kd) bb xx = true := by
      rw [v51] at h; by_contra hc; rw [if_neg hc] at h; simp at h
    refine fw_mono (ops_fw_le NB 1 [.copy 48 48]
      ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, NB], rfl, by simp, le_rfl⟩ s6) ?_
      (by simp)
    rintro s5 ⟨rfl, hf5⟩
    refine ⟨F4.trans hf5, ?_, ?_, ?_⟩
    · simp [applyAll_cons, Op.apply, v51]
    · simp [applyAll_cons, Op.apply, v48, if_pos hc]
    · simp [applyAll_cons, Op.apply, v47]
  · have hc : ¬ (R ∧ Prm.isComp t kd = true ∧ vF (prmOf n b) (tV kd) bb xx = true) := by
      intro hc; rw [v51, if_pos hc] at h; simp at h
    refine fw_mono (ops_fw_le NB 1 [.zero 48]
      ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, NB], rfl, by simp, le_rfl⟩ s6) ?_
      (by simp)
    rintro s5 ⟨rfl, hf5⟩
    refine ⟨F4.trans hf5, ?_, ?_, ?_⟩
    · simp [applyAll_cons, Op.apply, v51]
    · simp [applyAll_cons, Op.apply, if_neg hc]
    · simp [applyAll_cons, Op.apply, v47]
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def gD : List Op := [.zero 44, .inc 44, .zero 45, .inc 45, .inc 45, .zero 46, .inc 46, .zero 47]
def gL : List (List Op) := [gD,
  [.copy 44 56, .zero 45, .inc 45, .inc 45, .zero 46, .inc 46, .zero 47],
  [.zero 44, .inc 44, .inc 44, .zero 45, .inc 45, .inc 45, .zero 46, .inc 46, .zero 47],
  [.zero 44, .inc 44, .copy 45 15, .zero 46, .zero 47, .inc 47],
  [.copy 44 12, .add 45 12 12, .zero 46, .zero 47, .inc 47],
  [.copy 44 12, .dec 44, .sub 44 44 49, .add 45 12 12, .zero 46, .zero 47],
  [.copy 44 12, .add 45 12 12, .zero 46, .zero 47],
  [.zero 44, .inc 44, .inc 44, .zero 45, .inc 45, .inc 45, .inc 45, .inc 45, .zero 46, .inc 46,
    .inc 46, .zero 47],
  [.copy 44 12, .zero 45, .inc 45, .inc 45, .zero 46, .inc 46, .zero 47],
  [.copy 44 5, .dec 44, .sub 44 44 49, .copy 45 15, .zero 46, .zero 47],
  [.copy 44 5, .zero 45, .inc 45, .inc 45, .zero 46, .inc 46, .zero 47],
  [.add 44 11 53, .add 45 11 11, .copy 46 52, .zero 47]]
def nC : Prog := seqs [opsP [.zero 57, .inc 57, .bxor 57 57 44, .eqz 57 57],
  .ite 57 (opsP [.zero 56, .inc 56]) (opsP [.copy 56 11]),
  .ite 51 (disp 47 55 (gL.map opsP) (opsP gD)) (opsP gD)]
def NC (j : Wd) : Prop := (44 ≤ j.val ∧ j.val ≤ 47) ∨ (55 ≤ j.val ∧ j.val ≤ 57)
theorem NC_ScD : ∀ j, NC j → ScD j := by unfold NC ScD; decide
theorem g_good : ∀ l ∈ gD :: gL, GoodL NC 12 l := by
  intro l hl
  simp only [gL, gD, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, rfl, by simp, by simp⟩ <;> intro o ho <;> simp at ho <;>
    (repeat' rcases ho with rfl | ho) <;> (try subst ho) <;> simp [OkOp, NC]
theorem tG_le (k : ℕ) : tG k ≤ 11 := by
  rcases Nat.lt_or_ge k 27 with h | h
  · interval_cases k <;> decide
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 27 := ⟨k - 27, by omega⟩
    rw [tG_big]; omega
theorem tG5 (p : Prm) (k bb xx : ℕ) (hk : k < 32) (h : tG k = 5) (hv : vF p (tV k) bb xx = true) :
    xx < p.Q := by
  interval_cases k <;> simp_all [tG, tV, vF]
theorem tG9 (p : Prm) (k bb xx : ℕ) (hk : k < 32) (h : tG k = 9) (hv : vF p (tV k) bb xx = true) :
    xx < p.W := by
  interval_cases k <;> simp_all [tG, tV, vF]
theorem g_vals {x : List Bool} {W : ℕ} (p : Prm) (s : St) (c t xx aa bb : ℕ) (hc : c ≤ 11)
    (hW : 3 ≤ W) (h56 : s.w 56 = if t = 1 then 1 else p.g) (h15 : s.w 15 = p.MW)
    (h12 : s.w 12 = p.Q) (h49 : s.w 49 = xx) (h5 : s.w 5 = p.W) (h11 : s.w 11 = p.g)
    (h53 : s.w 53 = aa) (h52 : s.w 52 = bb) (hQ : 2 * p.Q < 2 ^ W) (hg : p.g + aa < 2 ^ W)
    (hg2 : 2 * p.g < 2 ^ W) (hWW : p.W < 2 ^ W)
    (h5c : c = 5 → xx < p.Q) (h9c : c = 9 → xx < p.W) :
    ((applyAll x W (gL.getD c gD) s).w 44, (applyAll x W (gL.getD c gD) s).w 45,
      (applyAll x W (gL.getD c gD) s).w 46, (applyAll x W (gL.getD c gD) s).w 47) =
      gP p c t xx aa bb := by
  have h8 : (8 : ℕ) ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  have m1 : 1 % 2 ^ W = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 % 2 ^ W = 2 := Nat.mod_eq_of_lt (by omega)
  have m3 : 3 % 2 ^ W = 3 := Nat.mod_eq_of_lt (by omega)
  have m4 : 4 % 2 ^ W = 4 := Nat.mod_eq_of_lt (by omega)
  have hQ1 : 1 ≤ p.Q := Prm.Q_pos p
  interval_cases c
  · simp [gL, gD, gP, applyAll_cons, Op.apply, m1, m2]
  · simp [gL, gP, applyAll_cons, Op.apply, m1, m2, h56]; split_ifs <;> rfl
  · simp [gL, gP, applyAll_cons, Op.apply, m1, m2]
  · simp [gL, gP, applyAll_cons, Op.apply, m1, h15]
  · simp [gL, gP, applyAll_cons, Op.apply, m1, h12]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hx := h5c rfl
    simp [gL, gP, applyAll_cons, Op.apply, h12, h49]
    refine ⟨?_, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
    rw [show p.Q + (2 ^ W - 1) + (2 ^ W - xx) = (p.Q - 1 - xx) + 2 ^ W * 2 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · simp [gL, gP, applyAll_cons, Op.apply, h12]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [gL, gP, applyAll_cons, Op.apply, m1, m2, m3, m4]
  · simp [gL, gP, applyAll_cons, Op.apply, m1, m2, h12]
  · have hx := h9c rfl
    have hW1 : 1 ≤ p.W := by omega
    simp [gL, gP, applyAll_cons, Op.apply, h5, h49, h15]
    rw [show p.W + (2 ^ W - 1) + (2 ^ W - xx) = (p.W - 1 - xx) + 2 ^ W * 2 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · simp [gL, gP, applyAll_cons, Op.apply, m1, m2, h5]
  · simp [gL, gP, applyAll_cons, Op.apply, h11, h53, h52]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem gD_vals {x : List Bool} {W : ℕ} (s : St) (hW : 3 ≤ W) :
    ((applyAll x W gD s).w 44, (applyAll x W gD s).w 45, (applyAll x W gD s).w 46,
      (applyAll x W gD s).w 47) = (1, 2, 1, 0) := by
  have h8 : (8 : ℕ) ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  have m1 : 1 % 2 ^ W = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 % 2 ^ W = 2 := Nat.mod_eq_of_lt (by omega)
  simp [gD, applyAll_cons, Op.apply, m1, m2]
theorem gate_bnds {n b : ℕ} (st : St) (hI : InvC n b st) :
    2 * (prmOf n b).Q < 2 ^ Wof n b ∧ 2 * (prmOf n b).g < 2 ^ Wof n b ∧
      (prmOf n b).W < 2 ^ Wof n b ∧ (prmOf n b).MW < 2 ^ Wof n b := by
  obtain ⟨hok, hcap, hroom, hszc, hhpc, -⟩ := hI.bnds
  have h1 := small_HPL (prmOf n b)
  have h2 := HPL_le_HP (prmOf n b)
  have hQ := Prm.Q_pos (prmOf n b)
  have hQQ : (prmOf n b).Q ≤ (prmOf n b).Q * (prmOf n b).Q := Nat.le_mul_of_pos_left _ hQ
  have hMW : 1 ≤ (prmOf n b).MW := Nat.one_le_two_pow
  have hMM : (prmOf n b).MW ≤ (prmOf n b).MW * (prmOf n b).MW := Nat.le_mul_of_pos_left _ hMW
  have hWW : (prmOf n b).W < 2 ^ Wof n b := Nat.lt_two_pow_self
  omega
theorem nC_fw {x : List Bool} {n b : ℕ} (s : St) (hI : InvC n b s) (C : Prop) [Decidable C]
    (t cl xx aa bb : ℕ) (h44 : s.w 44 = t) (h51 : s.w 51 = if C then 1 else 0) (h47 : s.w 47 = cl)
    (hcl : cl ≤ 11) (h49 : s.w 49 = xx) (h53 : s.w 53 = aa) (h52 : s.w 52 = bb)
    (ha : aa < (prmOf n b).g) (h5c : C → cl = 5 → xx < (prmOf n b).Q)
    (h9c : C → cl = 9 → xx < (prmOf n b).W) :
    Fw x (Wof n b) (Sof n) nC s (fun s' => Fr NC s s' ∧
      (s'.w 44, s'.w 45, s'.w 46, s'.w 47) =
        if C then gP (prmOf n b) cl t xx aa bb else (1, 2, 1, 0))
      (80 * opCost (Wof n b) (Sof n)) := by
  obtain ⟨hQ2, hg2, hWW, hMW⟩ := gate_bnds s hI
  have hW16 : 16 ≤ Wof n b := W16 n b
  have h15 : s.w 15 = (prmOf n b).MW := hI.w15
  have h12 : s.w 12 = (prmOf n b).Q := hI.w12
  have h5 : s.w 5 = (prmOf n b).W := hI.w5
  have h11 : s.w 11 = (prmOf n b).g := hI.w11
  set p := prmOf n b with hp
  set W := Wof n b with hW
  set S := Sof n with hS
  have h8 : (16 : ℕ) ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 4 ≤ W by omega))
  refine fw_seq_le (c2 := 76 * opCost W S) (ops_fw_le NC 4 [.zero 57, .inc 57, .bxor 57 57 44, .eqz 57 57]
    ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;> simp [OkOp, NC],
      rfl, by simp, le_rfl⟩ s) ?_ (cadd (by norm_num) _)
  rintro s1 ⟨rfl, hf1⟩
  have v57 : (applyAll x W [.zero 57, .inc 57, .bxor 57 57 44, .eqz 57 57] s).w 57 =
      if t = 1 then 1 else 0 := by
    simp [applyAll_cons, Op.apply, h44, Nat.one_mod_two_pow (show 0 < W by omega),
      Nat.xor_eq_zero_iff, @eq_comm ℕ 1 t]
  have b1 : ∀ j : Wd, j ≠ 57 → (applyAll x W [.zero 57, .inc 57, .bxor 57 57 44, .eqz 57 57] s).w j
      = s.w j := fun j h => by simp [applyAll_cons, Op.apply, h]
  set s1 := applyAll x W [.zero 57, .inc 57, .bxor 57 57 44, .eqz 57 57] s with hs1
  refine fw_seq_le (c2 := 73 * opCost W S)
    (Q1 := fun s2 => Fr NC s s2 ∧ s2.w 56 = (if t = 1 then 1 else p.g) ∧
      ∀ j : Wd, j ≠ 56 → j ≠ 57 → s2.w j = s.w j)
    (fw_ite_op (c1 := 2 * opCost W S) (fun h => ?_) (fun h => ?_) le_rfl) ?_
    (by omega)
  · have ht : t = 1 := by rw [v57] at h; by_contra hc; rw [if_neg hc] at h; simp at h
    refine fw_mono (ops_fw_le NC 2 [.zero 56, .inc 56]
      ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl <;> simp [OkOp, NC], rfl, by simp,
        le_rfl⟩ s1) ?_ le_rfl
    rintro s2 ⟨rfl, hf2⟩
    refine ⟨hf1.trans hf2, ?_, fun j h1 h2 => ?_⟩
    · simp [applyAll_cons, Op.apply, ht, Nat.one_mod_two_pow (show 0 < W by omega)]
    · simp [applyAll_cons, Op.apply, h1, b1 j h2]
  · have ht : ¬ t = 1 := by intro hc; rw [v57, if_pos hc] at h; simp at h
    refine fw_mono (ops_fw_le NC 2 [.copy 56 11]
      ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, NC], rfl, by simp, by simp⟩ s1) ?_ le_rfl
    rintro s2 ⟨rfl, hf2⟩
    refine ⟨hf1.trans hf2, ?_, fun j h1 h2 => ?_⟩
    · simp [applyAll_cons, Op.apply, ht, b1 11 (by decide), h11]
    · simp [applyAll_cons, Op.apply, h1, b1 j h2]
  rintro s2 ⟨hf2, v56, b2⟩
  have hg : p.g + aa < 2 ^ W := by omega
  refine fw_ite_op (c1 := 60 * opCost W S) (fun h => ?_) (fun h => ?_) (by omega)
  · have hC : C := by
      rw [b2 51 (by decide) (by decide), h51] at h; by_contra hc; rw [if_neg hc] at h; simp at h
    have hD := disp_ops_fw (x := x) (W := W) (S := S) 47 55 (by decide) NC (by unfold NC; decide)
      (by unfold NC; decide) 12 gL gD g_good s2
      (by rw [b2 47 (by decide) (by decide), h47]; omega)
    have hlen : gL.length = 12 := rfl
    rw [hlen, b2 47 (by decide) (by decide), h47] at hD
    refine fw_mono hD ?_ (by have := ctl_le_op W S; omega)
    rintro s3 ⟨hf3, s2', hf2', rfl⟩
    refine ⟨hf2.trans hf3, ?_⟩
    rw [if_pos hC]
    have w : ∀ j : Wd, j ≠ 47 → j ≠ 55 → j ≠ 56 → j ≠ 57 → s2'.w j = s.w j := fun j h1 h2 h3 h4 => by
      rw [hf2'.w j (fun h => h.elim h1 h2), b2 j h3 h4]
    exact g_vals p s2' cl t xx aa bb hcl (by omega)
      (by rw [hf2'.w 56 (by decide)]; exact v56)
      (by rw [w 15 (by decide) (by decide) (by decide) (by decide), h15])
      (by rw [w 12 (by decide) (by decide) (by decide) (by decide), h12])
      (by rw [w 49 (by decide) (by decide) (by decide) (by decide), h49])
      (by rw [w 5 (by decide) (by decide) (by decide) (by decide), h5])
      (by rw [w 11 (by decide) (by decide) (by decide) (by decide), h11])
      (by rw [w 53 (by decide) (by decide) (by decide) (by decide), h53])
      (by rw [w 52 (by decide) (by decide) (by decide) (by decide), h52])
      hQ2 hg hg2 hWW (h5c hC) (h9c hC)
  · have hC : ¬ C := by
      intro hc; rw [b2 51 (by decide) (by decide), h51, if_pos hc] at h; simp at h
    refine fw_mono (ops_fw_le NC 8 gD ⟨(g_good gD (by simp)).1, rfl, by simp [gD], by simp [gD]⟩ s2)
      ?_ (Nat.mul_le_mul_right _ (by norm_num))
    rintro s3 ⟨rfl, hf3⟩
    refine ⟨hf2.trans hf3, ?_⟩
    rw [if_neg hC]
    exact gD_vals s2 (by omega)
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
theorem off_lt' (p : Prm) (hp : p.Ok) (ℓ i : ℕ) (hℓ : ℓ ≤ p.depth) (hi : i < p.sz) :
    p.off ℓ i < p.HPL := by
  by_cases h0 : ℓ = 0
  · subst h0
    have hr : p.rg 0 i = 0 := by unfold Prm.rg Prm.isBig; simp
    have hs : p.slot 0 i = i := by unfold Prm.slot Prm.isBig; simp
    unfold Prm.off; rw [hr, hs]
    have := (HPL_parts p).1
    simp [Prm.rB, Prm.Ms]; omega
  · have hm : 0 < p.vc.md ℓ i := (p.node_ok hp ℓ i hℓ hi).1.1
    simpa using p.off_lt_HPL hp ℓ i 0 (by omega) hi hm
theorem slot_eq (p : Prm) (ℓ i : ℕ) :
    p.slot ℓ i = if p.rg ℓ i = 0 then i else p.pidx i * p.Xs (p.rg ℓ i) + p.xOf i := by
  unfold Prm.slot
  by_cases hb : p.isBig ℓ i = true
  · have hr := (p.big_iff ℓ i).1 hb
    rw [if_pos hb, if_neg hr]
    unfold Prm.rg; rw [if_pos hb]
  · have hr : p.rg ℓ i = 0 := by unfold Prm.rg; rw [if_neg hb]
    rw [if_neg hb, hr, if_pos rfl]
def hLs : List (List Op) := [[.zero 52, .zero 53, .zero 50, .inc 50, .inc 50],
  [.copy 52 23, .copy 53 10, .copy 50 6, .inc 50],
  [.copy 52 24, .copy 53 9, .copy 50 9, .inc 50],
  [.copy 52 25, .copy 53 9, .copy 50 9, .inc 50],
  [.copy 52 26, .copy 53 9, .copy 50 9, .inc 50],
  [.copy 52 27, .copy 53 9, .copy 50 9, .inc 50],
  [.copy 52 28, .copy 53 6, .inc 53, .copy 50 6, .inc 50],
  [.copy 52 29, .zero 53, .copy 50 8, .inc 50]]
def hDf : List Op := [.zero 52, .zero 53, .zero 50, .inc 50, .inc 50]
def nD : Prog := seqs [opsP [.copy 58 48], disp 58 55 (hLs.map opsP) (opsP hDf), opsP [.nez 55 48],
  .ite 55 (seqs [dshl 54 54 53, opsP [.add 54 54 49]]) (opsP [.copy 54 41]),
  dshl 54 54 50, opsP [.add 54 54 52], mulB 48 22 40, opsP [.add 48 48 54]]
def ND (j : Wd) : Prop := j = 48 ∨ j = 50 ∨ (52 ≤ j.val ∧ j.val < 64 ∧ j ≠ 59)
theorem ND_ScD : ∀ j, ND j → ScD j := by unfold ND ScD; decide
theorem h_good : ∀ l ∈ hDf :: hLs, GoodL ND 5 l := by
  intro l hl
  simp only [hLs, hDf, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, rfl, by simp, by simp⟩ <;> intro o ho <;> simp at ho <;>
    (repeat' rcases ho with rfl | ho) <;> (try subst ho) <;> simp [OkOp, ND]
theorem h_vals {x : List Bool} {W : ℕ} (p : Prm) (s : St) (r : ℕ) (hr : r ≤ 7) (hW : 2 ≤ W)
    (h23 : s.w 23 = p.rB 1) (h24 : s.w 24 = p.rB 2) (h25 : s.w 25 = p.rB 3)
    (h26 : s.w 26 = p.rB 4) (h27 : s.w 27 = p.rB 5) (h28 : s.w 28 = p.rB 6)
    (h29 : s.w 29 = p.rB 7) (h10 : s.w 10 = p.lx) (h9 : s.w 9 = p.lq)
    (h6 : s.w 6 = Nat.log 2 p.W) (h8 : s.w 8 = p.c0) (hb : p.eMax + 1 < 2 ^ W) :
    (applyAll x W (hLs.getD r hDf) s).w 52 = p.rB r ∧
    (applyAll x W (hLs.getD r hDf) s).w 53 = lXs p r ∧
    (applyAll x W (hLs.getD r hDf) s).w 50 = lMs p r := by
  have h4 : (4 : ℕ) ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  have m1 : 1 % 2 ^ W = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 % 2 ^ W = 2 := Nat.mod_eq_of_lt (by omega)
  have e1 : (Nat.log 2 p.W + 1) % 2 ^ W = Nat.log 2 p.W + 1 :=
    Nat.mod_eq_of_lt (by unfold Prm.eMax at hb; omega)
  have e2 : (p.lq + 1) % 2 ^ W = p.lq + 1 := Nat.mod_eq_of_lt (by unfold Prm.eMax at hb; omega)
  have e3 : (p.c0 + 1) % 2 ^ W = p.c0 + 1 := Nat.mod_eq_of_lt (by unfold Prm.eMax at hb; omega)
  interval_cases r <;>
    simp [hLs, hDf, applyAll_cons, Op.apply, lXs, lMs, m1, m2, e1, e2, e3, h23, h24, h25, h26,
      h27, h28, h29, h10, h9, h6, h8, Prm.rB]
theorem h_fr {x : List Bool} {W : ℕ} (s : St) (r : ℕ) (j : Wd) (h1 : j ≠ 50) (h2 : j ≠ 52)
    (h3 : j ≠ 53) : (applyAll x W (hLs.getD r hDf) s).w j = s.w j := by
  by_cases hr : r ≤ 7
  · interval_cases r <;> simp [hLs, applyAll_cons, Op.apply, h1, h2, h3]
  · rw [List.getD_eq_default _ _ (by simp [hLs]; omega)]
    simp [hDf, applyAll_cons, Op.apply, h1, h2, h3]
theorem lXs_le (p : Prm) (r : ℕ) : lXs p r ≤ p.lx + p.eMax := by
  unfold lXs; split <;> (try unfold Prm.eMax) <;> omega
theorem lMs_le (p : Prm) (r : ℕ) : lMs p r ≤ p.eMax := by
  unfold lMs; split <;> (try unfold Prm.eMax) <;> omega
theorem TS_ND : ∀ j, TS j → ND j := by unfold TS ND; decide
theorem TM_ND : ∀ j, TM j → ND j := by unfold TM ND; decide
theorem ND_lt : ∀ j : Wd, j.val < 43 → ¬ ND j := by unfold ND; decide
theorem nD_fw {x : List Bool} {n b : ℕ} (s : St) (hI : InvC n b s) (ℓ i : ℕ) (h40 : s.w 40 = ℓ)
    (h41 : s.w 41 = i) (hl : ℓ ≤ (prmOf n b).depth) (hi : i < (prmOf n b).sz)
    (h48 : s.w 48 = (prmOf n b).rg ℓ i) (h49 : s.w 49 = (prmOf n b).xOf i)
    (h54 : s.w 54 = (prmOf n b).pidx i) :
    Fw x (Wof n b) (Sof n) nD s (fun s' => Fr ND s s' ∧ s'.w 48 = (prmOf n b).heapPos ℓ i)
      ((8 * (prmOf n b).depth + 100) * opCost (Wof n b) (Sof n)) := by
  obtain ⟨hok, hcap, hroom, hszc, hhpc, -⟩ := hI.bnds
  have hlen : s.dirty.length = capC n b := hI.dlen
  have hW16 : 16 ≤ Wof n b := W16 n b
  have r23 : s.w 23 = (prmOf n b).rB 1 := hI.wrB ⟨0, by norm_num⟩
  have r24 : s.w 24 = (prmOf n b).rB 2 := hI.wrB ⟨1, by norm_num⟩
  have r25 : s.w 25 = (prmOf n b).rB 3 := hI.wrB ⟨2, by norm_num⟩
  have r26 : s.w 26 = (prmOf n b).rB 4 := hI.wrB ⟨3, by norm_num⟩
  have r27 : s.w 27 = (prmOf n b).rB 5 := hI.wrB ⟨4, by norm_num⟩
  have r28 : s.w 28 = (prmOf n b).rB 6 := hI.wrB ⟨5, by norm_num⟩
  have r29 : s.w 29 = (prmOf n b).rB 7 := hI.wrB ⟨6, by norm_num⟩
  have r10 : s.w 10 = (prmOf n b).lx := hI.w10
  have r9 : s.w 9 = (prmOf n b).lq := hI.w9
  have r6 : s.w 6 = Nat.log 2 (prmOf n b).W := hI.w6
  have r8 : s.w 8 = (prmOf n b).c0 := hI.w8
  have r22 : s.w 22 = (prmOf n b).HPL := hI.w22
  have r20 : s.w 20 = baseOf n b := hI.w20
  have hoff := off_lt' (prmOf n b) hok ℓ i hl hi
  have hHP : (prmOf n b).heapPos ℓ i < 2 ^ Wof n b := by
    have h2 : (ℓ + 1) * (prmOf n b).HPL ≤ ((prmOf n b).depth + 1) * (prmOf n b).HPL :=
      Nat.mul_le_mul_right _ (by omega)
    rw [HPL_HP] at h2
    unfold Prm.heapPos; rw [add_mul, one_mul] at h2; omega
  have hlxW : (prmOf n b).lx < Wof n b := by
    have hX : (prmOf n b).X ≤ (prmOf n b).HPL := by
      have h1 := small_HPL (prmOf n b)
      have : (prmOf n b).X ≤ (prmOf n b).X * (prmOf n b).MW :=
        Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
      omega
    have h2 := HPL_le_HP (prmOf n b)
    by_contra hc
    have : 2 ^ Wof n b ≤ (prmOf n b).X := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hE : (prmOf n b).eMax ≤ Wof n b := hok.eMax_le
  have hEW : (prmOf n b).eMax + 1 < 2 ^ Wof n b := by
    have := Nat.lt_two_pow_self (n := Wof n b)
    have : Wof n b + 1 < 2 ^ Wof n b := by
      have : 2 * Wof n b ≤ 2 ^ Wof n b := by
        have h := Nat.lt_two_pow_self (n := Wof n b - 1)
        have e : 2 ^ Wof n b = 2 * 2 ^ (Wof n b - 1) := by
          rw [← pow_succ']; congr 1; (try omega)
        omega
      omega
    omega
  set p := prmOf n b with hp
  set W := Wof n b with hW
  set S := Sof n with hS
  have hR7 : p.rg ℓ i ≤ 7 := by have := p.rg_lt ℓ i; omega
  obtain ⟨R, hRdef⟩ : ∃ R, p.rg ℓ i = R := ⟨_, rfl⟩
  rw [hRdef] at h48 hR7
  have hslot := slot_eq p ℓ i
  rw [hRdef] at hslot
  have hoffe : p.off ℓ i = p.rB R + p.slot ℓ i * p.Ms R := by unfold Prm.off; rw [hRdef]
  have hMs := Ms_eq p R hR7
  have kk : ∀ s' : St, Fr ND s s' → ∀ j : Wd, j.val < 43 → s'.w j = s.w j :=
    fun s' h j hj => h.w j (ND_lt j hj)
  have hctl := ctl_le_op W S
  refine fw_seq_le (c2 := (8 * p.depth + 99) * opCost W S) (ops_fw_le ND 1 [.copy 58 48]
    ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, ND], rfl, by simp, le_rfl⟩ s) ?_
    (cadd (by omega) _)
  rintro s1 ⟨rfl, hf1⟩
  have e58 : (applyAll x W [.copy 58 48] s).w 58 = R := by simp [applyAll_cons, Op.apply, h48]
  have b1 : ∀ j : Wd, j ≠ 58 → (applyAll x W [.copy 58 48] s).w j = s.w j :=
    fun j h => by simp [applyAll_cons, Op.apply, h]
  set s1 := applyAll x W [.copy 58 48] s with hs1
  have hD := disp_ops_fw (x := x) (W := W) (S := S) 58 55 (by decide) ND (by unfold ND; decide)
    (by unfold ND; decide) 5 hLs hDf h_good s1 (by rw [e58]; omega)
  have hlen8 : hLs.length = 8 := rfl
  rw [hlen8, e58] at hD
  refine fw_seq_le (c2 := (8 * p.depth + 70) * opCost W S) hD ?_ (by
    have : 5 * opCost W S + 8 * (2 * opCost W S + ctlCost) ≤ 29 * opCost W S := by omega
    have e : (8 * p.depth + 99) * opCost W S = 29 * opCost W S + (8 * p.depth + 70) * opCost W S := by ring
    omega)
  rintro s2 ⟨hf2, s1', hf1', rfl⟩
  have w1 : ∀ j : Wd, j ≠ 58 → j ≠ 55 → s1'.w j = s.w j := fun j h1 h2 => by
    rw [hf1'.w j (fun h => h.elim h1 h2), b1 j h1]
  obtain ⟨v52, v53, v50⟩ := h_vals (x := x) (W := W) p s1' R hR7 (by omega)
    (by rw [w1 23 (by decide) (by decide), r23]) (by rw [w1 24 (by decide) (by decide), r24])
    (by rw [w1 25 (by decide) (by decide), r25]) (by rw [w1 26 (by decide) (by decide), r26])
    (by rw [w1 27 (by decide) (by decide), r27]) (by rw [w1 28 (by decide) (by decide), r28])
    (by rw [w1 29 (by decide) (by decide), r29]) (by rw [w1 10 (by decide) (by decide), r10])
    (by rw [w1 9 (by decide) (by decide), r9]) (by rw [w1 6 (by decide) (by decide), r6])
    (by rw [w1 8 (by decide) (by decide), r8]) hEW
  have w2 : ∀ j : Wd, j ≠ 58 → j ≠ 55 → j ≠ 50 → j ≠ 52 → j ≠ 53 →
      (applyAll x W (hLs.getD R hDf) s1').w j = s.w j := fun j h1 h2 h3 h4 h5 => by
    rw [h_fr s1' R j h3 h4 h5, w1 j h1 h2]
  set s2 := applyAll x W (hLs.getD R hDf) s1' with hs2
  have F2 : Fr ND s s2 := hf1.trans hf2
  refine fw_seq_le (c2 := (8 * p.depth + 69) * opCost W S) (ops_fw_le ND 1 [.nez 55 48]
    ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, ND], rfl, by simp, le_rfl⟩ s2) ?_
    (cadd (by omega) _)
  rintro s3 ⟨rfl, hf3⟩
  have g48 : s2.w 48 = R := by
    rw [w2 48 (by decide) (by decide) (by decide) (by decide) (by decide), h48]
  have v55 : (applyAll x W [.nez 55 48] s2).w 55 = if R = 0 then 0 else 1 := by
    simp [applyAll_cons, Op.apply, g48]
  have b3 : ∀ j : Wd, j ≠ 55 → (applyAll x W [.nez 55 48] s2).w j = s2.w j :=
    fun j h => by simp [applyAll_cons, Op.apply, h]
  set s3 := applyAll x W [.nez 55 48] s2 with hs3
  have F3 : Fr ND s s3 := F2.trans hf3
  have hsl : p.slot ℓ i * p.Ms R < 2 ^ W := by
    have : p.slot ℓ i * p.Ms R ≤ p.off ℓ i := by rw [hoffe]; omega
    have : p.off ℓ i ≤ p.heapPos ℓ i := by unfold Prm.heapPos; omega
    omega
  have hslW : p.slot ℓ i < 2 ^ W := by
    have : p.slot ℓ i ≤ p.slot ℓ i * p.Ms R := Nat.le_mul_of_pos_right _ (by rw [hMs]; exact Nat.one_le_two_pow)
    omega
  refine fw_seq_le (c2 := (8 * p.depth + 51) * opCost W S)
    (Q1 := fun s4 => Fr ND s s4 ∧ s4.w 54 = p.slot ℓ i ∧ ∀ j : Wd, ¬ TS j → j ≠ 54 → j ≠ 55 →
      s4.w j = s2.w j)
    (fw_ite_op (c1 := 17 * opCost W S) (fun h => ?_) (fun h => ?_) le_rfl) ?_
    (by rw [show (8 * p.depth + 69) * opCost W S = 17 * opCost W S + opCost W S +
          (8 * p.depth + 51) * opCost W S by ring])
  · have hR : R ≠ 0 := by intro hc; rw [v55, if_pos hc] at h; simp at h
    rw [if_neg hR] at hslot
    have hXs := Xs_eq p R (by omega) hR7
    have g54 : s3.w 54 = p.pidx i := by
      rw [b3 54 (by decide), w2 54 (by decide) (by decide) (by decide) (by decide) (by decide), h54]
    have g53 : s3.w 53 = lXs p R := by rw [b3 53 (by decide), v53]
    refine fw_seq_le (c2 := opCost W S) (dshl_fr 54 54 53 (by unfold TS; decide)
      (by unfold TS; decide) s3
      (by rw [kk s3 F3 20 (by decide), r20, g53, F3.2.1, hlen]
          have := lXs_le p R; omega)
      (by rw [F3.2.1, hlen]; exact hcap)
      (by rw [g54, g53, ← hXs]; omega)) ?_ (by omega)
    rintro s4 ⟨hf4, v4, -⟩
    rw [g54, g53, ← hXs] at v4
    refine fw_mono (ops_fw_le ND 1 [.add 54 54 49]
      ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, ND], rfl, by simp, le_rfl⟩ s4) ?_
      (by omega)
    rintro s5 ⟨rfl, hf5⟩
    have c4 : ∀ j : Wd, ¬ TS j → j ≠ 54 → s4.w j = s3.w j := fun j h1 h2 =>
      hf4.w j (fun h => h.elim h2 h1)
    refine ⟨(F3.trans (hf4.mono (TS_sub_ScD 54 (by unfold ScD; decide) |> fun _ => by
        intro j hj; rcases hj with rfl | h
        · unfold ND; decide
        · exact TS_ND j h))).trans hf5, ?_, fun j h1 h2 h3 => ?_⟩
    · have g49 : s4.w 49 = p.xOf i := by
        rw [c4 49 (by unfold TS; decide) (by decide), b3 49 (by decide),
          w2 49 (by decide) (by decide) (by decide) (by decide) (by decide), h49]
      simp [applyAll_cons, Op.apply, v4, g49]
      rw [hslot]; exact Nat.mod_eq_of_lt (by rw [← hslot]; exact hslW)
    · simp [applyAll_cons, Op.apply, h2]
      rw [c4 j h1 h2, b3 j h3]
  · have hR : R = 0 := by by_contra hc; rw [v55, if_neg hc] at h; simp at h
    rw [if_pos hR] at hslot
    refine fw_mono (ops_fw_le ND 1 [.copy 54 41]
      ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, ND], rfl, by simp, le_rfl⟩ s3) ?_
      (by omega)
    rintro s4 ⟨rfl, hf4⟩
    refine ⟨F3.trans hf4, ?_, fun j h1 h2 h3 => ?_⟩
    · simp [applyAll_cons, Op.apply]
      rw [b3 41 (by decide), kk s2 F2 41 (by decide), h41, hslot]
    · simp [applyAll_cons, Op.apply, h2]; rw [b3 j h3]
  rintro s4 ⟨F4, v54, c4⟩
  have g50 : s4.w 50 = lMs p R := by rw [c4 50 (by unfold TS; decide) (by decide) (by decide), v50]
  have g52 : s4.w 52 = p.rB R := by rw [c4 52 (by unfold TS; decide) (by decide) (by decide), v52]
  refine fw_seq_le (c2 := (8 * p.depth + 35) * opCost W S) (dshl_fr 54 54 50 (by unfold TS; decide)
      (by unfold TS; decide) s4
      (by rw [kk s4 F4 20 (by decide), r20, g50, F4.2.1, hlen]
          have := lMs_le p R; omega)
      (by rw [F4.2.1, hlen]; exact hcap)
      (by rw [v54, g50, ← hMs]; exact hsl)) ?_
      (by rw [show (8 * p.depth + 51) * opCost W S = 16 * opCost W S +
          (8 * p.depth + 35) * opCost W S by ring])
  rintro s5 ⟨hf5, v5, -⟩
  rw [v54, g50, ← hMs] at v5
  have F5 : Fr ND s s5 := F4.trans (hf5.mono (fun j hj => by
    rcases hj with rfl | h
    · unfold ND; decide
    · exact TS_ND j h))
  have c5 : ∀ j : Wd, ¬ TS j → j ≠ 54 → s5.w j = s4.w j := fun j h1 h2 =>
    hf5.w j (fun h => h.elim h2 h1)
  refine fw_seq_le (c2 := (8 * p.depth + 34) * opCost W S) (ops_fw_le ND 1 [.add 54 54 52]
    ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, ND], rfl, by simp, le_rfl⟩ s5) ?_
    (cadd (by omega) _)
  rintro s6 ⟨rfl, hf6⟩
  have v6 : (applyAll x W [.add 54 54 52] s5).w 54 = p.off ℓ i := by
    simp [applyAll_cons, Op.apply, v5, c5 52 (by unfold TS; decide) (by decide), g52]
    rw [hoffe, add_comm]
    exact Nat.mod_eq_of_lt (by
      have : p.off ℓ i ≤ p.heapPos ℓ i := by unfold Prm.heapPos; omega
      omega)
  have b6 : ∀ j : Wd, j ≠ 54 → (applyAll x W [.add 54 54 52] s5).w j = s5.w j :=
    fun j h => by simp [applyAll_cons, Op.apply, h]
  set s6 := applyAll x W [.add 54 54 52] s5 with hs6
  have F6 : Fr ND s s6 := F5.trans hf6
  have g22 : s6.w 22 = p.HPL := by rw [kk s6 F6 22 (by decide), r22]
  have g40 : s6.w 40 = ℓ := by rw [kk s6 F6 40 (by decide), h40]
  have hHl : p.HPL * ℓ ≤ p.heapPos ℓ i := by unfold Prm.heapPos; rw [mul_comm]; omega
  have hHPLW : p.HPL < 2 ^ W := by
    have h2 := HPL_le_HP p; omega
  have hdep := depth_HP p hok.c0_le
  have hsz : Nat.size ℓ ≤ p.depth := le_trans (Nat.size_le.mpr Nat.lt_two_pow_self) hl
  refine fw_seq_le (c2 := 18 * opCost W S) (fw_mono (mulB_fr 48 22 40 (by unfold TM; decide)
      (by decide) s6 (by rw [g22]; exact hHPLW) (by rw [g40]; omega)
      (by rw [g22, g40]; omega)) (fun _ h => h)
      (show _ ≤ (8 * p.depth + 16) * opCost W S by
        rw [g40]
        have : (Nat.size ℓ + 2) * (8 * opCost W S) = (8 * Nat.size ℓ + 16) * opCost W S := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by omega))) ?_ (cadd (by omega) _)
  rintro s7 ⟨hf7, v7, -⟩
  rw [g22, g40] at v7
  have F7 : Fr ND s s7 := F6.trans (hf7.mono (fun j hj => by
    rcases hj with rfl | h
    · unfold ND; decide
    · exact TM_ND j h))
  have g54 : s7.w 54 = p.off ℓ i := by
    rw [hf7.w 54 (by rintro (h | h) <;> [exact absurd h (by decide); (unfold TM at h; simp at h)]),
      v6]
  refine fw_mono (ops_fw_le ND 1 [.add 48 48 54]
    ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, ND], rfl, by simp, le_rfl⟩ s7) ?_
    (Nat.mul_le_mul_right _ (by norm_num))
  rintro s8 ⟨rfl, hf8⟩
  refine ⟨F7.trans hf8, ?_⟩
  simp [applyAll_cons, Op.apply, v7, g54]
  unfold Prm.heapPos
  rw [mul_comm]; exact Nat.mod_eq_of_lt (by unfold Prm.heapPos at hHP; exact hHP)
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def dNodeB : Prog := seqs [nA1, nA2, nB, nC, nD]
def dNodeP : Prog := wrapD dNodeB
theorem gP_lt (p : Prm) (c t xx aa bb W : ℕ) (hQ : 2 * p.Q < 2 ^ W) (hg : 2 * p.g < 2 ^ W)
    (hW : p.W < 2 ^ W) (hM : p.MW < 2 ^ W) (ha : aa < p.g) (hb : bb < p.g) (h16 : 16 ≤ 2 ^ W) (hW1 : 1 ≤ W) :
    (gP p c t xx aa bb).1 < 2 ^ W ∧ (gP p c t xx aa bb).2.1 < 2 ^ W ∧
      (gP p c t xx aa bb).2.2.1 < 2 ^ W ∧ (gP p c t xx aa bb).2.2.2 < 2 ^ W := by
  unfold gP; split <;> (try split_ifs) <;> simp <;> omega
theorem rg_eq (p : Prm) (ℓ i : ℕ) (C : Prop) [Decidable C]
    (hC : C ↔ (1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ p.K) ∧ Prm.isComp ((ℓ - 1) % 19 + 1) (p.kOf i) = true ∧
      vF p (tV (p.kOf i)) (p.bOf i) (p.xOf i) = true) :
    (if C then rk (p.kOf i) else 0) = p.rg ℓ i := by
  unfold Prm.rg Prm.isBig
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, validB_eq]
  by_cases h : C
  · rw [if_pos h]
    have h' := hC.1 h
    by_cases hr : rk (p.kOf i) = 0
    · rw [hr]; split_ifs <;> rfl
    · rw [if_pos ⟨⟨⟨⟨h'.1.1, h'.1.2⟩, h'.2.1⟩, h'.2.2⟩, hr⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩
    exact h (hC.2 ⟨⟨h1, h2⟩, h3, h4⟩)
theorem node_cost (n b : ℕ) :
    opCost (Wof n b) (Sof n) + (16 * Kof n + 8 * (prmOf n b).depth + 610) *
      opCost (Wof n b) (Sof n) + 16 * opCost (Wof n b) (Sof n) ≤ cDof n b := by
  refine le_trans ?_ (cDof_ge n b)
  have h1 := RCP.four_K_le n
  have h2 := RCP.K_le n
  have hd : (prmOf n b).depth = 19 * 4 ^ Kof n + 1 := rfl
  have e : opCost (Wof n b) (Sof n) + (16 * Kof n + 8 * (prmOf n b).depth + 610) *
      opCost (Wof n b) (Sof n) + 16 * opCost (Wof n b) (Sof n) =
      (16 * Kof n + 8 * (prmOf n b).depth + 627) * opCost (Wof n b) (Sof n) := by ring
  rw [e]
  exact Nat.mul_le_mul_right _ (by omega)
theorem heapPos_lt {n b : ℕ} {st : St} (hI : InvC n b st) (ℓ i : ℕ) (hl : ℓ ≤ (prmOf n b).depth)
    (hi : i < (prmOf n b).sz) : (prmOf n b).heapPos ℓ i < 2 ^ Wof n b := by
  obtain ⟨hok, hcap, hroom, hszc, hhpc, -⟩ := hI.bnds
  have hoff := off_lt' (prmOf n b) hok ℓ i hl hi
  have h2 : (ℓ + 1) * (prmOf n b).HPL ≤ ((prmOf n b).depth + 1) * (prmOf n b).HPL :=
    Nat.mul_le_mul_right _ (by omega)
  rw [HPL_HP] at h2
  unfold Prm.heapPos; rw [add_mul, one_mul] at h2; omega
theorem fr_chain {D1 D2 D3 D4 D5 : Wd → Prop} {a b c d e f : St} (h1 : Fr D1 a b) (h2 : Fr D2 b c)
    (h3 : Fr D3 c d) (h4 : Fr D4 d e) (h5 : Fr D5 e f) (j : Wd) (n1 : ¬ D2 j) (n2 : ¬ D3 j)
    (n3 : ¬ D4 j) (n4 : ¬ D5 j) : f.w j = b.w j := by
  rw [h5.w j n4, h4.w j n3, h3.w j n2, h2.w j n1]
theorem ND_mid : ∀ j : Wd, 43 ≤ j.val → j.val ≤ 47 → ¬ ND j := by unfold ND; decide
theorem dNodeB_fw {x : List Bool} {n b : ℕ} (st : St) (hI : InvC n b st)
    (hl : st.w 40 ≤ (prmOf n b).depth) (hi : st.w 41 < (prmOf n b).sz)
    (hb : ∀ i, st.w i < 2 ^ Wof n b) :
    Fw x (Wof n b) (Sof n) dNodeB (st.set 59 st.da) (fun s => Fr ScD (st.set 59 st.da) s ∧
      (s.w 43 = ((prmOf n b).vc.vec (st.w 40) (st.w 41)).toNat ∧
        (1 ≤ st.w 40 → s.w 44 = (prmOf n b).vc.fanin (st.w 40) (st.w 41) ∧
          s.w 45 = (prmOf n b).vc.md (st.w 40) (st.w 41) ∧
          s.w 46 = (prmOf n b).vc.ex (st.w 40) (st.w 41) ∧
          s.w 47 = ((prmOf n b).vc.pol (st.w 40) (st.w 41)).toNat ∧
          ((prmOf n b).vc.vec (st.w 40) (st.w 41) = false →
            s.w 48 = (prmOf n b).heapPos (st.w 40) (st.w 41)))) ∧
      ∀ i : Wd, 43 ≤ i.val → i.val < 49 → s.w i < 2 ^ Wof n b)
      ((16 * Kof n + 8 * (prmOf n b).depth + 610) * opCost (Wof n b) (Sof n)) := by
  have hI0 := hI.set59 st.da
  obtain ⟨hQ2, hg2, hWW, hMW⟩ := gate_bnds st hI
  have hW16 : 16 ≤ Wof n b := W16 n b
  have h16 : (16 : ℕ) ≤ 2 ^ Wof n b :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 4 ≤ Wof n b by omega))
  have e40 : (st.set 59 st.da).w 40 = st.w 40 := by simp
  have e41 : (st.set 59 st.da).w 41 = st.w 41 := by simp
  have e32 : (st.set 59 st.da).w 32 = st.w 32 := by simp
  have hHP := heapPos_lt hI (st.w 40) (st.w 41) hl hi
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, st.w 40 = ℓ := ⟨_, rfl⟩
  obtain ⟨i, hi'⟩ : ∃ i, st.w 41 = i := ⟨_, rfl⟩
  rw [hℓ, hi']
  rw [hℓ] at e40 hl hHP
  rw [hi'] at e41 hi hHP
  set s0 := st.set 59 st.da with hs0
  set p := prmOf n b with hp
  set W := Wof n b with hW
  set S := Sof n with hS
  have stab : ∀ s' : St, Fr ScD s0 s' → InvC n b s' := fun s' h =>
    InvC.stable n b s0 s' (fun j hj => h.w j (by unfold ScD; omega)) (by rw [h.2.1]) hI0
  refine fw_seq_le (c2 := (16 * Kof n + 8 * p.depth + 410) * opCost W S)
    (nA1_fw s0 hI0 (by rw [e41]; exact hi) (by rw [e32]; exact hb 32)) ?_ (cadd (by omega) _)
  rintro s1 ⟨F1, v43, v49, v50, v52, v53, v54⟩
  rw [e41] at v43 v49 v50 v52 v53 v54
  have hI1 := stab s1 F1
  have g40 : s1.w 40 = ℓ := by rw [F1.w 40 (by unfold ScD; decide), e40]
  have g41 : s1.w 41 = i := by rw [F1.w 41 (by unfold ScD; decide), e41]
  refine fw_seq_le (c2 := (8 * p.depth + 380) * opCost W S)
    (nA2_fw s1 hI1 (by rw [g40]; exact hl)) ?_ (cadd (by omega) _)
  rintro s2 ⟨F2, w51, w44⟩
  rw [g40] at w51 w44
  have F12 : Fr ScD s0 s2 := F1.trans (F2.mono NW2_ScD)
  have hI2 := stab s2 F12
  obtain ⟨t, ht⟩ : ∃ t, (if 1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ Kof n then ℓ - 1 else 0) % 19 + 1 = t :=
    ⟨_, rfl⟩
  rw [ht] at w44
  have n2 : ∀ j : Wd, j = 43 ∨ (49 ≤ j.val ∧ j.val ≤ 54 ∧ j ≠ 51) → s2.w j = s1.w j := by
    intro j hj; exact F2.w j (by revert j; unfold NW2; decide)
  refine fw_seq_le (c2 := (8 * p.depth + 180) * opCost W S)
    (nB_fw s2 hI2 (p.kOf i) (p.xOf i) (p.bOf i) t (1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ Kof n)
      (by rw [n2 50 (by decide), v50]) (Prm.kOf_lt p i) (by rw [n2 49 (by decide), v49])
      (by rw [n2 52 (by decide), v52]) w44 w51) ?_ (cadd (by omega) _)
  rintro s3 ⟨F3, u51, u48, u47⟩
  have F123 : Fr ScD s0 s3 := F12.trans (F3.mono NB_ScD)
  have hI3 := stab s3 F123
  have n3 : ∀ j : Wd, j = 43 ∨ j = 44 ∨ j = 49 ∨ j = 50 ∨ (52 ≤ j.val ∧ j.val ≤ 54) →
      s3.w j = s2.w j := by
    intro j hj; exact F3.w j (by revert j; unfold NB; decide)
  refine fw_seq_le (c2 := (8 * p.depth + 100) * opCost W S)
    (nC_fw s3 hI3 (((1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ Kof n) ∧ Prm.isComp t (p.kOf i) = true ∧
        vF p (tV (p.kOf i)) (p.bOf i) (p.xOf i) = true))
      t (tG (p.kOf i)) (p.xOf i) (p.aOf i) (p.bOf i)
      (by rw [n3 44 (by decide), w44]) u51 u47 (tG_le _)
      (by rw [n3 49 (by decide), n2 49 (by decide), v49])
      (by rw [n3 53 (by decide), n2 53 (by decide), v53])
      (by rw [n3 52 (by decide), n2 52 (by decide), v52]) (Prm.aOf_lt p i)
      (fun hC h5 => tG5 p _ _ _ (Prm.kOf_lt p i) h5 hC.2.2)
      (fun hC h9 => tG9 p _ _ _ (Prm.kOf_lt p i) h9 hC.2.2)) ?_ (cadd (by omega) _)
  rintro s4 ⟨F4, tup⟩
  have F1234 : Fr ScD s0 s4 := F123.trans (F4.mono NC_ScD)
  have hI4 := stab s4 F1234
  have n4 : ∀ j : Wd, j = 40 ∨ j = 41 ∨ j = 43 ∨ j = 48 ∨ j = 49 ∨ j = 54 → s4.w j = s3.w j := by
    intro j hj; exact F4.w j (by revert j; unfold NC; decide)
  have hCiff : (((1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ Kof n) ∧ Prm.isComp t (p.kOf i) = true ∧
        vF p (tV (p.kOf i)) (p.bOf i) (p.xOf i) = true)) ↔
      (1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ p.K) ∧ Prm.isComp ((ℓ - 1) % 19 + 1) (p.kOf i) = true ∧
        vF p (tV (p.kOf i)) (p.bOf i) (p.xOf i) = true := by
    constructor
    · rintro ⟨hR, h1, h2⟩
      refine ⟨hR, ?_, h2⟩
      rw [← ht, if_pos hR] at h1; exact h1
    · rintro ⟨hR, h1, h2⟩
      refine ⟨hR, ?_, h2⟩
      rw [← ht, if_pos (show 1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ Kof n from hR)]; exact h1
  refine fw_mono (nD_fw s4 hI4 ℓ i
    (by rw [n4 40 (by decide), F3.w 40 (by unfold NB; decide), F2.w 40 (by unfold NW2; decide), g40])
    (by rw [n4 41 (by decide), F3.w 41 (by unfold NB; decide), F2.w 41 (by unfold NW2; decide), g41])
    hl hi (by rw [n4 48 (by decide), u48]; exact rg_eq p ℓ i _ hCiff)
    (by rw [n4 49 (by decide), n3 49 (by decide), n2 49 (by decide), v49])
    (by rw [n4 54 (by decide), n3 54 (by decide), n2 54 (by decide), v54])) ?_ le_rfl
  rintro s5 ⟨F5, v48⟩
  have n5 : ∀ j : Wd, 43 ≤ j.val → j.val ≤ 47 → s5.w j = s4.w j := by
    intro j h1 h2; exact F5.w j (ND_mid j h1 h2)
  have x43 : s5.w 43 = (isVec (p.kOf i)).toNat := by
    rw [n5 43 (by decide) (by decide), n4 43 (by decide), n3 43 (by decide), n2 43 (by decide), v43]
  have tup5 : (s5.w 44, s5.w 45, s5.w 46, s5.w 47) =
      if ((1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ Kof n) ∧ Prm.isComp t (p.kOf i) = true ∧
        vF p (tV (p.kOf i)) (p.bOf i) (p.xOf i) = true)
      then gP p (tG (p.kOf i)) t (p.xOf i) (p.aOf i) (p.bOf i) else (1, 2, 1, 0) := by
    rw [n5 44 (by decide) (by decide), n5 45 (by decide) (by decide), n5 46 (by decide) (by decide),
      n5 47 (by decide) (by decide)]; exact tup
  refine ⟨F1234.trans (F5.mono ND_ScD), ⟨x43, fun h1 => ?_⟩, ?_⟩
  · have key : (if ((1 ≤ ℓ ∧ ℓ ≤ 19 * 4 ^ Kof n) ∧ Prm.isComp t (p.kOf i) = true ∧
        vF p (tV (p.kOf i)) (p.bOf i) (p.xOf i) = true)
        then gP p (tG (p.kOf i)) t (p.xOf i) (p.aOf i) (p.bOf i) else (1, 2, 1, 0)) =
        flds (p.gate ℓ i) := by
      rw [gate_flds p ℓ i h1]
      by_cases hR : ℓ ≤ 19 * 4 ^ Kof n
      · have htt : t = (ℓ - 1) % 19 + 1 := by rw [← ht, if_pos ⟨h1, hR⟩]
        subst htt
        exact if_congr ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h1, h.1⟩, h.2⟩⟩ rfl rfl
      · rw [if_neg (fun h => hR h.1.2), if_neg (fun h => hR h.1)]
    rw [key] at tup5
    simp only [flds, Prod.mk.injEq] at tup5
    exact ⟨tup5.1, tup5.2.1, tup5.2.2.1, tup5.2.2.2, fun _ => v48⟩
  · have hT : s5.w 44 < 2 ^ W ∧ s5.w 45 < 2 ^ W ∧ s5.w 46 < 2 ^ W ∧ s5.w 47 < 2 ^ W := by
      have hG := gP_lt p (tG (p.kOf i)) t (p.xOf i) (p.aOf i) (p.bOf i) W hQ2 hg2 hWW hMW
        (Prm.aOf_lt p i) (Prm.bOf_lt p i) h16 (by omega)
      split_ifs at tup5 with hc
      · rw [← tup5] at hG; simp only at hG; exact hG
      · simp only [Prod.mk.injEq] at tup5
        rw [tup5.1, tup5.2.1, tup5.2.2.1, tup5.2.2.2]; omega
    intro j h1 h2
    rcases j with ⟨jv, hjv⟩
    simp only at h1 h2
    interval_cases jv
    · show s5.w 43 < _
      rw [x43]; cases isVec (p.kOf i) <;> simp <;> omega
    · exact hT.1
    · exact hT.2.1
    · exact hT.2.2.1
    · exact hT.2.2.2
    · show s5.w 48 < _
      rw [v48]; exact hHP
theorem dNodeP_ok (x : List Bool) (n b : ℕ) :
    Desc x (Wof n b) (Sof n) (InvC n b) dNodeP
      (fun st => st.w 40 ≤ (prmOf n b).vc.depth ∧ st.w 41 < (prmOf n b).vc.size (st.w 40))
      (fun st st' => st'.w 43 = ((prmOf n b).vc.vec (st.w 40) (st.w 41)).toNat ∧
        (1 ≤ st.w 40 → st'.w 44 = (prmOf n b).vc.fanin (st.w 40) (st.w 41) ∧
          st'.w 45 = (prmOf n b).vc.md (st.w 40) (st.w 41) ∧
          st'.w 46 = (prmOf n b).vc.ex (st.w 40) (st.w 41) ∧
          st'.w 47 = ((prmOf n b).vc.pol (st.w 40) (st.w 41)).toNat ∧
          ((prmOf n b).vc.vec (st.w 40) (st.w 41) = false →
            st'.w 48 = (prmOf n b).heapPos (st.w 40) (st.w 41)))) (cDof n b) := by
  refine wrap_desc (cb := (16 * Kof n + 8 * (prmOf n b).depth + 610) * opCost (Wof n b) (Sof n))
    (node_cost n b) ?_ ?_
  · intro st s s' h hs
    rw [h 43 (by decide) (by decide), h 44 (by decide) (by decide), h 45 (by decide) (by decide),
      h 46 (by decide) (by decide), h 47 (by decide) (by decide), h 48 (by decide) (by decide)]
    exact hs
  · intro st hI hpre hb
    exact dNodeB_fw st hI hpre.1 hpre.2 hb
end RC
end CS494S
end


