-- Prove2me | Definitions.hex_57.hex_35.Def_KCF_L31_C
-- name    : KCF_L31_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:10:38.191318+00:00
-- url     : https://prove2.me/theorems/5735061f-ffd8-5b07-80cb-b0b1d1355dd5
-- title:
--   Computing the size of the oracle region
-- statement:
--   A RAM routine computing the bit size $\sigma(x)$ of the input, the value $E=C(\sigma(x)+1)^d$ and the step $2^E+L+C_P+1$ that separates consecutive oracle calls in memory; $2^E$ bounds the register values of the decision algorithm.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_c7.hex_25.Def_KCF_L31_B

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem size_half (n : ℕ) : Nat.size (n / 2) = Nat.size n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have e : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
      have := Nat.bit_decide_mod_two_eq_one_shiftRight_one n
      simpa [Nat.shiftRight_one] using this
    have h := Nat.size_bit (b := decide (n % 2 = 1)) (n := n / 2) (by rw [e]; omega)
    rw [e] at h; omega

theorem eval_le_one_mul (p : Polynomial ℕ) (b : ℕ) :
    p.eval b ≤ p.eval 1 * (b + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range b, Polynomial.eval_eq_sum_range 1, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  have hi' : i ≤ p.natDegree := by simp at hi; omega
  calc b ^ i ≤ (b + 1) ^ i := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 1) ^ p.natDegree := Nat.pow_le_pow_right (by omega) hi'

def bsum (x : List ℤ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (1 + Nat.size (x.getD i 0).natAbs)

theorem bsum_length (x : List ℤ) : bsum x x.length = bitSize x := by
  induction x using List.reverseRecOn with
  | nil => simp [bsum, bitSize]
  | append_singleton l a ih =>
    rw [bitSize_append, ← ih]
    simp only [bsum, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp at hi
      rw [List.getD_append _ _ _ _ hi]
    · simp [bitSize]

theorem bsum_le (x : List ℤ) (j : ℕ) (hj : j ≤ x.length) : bsum x j ≤ bitSize x := by
  rw [← bsum_length]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

theorem bsum_succ (x : List ℤ) (j : ℕ) :
    bsum x (j + 1) = bsum x j + 1 + Nat.size (x.getD j 0).natAbs := by
  simp [bsum, Finset.sum_range_succ]; ring

def SZB : St := .seq (.asg 71 (.div (.v 71) (.c 2))) (.asg 72 (.add (.v 72) (.c 1)))
def SZP : St := .seq (.asg 71 (.rd (.add (.v 17) (.v 70))))
  (.seq (St.ifLe (.v 71) (.c (-1)) (.asg 71 (.sub (.c 0) (.v 71)))) (.asg 72 (.add (.v 72) (.c 1))))
def SZ1 : St := .seq SZP (.loop (.c 1) (.v 71) SZB)
def SZ : St := .seq (.asg 72 (.c 0)) (St.forL 70 (.v 16) SZ1)
def PW (d C : ℕ) : St := .seq (.asg 74 (.c 1))
  (.seq (St.forL 73 (.c d) (.asg 74 (.mul (.v 74) (.add (.v 72) (.c 1))))) (.asg 75 (.mul (.c C) (.v 74))))
def DB : St := .seq (.asg 76 (.c 1)) (St.forL 73 (.v 75) (.asg 76 (.mul (.c 2) (.v 76))))
def SETUP (d C CP : ℕ) : St :=
  .seq SZ (.seq (PW d C) (.seq DB (.asg 42 (.add (.add (.v 76) (.v 16)) (.c (CP + 1))))))

def FS (σ0 σ : ℕ → ℤ) : Prop := ∀ j, (j < 70 ∨ 76 < j) → σ j = σ0 j

theorem FS_upd {σ0 σ : ℕ → ℤ} (h : FS σ0 σ) (a : ℕ) (z : ℤ) (h1 : 70 ≤ a) (h2 : a ≤ 76) :
    FS σ0 (Function.update σ a z) := fun j hj => by
  rw [Function.update_of_ne (by omega)]; exact h j hj

section
variable {W : ℕ} {x : List ℤ} {σ0 : ℕ → ℤ}

theorem sz_ht (hP : PreS x σ0) (hW : bitSize x + 10 ≤ W) :
    SHT W SZ (· = σ0) (fun σ => (FS σ0 σ ∧ σ 72 = bitSize x) ∧ σ 70 = x.length)
      (forCost x.length 1 (SZP.cost + (1 + 1 + ((bitSize x + 1) * (SZB.cost + (1 + 1) + 2) + 2))) + 2) := by
  obtain ⟨h16, h17, h18, hin, hz⟩ := hP
  have hbW : bitSize x + 4 < 2 ^ W := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) hW) |>.trans_le' (by omega)
  have hLb : x.length ≤ bitSize x := length_le_bitSize x
  have hW0 : W ≠ 0 := by omega
  have h2W : 1024 * (x.length + 1) ≤ 2 ^ W := by
    have := Nat.lt_two_pow_self (n := x.length)
    have e : 2 ^ (x.length + 10) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add] at e; omega
  have s0 : SHT W (.asg 72 (.c 0)) (· = σ0) (fun σ => FS σ0 σ ∧ σ 72 = bsum x 0) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    exact ⟨by norm_num, by simp [Ex.ok], FS_upd (fun _ _ => rfl) _ _ (by norm_num) (by norm_num),
      by simp [Ex.eval, bsum]⟩
  have s1 := SHT.forL (W := W) (i := 70) (hi := .v 16) (body := SZ1)
    (P := fun σ => FS σ0 σ ∧ σ 72 = bsum x 0) x.length (fun j σ => FS σ0 σ ∧ σ 72 = bsum x j)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨hF, h72⟩ => ⟨FS_upd hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h72⟩)
    (fun j σ _ ⟨hF, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval, hF 16 (by norm_num), h16]⟩)
    (fun j σ z ⟨hF, h72⟩ => ⟨FS_upd hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h72⟩)
    (Tb := SZP.cost + (1 + 1 + ((bitSize x + 1) * (SZB.cost + (1 + 1) + 2) + 2)))
    (fun j hj => by
      obtain ⟨a, ha⟩ : ∃ a, a = x.getD j 0 := ⟨_, rfl⟩
      obtain ⟨S, hS⟩ : ∃ S, S = Nat.size a.natAbs := ⟨_, rfl⟩
      have hjb : bsum x (j + 1) ≤ bitSize x := bsum_le x (j + 1) hj
      rw [bsum_succ, ← ha, ← hS] at hjb
      have haW : a.natAbs < 2 ^ W :=
        lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hib : inBase x.length = 16 * x.length + 64 := rfl
      have haW' : (a.natAbs : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast haW
      let IZ : ℕ → (ℕ → ℤ) → Prop := fun k σ => FS σ0 σ ∧ σ 70 = j ∧ 0 ≤ σ 71 ∧
        σ 71 < 2 ^ W ∧ Nat.size (σ 71).toNat = k ∧ k ≤ S ∧ σ 72 + k = (bsum x j + 1 + S : ℕ)
      have p1 : SHT W SZP (fun σ => (FS σ0 σ ∧ σ 72 = bsum x j) ∧ σ 70 = j) (IZ S) SZP.cost := by
        apply SHT.of_wp (by simp [SZP, St.ifLe, St.dok, Ex.depth]) _ le_rfl
        rintro σ ⟨⟨hF, h72⟩, h70⟩
        have ev : σ ((σ 17 + σ 70).toNat) = a := by
          rw [hF 17 (by norm_num), h17, h70, tn, hF _ (by omega), hin j hj, ha]
        simp only [SZP, St.ifLe, wp, Ex.ok, Ex.eval, ev]
        refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by rw [hF 17 (by norm_num), h17, h70]; omega⟩,
          by rw [hF 17 (by norm_num), h17, h70]; omega⟩, ?_⟩
        rw [Function.update_self]
        refine ⟨by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), ?_, ?_⟩
        · intro hle
          refine ⟨by norm_num, ⟨by simp, by norm_num, by omega⟩, by norm_num,
            ⟨by norm_num, by simp <;> omega, by simp [Function.update_apply, h72]; omega⟩, ?_⟩
          refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, le_rfl, ?_⟩
          · simp only [Function.update_apply]; split_ifs <;> first | omega | exact hF i hi
          all_goals simp [Function.update_apply, h70, h72]
          all_goals first | omega | (rw [hS]; congr 1; omega) | (push_cast; ring) | (push_cast; omega) | skip
        · intro hle
          refine ⟨by norm_num, ⟨by norm_num, by simp <;> omega, by simp [Function.update_apply, h72]; omega⟩, ?_⟩
          refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, le_rfl, ?_⟩
          · simp only [Function.update_apply]; split_ifs <;> first | omega | exact hF i hi
          all_goals simp [Function.update_apply, h70, h72]
          all_goals first | omega | (rw [hS]; congr 1; omega) | (push_cast; ring) | (push_cast; omega) | skip
      have p2 := SHT.loop (W := W) (a := .c 1) (b := .v 71) (s := SZB) IZ (Tb := SZB.cost)
        (by simp [Ex.depth]) (by simp [Ex.depth])
        (fun k σ _ => ⟨by simp [Ex.ok]; omega, by simp [Ex.ok]⟩)
        (fun σ ⟨_, _, h0, _, hs, _⟩ => by
          simp only [Ex.eval]
          have : (σ 71).toNat = 0 := Nat.size_eq_zero.mp hs
          omega)
        (fun k σ ⟨_, _, h0, _, hs, _⟩ => by
          simp only [Ex.eval]
          by_contra hc
          have : (σ 71).toNat = 0 := by omega
          rw [this] at hs; simp at hs)
        (fun k => by
          apply SHT.of_wp (by simp [SZB, St.dok, Ex.depth]) _ le_rfl
          rintro σ ⟨hF, h70, h0, hlt, hs, hk, h72⟩
          simp only [SZB, wp, Ex.ok, Ex.eval]
          have hd0 : 0 ≤ σ 71 / 2 := Int.ediv_nonneg h0 (by norm_num)
          have hd1 : σ 71 / 2 ≤ σ 71 := Int.ediv_le_self _ h0
          have hb1 : ((σ 71 / 2).natAbs : ℤ) < (2 : ℤ) ^ W := by omega
          have hb2 : (σ 71 / 2).natAbs < 2 ^ W := by exact_mod_cast hb1
          refine ⟨by norm_num, ⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), hb2⟩, ?_⟩
          rw [Function.update_of_ne (by norm_num)]
          refine ⟨by norm_num, ⟨by norm_num, by (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega⟩, ?_⟩
          refine ⟨FS_upd (FS_upd hF _ _ (by norm_num) (by norm_num)) _ _ (by norm_num) (by norm_num),
            ?_, ?_, ?_, ?_, by omega, ?_⟩
          · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h70
          all_goals simp only [Function.update_of_ne (show (71:ℕ) ≠ 72 by norm_num),
            Function.update_self, Function.update_of_ne (show (72:ℕ) ≠ 71 by norm_num)]
          · omega
          · omega
          · have : (σ 71 / 2).toNat = (σ 71).toNat / 2 := by omega
            rw [this, size_half, hs]; omega
          · push_cast at h72 ⊢; linarith) S
      refine (SHT.seq p1 (p2.mono (fun σ h => h) ?_ le_rfl)).cost_le ?_
      · rintro σ ⟨hF, h70, _, _, _, _, h72⟩
        refine ⟨⟨hF, ?_⟩, h70⟩
        rw [bsum_succ, ← ha, ← hS]; push_cast at h72 ⊢; linarith
      · simp only [Ex.size]
        have : S ≤ bitSize x := by omega
        have := Nat.mul_le_mul_right (SZB.cost + (1 + 1) + 2) (show S ≤ bitSize x + 1 by omega)
        omega)
  refine (SHT.seq s0 (s1.mono (fun σ h => h) ?_ le_rfl)).cost_le ?_
  · rintro σ ⟨⟨hF, h72⟩, h70⟩
    exact ⟨⟨hF, by rw [h72, bsum_length]⟩, h70⟩
  · simp only [Ex.size]; omega

theorem lt_two_pow_of_le {a W : ℕ} (h : a + 1 ≤ W) : a + 1 < 2 ^ W :=
  lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) h) |>.trans_le' le_rfl
    |> fun h' => by have := Nat.lt_two_pow_self (n := W); omega

theorem pw_ht (d C : ℕ) (b : ℕ) (hC : 1 ≤ C) (hb : 1 ≤ b) (hW : C * (b + 1) ^ d + 10 ≤ W) :
    SHT W (PW d C) (fun σ => (FS σ0 σ ∧ σ 72 = b) ∧ σ 70 = x.length)
      (fun σ => FS σ0 σ ∧ σ 72 = b ∧ σ 75 = (C * (b + 1) ^ d : ℕ))
      (2 + forCost d 1 6 + 4) := by
  have hpd : ∀ j ≤ d, (b + 1) ^ j ≤ C * (b + 1) ^ d := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (Nat.le_mul_of_pos_left _ hC)
  have hE : C * (b + 1) ^ d + 2 < 2 ^ W := by
    have := Nat.lt_two_pow_self (n := W); omega
  have hd : d + 2 < 2 ^ W := by
    have h1 : d < (b + 1) ^ d := Nat.lt_pow_self (by omega)
    have := hpd d le_rfl; omega
  have s0 : SHT W (.asg 74 (.c 1)) (fun σ => (FS σ0 σ ∧ σ 72 = b) ∧ σ 70 = x.length)
      (fun σ => FS σ0 σ ∧ σ 72 = b ∧ σ 74 = ((b + 1) ^ 0 : ℕ)) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h72⟩, _⟩
    refine ⟨by norm_num, by simp [Ex.ok]; omega, FS_upd hF _ _ (by norm_num) (by norm_num), ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h72
    · simp [Ex.eval]
  have s1 := SHT.forL (W := W) (i := 73) (hi := .c d) (body := .asg 74 (.mul (.v 74) (.add (.v 72) (.c 1))))
    (P := fun σ => FS σ0 σ ∧ σ 72 = b ∧ σ 74 = ((b + 1) ^ 0 : ℕ)) d
    (fun j σ => FS σ0 σ ∧ σ 72 = b ∧ σ 74 = ((b + 1) ^ j : ℕ))
    (by norm_num) (by simp [Ex.depth]) hd
    (fun σ ⟨hF, h72, h74⟩ => ⟨FS_upd hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h72,
      by rw [Function.update_of_ne (by norm_num)]; exact h74⟩)
    (fun j σ hj _ => ⟨by simp [Ex.ok]; omega, by simp [Ex.eval]⟩)
    (fun j σ z ⟨hF, h72, h74⟩ => ⟨FS_upd hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h72,
      by rw [Function.update_of_ne (by norm_num)]; exact h74⟩)
    (fun j hj => by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨hF, h72, h74⟩, h73⟩
      have hp := hpd (j + 1) hj
      have e : ((b + 1) ^ j : ℕ) * (b + 1) = (b + 1) ^ (j + 1) := by ring
      have hp' : (b + 1) ^ j * (b + 1) < 2 ^ W := by rw [e]; omega
      refine ⟨by norm_num, ?_, ⟨FS_upd hF _ _ (by norm_num) (by norm_num), ?_, ?_⟩, ?_⟩
      · simp only [Ex.ok, Ex.eval, h74, h72]
        have hb1 : b + 1 < 2 ^ W := by
          have : b + 1 ≤ (b + 1) ^ (j + 1) := Nat.le_self_pow (by omega) _
          omega
        have hb2 : ((b : ℤ) + 1).natAbs < 2 ^ W := by
          rw [show ((b : ℤ) + 1) = ((b + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; exact hb1
        refine ⟨by norm_num, ⟨by norm_num, by simp; omega, hb2⟩, ?_⟩
        rw [show ((((b + 1) ^ j : ℕ) : ℤ) * ((b : ℤ) + 1)) = (((b + 1) ^ j * (b + 1) : ℕ) : ℤ) by
          push_cast; ring, Int.natAbs_natCast]; exact hp'
      · rw [Function.update_of_ne (by norm_num)]; exact h72
      · simp only [Function.update_self, Ex.eval, h74, h72]; push_cast; ring
      · rw [Function.update_of_ne (by norm_num)]; exact h73)
  have s2 : SHT W (.asg 75 (.mul (.c C) (.v 74)))
      (fun σ => (FS σ0 σ ∧ σ 72 = b ∧ σ 74 = ((b + 1) ^ d : ℕ)) ∧ σ 73 = d)
      (fun σ => FS σ0 σ ∧ σ 72 = b ∧ σ 75 = (C * (b + 1) ^ d : ℕ)) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h72, h74⟩, _⟩
    refine ⟨by norm_num, ?_, FS_upd hF _ _ (by norm_num) (by norm_num), ?_, ?_⟩
    · simp only [Ex.ok, Ex.eval, h74]
      have hpos : 1 ≤ (b + 1) ^ d := Nat.one_le_pow _ _ (by omega)
      have hCle : C ≤ C * (b + 1) ^ d := Nat.le_mul_of_pos_right _ hpos
      refine ⟨by simp; omega, by norm_num, ?_⟩
      rw [show ((C : ℤ) * (((b + 1) ^ d : ℕ) : ℤ)) = ((C * (b + 1) ^ d : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]; omega
    · rw [Function.update_of_ne (by norm_num)]; exact h72
    · simp only [Function.update_self, Ex.eval, h74]; push_cast; ring
  exact (SHT.seq s0 (SHT.seq s1 s2)).cost_le (by simp only [forCost, Ex.size]; omega)

theorem db_ht (E : ℕ) (b : ℕ) (hW : E + 10 ≤ W) :
    SHT W DB (fun σ => FS σ0 σ ∧ σ 72 = b ∧ σ 75 = (E : ℕ))
      (fun σ => FS σ0 σ ∧ σ 76 = ((2 ^ E : ℕ) : ℤ)) (2 + forCost E 1 4) := by
  have hE : ∀ j ≤ E, 2 * 2 ^ j < 2 ^ W := fun j hj => by
    rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hE2 : E + 2 < 2 ^ W := by
    have := Nat.lt_two_pow_self (n := E + 2)
    have : 2 ^ (E + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have s0 : SHT W (.asg 76 (.c 1)) (fun σ => FS σ0 σ ∧ σ 72 = b ∧ σ 75 = (E : ℕ))
      (fun σ => FS σ0 σ ∧ σ 75 = (E : ℕ) ∧ σ 76 = ((2 ^ 0 : ℕ) : ℤ)) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, _, h75⟩
    refine ⟨by norm_num, by simp [Ex.ok]; omega, FS_upd hF _ _ (by norm_num) (by norm_num), ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h75
    · simp [Ex.eval]
  have s1 := SHT.forL (W := W) (i := 73) (hi := .v 75) (body := .asg 76 (.mul (.c 2) (.v 76)))
    (P := fun σ => FS σ0 σ ∧ σ 75 = (E : ℕ) ∧ σ 76 = ((2 ^ 0 : ℕ) : ℤ)) E
    (fun j σ => FS σ0 σ ∧ σ 75 = (E : ℕ) ∧ σ 76 = ((2 ^ j : ℕ) : ℤ))
    (by norm_num) (by simp [Ex.depth]) hE2
    (fun σ ⟨hF, h75, h76⟩ => ⟨FS_upd hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h75,
      by rw [Function.update_of_ne (by norm_num)]; exact h76⟩)
    (fun j σ hj ⟨_, h75, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval, h75]⟩)
    (fun j σ z ⟨hF, h75, h76⟩ => ⟨FS_upd hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h75,
      by rw [Function.update_of_ne (by norm_num)]; exact h76⟩)
    (fun j hj => by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨hF, h75, h76⟩, h73⟩
      have hp := hE j (by omega)
      refine ⟨by norm_num, ?_, ⟨FS_upd hF _ _ (by norm_num) (by norm_num), ?_, ?_⟩, ?_⟩
      · simp only [Ex.ok, Ex.eval, h76]
        refine ⟨by simp; omega, by norm_num, ?_⟩
        rw [show ((2 : ℤ) * ((2 ^ j : ℕ) : ℤ)) = ((2 * 2 ^ j : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]; exact hp
      · rw [Function.update_of_ne (by norm_num)]; exact h75
      · simp only [Function.update_self, Ex.eval, h76]; push_cast; ring
      · rw [Function.update_of_ne (by norm_num)]; exact h73)
  exact (SHT.seq s0 (s1.mono (fun σ h => h) (fun σ ⟨⟨hF, _, h76⟩, _⟩ => ⟨hF, h76⟩) le_rfl)).cost_le
    (by simp [Ex.size])

def CSETUP (L b d E : ℕ) : ℕ :=
  (forCost L 1 (SZP.cost + (1 + 1 + ((b + 1) * (SZB.cost + (1 + 1) + 2) + 2))) + 2) +
  ((2 + forCost d 1 6 + 4) + ((2 + forCost E 1 4) + 6))

theorem setup_ht (d C CP : ℕ) (hP : PreS x σ0) (hx : 1 ≤ x.length) (hC : 1 ≤ C)
    (hW : C * (bitSize x + 1) ^ d + bitSize x + CP + 10 ≤ W) :
    SHT W (SETUP d C CP) (· = σ0)
      (fun σ => (∀ j, j ≠ 42 → (j < 70 ∨ 76 < j) → σ j = σ0 j) ∧
        σ 42 = ((2 ^ (C * (bitSize x + 1) ^ d) + x.length + CP + 1 : ℕ) : ℤ))
      (CSETUP x.length (bitSize x) d (C * (bitSize x + 1) ^ d)) := by
  have h16 := hP.1
  have hLb : x.length ≤ bitSize x := length_le_bitSize x
  obtain ⟨E, hE⟩ : ∃ E, E = C * (bitSize x + 1) ^ d := ⟨_, rfl⟩
  rw [← hE]
  have hEW : 2 ^ E + x.length + CP + 1 < 2 ^ W := by
    have h1 : 2 ^ (E + (bitSize x + CP + 10)) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add] at h1
    have h2 := Nat.lt_two_pow_self (n := bitSize x + CP + 10)
    have h3 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have h4 : 2 ^ E + 2 ^ (bitSize x + CP + 10) ≤ 2 ^ E * 2 ^ (bitSize x + CP + 10) + 1 := by
      have h5 : 1 ≤ 2 ^ (bitSize x + CP + 10) := Nat.one_le_two_pow
      nlinarith
    omega
  have hCP : CP + 1 < 2 ^ W := by have := Nat.one_le_two_pow (n := E); omega
  have a1 := sz_ht hP (W := W) (by omega)
  have a2 := pw_ht (σ0 := σ0) (x := x) (W := W) d C (bitSize x) hC (by omega) (by omega)
  have a3 := db_ht (σ0 := σ0) (W := W) E (bitSize x) (by omega)
  have a4 : SHT W (.asg 42 (.add (.add (.v 76) (.v 16)) (.c (CP + 1))))
      (fun σ => FS σ0 σ ∧ σ 76 = ((2 ^ E : ℕ) : ℤ))
      (fun σ => (∀ j, j ≠ 42 → (j < 70 ∨ 76 < j) → σ j = σ0 j) ∧
        σ 42 = ((2 ^ E + x.length + CP + 1 : ℕ) : ℤ)) 6 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h76⟩
    have e16 : σ 16 = x.length := (hF 16 (by norm_num)).trans h16
    simp only [Ex.ok, Ex.eval, h76, e16]
    have q1 : (((2 ^ E : ℕ) : ℤ) + (x.length : ℤ)).natAbs < 2 ^ W := by
      rw [show (((2 ^ E : ℕ) : ℤ) + (x.length : ℤ)) = ((2 ^ E + x.length : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]; omega
    have q2 : (((2 ^ E : ℕ) : ℤ) + (x.length : ℤ) + ((CP + 1 : ℕ) : ℤ)).natAbs < 2 ^ W := by
      rw [show (((2 ^ E : ℕ) : ℤ) + (x.length : ℤ) + ((CP + 1 : ℕ) : ℤ)) =
        ((2 ^ E + x.length + CP + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
    have q3 : ((CP + 1 : ℕ) : ℤ).natAbs < 2 ^ W := by
      rw [Int.natAbs_natCast]; exact hCP
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, q1⟩, q3, q2⟩,
      fun j hj hj' => ?_, ?_⟩
    · rw [Function.update_of_ne hj]; exact hF j hj'
    · rw [Function.update_self]; push_cast; ring
  refine (SHT.seq a1 (SHT.seq (a2.mono (fun σ h => h) (fun σ ⟨hF, h72, h75⟩ => ⟨hF, h72, by
    rw [h75, hE]⟩) le_rfl) (SHT.seq a3 a4))).cost_le ?_
  simp only [CSETUP]; omega

end

end KColoringFaster.ListBootstrap.L31


