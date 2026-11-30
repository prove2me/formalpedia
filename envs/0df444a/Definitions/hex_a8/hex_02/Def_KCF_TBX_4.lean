-- Prove2me | Definitions.hex_a8.hex_02.Def_KCF_TBX_4
-- name    : KCF_TBX_4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:29:05.632885+00:00
-- url     : https://prove2.me/theorems/a802cb33-8979-4b49-9bd4-d3e48b1e5117
-- title:
--   Two-block coloring IV: the whole program and its cost
-- statement:
--   The whole deterministic RAM program for Theorem 3.7: it parses $n$ and $|P|$, runs the per-side routine for $Q$ and for $R$, enumerates the masks of the $Q$-side and writes the one-element output $[1]$ on yes-instances and $[0]$ on no-instances. Its correctness from the input layout, a bound $\mathrm{cost}\le M^{14}(2^{|D_Q|}+2^{|D_R|})$ with $M=8\sigma+200$ linear in the encoding size $\sigma$, a sufficient word size polynomial in $\sigma$, and the identities $|D_Q|=|\bigcup_{c\in Q}V_c|$, $|D_R|=|\bigcup_{c\in P\setminus Q}V_c|$.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2 that implements the algorithm of Theorem 3.7; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.3, Theorem 3.7 (Two-block restricted coloring), p. 11

import Mathlib
import Definitions.hex_4b.hex_f3.Def_KCF_TBX_3

section
open Classical Finset

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.IE CongruencyTU KColoringFaster.RAM

variable (I : TwoBlockInstance)

def PARSE : St := St.seqs [.asg 20 (.rd (.v 17)), .asg 21 (.rd (.add (.add (.v 17) (.c 1)) (.mul (.v 20) (.v 20)))),
  .asg 23 (.add (.v 18) (.c 200)), .asg 24 (.c 1)]
def COPY1 : St := St.seqs [.asg 71 (.v 45), .asg 72 (.v 26), .asg 73 (.v 34), .asg 24 (.c 0)]
def COPY2 : St := .seq (.asg 74 (.v 45)) (.asg 75 (.v 26))
def OUTP : St := St.seqs [.wr (.v 23) (.c 1), .wr (.add (.v 23) (.c 1)) (.v 76), .asg 19 (.v 23)]
def MAIN : St := .seq PARSE (.seq SIDE (.seq COPY1 (.seq SIDE (.seq COPY2 (.seq ENUM OUTP)))))

noncomputable def MAINc (n m dQ dR : ℕ) : ℕ := PARSE.cost + (SIDEc n m dQ + (COPY1.cost + (SIDEc n m dR +
  (COPY2.cost + (ENUMc n dQ + OUTP.cost)))))

def roomT (n m L : ℕ) : ℕ := roomS n m (16 * L + 64 + L + 200 + 4 * n + m + 2 * 2 ^ n)

set_option maxHeartbeats 4000000 in
theorem main_ht {W : ℕ} (hW : 4 * roomT I.n (np I) (xL I) < 2 ^ W) :
    SHT W MAIN (PreS (encTwoBlock I)) (fun σ => PostS W [if I.Yes then 1 else 0] σ)
      (MAINc I.n (np I) (SD I 1).card (SD I 0).card) := by
  apply SHT_of_forall
  rintro σ0 ⟨h16, h17, h18, hin, hz⟩
  have hiB := iB_ge I; have hxl := xL_ge I; have hnp := np_le I
  have eiB : iB I = 16 * xL I + 64 := rfl
  have h17' : σ0 17 = (iB I : ℤ) := h17
  have h18' : σ0 18 = ((iB I + xL I : ℕ) : ℤ) := by rw [h18]; push_cast; rfl
  have hin' : ∀ j < xL I, σ0 (iB I + j) = (encTwoBlock I).getD j 0 := hin
  have hz' : ∀ a, iB I + xL I ≤ a → σ0 a = 0 := hz
  have hQ0 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hdQ : 2 ^ (SD I 1).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) (card_le_n I (SD_sub I 1))
  have hdR : 2 ^ (SD I 0).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) (card_le_n I (SD_sub I 0))
  have hP1 : 1 ≤ 2 ^ (SD I 1).card := Nat.one_le_two_pow
  have hP0 : 1 ≤ 2 ^ (SD I 0).card := Nat.one_le_two_pow
  unfold roomT roomS at hW
  rw [← eiB] at hW
  have hRW : iB I + xL I + 200 + 9 * I.n + 2 * np I + 8 * 2 ^ I.n + 16 < 2 ^ W := by
    generalize (2 ^ I.n) ^ (np I + 1) = Z at hW; omega
  have hnn : I.n * I.n + 2 ≤ xL I := by omega

  let F1 := iB I + xL I + 200
  let R1 : (ℕ → ℤ) → Prop := fun σ =>
    (∀ a, ¬ (a = 20 ∨ a = 21 ∨ a = 23 ∨ a = 24) → σ a = σ0 a) ∧ σ 20 = I.n ∧ σ 21 = np I ∧
      σ 23 = (F1 : ℤ) ∧ σ 24 = 1
  have s1 : SHT W PARSE (· = σ0) R1 PARSE.cost := by
    apply SHT.of_wp (by simp [PARSE, St.seqs, St.dok, Ex.depth]) _ le_rfl
    rintro σ rfl
    have v0 : σ (iB I) = I.n := by rw [show iB I = iB I + 0 by rfl, hin' 0 (by omega)]; exact tb_n I
    have v1 : σ (iB I + (1 + I.n * I.n)) = np I := by rw [hin' _ (by omega)]; exact tb_np I
    have a1 : ((iB I : ℤ) + 1 + (I.n : ℤ) * (I.n : ℤ)).toNat = iB I + (1 + I.n * I.n) := by
      rw [show (iB I : ℤ) + 1 + (I.n : ℤ) * (I.n : ℤ) = ((iB I + (1 + I.n * I.n) : ℕ) : ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
    simp only [PARSE, St.seqs, wp, Ex.ok, Ex.eval, Function.update_apply]
    norm_num [h17', h18', v0]
    rw [a1, if_neg (by omega), v1]
    have hW0 : W ≠ 0 := by rintro rfl; simp at hRW
    have hnn' : ((I.n : ℤ) * I.n) = ((I.n * I.n : ℕ) : ℤ) := by push_cast; ring
    rw [hnn']
    have hsq : I.n * I.n + 2 ≤ xL I := hnn
    generalize I.n * I.n = NN at hsq ⊢
    refine ⟨by omega, ⟨⟨⟨hW0, by omega⟩, by omega, by omega⟩, by omega⟩, ⟨by omega, by omega⟩, hW0, ?_⟩
    refine ⟨fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    all_goals simp [Function.update_apply, F1]
  unfold MAIN
  refine SHT.seq s1 ?_
  apply SHT_of_forall
  rintro σ1 ⟨hf1, r20, r21, r23, r24⟩
  have hE1 : Env I σ1 := ⟨by rw [hf1 17 (by omega)]; exact h17',
    fun j hj => by rw [hf1 _ (by omega)]; exact hin' j hj, r20, r21⟩
  have hSP1 : SPre I W σ1 1 F1 := ⟨hE1, r23, r24, le_rfl,
    fun a ha => by rw [hf1 a (by omega)]; exact hz' a (by omega),
    by unfold roomS; generalize (2 ^ I.n) ^ (np I + 1) = Z at hW ⊢; omega⟩
  refine SHT.seq (side_ht I σ1 1 F1 hSP1) ?_
  apply SHT_of_forall
  rintro σ2 ⟨hf2, s23, s45, s26, s34, spw, sgt⟩
  have hf2' : ∀ a, ¬ ((22 ≤ a ∧ a ≤ 70) ∨ (F1 ≤ a ∧ a < F1 + 4 * I.n + np I + 2 ^ (SD I 1).card +
      2 ^ (SD I 1).card)) → σ2 a = σ1 a := hf2
  have s23' : σ2 23 = ((F1 + 4 * I.n + np I + 2 ^ (SD I 1).card + 2 ^ (SD I 1).card : ℕ) : ℤ) := s23
  have s45' : σ2 45 = ((F1 + 4 * I.n + np I + 2 ^ (SD I 1).card : ℕ) : ℤ) := s45
  have sgt' : ∀ Y < 2 ^ (SD I 1).card, σ2 (F1 + 4 * I.n + np I + 2 ^ (SD I 1).card + Y) =
      cnt (locA I 1) (locD I 1) (np I) (SD I 1).card (bits Y) := sgt

  let F0 := F1 + 4 * I.n + np I + 2 ^ (SD I 1).card + 2 ^ (SD I 1).card
  let R3 : (ℕ → ℤ) → Prop := fun σ =>
    (∀ a, ¬ ((71 ≤ a ∧ a ≤ 73) ∨ a = 24) → σ a = σ2 a) ∧
      σ 71 = ((F1 + 4 * I.n + np I + 2 ^ (SD I 1).card : ℕ) : ℤ) ∧ σ 72 = ((F1 + I.n : ℕ) : ℤ) ∧
      σ 73 = ((2 ^ (SD I 1).card : ℕ) : ℤ) ∧ σ 24 = 0
  refine SHT.seq (SHT.of_wp (Q := R3) (by simp [COPY1, St.seqs, St.dok, Ex.depth]) ?_ le_rfl) ?_
  · rintro σ rfl
    simp only [COPY1, St.seqs, wp, Ex.ok, Ex.eval]
    simp only [R3]
    repeat' apply And.intro
    all_goals first
      | (norm_num; done)
      | (intro a ha; simp only [Function.update_apply]
         rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
      | (simp only [Function.update_apply]; norm_num [s45', s26, s34])
  apply SHT_of_forall
  rintro σ3 ⟨hf3, c71, c72, c73, c24⟩
  have b3 : ∀ a, ¬ ((71 ≤ a ∧ a ≤ 73) ∨ a = 24) → ¬ ((22 ≤ a ∧ a ≤ 70) ∨ (F1 ≤ a ∧ a < F0)) →
      ¬ (a = 20 ∨ a = 21 ∨ a = 23 ∨ a = 24) → σ3 a = σ0 a :=
    fun a h1 h2 h3 => by rw [hf3 a h1, hf2' a h2, hf1 a h3]
  have hE3 : Env I σ3 := Env.transfer I hE1 (fun a ha => by
    unfold EnvC at ha; rw [hf3 a (by omega), hf2' a (by omega)])
  have hSP0 : SPre I W σ3 0 F0 := ⟨hE3, by rw [hf3 23 (by omega), s23'], c24, by omega,
    fun a ha => by rw [b3 a (by omega) (by omega) (by omega)]; exact hz' a (by omega),
    by unfold roomS; generalize (2 ^ I.n) ^ (np I + 1) = Z at hW ⊢; omega⟩
  refine SHT.seq (side_ht I σ3 0 F0 hSP0) ?_
  apply SHT_of_forall
  rintro σ4 ⟨hf4, t23, t45, t26, t34, tpw, tgt⟩
  have hf4' : ∀ a, ¬ ((22 ≤ a ∧ a ≤ 70) ∨ (F0 ≤ a ∧ a < F0 + 4 * I.n + np I + 2 ^ (SD I 0).card +
      2 ^ (SD I 0).card)) → σ4 a = σ3 a := hf4
  have t23' : σ4 23 = ((F0 + 4 * I.n + np I + 2 ^ (SD I 0).card + 2 ^ (SD I 0).card : ℕ) : ℤ) := t23
  have t45' : σ4 45 = ((F0 + 4 * I.n + np I + 2 ^ (SD I 0).card : ℕ) : ℤ) := t45
  have tgt' : ∀ Y < 2 ^ (SD I 0).card, σ4 (F0 + 4 * I.n + np I + 2 ^ (SD I 0).card + Y) =
      cnt (locA I 0) (locD I 0) (np I) (SD I 0).card (bits Y) := tgt

  let R5 : (ℕ → ℤ) → Prop := fun σ =>
    (∀ a, ¬ (a = 74 ∨ a = 75) → σ a = σ4 a) ∧
      σ 74 = ((F0 + 4 * I.n + np I + 2 ^ (SD I 0).card : ℕ) : ℤ) ∧ σ 75 = ((F0 + I.n : ℕ) : ℤ)
  refine SHT.seq (SHT.of_wp (Q := R5) (by simp [COPY2, St.dok, Ex.depth]) ?_ le_rfl) ?_
  · rintro σ rfl
    simp only [COPY2, wp, Ex.ok, Ex.eval]
    simp only [R5]
    repeat' apply And.intro
    all_goals first
      | (norm_num; done)
      | (intro a ha; simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)])
      | (simp only [Function.update_apply]; norm_num [t45', t26])
  apply SHT_of_forall
  rintro σ5 ⟨hf5, c74, c75⟩

  have b5 : ∀ a, ¬ (a = 74 ∨ a = 75) → ¬ ((22 ≤ a ∧ a ≤ 70) ∨ (F0 ≤ a ∧ a < F0 + 4 * I.n + np I +
      2 ^ (SD I 0).card + 2 ^ (SD I 0).card)) → σ5 a = σ3 a :=
    fun a h1 h2 => by rw [hf5 a h1, hf4' a h2]
  have hEB : EB I W σ5 (F1 + 4 * I.n + np I + 2 ^ (SD I 1).card) (F1 + I.n)
      (F0 + 4 * I.n + np I + 2 ^ (SD I 0).card) (F0 + I.n) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun u hu => ?_, fun u hu => ?_, fun Y hY => ?_, fun Y hY => ?_, ?_, ?_⟩
    · rw [b5 20 (by omega) (by omega)]; exact hE3.h20
    · rw [b5 71 (by omega) (by omega)]; exact c71
    · rw [b5 72 (by omega) (by omega)]; exact c72
    · rw [b5 73 (by omega) (by omega)]; exact c73
    · exact c74
    · exact c75
    · rw [b5 _ (by omega) (by omega), hf3 _ (by omega)]; exact spw u hu
    · rw [hf5 _ (by omega)]; exact tpw u hu
    · rw [b5 _ (by omega) (by omega), hf3 _ (by omega)]; exact sgt' Y hY
    · rw [hf5 _ (by omega)]; exact tgt' Y hY
    · omega
    · generalize (2 ^ I.n) ^ (np I + 1) = Z at hW; omega
  refine SHT.seq (enum_ht I σ5 hEB) ?_
  apply SHT_of_forall
  rintro σ6 ⟨hf6, a76⟩

  have u23 : σ6 23 = ((F0 + 4 * I.n + np I + 2 ^ (SD I 0).card + 2 ^ (SD I 0).card : ℕ) : ℤ) := by
    rw [hf6 23 (by omega), hf5 23 (by omega), t23']
  apply SHT.of_wp (by simp [OUTP, St.seqs, St.dok, Ex.depth]) _ le_rfl
  rintro σ rfl
  simp only [OUTP, St.seqs, wp, Ex.ok, Ex.eval, Function.update_apply]
  generalize hB : F0 + 4 * I.n + np I + 2 ^ (SD I 0).card + 2 ^ (SD I 0).card = B at u23
  have hBl : 296 ≤ B := by omega
  have hBW : 2 * B + 16 < 2 ^ W := by
    rw [← hB]; generalize (2 ^ I.n) ^ (np I + 1) = Z at hW; omega
  have eB : ((B : ℤ)).toNat = B := Int.toNat_natCast B
  have eB1 : ((B : ℤ) + 1).toNat = B + 1 := by omega
  simp only [u23, eB, eB1]
  norm_num
  have n23 : ¬ (23 = B) := by omega
  have n76 : ¬ (76 = B) := by omega
  have n23' : ¬ (23 = B + 1) := by omega
  have hW0 : W ≠ 0 := by rintro rfl; simp at hRW
  simp only [n23, n76, if_false, eB1, n23', a76]
  refine ⟨hW0, by omega, ⟨hW0, by omega⟩, by omega, ?_⟩
  refine ⟨B, ?_, by simp; omega, by omega, hBW, ?_, ?_⟩
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; simp
  · intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    rw [Function.update_of_ne (by omega), show B + 1 + 0 = B + 1 by rfl, Function.update_self]
    simp

end KColoringFaster.TB
end

section
open Classical Finset

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.IE CongruencyTU KColoringFaster.RAM

theorem fcY (M Y a k N S Tb : ℕ) (hM : 64 ≤ M) (hY : 1 ≤ Y) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hN : N ≤ M ^ a) (hS : S ≤ M) (hT : Tb ≤ M ^ k * Y) : forCost N S Tb ≤ M ^ (a + k + 1) * Y := by
  obtain ⟨A, hA⟩ : ∃ A, A = M ^ a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = M ^ k * Y := ⟨_, rfl⟩
  have hA1 : M ≤ A := by rw [hA]; exact Nat.le_self_pow (by omega) M
  have hB1 : M ≤ B := by
    rw [hB]; exact (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ (by omega))
  have e : M ^ (a + k + 1) * Y = A * B * M := by rw [hA, hB]; ring
  rw [e]
  unfold forCost
  have h1 : N * (Tb + 4 + (1 + (S + 2)) + 2) ≤ A * (B + M + 9) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : A * (B + M + 9) = A * B + A * M + 9 * A := by ring
  have h3 : 64 * (A * B) ≤ A * B * M := by rw [mul_comm 64]; exact Nat.mul_le_mul_left _ hM
  have h4 : A * M ≤ A * B := Nat.mul_le_mul_left _ hB1
  have h5 : M * M ≤ A * M := Nat.mul_le_mul_right _ hA1
  have h6 : 64 * M ≤ M * M := Nat.mul_le_mul_right _ hM
  have h7 : A * 64 ≤ A * M := Nat.mul_le_mul_left _ hM
  omega

theorem fcE (M N S Tb k : ℕ) (hM : 64 ≤ M) (hN : 1 ≤ N) (hk : 1 ≤ k) (hS : S ≤ M) (hT : Tb ≤ M ^ k) :
    forCost N S Tb ≤ M ^ (k + 1) * N := by
  obtain ⟨A, hA⟩ : ∃ A, A = M ^ k := ⟨_, rfl⟩
  have hA1 : M ≤ A := by rw [hA]; exact Nat.le_self_pow (by omega) M
  rw [← hA] at hT
  have e : M ^ (k + 1) * N = A * M * N := by rw [hA, pow_succ]
  rw [e]
  unfold forCost
  have h1 : N * (Tb + 4 + (1 + (S + 2)) + 2) ≤ N * (A + M + 9) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 1 * (M + 7) ≤ N * (M + 7) := Nat.mul_le_mul_right _ hN
  have h3 : N * (A + M + 9) + N * (M + 7) = N * (A + 2 * M + 16) := by ring
  have h4 : N * (A + 2 * M + 16) ≤ N * (4 * A) := Nat.mul_le_mul_left _ (by omega)
  have h5 : N * (4 * A) ≤ A * M * N := by
    rw [show A * M * N = N * (A * M) by ring]; exact Nat.mul_le_mul_left _ (by nlinarith)
  omega

theorem absorb (M Y k X c : ℕ) (hM : 64 ≤ M) (hY : 1 ≤ Y) (hX : X ≤ M ^ k * Y) (hc : c ≤ 63) :
    X + c ≤ M ^ (k + 1) * Y := by
  have h1 : 1 ≤ M ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ M ^ k * Y := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : M ^ (k + 1) * Y = M * (M ^ k * Y) := by rw [pow_succ]; ring
  rw [e]
  have : 64 * (M ^ k * Y) ≤ M * (M ^ k * Y) := Nat.mul_le_mul_right _ hM
  omega

theorem powmono (M Y k k' : ℕ) (hM : 1 ≤ M) (h : k ≤ k') : M ^ k * Y ≤ M ^ k' * Y :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM h)

theorem sidec_bound (M n m d : ℕ) (hM : 64 ≤ M) (hn : n ≤ M) (hm : m ≤ M) (hd : d ≤ M) :
    SIDEc n m d ≤ M ^ 12 * 2 ^ d := by
  have hY : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hM1 : 1 ≤ M := by omega
  have p1 : ∀ c, c ≤ 63 → c ≤ M ^ 1 * 1 := fun c hc => by simp; omega
  have hn' : n ≤ M ^ 1 := by simpa using hn
  have hm' : m ≤ M ^ 1 := by simpa using hm
  have hd' : d ≤ M ^ 1 := by simpa using hd

  have c1 : MBLKc n ≤ M ^ 4 * 1 := by
    have : _ ≤ M ^ 3 * 1 := fcY M 1 1 1 n 1 MEL.cost hM le_rfl le_rfl le_rfl hn' (by omega) (p1 _ (by decide))
    have : _ ≤ M ^ 4 * 1 := absorb M 1 3 _ 28 hM le_rfl this (by norm_num)
    unfold MBLKc; omega
  have c2 : MARKc n m ≤ M ^ 7 * 1 := by
    have : _ ≤ M ^ 6 * 1 := fcY M 1 1 4 m 1 (MBLKc n) hM le_rfl le_rfl (by norm_num) hm' (by omega) c1
    have : _ ≤ M ^ 7 * 1 := absorb M 1 6 _ 6 hM le_rfl this (by norm_num)
    unfold MARKc; omega
  have c3 : SCANc n ≤ M ^ 4 * 1 := by
    have : _ ≤ M ^ 3 * 1 := fcY M 1 1 1 n 1 SBc hM le_rfl le_rfl le_rfl hn' (by omega) (p1 _ (by decide))
    have : _ ≤ M ^ 4 * 1 := absorb M 1 3 _ 4 hM le_rfl this (by norm_num)
    unfold SCANc; omega
  have c4 : NBPc n ≤ M ^ 6 * 1 := by
    have h1 : _ ≤ M ^ 3 * 1 := fcY M 1 1 1 n 1 NBIc hM le_rfl le_rfl le_rfl hn' (by omega) (p1 _ (by decide))
    have h2 : _ ≤ M ^ 4 * 1 := absorb M 1 3 _ 9 hM le_rfl h1 (by norm_num)
    have h3 : NBOc n ≤ M ^ 4 * 1 := by unfold NBOc; omega
    exact fcY M 1 1 4 n 1 (NBOc n) hM le_rfl le_rfl (by norm_num) hn' (by omega) h3
  have c5 : DMPc n m ≤ M ^ 7 * 1 := by
    have h1 : _ ≤ M ^ 3 * 1 := fcY M 1 1 1 n 1 DME.cost hM le_rfl le_rfl le_rfl hn' (by omega) (p1 _ (by decide))
    have h2 : _ ≤ M ^ 4 * 1 := absorb M 1 3 _ 40 hM le_rfl h1 (by norm_num)
    have h3 : DMBc n ≤ M ^ 4 * 1 := by unfold DMBc; omega
    have h4 : _ ≤ M ^ 6 * 1 := fcY M 1 1 4 m 1 (DMBc n) hM le_rfl le_rfl (by norm_num) hm' (by omega) h3
    have h5 : _ ≤ M ^ 7 * 1 := absorb M 1 6 _ 6 hM le_rfl h4 (by norm_num)
    unfold DMPc; omega

  have c6 : INDc d ≤ M ^ 10 * 2 ^ d := by
    have h1 : _ ≤ M ^ 3 * 1 := fcY M 1 1 1 d 1 (BITB ANDNE).cost hM le_rfl le_rfl le_rfl hd' (by omega) (p1 _ (by decide))
    have h2 : _ ≤ M ^ 4 * 1 := absorb M 1 3 _ 26 hM le_rfl h1 (by norm_num)
    have h3 : INDBc d ≤ M ^ 4 := by
      unfold INDBc; rw [show INDB1.cost = 7 from rfl, show INDB2.cost = 15 from rfl]; simp at h2; omega
    have h4 : _ ≤ M ^ 5 * (2 ^ d) := fcE M (2 ^ d) 1 (INDBc d) 4 hM hY (by norm_num) (by omega) h3
    have h5 : _ ≤ M ^ 6 * (2 ^ d) := absorb M (2 ^ d) 5 _ 4 hM hY h4 (by norm_num)
    have h6 : _ ≤ M ^ 8 * (2 ^ d) := fcY M (2 ^ d) 1 6 d 1 _ hM hY le_rfl (by norm_num) hd' (by omega) h5
    have h7 : _ ≤ M ^ 9 * (2 ^ d) := absorb M (2 ^ d) 8 _ 5 hM hY h6 (by norm_num)
    have h8 := powmono M (2 ^ d) 9 10 (by omega) (by norm_num)
    unfold INDc; omega
  have c7 : GTc d m ≤ M ^ 9 * 2 ^ d := by
    have h1 : _ ≤ M ^ 3 * 1 := fcY M 1 1 1 d 1 (BITB ANDE).cost hM le_rfl le_rfl le_rfl hd' (by omega) (p1 _ (by decide))
    have h2 : _ ≤ M ^ 4 * 1 := absorb M 1 3 _ 18 hM le_rfl h1 (by norm_num)
    have h3 : GB2c d ≤ M ^ 4 * 1 := by unfold GB2c; omega
    have h4 : _ ≤ M ^ 6 * 1 := fcY M 1 1 4 m 1 (GB2c d) hM le_rfl le_rfl (by norm_num) hm' (by omega) h3
    have h5 : _ ≤ M ^ 7 * 1 := absorb M 1 6 _ 9 hM le_rfl h4 (by norm_num)
    have h6 : GBc d m ≤ M ^ 7 := by unfold GBc; simp at h5; omega
    have h7 : _ ≤ M ^ 8 * (2 ^ d) := fcE M (2 ^ d) 1 (GBc d m) 7 hM hY (by norm_num) (by omega) h6
    unfold GTc; exact h7.trans (powmono M _ 8 9 (by omega) (by norm_num))
  have c8 : MOBc d ≤ M ^ 7 * 2 ^ d := by
    have h1 : MBc ≤ M ^ 1 := by unfold MBc; rw [show MWR.cost = 15 from rfl]; simp; omega
    have h2 : _ ≤ M ^ 2 * (2 ^ d) := fcE M (2 ^ d) 1 MBc 1 hM hY le_rfl (by omega) h1
    have h3 : _ ≤ M ^ 3 * (2 ^ d) := absorb M (2 ^ d) 2 _ 4 hM hY h2 (by norm_num)
    have h4 : _ ≤ M ^ 5 * (2 ^ d) := fcY M (2 ^ d) 1 3 d 1 _ hM hY le_rfl (by norm_num) hd' (by omega) h3
    have h5 : _ ≤ M ^ 6 * (2 ^ d) := absorb M (2 ^ d) 5 _ 2 hM hY h4 (by norm_num)
    unfold MOBc; exact (by omega : _ ≤ _).trans (h5.trans (powmono M _ 6 7 (by omega) (by norm_num)))
  have c9 : COREc d m ≤ M ^ 11 * 2 ^ d := by
    have a1 := powmono M (2 ^ d) 9 10 (by omega) (by norm_num)
    have a2 := powmono M (2 ^ d) 7 10 (by omega) (by norm_num)
    have e : M ^ 11 * 2 ^ d = M * (M ^ 10 * 2 ^ d) := by rw [pow_succ]; ring
    have : 64 * (M ^ 10 * 2 ^ d) ≤ M * (M ^ 10 * 2 ^ d) := Nat.mul_le_mul_right _ hM
    unfold COREc; omega

  have q1 : M ^ 7 * 1 ≤ M ^ 11 * 2 ^ d :=
    (powmono M 1 7 11 hM1 (by norm_num)).trans (Nat.mul_le_mul_left _ hY)
  have q2 : M ^ 4 * 1 ≤ M ^ 7 * 1 := powmono M 1 4 7 hM1 (by norm_num)
  have q3 : M ^ 6 * 1 ≤ M ^ 7 * 1 := powmono M 1 6 7 hM1 (by norm_num)
  have e : M ^ 12 * 2 ^ d = M * (M ^ 11 * 2 ^ d) := by rw [pow_succ]; ring
  have : 64 * (M ^ 11 * 2 ^ d) ≤ M * (M ^ 11 * 2 ^ d) := Nat.mul_le_mul_right _ hM
  have hp1 : 1 ≤ M ^ 11 * 2 ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold SIDEc
  rw [show SSET.cost = 24 from rfl]
  simp only [Ex.size]
  omega

theorem enumc_bound (M n d : ℕ) (hM : 64 ≤ M) (hn : n ≤ M) :
    ENUMc n d ≤ M ^ 6 * 2 ^ d := by
  have hY : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hn' : n ≤ M ^ 1 := by simpa using hn
  have h1 : _ ≤ M ^ 3 * 1 := fcY M 1 1 1 n 1 INB.cost hM le_rfl le_rfl le_rfl hn' (by omega)
    (by rw [show INB.cost = 33 from rfl]; simp; omega)
  have h2 : _ ≤ M ^ 4 * 1 := absorb M 1 3 _ 24 hM le_rfl h1 (by norm_num)
  have h3 : OBc n ≤ M ^ 4 := by
    unfold OBc; rw [show OTAIL.cost = 20 from rfl, show (St.seq (.asg 78 (.c 0)) (.asg 79 (.c 0))).cost = 4 from rfl]
    simp at h2; omega
  have h4 : _ ≤ M ^ 5 * (2 ^ d) := fcE M (2 ^ d) 1 (OBc n) 4 hM hY (by norm_num) (by omega) h3
  have h5 : _ ≤ M ^ 6 * (2 ^ d) := absorb M (2 ^ d) 5 _ 2 hM hY h4 (by norm_num)
  unfold ENUMc; omega

theorem mainc_bound (M n m dQ dR L : ℕ) (hM : 64 ≤ M) (hn : n ≤ M) (hm : m ≤ M) (hdQ : dQ ≤ M)
    (hdR : dR ≤ M) (hL : 8 * L + 100 ≤ M) :
    proCost L + 3 + MAINc n m dQ dR + emCost 1 ≤ M ^ 14 * (2 ^ dQ + 2 ^ dR) := by
  have s1 := sidec_bound M n m dQ hM hn hm hdQ
  have s2 := sidec_bound M n m dR hM hn hm hdR
  have s3 := enumc_bound M n dQ hM hn
  have hQ : 1 ≤ 2 ^ dQ := Nat.one_le_two_pow
  have hR : 1 ≤ 2 ^ dR := Nat.one_le_two_pow
  have a1 := powmono M (2 ^ dQ) 6 12 (by omega) (by norm_num)
  have e : M ^ 14 * (2 ^ dQ + 2 ^ dR) = M * M * (M ^ 12 * 2 ^ dQ) + M * M * (M ^ 12 * 2 ^ dR) := by ring
  have b1 : 64 * (M ^ 12 * 2 ^ dQ) ≤ M * M * (M ^ 12 * 2 ^ dQ) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have b2 : 64 * (M ^ 12 * 2 ^ dR) ≤ M * M * (M ^ 12 * 2 ^ dR) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have b3 : M ≤ M * M * (M ^ 12 * 2 ^ dR) := by
    have h1 : 1 ≤ M ^ 12 * 2 ^ dR := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2 : M ≤ M * M := Nat.le_mul_of_pos_left _ (by omega)
    exact h2.trans (Nat.le_mul_of_pos_right _ h1)
  have hXR : M ≤ M ^ 12 * 2 ^ dR :=
    (Nat.le_self_pow (by norm_num) M).trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [e]
  unfold MAINc proCost emCost
  rw [show PARSE.cost = 18 from rfl, show COPY1.cost = 8 from rfl, show COPY2.cost = 4 from rfl,
    show OUTP.cost = 10 from rfl]
  generalize M ^ 12 * 2 ^ dQ = XQ at *
  generalize M ^ 12 * 2 ^ dR = XR at *
  generalize M ^ 6 * 2 ^ dQ = X6 at *
  generalize M * M * XQ = YQ at *
  generalize M * M * XR = YR at *
  omega

variable (I : TwoBlockInstance)

theorem SD_one_eq : SD I 1 = I.DQ.map Fin.valEmbedding := by
  ext v
  simp only [mem_SD, Finset.mem_map, TwoBlockInstance.DQ, Finset.mem_biUnion, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨k, hk, hfl, hv⟩
    obtain ⟨hvn, hvV⟩ := (mem_VK I).mp hv
    exact ⟨⟨v, hvn⟩, ⟨colK I k, (flK_one I).mp hfl, hvV⟩, rfl⟩
  · rintro ⟨w, ⟨c, hc, hw⟩, rfl⟩
    obtain ⟨k, hk, hck⟩ := colK_surj I (I.hQP hc)
    refine ⟨k, hk, (flK_one I).mpr (by rw [hck]; exact hc), (mem_VK I).mpr ⟨w.isLt, ?_⟩⟩
    rw [hck]; exact hw

theorem SD_zero_eq : SD I 0 = I.DR.map Fin.valEmbedding := by
  ext v
  simp only [mem_SD, Finset.mem_map, TwoBlockInstance.DR, Finset.mem_biUnion, Fin.valEmbedding_apply,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨k, hk, hfl, hv⟩
    obtain ⟨hvn, hvV⟩ := (mem_VK I).mp hv
    exact ⟨⟨v, hvn⟩, ⟨colK I k, ⟨colK_mem I hk, (flK_zero I).mp hfl⟩, hvV⟩, rfl⟩
  · rintro ⟨w, ⟨c, ⟨hcP, hcQ⟩, hw⟩, rfl⟩
    obtain ⟨k, hk, hck⟩ := colK_surj I hcP
    refine ⟨k, hk, (flK_zero I).mpr (by rw [hck]; exact hcQ), (mem_VK I).mpr ⟨w.isLt, ?_⟩⟩
    rw [hck]; exact hw

theorem card_SD_one : (SD I 1).card = I.DQ.card := by rw [SD_one_eq, Finset.card_map]
theorem card_SD_zero : (SD I 0).card = I.DR.card := by rw [SD_zero_eq, Finset.card_map]

end KColoringFaster.TB
end


