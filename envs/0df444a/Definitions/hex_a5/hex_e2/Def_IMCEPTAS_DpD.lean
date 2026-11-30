-- Prove2me | Definitions.hex_a5.hex_e2.Def_IMCEPTAS_DpD
-- name    : IMCEPTAS_DpD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:28:09.017773+00:00
-- url     : https://prove2.me/theorems/a5e2899b-6565-5964-9611-cd266c28ef66
-- title:
--   EPTAS for interval Max-Cut: dynamic program IV (main loop and cost)
-- statement:
--   The dynamic program of Section 5 of the source (Lemma 5.3) for the program of Theorem 1.1, part 4: the main loop over the cells $C = 8M-1, \dots, 1$, which writes the table of every cell at a fresh address, together with the cost estimate
--   $$\text{cost} \le 10^7\,\omega^{\Lambda}(\Lambda+1)^2(n+1)^2 + 10^4(n+b+1)^2,$$
--   obtained from $|A(C)|+|R(C)| \le \Lambda$, $|D_g| \le \omega$ and $\sum_C W(2C)W(2C+1) \le n^2$. The result is the specification `SpecDP` of the dynamic-programming procedure.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_24.hex_23.Def_IMCEPTAS_DpC
import Definitions.hex_07.hex_aa.Def_IMCEPTAS_Dphelp

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F5

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

theorem W_zero_of_ge (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (C : ℕ)
    (hC : 4 * bigM n ≤ C) : W S C = 0 := by
  unfold W VC
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro v - ⟨hv, k, hk⟩
  have h1 := IntervalMaxCutEPTAS.Impl.F4.anchor_lt S hb hθ v hv
  have h2 := Nat.div_le_self (anchor S v) (2 ^ k)
  omega

theorem prX_full (S : Setup n) (γ : ℝ) (C : ℕ) :
    prX S γ C (recList S C).length = nRows S γ C := by
  unfold prX nRows; rw [List.take_length]

theorem radX_prod (S : Setup n) (γ : ℝ) (C i : ℕ) : (radX S γ C i).prod = prX S γ C i := by
  unfold radX prX; rw [List.prod_reverse]

theorem radX_len (S : Setup n) (γ : ℝ) (C i : ℕ) : (radX S γ C i).length ≤ n := by
  unfold radX
  rw [List.length_reverse, List.length_map, List.length_take]
  exact le_trans (min_le_right _ _) (len_le_n _)

theorem radX_pos (S : Setup n) (γ : ℝ) (C i : ℕ) : ∀ c ∈ radX S γ C i, 1 ≤ c := by
  intro c hc
  unfold radX at hc
  rw [List.mem_reverse, List.mem_map] at hc
  obtain ⟨g, -, rfl⟩ := hc
  exact Dset_card_pos' S γ g

theorem radY_pos (S : Setup n) (γ : ℝ) (C i : ℕ) : ∀ c ∈ radY S γ C i, 1 ≤ c := by
  intro c hc
  unfold radY at hc
  rw [List.mem_map] at hc
  obtain ⟨g, -, rfl⟩ := hc
  exact Dset_card_pos' S γ g

theorem omega_pos (γ : ℝ) : 1 ≤ omegaOf γ := by unfold omegaOf; omega

theorem b_le_lam (b : ℕ) : b ≤ bigLam b := by
  unfold bigLam
  have : 1 ≤ (2 ^ (b + 1) + 1) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have : b ≤ 2 * b * (b + 1) := by nlinarith
  nlinarith

theorem cell_cost_le (S : Setup n) (γ : ℝ) (b C : ℕ) (hfa : DPFacts S γ) (hb : S.b = b)
    (hC : IsCell n C) :
    costR (radX S γ C (recList S C).length) (Tx0 S b C γ) ≤
      omegaOf γ ^ bigLam b * (Tbot S b C + 900 * (n + 1) + 70) := by
  set ω := omegaOf γ with hω
  set A := ω ^ bigLam b with hA
  have h1 := costR_le (Tx0 S b C γ) _ (radX_pos S γ C (recList S C).length)
  rw [radX_prod, prX_full] at h1
  have hl1 := radX_len S γ C (recList S C).length
  have h2 := costR_le (Tbot S b C) _ (radY_pos S γ C 0)
  have hl2 : (radY S γ C 0).length ≤ n := by
    unfold radY; rw [List.length_map, List.drop_zero]; exact len_le_n _
  set pX := nRows S γ C with hpX
  set pY := (radY S γ C 0).prod with hpY
  have hω1 : 1 ≤ ω := omega_pos γ
  have hpXle : pX ≤ ω ^ (recList S C).length :=
    prod_le_pow S γ _ ω (fun g hg => hfa.hom g (recent_sub S C ((mem_sort' _ _).1 hg)))
  have hpYle : pY ≤ ω ^ (ownList S C).length := by
    rw [hpY]; unfold radY; rw [List.drop_zero]
    exact prod_le_pow S γ _ ω (fun g hg => hfa.hom g (own_sub S C ((mem_sort' _ _).1 hg)))
  have hlam := hfa.hlam C hC
  rw [hb] at hlam
  have hlen : (recList S C).length + (ownList S C).length ≤ bigLam b := by
    unfold recList ownList; rw [length_sort', length_sort']; omega
  have hXY : pX * pY ≤ A := by
    calc pX * pY ≤ ω ^ (recList S C).length * ω ^ (ownList S C).length := Nat.mul_le_mul hpXle hpYle
      _ = ω ^ ((recList S C).length + (ownList S C).length) := (pow_add _ _ _).symm
      _ ≤ A := Nat.pow_le_pow_right hω1 hlen
  have hpY1 : 1 ≤ pY := List.one_le_prod_of_one_le (radY_pos S γ C 0)
  have hpX1 : 1 ≤ pX := prod_pos S γ _
  have hX : pX ≤ A := le_trans (Nat.le_mul_of_pos_right _ hpY1) hXY
  have hW := W_le' S C
  have hTx : Tx0 S b C γ ≤ pY * (Tbot S b C + 400 * (n + 1)) + 20 * (n + 1) + 50 := by
    unfold Tx0
    have : pY * (Tbot S b C + 400 * ((radY S γ C 0).length + 1)) ≤ pY * (Tbot S b C + 400 * (n + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  calc costR (radX S γ C (recList S C).length) (Tx0 S b C γ)
      ≤ pX * (Tx0 S b C γ + 400 * ((radX S γ C (recList S C).length).length + 1)) := h1
    _ ≤ pX * ((pY * (Tbot S b C + 400 * (n + 1)) + 20 * (n + 1) + 50) + 400 * (n + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = (pX * pY) * (Tbot S b C + 400 * (n + 1)) + pX * (420 * (n + 1) + 50) := by ring
    _ ≤ A * (Tbot S b C + 400 * (n + 1)) + A * (420 * (n + 1) + 50) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hXY) (Nat.mul_le_mul_right _ hX)
    _ ≤ A * (Tbot S b C + 900 * (n + 1) + 70) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

noncomputable def cellB (S : Setup n) (b : ℕ) (γ : ℝ) (C : ℕ) : ℕ :=
  500 * (n + b + 1) + costR (radX S γ C (recList S C).length) (Tx0 S b C γ) + 300

theorem sum_W_prod (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (γ : ℝ)
    (hfa : DPFacts S γ) :
    ∑ C ∈ Finset.Ico 1 (8 * bigM n), (W S (2 * C) + 1) * (W S (2 * C + 1) + 1) ≤
      n ^ 2 + (8 * bigM n) * (2 * n + 1) := by
  have hsplit : ∀ C ∈ Finset.Ico 1 (8 * bigM n), (W S (2 * C) + 1) * (W S (2 * C + 1) + 1) ≤
      (if C < 4 * bigM n then W S (2 * C) * W S (2 * C + 1) else 0) + (2 * n + 1) := by
    intro C _
    have h1 := W_le' S (2 * C)
    have h2 := W_le' S (2 * C + 1)
    split_ifs with h
    · have : (W S (2 * C) + 1) * (W S (2 * C + 1) + 1) =
          W S (2 * C) * W S (2 * C + 1) + W S (2 * C) + W S (2 * C + 1) + 1 := by ring
      omega
    · rw [W_zero_of_ge S hb hθ (2 * C) (by omega), W_zero_of_ge S hb hθ (2 * C + 1) (by omega)]
      omega
  refine le_trans (Finset.sum_le_sum hsplit) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hM : 1 ≤ bigM n := Nat.one_le_two_pow
  have e : ∑ C ∈ Finset.Ico 1 (8 * bigM n), (if C < 4 * bigM n then W S (2 * C) * W S (2 * C + 1) else 0)
      = ∑ C ∈ Finset.Ico 1 (4 * bigM n), W S (2 * C) * W S (2 * C + 1) := by
    rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ 4 * bigM n by omega) (show 4 * bigM n ≤ 8 * bigM n by omega)]
    rw [Finset.sum_congr rfl (fun C hC => if_pos (Finset.mem_Ico.1 hC).2),
      Finset.sum_congr rfl (fun C hC => if_neg (not_lt.2 (Finset.mem_Ico.1 hC).1))]
    simp
  rw [e]
  have := hfa.hww
  have : (8 * bigM n - 1) * (2 * n + 1) ≤ 8 * bigM n * (2 * n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem arith_dp (A L N n b K Λ s : ℕ) (hA1 : 1 ≤ A) (hL : Λ + 1 ≤ L) (hbΛ : b ≤ Λ)
    (hN : N = n + 1) (hK : K ≤ 32 * N) (hs : s ≤ n ^ 2 + K * (2 * n + 1)) :
    (K - 1) * (500 * (n + b + 1) + 300 + A * (1000 * L + 900 * N + 70)) + 200 * A * s + 1000 ≤
      10 ^ 7 * (A * L * N * N) := by
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ L := by omega
  have f1 : K - 1 ≤ 32 * N := by omega
  have f2 : n + b + 1 ≤ N * L := by
    have : N * (Λ + 1) ≤ N * L := Nat.mul_le_mul_left _ hL
    have : N * (Λ + 1) = N + N * Λ := by ring
    have : Λ ≤ N * Λ := Nat.le_mul_of_pos_left _ hN1
    omega
  have x1 : N * N * L ≤ A * L * N * N := calc
    N * N * L = 1 * (L * N * N) := by ring
    _ ≤ A * (L * N * N) := Nat.mul_le_mul_right _ hA1
    _ = A * L * N * N := by ring
  have x2 : A * L * N ≤ A * L * N * N := Nat.le_mul_of_pos_right _ hN1
  have x3 : A * N * N ≤ A * L * N * N := calc
    A * N * N = A * N * N * 1 := by ring
    _ ≤ A * N * N * L := Nat.mul_le_mul_left _ hL1
    _ = A * L * N * N := by ring
  have x4 : A * N ≤ A * N * N := Nat.le_mul_of_pos_right _ hN1
  have x5 : N ≤ N * N * L := calc
    N = N * 1 * 1 := by ring
    _ ≤ N * N * L := Nat.mul_le_mul (Nat.mul_le_mul_left _ hN1) hL1
  have x6 : 1 ≤ N * N * L := le_trans hN1 x5
  have t1 : (K - 1) * (500 * (n + b + 1)) ≤ 16000 * (N * N * L) := calc
    (K - 1) * (500 * (n + b + 1)) ≤ (32 * N) * (500 * (N * L)) :=
      Nat.mul_le_mul f1 (Nat.mul_le_mul_left _ f2)
    _ = 16000 * (N * N * L) := by ring
  have t3 : (K - 1) * (A * (1000 * L + 900 * N + 70)) ≤
      32000 * (A * L * N) + 28800 * (A * N * N) + 2240 * (A * N) := calc
    (K - 1) * (A * (1000 * L + 900 * N + 70)) ≤ (32 * N) * (A * (1000 * L + 900 * N + 70)) :=
      Nat.mul_le_mul_right _ f1
    _ = 32000 * (A * L * N) + 28800 * (A * N * N) + 2240 * (A * N) := by ring
  have t4 : 200 * A * s ≤ 13000 * (A * N * N) := by
    have h1 : n ^ 2 ≤ N * N := by rw [hN]; nlinarith
    have h2 : K * (2 * n + 1) ≤ (32 * N) * (2 * N) := Nat.mul_le_mul hK (by omega)
    calc 200 * A * s ≤ 200 * A * (65 * (N * N)) := Nat.mul_le_mul_left _ (by
          have : (32 * N) * (2 * N) = 64 * (N * N) := by ring
          omega)
      _ = 13000 * (A * N * N) := by ring
  have e : (K - 1) * (500 * (n + b + 1) + 300 + A * (1000 * L + 900 * N + 70)) =
      (K - 1) * (500 * (n + b + 1)) + (K - 1) * 300 + (K - 1) * (A * (1000 * L + 900 * N + 70)) := by
    ring
  have e2 : 10 ^ 7 * (A * L * N * N) = 10000000 * (A * L * N * N) := by norm_num
  omega

set_option maxHeartbeats 1000000 in
theorem dp_sum_le (S : Setup n) (b : ℕ) (hb : S.b = b) (hb4 : 4 ≤ b) (hθ : S.θ < 2 * bigM n) (γ : ℝ)
    (hfa : DPFacts S γ) :
    ∑ C ∈ Finset.Ico 1 (8 * bigM n), cellB S b γ C + 1000 ≤ costDP n b γ := by
  have hA1 : 1 ≤ omegaOf γ ^ bigLam b := Nat.one_le_pow _ _ (omega_pos γ)
  have hM := bigM_le n
  have hb4' : 4 ≤ S.b := by omega
  have hcell : ∀ C ∈ Finset.Ico 1 (8 * bigM n), cellB S b γ C ≤
      (500 * (n + b + 1) + 300 + omegaOf γ ^ bigLam b * (1000 * (bigLam b + 1) ^ 2 + 900 * (n + 1) + 70)) +
        200 * omegaOf γ ^ bigLam b * ((W S (2 * C) + 1) * (W S (2 * C + 1) + 1)) := by
    intro C hC
    have hc := cell_cost_le S γ b C hfa hb ⟨(Finset.mem_Ico.1 hC).1, (Finset.mem_Ico.1 hC).2⟩
    unfold Tbot at hc
    unfold cellB
    have : omegaOf γ ^ bigLam b * (1000 * (bigLam b + 1) ^ 2 + 200 * ((W S (2 * C) + 1) * (W S (2 * C + 1) + 1)) +
        900 * (n + 1) + 70) = omegaOf γ ^ bigLam b * (1000 * (bigLam b + 1) ^ 2 + 900 * (n + 1) + 70) +
        200 * omegaOf γ ^ bigLam b * ((W S (2 * C) + 1) * (W S (2 * C + 1) + 1)) := by ring
    omega
  refine le_trans (Nat.add_le_add_right (Finset.sum_le_sum hcell) _) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, ← Finset.mul_sum]
  have hWs := sum_W_prod S hb4' hθ γ hfa
  have key := arith_dp (omegaOf γ ^ bigLam b) ((bigLam b + 1) ^ 2) (n + 1) n b (8 * bigM n) (bigLam b) _
    hA1 (by nlinarith) (b_le_lam b) rfl (by omega) hWs
  have hcd : costDP n b γ = 10 ^ 7 * (omegaOf γ ^ bigLam b * (bigLam b + 1) ^ 2 * (n + 1) * (n + 1)) +
      10 ^ 4 * (n + b + 1) ^ 2 := by
    unfold costDP; ring
  rw [hcd]
  generalize 10 ^ 7 * (omegaOf γ ^ bigLam b * (bigLam b + 1) ^ 2 * (n + 1) * (n + 1)) = Z at key ⊢
  omega

end IntervalMaxCutEPTAS.Impl.F5
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F5

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

def cellStep : Stmt :=
  .seq (.store (cbE 6 (.var 6)) (.var 5))
  (.seq (.call iLists [.var 0, .var 1, .var 2, .var 3, .var 4, .var 6] 7)
  (.seq (.set 8 (.load (cbE 5 (.var 6))))
  (.seq (.set 9 (.load (lensE 1)))
  (.seq (.call iX [.var 0, .var 1, .var 2, .var 3, .var 4, .var 6, .var 9, .const 0, .var 5, .var 8] 10)
  (.seq (.set 5 (.op .add (.var 5) (.op .mul (.var 10) (.op .add (.var 8) (.const 1)))))
   (.set 6 (.op .sub (.var 6) (.const 1))))))))

noncomputable def rowsC (S : Setup n) (γ : ℝ) (C : ℕ) : ℕ := nRows S γ C * (W S C + 1)

noncomputable def fpOf (S : Setup n) (γ : ℝ) (K b i : ℕ) : ℕ :=
  tbl0 n K b + ∑ C ∈ Finset.Ico (K - i) K, rowsC S γ C

theorem fpOf_zero (S : Setup n) (γ : ℝ) (K b : ℕ) : fpOf S γ K b 0 = tbl0 n K b := by
  simp [fpOf]

theorem fpOf_succ (S : Setup n) (γ : ℝ) (K b i : ℕ) (hi : i + 1 ≤ K) :
    fpOf S γ K b (i + 1) = fpOf S γ K b i + rowsC S γ (K - 1 - i) := by
  unfold fpOf
  rw [Finset.sum_eq_sum_Ico_succ_bot (show K - (i + 1) < K by omega),
    show K - (i + 1) + 1 = K - i by omega, show K - 1 - i = K - (i + 1) by omega]
  ring

theorem fpOf_le (S : Setup n) (γ : ℝ) (K b i : ℕ) (hK : K = 8 * bigM n) (hi : i + 1 ≤ K) :
    fpOf S γ K b i ≤ tbl0 n K b + tableTotal S γ := by
  unfold fpOf tableTotal
  rw [← hK]
  apply Nat.add_le_add_left
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)

theorem fpOf_full (S : Setup n) (γ : ℝ) (K b : ℕ) (hK : K = 8 * bigM n) (hK1 : 1 ≤ K) :
    fpOf S γ K b (K - 1) = tbl0 n K b + tableTotal S γ := by
  unfold fpOf tableTotal
  rw [← hK, show K - (K - 1) = 1 by omega]
  rfl

theorem tbl0_le_fpOf (S : Setup n) (γ : ℝ) (K b i : ℕ) : tbl0 n K b ≤ fpOf S γ K b i := by
  unfold fpOf; omega

theorem lay (n K b : ℕ) : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 ∧ upB n K = 3 + 29 * n + 8 * K ∧
    cb n K 6 = 3 + 29 * n + 6 * K ∧ cb n K 5 = 3 + 29 * n + 5 * K ∧ vb n 16 = 3 + 18 * n ∧
    vb n 17 = 3 + 19 * n ∧ vb n 18 = 3 + 20 * n ∧ lensB n K b = 3 + 29 * n + 8 * K + 2 * b + 2 := by
  unfold tbl0 upB cb vb lensB upB; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

noncomputable def regs (n K b : ℕ) (S : Setup n) (γ : ℝ) : List (ℕ × ℕ) :=
  [(vb n 16, 8 * n), (upB n K, 2 * b + 8), (cb n K 6, K), (tbl0 n K b, tableTotal S γ)]

theorem regs_iff (n K b : ℕ) (S : Setup n) (γ : ℝ) (a : ℕ) :
    (∀ w ∈ regs n K b S γ, a < w.1 ∨ w.1 + w.2 ≤ a) ↔
      ((a < vb n 16 ∨ vb n 16 + 8 * n ≤ a) ∧ (a < upB n K ∨ upB n K + (2 * b + 8) ≤ a) ∧
        (a < cb n K 6 ∨ cb n K 6 + K ≤ a) ∧
        (a < tbl0 n K b ∨ tbl0 n K b + tableTotal S γ ≤ a)) := by
  simp [regs]

theorem frame2 {m m' : ℕ → ℤ} {a1 l1 a2 l2 : ℕ} (h : Frame m m' [(a1, l1), (a2, l2)]) (a : ℕ)
    (h1 : a < a1 ∨ a1 + l1 ≤ a) (h2 : a < a2 ∨ a2 + l2 ≤ a) : m' a = m a :=
  h a (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; rintro w (rfl | rfl) <;> assumption)

def DI (n K b p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 2 = b ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧
    σ.loc 5 = (fpOf S (gam p q) K b i : ℤ) ∧ σ.loc 6 = ((K - 1 - i : ℕ) : ℤ) ∧
    (∀ C', K - i ≤ C' → C' < K → TabOk σ.mem n K b S (gam p q) C' (fpOf S (gam p q) K b i)) ∧
    Frame mem σ.mem (regs n K b S (gam p q))

theorem frame_struct {mem m : ℕ → ℤ} {K b p q : ℕ} {S : Setup n} {γ : ℝ}
    (h : StructMem mem n K S p q) (hf : Frame mem m (regs n K b S γ)) : StructMem m n K S p q := by
  refine StructMem.mono h (fun a ha => hf a ((regs_iff n K b S γ a).2 ?_))
  have := lay n K b
  have : vb n 24 = 3 + 26 * n := by unfold vb; ring
  omega

theorem notVD (a : ℕ) (ha : vb n 18 ≤ a) (Lg : List (Fin n)) :
    ∀ g ∈ Lg, a ≠ vb n 16 + g ∧ a ≠ vb n 17 + g := by
  intro g _
  have := g.isLt
  have := lay n 0 0
  constructor <;> omega

theorem mem_after_lists {mem m m2 : ℕ → ℤ} {K b : ℕ} {S : Setup n} {γ : ℝ} (C fp : ℕ)
    (hCK : C < K) (htb : tbl0 n K b ≤ fp)
    (hfr : Frame mem m (regs n K b S γ))
    (htab : ∀ C', C < C' → C' < K → TabOk m n K b S γ C' fp)
    (h2 : Frame (Function.update m (cb n K 6 + C) (fp : ℤ)) m2 [(vb n 18, 6 * n), (upB n K, 2 * b + 8)]) :
    m2 (cb n K 6 + C) = fp ∧ (∀ C', C < C' → C' < K → TabOk m2 n K b S γ C' fp) ∧
      Frame mem m2 (regs n K b S γ) := by
  have hL : ∀ a, (a < vb n 18 ∨ vb n 18 + 6 * n ≤ a) → (a < upB n K ∨ upB n K + (2 * b + 8) ≤ a) →
      m2 a = Function.update m (cb n K 6 + C) (fp : ℤ) a := fun a ha1 ha2 => frame2 h2 a ha1 ha2
  have hl := lay n K b
  refine ⟨?_, fun C' h1 h2' => ?_, fun a ha => ?_⟩
  · rw [hL _ (by omega) (by omega)]; simp
  · refine TabOk.mono (htab C' h1 h2') ?_ ?_
    · rw [hL _ (by omega) (by omega), Function.update_of_ne (by omega)]
    · intro a ha1 ha2
      rw [hL _ (by omega) (by omega), Function.update_of_ne (by omega)]
  · obtain ⟨r1, r2, r3, r4⟩ := (regs_iff n K b S γ a).1 ha
    rw [hL a (by omega) (by omega), Function.update_of_ne (by omega)]
    exact hfr a ha

theorem mem_after_X {mem m m' : ℕ → ℤ} {K b : ℕ} {S : Setup n} {γ : ℝ} (C fp : ℕ)
    (hCK : C < K) (htb : tbl0 n K b ≤ fp) (hfp : fp + rowsC S γ C ≤ tbl0 n K b + tableTotal S γ)
    (hfr : Frame mem m (regs n K b S γ)) (hcb : m (cb n K 6 + C) = fp)
    (htab : ∀ C', C < C' → C' < K → TabOk m n K b S γ C' fp) (xv : Fin n → ℕ)
    (hX : FrX m m' (fp + 0 * prX S γ C (recList S C).length * (W S C + 1))
      (fp + (0 + 1) * prX S γ C (recList S C).length * (W S C + 1))
      (ownList S C ++ (recList S C).take (recList S C).length))
    (hrows : ∀ x : Fin n → ℕ, IsBoundary S γ C x →
      (∀ g ∈ (recList S C).drop (recList S C).length, x g = xv g) → ∀ t ≤ W S C,
      m' (fp + tidx S γ C x * (W S C + 1) + t) = enc (F S γ C x t)) :
    (∀ C', C ≤ C' → C' < K → TabOk m' n K b S γ C' (fp + rowsC S γ C)) ∧
      Frame mem m' (regs n K b S γ) := by
  rw [prX_full] at hX
  simp only [zero_mul, add_zero, zero_add, one_mul] at hX
  have hr : rowsC S γ C = nRows S γ C * (W S C + 1) := rfl
  have hl := lay n K b
  have hlow : ∀ a, vb n 18 ≤ a → a < fp → m' a = m a := fun a h1 h2 =>
    hX a (Or.inl (by omega)) (notVD a h1 _)
  have hcb' : ∀ C', C' < K → m' (cb n K 6 + C') = m (cb n K 6 + C') := fun C' hC' =>
    hlow _ (by omega) (by omega)
  refine ⟨fun C' h1 h2 => ?_, fun a ha => ?_⟩
  · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · refine ⟨?_, ?_, ?_, fun x hx t ht => ?_⟩
      · rw [hcb' C hCK, hcb]; positivity
      · rw [hcb' C hCK, hcb, tn1]; exact htb
      · rw [hcb' C hCK, hcb, tn1, hr]
      · rw [hcb' C hCK, hcb, tn1]
        exact hrows x hx (by simp) t ht
    · have := (htab C' h1 h2).mono (m' := m') (hcb' C' h2) (fun a ha1 ha2 => hlow a
        (by omega) ha2)
      obtain ⟨t1, t2, t3, t4⟩ := this
      exact ⟨t1, t2, by omega, t4⟩
  · obtain ⟨r1, r2, r3, r4⟩ := (regs_iff n K b S γ a).1 ha
    rw [hX a (by omega) (fun g _ => by
      have := g.isLt
      constructor <;> omega)]
    exact hfr a ha

set_option maxHeartbeats 1000000 in
theorem step_tail {lim : Limits} {P : Program} (hX : P[iX]? = some bodyX) (hY : P[iY]? = some bodyY)
    (hB : P[iBot]? = some bodyBot) (hLoc : SpecLocG P) (hH : SpecHornerG P)
    (hS : P[iSum]? = some bodySum) (hP0 : P[iT0]? = some bodyT0) (hP1 : P[iT1]? = some bodyT1)
    {d K b p q : ℕ} {S : Setup n} {mem : ℕ → ℤ} (hok : Ok lim n K b p q d) (hb : S.b = b)
    (hθ : S.θ < 2 * bigM n) (hfa : DPFacts S (gam p q))
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space)
    {i C : ℕ} (hi : i + 1 < K) (hC : C = K - 1 - i) (σ : State)
    (l0 : σ.loc 0 = n) (l1 : σ.loc 1 = K) (l2 : σ.loc 2 = b) (l3 : σ.loc 3 = p) (l4 : σ.loc 4 = q)
    (l5 : σ.loc 5 = (fpOf S (gam p q) K b i : ℤ)) (l6 : σ.loc 6 = (C : ℤ))
    (env : CellEnv σ.mem n K b S p q C (fpOf S (gam p q) K b i))
    (hcb : σ.mem (cb n K 6 + C) = fpOf S (gam p q) K b i)
    (htab : ∀ C', C < C' → C' < K → TabOk σ.mem n K b S (gam p q) C' (fpOf S (gam p q) K b i))
    (hfr : Frame mem σ.mem (regs n K b S (gam p q))) :
    Ends lim P d (.seq (.set 8 (.load (cbE 5 (.var 6)))) (.seq (.set 9 (.load (lensE 1)))
      (.seq (.call iX [.var 0, .var 1, .var 2, .var 3, .var 4, .var 6, .var 9, .const 0, .var 5,
        .var 8] 10)
      (.seq (.set 5 (.op .add (.var 5) (.op .mul (.var 10) (.op .add (.var 8) (.const 1)))))
       (.set 6 (.op .sub (.var 6) (.const 1))))))) σ
      (costR (radX S (gam p q) C (recList S C).length) (Tx0 S b C (gam p q)) + 60)
      (DI n K b p q S mem (i + 1)) := by
  have hK := hok.hK
  have hW := (wordOk_of_ok hok).lin
  have hl := lay n K b
  obtain ⟨hKb, hspb⟩ := space_facts hok
  have hC1 : 1 ≤ C := by omega
  have hCK : C < K := by omega
  have hfps := fpOf_succ S (gam p q) K b i (by omega)
  rw [← hC] at hfps
  have hfpl := fpOf_le S (gam p q) K b (i + 1) hK (by omega)
  have htb := tbl0_le_fpOf S (gam p q) K b i
  generalize hfpdef : fpOf S (gam p q) K b i = fp at l5 env hcb htab hfps htb
  have hr : rowsC S (gam p q) C = nRows S (gam p q) C * (W S C + 1) := rfl
  have hWC := W_le' S C

  have v6 : (Expr.var 6).val σ = ((C : ℕ) : ℤ) := by simp [Expr.val, l6]
  have e8 := cbE_val (n := n) 5 (.var 6) σ K l0 l1 C v6
  have s8 : (cbE 5 (.var 6)).Safe lim σ := cbE_safe hok σ l0 l1 5 (by norm_num) _ trivial C v6 hCK.le
  have a8 : lim.Addr ((cbE 5 (.var 6)).val σ) := by
    rw [e8]; unfold Limits.Addr; constructor <;> push_cast <;> omega
  have v8 : (Expr.load (cbE 5 (.var 6))).val σ = ((W S C : ℕ) : ℤ) := by
    rw [load_val, e8, tn1]; exact env.sm.wc C hC1 hCK
  refine Ends.setB ⟨s8, a8⟩ (by simp) ?_
  rw [v8]
  set σ8 := σ.setv 8 ((W S C : ℕ) : ℤ) with hσ8
  have k0 : σ8.loc 0 = n := by simp [hσ8, l0]
  have k1 : σ8.loc 1 = K := by simp [hσ8, l1]
  have k2 : σ8.loc 2 = b := by simp [hσ8, l2]

  have e9 := lensE_val (n := n) 1 σ8 K b k0 k1 k2
  have s9 := lensE_safe hok σ8 k0 k1 k2 1 (by norm_num)
  have a9 : lim.Addr ((lensE 1).val σ8) := by
    rw [e9]; unfold Limits.Addr; constructor <;> push_cast <;> omega
  have v9 : (Expr.load (lensE 1)).val σ8 = (((recList S C).length : ℕ) : ℤ) := by
    rw [load_val, e9, tn1]; exact env.len1
  refine Ends.setB ⟨s9, a9⟩ (by simp) ?_
  rw [v9]
  set σ9 := σ8.setv 9 (((recList S C).length : ℕ) : ℤ) with hσ9
  have m9 : σ9.mem = σ.mem := by simp [hσ9, hσ8]
  have j9 : ∀ x, x ≠ 8 → x ≠ 9 → σ9.loc x = σ.loc x := by
    intro x h1 h2; simp [hσ9, hσ8, Function.update_of_ne h1, Function.update_of_ne h2]
  have j8 : σ9.loc 8 = ((W S C : ℕ) : ℤ) := by simp [hσ9, hσ8]
  have j9' : σ9.loc 9 = (((recList S C).length : ℕ) : ℤ) := by simp [hσ9]

  have hlen := card_own_recent S C hC1
  have hlr : (recList S C).length + (ownList S C).length ≤ n := by
    unfold recList ownList; rw [length_sort', length_sort']; omega
  have hdep := hok.hdepth
  have hspX : fp + nRows S (gam p q) C * (W S C + 1) ≤ lim.space := by omega
  have env9 : CellEnv σ9.mem n K b S p q C fp := by rw [m9]; exact env
  have cx : XCx lim n K b p q d S C σ9.mem (fun _ => 0) (recList S C).length :=
    ⟨hok, hb, hθ, hfa, hsp, hC1, hCK, fun g hg => by simp at hg⟩
  have hR1 : nRows S (gam p q) C * (W S C + 1) ≤ lim.space := by omega
  refine Ends.callG (R := fun m v => v = prX S (gam p q) C (recList S C).length ∧
      (∀ x : Fin n → ℕ, IsBoundary S (gam p q) C x →
          (∀ g ∈ (recList S C).drop (recList S C).length, x g = (fun _ => 0) g) → ∀ t ≤ W S C,
          m (fp + tidx S (gam p q) C x * (W S C + 1) + t) = enc (F S (gam p q) C x t)) ∧
        FrX σ9.mem m (fp + 0 * prX S (gam p q) C (recList S C).length * (W S C + 1))
          (fp + (0 + 1) * prX S (gam p q) C (recList S C).length * (W S C + 1))
          (ownList S C ++ (recList S C).take (recList S C).length))
    (T₁ := costR (radX S (gam p q) C (recList S C).length) (Tx0 S b C (gam p q)))
    (vals := [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), (((recList S C).length : ℕ) : ℤ),
      ((0 : ℕ) : ℤ), (fp : ℤ), (W S C : ℤ)]) ?_ ?_ hX (by omega) ?_ ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact trivial | (show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; omega)
  · simp only [List.map_cons, List.map_nil, Expr.val, j9 0 (by norm_num) (by norm_num),
      j9 1 (by norm_num) (by norm_num), j9 2 (by norm_num) (by norm_num),
      j9 3 (by norm_num) (by norm_num), j9 4 (by norm_num) (by norm_num),
      j9 5 (by norm_num) (by norm_num), j9 6 (by norm_num) (by norm_num), j8, j9', l0, l1, l2, l3, l4,
      l5, l6]
  · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, cbE_cost,
      lensE_cost]; omega
  · exact X_spec hX hY hB hLoc hH hS hP0 hP1 (Wc := W S C) rfl htb hspX (recList S C).length (d + 1)
      le_rfl (by omega) σ9.mem (fun _ => 0) 0 cx env9 (by simp [idxOf])
  · rintro σ'' hfr'' ⟨e1, e2, e3⟩
    have z : ∀ x, x ≠ 10 → x ≠ 8 → x ≠ 9 → σ''.loc x = σ.loc x := fun x h1 h2 h3 =>
      (hfr'' x h1).trans (j9 x h2 h3)
    have z8 : σ''.loc 8 = ((W S C : ℕ) : ℤ) := (hfr'' 8 (by norm_num)).trans j8
    have z5 : σ''.loc 5 = (fp : ℤ) := (z 5 (by norm_num) (by norm_num) (by norm_num)).trans l5
    have z6 : σ''.loc 6 = (C : ℤ) := (z 6 (by norm_num) (by norm_num) (by norm_num)).trans l6
    rw [prX_full] at e1
    have c1 : ((nRows S (gam p q) C : ℕ) : ℤ) * (((W S C : ℕ) : ℤ) + 1) ≤ lim.space := by
      exact_mod_cast hR1
    have c2 : (fp : ℤ) + ((nRows S (gam p q) C : ℕ) : ℤ) * (((W S C : ℕ) : ℤ) + 1) ≤ lim.space := by
      exact_mod_cast hspX
    have c0 : (0 : ℤ) ≤ ((nRows S (gam p q) C : ℕ) : ℤ) * (((W S C : ℕ) : ℤ) + 1) := by positivity
    have cW : ((W S C : ℕ) : ℤ) ≤ n := by exact_mod_cast hWC
    have cs : (0 : ℤ) ≤ lim.space := by positivity
    refine Ends.setB ?_ (by
      simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, cbE_cost,
        lensE_cost]; omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, z5, z8, e1]
      refine ⟨trivial, ⟨trivial, ⟨trivial, by push_cast; omega, ?_⟩, ?_⟩, ?_⟩
      · rw [abs_le]; constructor <;> push_cast <;> omega
      · rw [abs_le]; push_cast; constructor <;> linarith
      · rw [abs_le]; push_cast; constructor <;> linarith
    refine Ends.setL ?_ (by
      simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, cbE_cost,
        lensE_cost]; omega) ?_
    · simp only [Expr.Safe, State.setv_loc, Expr.val, Op.eval]
      rw [Function.update_of_ne (by norm_num), z6]
      refine ⟨trivial, by push_cast; omega, ?_⟩
      rw [abs_le]; constructor <;> push_cast <;> omega
    have hm9 : Frame mem σ9.mem (regs n K b S (gam p q)) := by rw [m9]; exact hfr
    have hcb9 : σ9.mem (cb n K 6 + C) = fp := by rw [m9]; exact hcb
    have htab9 : ∀ C', C < C' → C' < K → TabOk σ9.mem n K b S (gam p q) C' fp := by
      rw [m9]; exact htab
    obtain ⟨T1, T2⟩ := mem_after_X C fp hCK htb (by omega) hm9 hcb9 htab9 (fun _ => 0) e3 e2
    have ef : K - 1 - (i + 1) = C - 1 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [State.setv_loc]
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
        z 0 (by norm_num) (by norm_num) (by norm_num), l0]
    · simp only [State.setv_loc]
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
        z 1 (by norm_num) (by norm_num) (by norm_num), l1]
    · simp only [State.setv_loc]
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
        z 2 (by norm_num) (by norm_num) (by norm_num), l2]
    · simp only [State.setv_loc]
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
        z 3 (by norm_num) (by norm_num) (by norm_num), l3]
    · simp only [State.setv_loc]
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
        z 4 (by norm_num) (by norm_num) (by norm_num), l4]
    · simp only [State.setv_loc]
      rw [Function.update_of_ne (by norm_num), Function.update_self]
      simp only [Expr.val, Op.eval, z5, z8, e1, hfps, hr]
      push_cast; ring
    · simp only [State.setv_loc, Function.update_self, Expr.val, Op.eval]
      rw [Function.update_of_ne (by norm_num), z6, ef, Nat.cast_sub hC1]
    · intro C' h1 h2
      simp only [State.setv_mem]
      rw [hfps]
      exact T1 C' (by omega) h2
    · simp only [State.setv_mem]; exact T2

noncomputable def stepB (S : Setup n) (b : ℕ) (γ : ℝ) (C : ℕ) : ℕ :=
  500 * (n + b + 1) + costR (radX S γ C (recList S C).length) (Tx0 S b C γ) + 200

set_option maxHeartbeats 1000000 in
theorem dp_step {lim : Limits} {P : Program} (hX : P[iX]? = some bodyX) (hY : P[iY]? = some bodyY)
    (hB : P[iBot]? = some bodyBot) (hL : SpecListsG P) (hLoc : SpecLocG P) (hH : SpecHornerG P)
    (hS : P[iSum]? = some bodySum) (hP0 : P[iT0]? = some bodyT0) (hP1 : P[iT1]? = some bodyT1)
    {d K b p q : ℕ} {S : Setup n} {mem : ℕ → ℤ} (hok : Ok lim n K b p q d) (hb : S.b = b)
    (hθ : S.θ < 2 * bigM n) (hfa : DPFacts S (gam p q))
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space) (hsm : StructMem mem n K S p q)
    (i : ℕ) (hi : i + 1 < K) (σ : State) (hI : DI n K b p q S mem i σ) :
    Ends lim P d cellStep σ (stepB S b (gam p q) (K - 1 - i)) (DI n K b p q S mem (i + 1)) := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, htab, hfr⟩ := hI
  obtain ⟨bodyL, hpL, HL⟩ := hL
  have hK := hok.hK
  have hW := (wordOk_of_ok hok).lin
  have hl := lay n K b
  obtain ⟨hKb, hspb⟩ := space_facts hok
  have hfpl := fpOf_le S (gam p q) K b i hK (by omega)
  have htb := tbl0_le_fpOf S (gam p q) K b i
  generalize hC : K - 1 - i = C at l6 ⊢
  have hC1 : 1 ≤ C := by omega
  have hCK : C < K := by omega
  unfold cellStep

  have v6 : (Expr.var 6).val σ = ((C : ℕ) : ℤ) := by simp [Expr.val, l6]
  have e6 := cbE_val (n := n) 6 (.var 6) σ K l0 l1 C v6
  have s6 : (cbE 6 (.var 6)).Safe lim σ := cbE_safe hok σ l0 l1 6 (by norm_num) _ trivial C v6 hCK.le
  have a6 : lim.Addr ((cbE 6 (.var 6)).val σ) := by
    rw [e6]; unfold Limits.Addr; constructor <;> push_cast <;> omega
  have hdep := hok.hdepth
  refine Ends.storeB s6 trivial a6 (by simp only [cbE_cost, Expr.cost, stepB]; omega) ?_
  rw [e6, tn1]
  simp only [Expr.val, l5]
  set σ1 := σ.setm (cb n K 6 + C) ((fpOf S (gam p q) K b i : ℕ) : ℤ) with hσ1
  have m1 : σ1.mem = Function.update σ.mem (cb n K 6 + C) ((fpOf S (gam p q) K b i : ℕ) : ℤ) := rfl
  have sm1 : StructMem σ1.mem n K S p q := by
    refine StructMem.mono (frame_struct hsm hfr) (fun a ha => ?_)
    rw [m1, Function.update_of_ne (by omega)]

  refine Ends.callG (R := fun m _ => ArrL m (vb n 18) (ownList S C) ∧ ArrL m (vb n 19) (recList S C) ∧
        m (lensB n K b) = (ownList S C).length ∧
        m (lensB n K b + 1) = (recList S C).length ∧
        (¬ IsLeaf n C →
          ArrL m (vb n 20) (recList S (2 * C)) ∧ ArrL m (vb n 21) (recList S (2 * C + 1)) ∧
          ArrL m (vb n 22) (onList S C (2 * C)) ∧
          ArrL m (vb n 23) (onList S C (2 * C + 1)) ∧
          m (lensB n K b + 2) = (recList S (2 * C)).length ∧
          m (lensB n K b + 3) = (recList S (2 * C + 1)).length ∧
          m (lensB n K b + 4) = (onList S C (2 * C)).length ∧
          m (lensB n K b + 5) = (onList S C (2 * C + 1)).length) ∧
        Frame σ1.mem m [(vb n 18, 6 * n), (upB n K, 2 * b + 8)])
    (T₁ := 500 * (n + b + 1)) (vals := stdArgs n K b p q ++ [(C : ℤ)]) ?_ ?_ hpL (by omega) ?_
    (HL lim (d + 1) d n K b p q S σ1.mem C hok hb hθ sm1 hC1 hCK) ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial
  · simp [Expr.val, hσ1, State.setm, l0, l1, l2, l3, l4, l6, stdArgs]
  · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, cbE_cost, stepB]
    omega
  rintro σ2 hloc2 ⟨L1, L2, L3, L4, L5, L6⟩
  have htab' : ∀ C', C < C' → C' < K → TabOk σ.mem n K b S (gam p q) C' (fpOf S (gam p q) K b i) :=
    fun C' h1 h2 => htab C' (by omega) h2
  obtain ⟨M1, M2, M3⟩ := mem_after_lists (S := S) (γ := gam p q) C (fpOf S (gam p q) K b i) hCK htb
    hfr htab' (by rw [← m1]; exact L6)
  have env : CellEnv σ2.mem n K b S p q C (fpOf S (gam p q) K b i) :=
    ⟨frame_struct hsm M3, L1, L2, L3, L4, L5, fun hlf => by
      have := child_lt n C hC1 (by omega) hlf
      exact ⟨M2 (2 * C) (by omega) (by omega), M2 (2 * C + 1) (by omega) (by omega)⟩⟩
  have z : ∀ x, x ≠ 7 → σ2.loc x = σ.loc x := fun x hx => (hloc2 x hx).trans rfl
  refine Ends.mono (step_tail hX hY hB hLoc hH hS hP0 hP1 hok hb hθ hfa hsp hi hC.symm σ2
    ((z 0 (by norm_num)).trans l0) ((z 1 (by norm_num)).trans l1) ((z 2 (by norm_num)).trans l2)
    ((z 3 (by norm_num)).trans l3) ((z 4 (by norm_num)).trans l4) ((z 5 (by norm_num)).trans l5)
    ((z 6 (by norm_num)).trans l6) env M1 M2 M3) ?_ (fun _ h => h)
  simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, cbE_cost, stepB]
  omega

end IntervalMaxCutEPTAS.Impl.F5
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F5

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

def dpBody : Stmt :=
  .seq (.set 5 (lensE 6))
  (.seq (.set 6 (.op .sub (.var 1) (.const 1)))
  (.seq (.while (.lt (.const 0) (.var 6)) cellStep)
   (.set 0 (.const 0))))

theorem lensE_safe6 {lim : Limits} {K b p q d : ℕ} (hok : Ok lim n K b p q d) (σ : State)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h2 : σ.loc 2 = b) :
    (lensE 6).Safe lim σ := by
  have hW := (wordOk_of_ok hok).lin
  obtain ⟨hK, hsp⟩ := space_facts hok
  have : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at this
  simp [lensE, h0, h1, h2, abs_le, -abs_mul]
  constructorm* _ ∧ _ <;> push_cast <;> nlinarith

theorem sum_reflect (K : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (K - 1), f (K - 1 - i) = ∑ C ∈ Finset.Ico 1 K, f C := by
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect (fun k => f (1 + k)) (K - 1)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  congr 1; omega

set_option maxHeartbeats 1000000 in
theorem dp_spec {lim : Limits} {P : Program} (hX : P[iX]? = some bodyX) (hY : P[iY]? = some bodyY)
    (hB : P[iBot]? = some bodyBot) (hL : SpecListsG P) (hLoc : SpecLocG P) (hH : SpecHornerG P)
    (hS : P[iSum]? = some bodySum) (hP0 : P[iT0]? = some bodyT0) (hP1 : P[iT1]? = some bodyT1)
    {d K b p q : ℕ} {S : Setup n} {mem : ℕ → ℤ} (hok : Ok lim n K b p q d) (hb : S.b = b)
    (hθ : S.θ < 2 * bigM n) (hfa : DPFacts S (gam p q))
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space) (hsm : StructMem mem n K S p q) :
    Ends lim P d dpBody ⟨frame (stdArgs n K b p q), mem⟩ (costDP n b (gam p q))
      (fun σ' => TablesMem σ'.mem n K b S (gam p q) ∧
        Frame mem σ'.mem [(vb n 16, 8 * n), (upB n K, 2 * b + 8), (cb n K 6, K),
          (tbl0 n K b, tableTotal S (gam p q))]) := by
  have hK := hok.hK
  have hW := (wordOk_of_ok hok).lin
  have hl := lay n K b
  obtain ⟨hKb, hspb⟩ := space_facts hok
  have hM1 : 1 ≤ bigM n := Nat.one_le_two_pow
  have hK8 : 8 ≤ K := by omega
  have hsum := dp_sum_le S b hb hok.hb hθ (gam p q) hfa
  have hre := sum_reflect K (fun C => 4 + stepB S b (gam p q) C)
  have hcB : ∑ C ∈ Finset.Ico 1 K, (4 + stepB S b (gam p q) C) ≤
      ∑ C ∈ Finset.Ico 1 (8 * bigM n), cellB S b (gam p q) C := by
    rw [← hK]
    exact Finset.sum_le_sum (fun C _ => by unfold stepB cellB; omega)
  set σ0 : State := ⟨frame (stdArgs n K b p q), mem⟩ with hσ0
  have f0 : σ0.loc 0 = n := by simp [hσ0, frame, stdArgs]
  have f1 : σ0.loc 1 = K := by simp [hσ0, frame, stdArgs]
  have f2 : σ0.loc 2 = b := by simp [hσ0, frame, stdArgs]
  have f3 : σ0.loc 3 = p := by simp [hσ0, frame, stdArgs]
  have f4 : σ0.loc 4 = q := by simp [hσ0, frame, stdArgs]
  unfold dpBody
  refine Ends.setB (lensE_safe6 hok σ0 f0 f1 f2) (by simp only [lensE_cost]; omega) ?_
  rw [lensE_val 6 σ0 K b f0 f1 f2]
  set σ5 := σ0.setv 5 ((lensB n K b + 6 : ℕ) : ℤ) with hσ5
  refine Ends.setB ?_ (by simp only [Expr.cost, lensE_cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, hσ5, State.setv_loc]
    rw [Function.update_of_ne (by norm_num), f1]
    refine ⟨trivial, by push_cast; omega, ?_⟩
    rw [abs_le]; constructor <;> push_cast <;> omega
  set σ6 := σ5.setv 6 ((Expr.op .sub (.var 1) (.const 1)).val σ5) with hσ6
  have hloc : ∀ x, x ≠ 5 → x ≠ 6 → σ6.loc x = σ0.loc x := by
    intro x h1 h2; simp [hσ6, hσ5, Function.update_of_ne h1, Function.update_of_ne h2]
  refine Ends.whileSB (fun i σ => DI n K b p q S mem i σ) (K - 1)
    (fun i => stepB S b (gam p q) (K - 1 - i)) ?_ ?_ ?_ ?_
  · refine ⟨(hloc 0 (by norm_num) (by norm_num)).trans f0, (hloc 1 (by norm_num) (by norm_num)).trans f1,
      (hloc 2 (by norm_num) (by norm_num)).trans f2, (hloc 3 (by norm_num) (by norm_num)).trans f3,
      (hloc 4 (by norm_num) (by norm_num)).trans f4, ?_, ?_, fun C' h1 h2 => by omega,
      fun a _ => by simp [hσ6, hσ5, hσ0]⟩
    · simp only [hσ6, hσ5, State.setv_loc]
      rw [Function.update_of_ne (by norm_num), Function.update_self, fpOf_zero]
      have := hl.2.2.2.2.2.2.2; have := hl.1; congr 1
    · simp only [hσ6, hσ5, State.setv_loc, Function.update_self, Expr.val, Op.eval]
      rw [Function.update_of_ne (by norm_num), f1]
      push_cast; omega
  · simp only [Cond.cost, Expr.cost]
    rw [hre]
    simp only [lensE_cost] at *
    omega
  · intro i σ hi hI
    refine ⟨⟨by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; omega, trivial⟩, ?_, ?_⟩
    · simp only [Cond.Holds, Expr.val, hI.2.2.2.2.2.2.1]; push_cast; omega
    · exact dp_step hX hY hB hL hLoc hH hS hP0 hP1 hok hb hθ hfa hsp hsm i (by omega) σ hI
  · intro σ hI
    obtain ⟨-, -, -, -, -, -, l6, htab, hfr⟩ := hI
    refine ⟨⟨by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; omega, trivial⟩, ?_, ?_⟩
    · simp only [Cond.Holds, Expr.val, l6]; push_cast; omega
    refine Ends.setL (by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; omega) (by
      simp only [Cond.cost, Expr.cost]
      rw [hre]
      simp only [lensE_cost] at *
      omega) ?_
    rw [fpOf_full S (gam p q) K b hK (by omega)] at htab
    refine ⟨fun C h1 h2 => ?_, hfr⟩
    obtain ⟨t1, t2, t3, t4⟩ := htab C (by omega) h2
    exact ⟨t2, t1, t3, t4⟩

end IntervalMaxCutEPTAS.Impl.F5

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light

def bodyDP : Stmt := F5.dpBody

def HasDP (P : Program) : Prop :=
  P[13]? = some bodyDP ∧ P[18]? = some F5.bodyX ∧ P[19]? = some F5.bodyY ∧
    P[20]? = some F5.bodyBot ∧ P[21]? = some F5.bodySum ∧ P[22]? = some F5.bodyT1 ∧
    P[23]? = some F5.bodyT0

theorem specDP (P : Program) (hP : HasDP P) (hL : SpecListsG P) (hLoc : SpecLocG P)
    (hH : SpecHornerG P) : SpecDP P := by
  obtain ⟨h13, h18, h19, h20, h21, h22, h23⟩ := hP
  refine ⟨bodyDP, h13, ?_⟩
  intro lim d n K b p q S mem hok hb hθ hfa hsp hsm
  exact F5.dp_spec h18 h19 h20 hL hLoc hH h21 h23 h22 hok hb hθ hfa hsp hsm

end IntervalMaxCutEPTAS.Impl
end


