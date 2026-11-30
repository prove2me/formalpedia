-- Prove2me | Definitions.hex_17.hex_34.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U6a
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_U6a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:40:37.926579+00:00
-- url     : https://prove2.me/theorems/17347221-37c7-5e90-abf9-4a4e991183e2
-- title:
--   L28 library U6a: phase C
-- statement:
--   Phase C: the group loop calling the partial-match decider on each key bucket, then either the bisection/printing block or printing the no-solution answer, with output specification and cost.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_34.hex_91.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U5
section SMainD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

def phC (Q : Program) : Block := grpLoop Q ;; vIte rFND (yesB Q) (opsB onO)

def PairOK (X : ℕ → ℤ) (n NL : ℕ) (τ : ℤ) (ia ib : ℕ) : Prop :=
  dotv X n (n + 7 + ia * n) = τ - dotv X n (n + 7 + NL * n + ib * n) ∧
  ∀ u < n, X (n + 7 + ia * n + u) + X (n + 7 + NL * n + ib * n + u) = 0 ∨
    X (n + 7 + ia * n + u) + X (n + 7 + NL * n + ib * n + u) = 1

def OutPost (X : ℕ → ℤ) (n NL NR : ℕ) (τ : ℤ) (σ' : St) : Prop :=
  σ' 1 rN = n ∧ σ' 1 rZERO = 0 ∧
  ((∃ ia < NL, ∃ ib < NR, PairOK X n NL τ ia ib ∧ σ' 0 0 = n + 1 ∧ σ' 0 1 = 1 ∧
      (∀ t < n, σ' 0 (2 + t) = X (n + 7 + ia * n + t) + X (n + 7 + NL * n + ib * n + t)) ∧
      ∀ i, n + 2 ≤ i → σ' 0 i = 0) ∨
    ((¬ ∃ ia < NL, ∃ ib < NR, PairOK X n NL τ ia ib) ∧ σ' 0 0 = 1 ∧ σ' 0 1 = 0 ∧
      ∀ i, 2 ≤ i → σ' 0 i = 0))

def A0 (K : ℕ) : ℝ := 200 * (2 * wordLen (K : ℤ) + 20)

def costG (K Wb n NL NR : ℕ) (Cq A B : ℝ) : ℝ :=
  NL * (38 * U K Wb + 5 * oFor K Wb + A0 K * Cq) + ((NL + NR) * n : ℕ) * (6 * U K Wb + oFor K Wb) +
    A0 K * Cq * (A * NL + B * NR) + 2 * oFor K Wb

def costC (K Wb n w NL NR : ℕ) (Cq A B : ℝ) : ℝ :=
  costG K Wb n NL NR Cq A B + (U K Wb + yesCost K Wb (n / 3) NL NR (n / 3 - 2 * w + n / 3) n
    (Cq * (1 + A * NL + B * NR)))

theorem Mt_congr {σ σ' : St} (h8 : σ 8 = σ' 8) (h9 : σ 9 = σ' 9) (k lo hi nb n2 L : ℕ) :
    Mt σ k lo hi nb n2 L ↔ Mt σ' k lo hi nb n2 L := by
  unfold Mt; rw [Aof_congr h8, Bof_congr h9]

theorem mkCost_mono2 {K Wb na na' nb nb' n2 : ℕ} {T T' : ℝ} (h1 : na ≤ na') (h2 : nb ≤ nb')
    (h3 : T ≤ T') : mkCost K Wb na nb n2 T ≤ mkCost K Wb na' nb' n2 T' := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  unfold mkCost
  have e1 : ((na * n2 : ℕ) : ℝ) ≤ ((na' * n2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right _ h1
  have e2 : ((nb * n2 : ℕ) : ℝ) ≤ ((nb' * n2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right _ h2
  have e3 : (0 : ℝ) ≤ 200 * (2 * wordLen (K : ℤ) + 20) := by positivity
  have := mul_le_mul_of_nonneg_left h3 e3
  nlinarith

theorem yesCost_mono {K Wb m3 ca ca' cb cb' n2 n : ℕ} {T T' : ℝ} (h1 : ca ≤ ca') (h2 : cb ≤ cb')
    (h3 : T ≤ T') : yesCost K Wb m3 ca cb n2 n T ≤ yesCost K Wb m3 ca' cb' n2 n T' := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have hm := mkCost_mono2 (K := K) (Wb := Wb) (n2 := n2) h1 h2 h3
  have hc : (cb : ℝ) ≤ cb' := by exact_mod_cast h2
  have hX : 0 ≤ (12 * U K Wb + ((n : ℝ) * (10 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
      (U K Wb + 2 * U K Wb)) + oFor K Wb := by positivity
  unfold yesCost
  have hmm : (((m3 + m3 : ℕ) : ℝ)) * ((11 * U K Wb + mkCost K Wb ca cb n2 T) + oFor K Wb) ≤
      (((m3 + m3 : ℕ) : ℝ)) * ((11 * U K Wb + mkCost K Wb ca' cb' n2 T') + oFor K Wb) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcc := mul_le_mul_of_nonneg_right hc hX
  linarith

theorem keyL_le (X : ℕ → ℤ) (n : ℕ) (τ : ℤ) (b : ℕ) (hb : ∀ u < n, |X (b + u)| ≤ 1) :
    Ssh X n τ + dotv X n b ≤ Ssh X n τ + Ssh X n τ := by
  have h1 := dotv_abs X n b n le_rfl hb
  have h2 := (Ssh_bounds X n τ).2
  have h3 := abs_nonneg τ
  rw [abs_le] at h1; linarith

theorem grp_cost_le (K Wb n2 n NL NR nk : ℕ) (ca cb : ℕ → ℕ) (Cq A B : ℝ) (hCq : 0 ≤ Cq)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hnk : nk ≤ NL) (hsa : ∑ e ∈ Finset.range nk, ca e ≤ NL)
    (hsb : ∑ e ∈ Finset.range nk, cb e ≤ NR) (hn2 : n2 ≤ n) :
    (∑ e ∈ Finset.range nk, (8 * U K Wb + mkCost K Wb (ca e - 0) (cb e) n2
      (Cq * (1 + A * ((ca e - 0 : ℕ) : ℝ) + B * (cb e : ℝ))))) + nk * oFor K Wb + 2 * oFor K Wb ≤
      costG K Wb n NL NR Cq A B := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have hA0 : 0 ≤ A0 K := by unfold A0; positivity
  have hG : 0 ≤ 6 * U K Wb + oFor K Wb := by positivity
  set α := 38 * U K Wb + 4 * oFor K Wb + A0 K * Cq
  set β := (n : ℝ) * (6 * U K Wb + oFor K Wb) + A0 K * Cq * A
  set γ := (n : ℝ) * (6 * U K Wb + oFor K Wb) + A0 K * Cq * B
  have hn2' : (n2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hper : ∀ e, 8 * U K Wb + mkCost K Wb (ca e - 0) (cb e) n2
      (Cq * (1 + A * ((ca e - 0 : ℕ) : ℝ) + B * (cb e : ℝ))) ≤ α + (ca e : ℝ) * β + (cb e : ℝ) * γ := by
    intro e
    simp only [Nat.sub_zero, mkCost]
    have h1 : (0 : ℝ) ≤ ca e := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ cb e := Nat.cast_nonneg _
    have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn2' hG) h1
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn2' hG) h2
    push_cast
    have e0 : 200 * (2 * (wordLen (K : ℤ) : ℝ) + 20) = A0 K := by unfold A0; push_cast; ring
    rw [e0]
    simp only [α, β, γ]
    nlinarith
  have hs := Finset.sum_le_sum fun e (_ : e ∈ Finset.range nk) => hper e
  have hr : ∑ e ∈ Finset.range nk, (α + (ca e : ℝ) * β + (cb e : ℝ) * γ) =
      nk * α + (∑ e ∈ Finset.range nk, (ca e : ℝ)) * β + (∑ e ∈ Finset.range nk, (cb e : ℝ)) * γ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_mul, Finset.sum_mul]
  rw [hr] at hs
  have ha : (∑ e ∈ Finset.range nk, (ca e : ℝ)) ≤ NL := by rw [← Nat.cast_sum]; exact_mod_cast hsa
  have hb : (∑ e ∈ Finset.range nk, (cb e : ℝ)) ≤ NR := by rw [← Nat.cast_sum]; exact_mod_cast hsb
  have hnk' : (nk : ℝ) ≤ NL := by exact_mod_cast hnk
  have hβ : 0 ≤ β := by positivity
  have hγ : 0 ≤ γ := by positivity
  have hα : 0 ≤ α := by positivity
  have t1 := mul_le_mul_of_nonneg_right ha hβ
  have t2 := mul_le_mul_of_nonneg_right hb hγ
  have t3 := mul_le_mul_of_nonneg_right hnk' hα
  have t4 := mul_le_mul_of_nonneg_right hnk' hO
  unfold costG
  push_cast
  simp only [α, β, γ] at t1 t2 t3 hs
  nlinarith

theorem Aof_len (σ : St) (b n2 m : ℕ) : (Aof σ b n2 m).length = m := by simp [Aof]
theorem Bof_len (σ : St) (b n2 m : ℕ) : (Bof σ b n2 m).length = m := by simp [Bof]

theorem keyOf_pL (X : ℕ → ℤ) (n w L : ℕ) (S : ℤ) (i : ℕ) :
    keyOf (pLof n w L S) X i = S + dotv X n (n + 7 + i * n) := by simp [keyOf, pLof]

theorem keyOf_pR (X : ℕ → ℤ) (n w L NL : ℕ) (S τ : ℤ) (i : ℕ) :
    keyOf (pRof n w L NL S τ) X i = S + τ - dotv X n (n + 7 + NL * n + i * n) := by
  simp [keyOf, pRof]; ring

theorem rec_end (i NL n : ℕ) (h : i < NL) : i * n + n ≤ NL * n := by
  have := Nat.mul_le_mul_right n (show i + 1 ≤ NL by omega); rwa [Nat.add_one_mul] at this

theorem yesCost_ge (K Wb m3 ca cb n2 n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    2 * U K Wb ≤ yesCost K Wb m3 ca cb n2 n T := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have : (0 : ℝ) ≤ mkCost K Wb ca cb n2 T := by unfold mkCost; positivity
  unfold yesCost
  have h1 : (0 : ℝ) ≤ ((m3 + m3 : ℕ) : ℝ) * ((11 * U K Wb + mkCost K Wb ca cb n2 T) + oFor K Wb) := by
    positivity
  have h2 : (0 : ℝ) ≤ (cb : ℝ) * ((12 * U K Wb + ((n : ℝ) * (10 * U K Wb + oFor K Wb) +
      2 * oFor K Wb) + (U K Wb + 2 * U K Wb)) + oFor K Wb) := by positivity
  have h3 : (0 : ℝ) ≤ (n : ℝ) * (10 * U K Wb + oFor K Wb) := by positivity
  linarith

section PhC
variable {K : ℕ} {low : ℕ → ℤ}

theorem VT_absurd {B : Block} {P : St → Prop} {Q : St → St → Prop} {C : St → ℝ}
    (h : ∀ σ, ¬ P σ) : VT K low B P Q C := by
  intro Pr b hP c hc ⟨_, hp⟩; exact absurd hp (h _)

set_option maxHeartbeats 32000000 in
theorem VT_phC {Q : Program} (hQ : Deterministic Q) (Cq le re : ℝ) (hCq : 0 ≤ Cq)
    (hPMQ : ∀ (m : ℕ) (A : List (BinStr m)) (B : List (QueryStr m)), Even m → A.Nodup → B.Nodup →
      (∀ y ∈ B, 2 * (specified y).card = m) →
      Outputs Q blankTape (pmWords A B) (decisionWords (∃ x ∈ A, ∃ y ∈ B, Matches x y)) ∧
      CostWithin Q blankTape (pmWords A B)
        (Cq * (1 + (2 : ℝ) ^ (le * m) * A.length + (2 : ℝ) ^ (re * m) * B.length)))
    (X : ℕ → ℤ) (n w L NL NR : ℕ) (τ : ℤ) (V Wb : ℕ) (σA σB σ2 σC : St)
    (T : TwoPass X (pLof n w L (Ssh X n τ)) (pRof n w L NL (Ssh X n τ) τ) σA σB σ2 NL NR)
    (hfC : ∀ t, t ≠ 1 → σC t = σ2 t) (hnk0 : 0 ≤ σB 1 rNK)
    (hC : CRegs n (n / 3) (n / 3 - 2 * w + n / 3) L (n + 7) (n + 7 + NL * n) (σB 1 rNK).toNat σC)
    (hz0 : ∀ i, σC 0 i = 0) (hfz : ∀ t i, 20 ≤ t → σC t i = 0)
    (hn : 1 ≤ n) (h2w : 2 * w ≤ n / 3) (hL : L = n + 6 + NL * n + NR * n)
    (hA1 : ∀ i < NL, ∀ u < n, |X (n + 7 + i * n + u)| ≤ 1)
    (hB1 : ∀ i < NR, ∀ u < n, |X (n + 7 + NL * n + i * n + u)| ≤ 1)
    (hsuf : ∀ ia < NL, ∀ ib < NR, ∀ u, n / 3 ≤ u → u < n →
      X (n + 7 + ia * n + u) + X (n + 7 + NL * n + ib * n + u) = 0 ∨
      X (n + 7 + ia * n + u) + X (n + 7 + NL * n + ib * n + u) = 1)
    (hcnt : ∀ i < NR,
      ((Finset.range (n / 3)).filter fun u => X (n + 7 + NL * n + i * n + u) ≠ 0).card = w)
    (hK : 20 + NL + n < K)
    (hV : 5 * Mof L n (Ssh X n τ) * Mof L n (Ssh X n τ) ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hW : 10 ≤ Wb) :
    VT K low (phC Q) (fun σ => σ = σC) (fun _ σ' => OutPost X n NL NR τ σ')
      (fun _ => costC K Wb n w NL NR Cq ((2 : ℝ) ^ (le * ((n / 3 - 2 * w + n / 3 : ℕ) : ℝ)))
        ((2 : ℝ) ^ (re * ((n / 3 - 2 * w + n / 3 : ℕ) : ℝ)))) := by
  obtain ⟨hS1, hSZ⟩ := Ssh_bounds X n τ
  set S := Ssh X n τ with hSdef
  obtain ⟨M, hMdef⟩ : ∃ M, M = Mof L n S := ⟨_, rfl⟩
  rw [← hMdef] at hV
  have hSt : ((S.toNat : ℕ) : ℤ) = S := Int.toNat_of_nonneg (by omega)
  obtain ⟨P3, hP3⟩ : ∃ P3, P3 = 3 ^ (n / 3) := ⟨_, rfl⟩
  have hMe : M = L + P3 + 2 * S.toNat + 100 := by rw [hMdef, hP3]; rfl
  have h3M : 3 ^ (n / 3) ≤ M := by rw [← hP3]; omega
  have hLM : L + 100 ≤ M := by omega
  have hSM : S + S + 100 ≤ M := by
    have h2 : (M : ℤ) = (L : ℤ) + (P3 : ℤ) + 2 * ((S.toNat : ℕ) : ℤ) + 100 := by
      rw [hMe]; push_cast; ring
    rw [hSt] at h2; omega
  have hM1 : 1 ≤ M := by omega
  have hMM : 100 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  have h5 : 5 * M * M = 5 * (M * M) := by ring
  have hMV : M ≤ V := by omega
  have hMMV : M * M ≤ V := by omega
  have wa : ∀ x : ℤ, |x| ≤ V → wordLen x ≤ Wb := fun x h => wl_le (by rw [abs_le] at h; omega) hVW
  have hNLn : NL ≤ NL * n := Nat.le_mul_of_pos_right _ hn
  have hNRn : NR ≤ NR * n := Nat.le_mul_of_pos_right _ hn
  have hn2n : n / 3 - 2 * w + n / 3 ≤ n := by omega
  obtain ⟨nk, hnkNL, enk, hKS⟩ := T.ksinv
  rw [enk] at hC
  simp only [Int.toNat_natCast] at hC
  obtain ⟨cE, cER, cONE, cZERO, cTI, cTHREE, cC6, cN2, cL, cNF, cFND, cFK, cM3, cN, cLB0, cRB0⟩ := hC
  have x0 := T.x0
  have x1 := T.x1
  have x2 := T.x2
  have kp : ∀ t, t ≠ 1 → t ≠ 5 → t ≠ 11 → t ≠ 9 → t ≠ 13 → t ≠ 6 → σC t = σB t := fun t h1 h5 h11 h9 h13 h6 =>
    funext fun j => by rw [hfC t h1]; exact T.keep t h1 h5 h11 h9 h13 h6 j
  have eC6 : σC 6 = σB 6 := by rw [hfC 6 (by norm_num)]; exact funext T.keep6
  have eC10 : σC 10 = σB 10 := kp 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have eC12 : σC 12 = σB 12 := kp 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have eC2 : σC 2 = X := by rw [hfC 2 (by norm_num), x2]
  have c10 : ∀ k, 0 ≤ σB 10 k ∧ σB 10 k ≤ NL := fun k => ⟨(T.IL4 k).1, (T.IL4 k).2.1⟩
  have c11 : ∀ k, 0 ≤ σ2 11 k ∧ σ2 11 k ≤ NR := fun k => ⟨(T.IR.2.2.2.1 k).1, (T.IR.2.2.2.1 k).2.1⟩

  set ks : ℕ → ℕ := fun e => (σB 6 e).toNat with hks
  set ca : ℕ → ℕ := fun e => (σB 10 (ks e)).toNat with hca
  set cb : ℕ → ℕ := fun e => (σ2 11 (ks e)).toNat with hcb
  set n2 := n / 3 - 2 * w + n / 3 with hn2
  set Aw : ℝ := (2 : ℝ) ^ (le * (n2 : ℝ)) with hAw
  set Bw : ℝ := (2 : ℝ) ^ (re * (n2 : ℝ)) with hBw
  have hAw0 : 0 ≤ Aw := by positivity
  have hBw0 : 0 ≤ Bw := by positivity
  set Tc : ℕ → ℝ := fun e => Cq * (1 + Aw * ((ca e - 0 : ℕ) : ℝ) + Bw * (cb e : ℝ)) with hTc
  set Tmax : ℝ := Cq * (1 + Aw * NL + Bw * NR) with hTmax

  have keyb : ∀ k, 0 < σB 10 k → (k : ℤ) + 1 ≤ S + S + 1 ∧ ∃ i < NL, keyN (pLof n w L S) X i = k := by
    intro k hk
    have g := (T.gL k).1 0 (by show 0 < (σB 10 k).toNat; omega)
    rw [x0] at g
    obtain ⟨-, hi, hkey, -⟩ := g
    set i := orig (pLof n w L S) σB k 0
    refine ⟨?_, i, hi, hkey⟩
    rw [← hkey]; unfold keyN
    have := keyL_le X n τ (n + 7 + i * n) (hA1 i hi)
    have h0 : 0 ≤ keyOf (pLof n w L S) X i := by
      have := keyL_nonneg X n w L τ (n + 7 + i * n) (hA1 i hi)
      rw [keyOf_pL]; linarith
    rw [Int.toNat_of_nonneg h0, keyOf_pL]; linarith
  have hks_le : ∀ e < nk, ks e + 1 ≤ M := fun e he => by
    have h1 := (hKS.1 e he)
    have := (keyb _ h1.2).1
    have : ((ks e : ℕ) : ℤ) + 1 ≤ M := by simp only [hks]; omega
    exact_mod_cast this
  have hsum_a := T.sum_ca nk hKS
  have hsum_b := T.sum_cb nk hKS
  have heven : Even n2 := ⟨n / 3 - w, by omega⟩
  have hw2 : 2 * ((pLof n w L S).d + w) = (pLof n w L S).n2 := by simp only [pLof]; omega
  have hcnt' : ∀ i < NR, ((Finset.range (pLof n w L S).m3).filter fun u =>
      X ((pRof n w L NL S τ).b0 + i * (pLof n w L S).n + u) ≠ 0).card = w := fun i hi => hcnt i hi
  have h8 : σC 8 = σ2 8 := hfC 8 (by norm_num)
  have h9 : σC 9 = σ2 9 := hfC 9 (by norm_num)

  have pmcall : ∀ (σ : St), σ 8 = σ2 8 → σ 9 = σ2 9 → ∀ k lo hi, lo ≤ hi → hi ≤ (σB 10 k).toNat →
      Outputs Q blankTape (pmWords (Aof σ (k * L + lo * n2) n2 (hi - lo)) (Bof σ (k * L) n2
        (σ2 11 k).toNat)) (decisionWords (Mt σ k lo hi (σ2 11 k).toNat n2 L)) ∧
      CostWithin Q blankTape (pmWords (Aof σ (k * L + lo * n2) n2 (hi - lo)) (Bof σ (k * L) n2
        (σ2 11 k).toNat)) (Cq * (1 + Aw * ((hi - lo : ℕ) : ℝ) + Bw * ((σ2 11 k).toNat : ℝ))) := by
    intro σ e8 e9 k lo hi hlh hhi
    rw [Aof_congr e8, Bof_congr e9]
    have hm : Mt σ k lo hi (σ2 11 k).toNat n2 L ↔ Mt σ2 k lo hi (σ2 11 k).toNat n2 L :=
      Mt_congr e8 e9 _ _ _ _ _ _
    rw [hm]
    have h := hPMQ (pLof n w L S).n2 _ _ heven (T.Aof_nodup k lo hi hhi) (T.Bof_nodup k)
      (T.Bof_spec k w hw2 hcnt')
    rw [Aof_len, Bof_len] at h
    exact ⟨h.1, h.2⟩
  have hca_e : ∀ e < nk, σC 10 (ks e) = ca e := fun e he => by
    rw [eC10]; simp only [hca]; rw [Int.toNat_of_nonneg (c10 _).1]
  have hcb_e : ∀ e < nk, σC 11 (ks e) = cb e := fun e he => by
    rw [hfC 11 (by norm_num)]; simp only [hcb]; rw [Int.toNat_of_nonneg (c11 _).1]
  have hks_e : ∀ e < nk, σC 6 e = ks e := fun e he => by
    rw [eC6]; simp only [hks]; rw [Int.toNat_of_nonneg (hKS.1 e he).1]
  have hca_le : ∀ e, ca e ≤ NL := fun e => by simp only [hca]; have := c10 (ks e); omega
  have hcb_le : ∀ e, cb e ≤ NR := fun e => by simp only [hcb]; have := c11 (ks e); omega
  have hsz : ∀ e < nk, ca e * n2 ≤ L ∧ cb e * n2 ≤ L ∧ ca e ≤ L ∧ cb e ≤ L ∧ ks e ≤ V ∧
      ks e * L + L ≤ V := fun e he => by
    have a1 := Nat.mul_le_mul (hca_le e) hn2n
    have a2 := Nat.mul_le_mul (hcb_le e) hn2n
    have a3 := hks_le e he
    have a4 : (ks e + 1) * L ≤ M * M := Nat.mul_le_mul a3 (by omega)
    rw [Nat.add_one_mul] at a4
    refine ⟨by omega, by omega, by have := hca_le e; omega, by have := hcb_le e; omega, by omega,
      by omega⟩
  have hM100 : 100 ≤ M := by omega
  have hV2 : 4 + 2 * L ≤ V := by omega
  have h6M : 6 * M ≤ V := by omega
  have hG := VT_grpLoop (K := K) (low := low) hQ Wb V σC nk 20 n2 L ks ca cb Tc
    (fun e => by simp only [hTc]; positivity) cE cER cONE cZERO cTI cTHREE cC6 cN2 cL
    (by rw [cNF]; rfl) cFND cFK le_rfl (by omega) hfz hks_e hca_e hcb_e
    (fun e he u hu => by
      rw [h8, zero_mul, add_zero]; exact T.cells8 (ks e) u (by simp only [Nat.sub_zero] at hu; exact hu))
    (fun e he u hu => by rw [h9]; exact T.cells9 (ks e) u hu) hsz (by omega) hV2 (by omega)
    (by omega) hVW
    (fun e he => pmcall σC h8 h9 (ks e) 0 (ca e) (Nat.zero_le _) le_rfl)
  refine VT.costc (c := ((∑ e ∈ Finset.range nk, (8 * U K Wb + mkCost K Wb (ca e - 0) (cb e) n2
    (Tc e))) + nk * oFor K Wb + 2 * oFor K Wb) + (U K Wb + yesCost K Wb (n / 3) NL NR n2 n Tmax))
    ?_ ?_
  swap
  · unfold costC
    have := grp_cost_le K Wb n2 n NL NR nk ca cb Cq Aw Bw hCq hAw0 hBw0 hnkNL (T.sum_ca nk hKS)
      (T.sum_cb nk hKS) hn2n
    simp only [hTc]
    linarith
  unfold phC
  refine VT_stepG hG rfl ?_
  rintro σG ⟨GI, eE, eER, eONE⟩
  obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8, G9, G10⟩ := GI
  have g8 : σG 8 = σ2 8 := by rw [← h8]; exact funext fun i => G1 8 i (by norm_num) (by norm_num)
  have g9 : σG 9 = σ2 9 := by rw [← h9]; exact funext fun i => G1 9 i (by norm_num) (by norm_num)
  have eG2 : σG 2 = X := by rw [← eC2]; exact funext fun i => G1 2 i (by norm_num) (by norm_num)
  have g0 : ∀ i, σG 0 i = 0 := fun i => by rw [G1 0 i (by norm_num) (by norm_num)]; exact hz0 i
  have gr : ∀ r, r ∉ Egrp → σG 1 r = σC 1 r := G3
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  refine VT_iteC Wb (r := rFND) (by decide) ?_ ?_
    (fun σ e => by subst e; exact wa _ (by rw [abs_of_nonneg G5]; omega))
  · by_cases hF : 0 < σG 1 rFND
    swap
    · exact VT_absurd (fun σ ⟨e, h⟩ => hF (e ▸ h))
    obtain ⟨e, he, hMk, hFK⟩ := G10 hF
    have hlo1 : ∀ j < ca e, 0 ≤ σB 12 (ks e * L + j) := fun j hj => ((T.gL (ks e)).1 j hj).1
    have hlo2 : ∀ j < cb e, 0 ≤ σ2 13 (ks e * L + j) := fun j hj => ((T.gR (ks e)).1 j hj).1
    have hoaL : ∀ j < ca e, orig (pLof n w L S) σB (ks e) j < NL := fun j hj => T.oa_lt _ j hj
    have hobL : ∀ j < cb e, orig (pRof n w L NL S τ) σ2 (ks e) j < NR := fun j hj => T.ob_lt _ j hj
    have hcaT : ca e ≤ 2 ^ (n / 3 + n / 3) := by
      have h1 := T.ca_le (ks e)
      have h2 : 3 ^ (n / 3) ≤ 4 ^ (n / 3) := Nat.pow_le_pow_left (by norm_num) _
      have h3 : (4 : ℕ) ^ (n / 3) = 2 ^ (n / 3 + n / 3) := by
        rw [← two_mul, pow_mul]; norm_num
      exact le_trans h1 (le_trans h2 h3.le)
    have hy := VT_yes (K := K) (low := low) hQ Wb V σG (20 + nk) (n / 3) (ks e) (ca e) (cb e) n2 L n
      (n + 7) (n + 7 + NL * n) (fun j => orig (pLof n w L S) σB (ks e) j)
      (fun j => orig (pRof n w L NL S τ) σ2 (ks e) j) Tmax (by positivity) hFK
      (by rw [gr _ (by decide)]; exact cM3) (by rw [gr _ (by decide)]; exact cN)
      (by rw [gr _ (by decide)]; exact cL) (by rw [gr _ (by decide)]; exact cLB0)
      (by rw [gr _ (by decide)]; exact cRB0) (by rw [G4]; push_cast; ring) eONE
      (by rw [gr _ (by decide)]; exact cZERO) (by rw [gr _ (by decide)]; exact cTI)
      (by rw [gr _ (by decide)]; exact cTHREE) (by rw [gr _ (by decide)]; exact cN2) (by omega)
      (by omega) G2 (by rw [G1 10 _ (by norm_num) (by norm_num)]; exact hca_e e he)
      (by rw [G1 11 _ (by norm_num) (by norm_num)]; exact hcb_e e he) hcaT
      (fun j hj => by
        rw [G1 12 _ (by norm_num) (by norm_num), eC12]
        exact (Int.toNat_of_nonneg (hlo1 j hj)).symm)
      (fun j hj => by
        rw [G1 13 _ (by norm_num) (by norm_num), hfC 13 (by norm_num)]
        exact (Int.toNat_of_nonneg (hlo2 j hj)).symm)
      (fun u hu => by rw [g8]; exact T.cells8 (ks e) u hu)
      (fun u hu => by rw [g9]; exact T.cells9 (ks e) u hu)
      (hsz e he).1 (hsz e he).2.1 (hsz e he).2.2.1 (hsz e he).2.2.2.1 (hsz e he).2.2.2.2.1
      (hsz e he).2.2.2.2.2 (by omega) hV2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hVW
      (fun lo hi hlh hhi => by
        have h := pmcall σG g8 g9 (ks e) lo hi hlh hhi
        refine ⟨h.1, h.2.mono ?_⟩
        have e1 : ((hi - lo : ℕ) : ℝ) ≤ NL := by exact_mod_cast (show hi - lo ≤ NL by
          have := hca_le e; omega)
        have e2 : ((σ2 11 (ks e)).toNat : ℝ) ≤ NR := by exact_mod_cast hcb_le e
        simp only [hTmax]
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left e1 hAw0)) (mul_le_mul_of_nonneg_left e2 hBw0)) hCq)
      ((Mt_congr g8 (by rw [g9, ← h9]) _ _ _ _ _ _).2 ((Mt_congr h8 h9 _ _ _ _ _ _).1 hMk))
      (fun lo hlo hm => by
        rw [Mt_congr g8 g9] at hm
        obtain ⟨j0, hj0a, hj0b, j', hj', hmat⟩ := (T.Mt_iff (ks e) lo (lo + 1) (by
          show lo + 1 ≤ ca e; omega)).1 hm
        obtain rfl : j0 = lo := by omega
        refine ⟨j', hj', ?_⟩
        rw [T.PB_iff _ _ (hoaL j0 hlo) (hobL j' hj')] at hmat
        intro u hu
        rw [sq1_eq_zero, eG2]
        by_cases hu3 : u < n / 3
        · exact hmat u hu3
        · exact hsuf _ (hoaL j0 hlo) _ (hobL j' hj') u (by omega) hu)
      (fun j hj u hu => by rw [eG2]; exact hA1 _ (hoaL j hj) u hu)
      (fun j hj u hu => by rw [eG2]; exact hB1 _ (hobL j hj) u hu)
      (fun j hj => by
        have := hoaL j hj
        have := rec_end _ _ n this
        constructor <;> omega)
      (fun j hj => by
        have := hobL j hj
        have := rec_end _ _ n this
        constructor <;> omega)
    refine (hy.costc (yesCost_mono (hca_le e) (hcb_le e) le_rfl)).conseq (fun σ h => h.1) ?_
      (fun _ _ => le_rfl)
    rintro σ σ' ⟨rfl, -⟩ ⟨y1, y2, y3, y4, y5, lo, hlo, j, hj, hBin, hout⟩
    have hk := T.keys_eq (ks e) lo j hlo hj
    rw [keyOf_pL, keyOf_pR] at hk
    have hk2 : dotv X n (n + 7 + orig (pLof n w L S) σB (ks e) lo * n) =
        τ - dotv X n (n + 7 + NL * n + orig (pRof n w L NL S τ) σ2 (ks e) j * n) := by
      linarith
    refine ⟨y4, y5, Or.inl ⟨_, hoaL lo hlo, _, hobL j hj, ⟨hk2, fun u hu => ?_⟩, y1, y2,
      fun t ht => by rw [hout t ht, eG2], fun i hi => by rw [y3 i hi, g0]⟩⟩
    have := (sq1_eq_zero _ _ _ _).1 (hBin u hu)
    rw [eG2] at this
    exact this
  · by_cases hF : 0 < σG 1 rFND
    · exact VT_absurd (fun σ ⟨e, h⟩ => by subst e; omega)
    have z1 : σG 1 rZERO = 0 := by rw [gr _ (by decide)]; exact cZERO
    have z2 : σG 1 rN = n := by rw [gr _ (by decide)]; exact cN
    refine (VT_ops (K := K) (low := low) Wb onO (by unfold onO; decide)).conseq
      (P' := fun σ => σ = σG ∧ σ 1 rFND ≤ 0) ?_ ?_ ?_
    · intro σ hσ
      rw [hσ.1]
      simp only [onO, okOps, Op.ok, Op.sem, vupd_apply]
      norm_num [z1, eONE]
      all_goals (and_intros <;> first | omega | (apply wa; norm_num; omega))
    · intro σ σ' hσ e'
      rw [e', hσ.1]
      refine ⟨?_, ?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · simp only [onO, runOps, Op.sem, vupd_apply]; norm_num [z1, eONE, z2]
      · simp only [onO, runOps, Op.sem, vupd_apply]; norm_num [z1, eONE, z2]
      · rintro ⟨ia, ha, ib, hb, hk, hs⟩
        have hk' : keyOf (pLof n w L S) X ia = keyOf (pRof n w L NL S τ) X ib := by
          rw [keyOf_pL, keyOf_pR]; linarith
        obtain ⟨nk', -, enk', e, he, h6, hMt⟩ := T.complete ia ib ha hb hk' (fun u hu => hs u (by
          simp only [pLof] at hu; omega))
        have : nk' = nk := by rw [enk'] at enk; exact_mod_cast enk
        subst this
        apply hF
        refine G9.2 ⟨e, he, ?_⟩
        have hke : ks e = keyN (pLof n w L S) X ia := by simp only [hks]; rw [h6]; simp
        show Mt σC (ks e) 0 (ca e) (cb e) n2 L
        rw [Mt_congr h8 h9]
        simp only [hca, hcb]
        rw [hke]
        exact hMt
      · simp only [onO, runOps, Op.sem, vupd_apply]; norm_num [z1, eONE]
      · simp only [onO, runOps, Op.sem, vupd_apply]; norm_num [z1, eONE]
      · intro i hi
        simp only [onO, runOps, Op.sem, vupd_apply]
        norm_num [z1, eONE]
        intros; rw [if_neg (by omega)]; exact g0 i
    · intro σ _
      have := yesCost_ge K Wb (n / 3) NL NR n2 n Tmax (by positivity)
      simp only [onO, List.length]
      push_cast
      linarith

end PhC
end L28
end SubsetSumPartialMatch.SubsetSum

end SMainD


