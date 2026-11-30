-- Prove2me | Definitions.hex_34.hex_91.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U5
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_U5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:15:31.639586+00:00
-- url     : https://prove2.me/theorems/349141f7-ad5b-53f2-be21-497803fe866d
-- title:
--   L28 library U5: phase B
-- statement:
--   Phase B of the Lemma 2.8 program: the bucketing passes over the left and right record lists, with their frame-view triple.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_fc.hex_2a.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U4
section SMainC

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

def pa3 : List Op := [.add rB0 rRB0 rZERO, .set rDEL 2, .set rSG (-1), .add rKS rKS rTAU, .set rGL 0,
  .set rKO 1, .set rTD 5, .set rTC 11, .set rTM 9, .set rTO 13, .set rI 0, .add rIR rNR rZERO]

def pa4 : List Op := [.set rE 0, .add rER rNK rZERO, .set rFND 0, .set rFK 0, .set rNF 20]

def phB : Block := passLoop ;; opsB pa3 ;; passLoop ;; opsB pa4

def CRegs (n m3 n2 L lb0 rb0 nk : ℕ) (σ : St) : Prop :=
  σ 1 rE = 0 ∧ σ 1 rER = nk ∧ σ 1 rONE = 1 ∧ σ 1 rZERO = 0 ∧ σ 1 rTI = 2 ∧ σ 1 rTHREE = 3 ∧
  σ 1 rC6 = 6 ∧ σ 1 rN2 = n2 ∧ σ 1 rL = L ∧ σ 1 rNF = 20 ∧ σ 1 rFND = 0 ∧ σ 1 rFK = 0 ∧
  σ 1 rM3 = m3 ∧ σ 1 rN = n ∧ σ 1 rLB0 = lb0 ∧ σ 1 rRB0 = rb0

def Mof (L n : ℕ) (S : ℤ) : ℕ := L + 3 ^ (n / 3) + 2 * S.toNat + 100

def costB (K Wb n w NL NR : ℕ) : ℝ :=
  (NL * (bodyCost K Wb n (n / 3) (n / 3 - 2 * w) + oFor K Wb) + 2 * oFor K Wb) +
  (((pa3.length : ℕ) : ℝ) * U K Wb + ((NR * (bodyCost K Wb n (n / 3) (n / 3 - 2 * w) + oFor K Wb) +
    2 * oFor K Wb) + ((pa4.length : ℕ) : ℝ) * U K Wb))

theorem abs_le_mul_self (x : ℤ) : |x| ≤ x * x := by
  rcases (abs_nonneg x).eq_or_lt with h | h
  · rw [← h]; exact mul_self_nonneg x
  · rw [← abs_mul_abs_self x]; nlinarith

theorem PInv_reg1 {p : PassP} {σ₀ σ : St} {i : ℕ} (h : PInv p σ₀ i σ)
    (hT : 1 ≠ p.TD ∧ 1 ≠ p.TC ∧ 1 ≠ p.TM ∧ 1 ≠ p.TO) (j : ℕ) (hj : j ∉ Ebody ∧ j ≠ rI ∧ j ≠ rIR) :
    σ 1 j = σ₀ 1 j :=
  h.1 1 j (fun _ => hj) hT.1 hT.2.1 hT.2.2.1 hT.2.2.2 (by norm_num)

theorem PassRegs_keep {p q : PassP} {σ₀ σ : St} {i : ℕ} (hR : PassRegs q σ₀) (h : PInv p σ₀ i σ)
    (hT : 1 ≠ p.TD ∧ 1 ≠ p.TC ∧ 1 ≠ p.TM ∧ 1 ≠ p.TO) : PassRegs q σ := by
  have k := PInv_reg1 h hT
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20,
    r21⟩ := hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [k _ (by decide)]; assumption)

section PhB
variable {K : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
theorem pa3_eff (σ : St) (n w L NL NR V Wb : ℕ) (S τ : ℤ) (hR : PassRegs (pLof n w L S) σ)
    (e1 : σ 1 rRB0 = ((n + 7 + NL * n : ℕ) : ℤ)) (e2 : σ 1 rTAU = τ) (e3 : σ 1 rNR = NR)
    (b1 : n + 7 + NL * n ≤ V) (b2 : |S| ≤ V) (b3 : |τ| ≤ V) (b4 : NR ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) (hV : 20 ≤ V) :
    okOps K Wb low pa3 σ ∧ PassRegs (pRof n w L NL S τ) (runOps low pa3 σ) ∧
      runOps low pa3 σ 1 rI = 0 ∧ runOps low pa3 σ 1 rIR = NR ∧
      (∀ j, j ∉ [rB0, rDEL, rSG, rKS, rGL, rKO, rTD, rTC, rTM, rTO, rI, rIR] →
        runOps low pa3 σ 1 j = σ 1 j) := by
  have wa : ∀ x : ℤ, |x| ≤ V → wordLen x ≤ Wb := fun x h => wl_le (by rw [abs_le] at h; omega) hVW
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20,
    r21⟩ := hR
  simp only [pLof] at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [pa3, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, e1, e2, e3]
    all_goals (and_intros <;> first | assumption | omega | (apply wa; assumption) |
      (apply wa; rw [abs_of_nonneg (by positivity)]; push_cast; omega) | (apply wa; norm_num; omega))
  · simp only [PassRegs, pRof, pa3, runOps, Op.sem, vupd_apply]
    norm_num [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
      r20, r21, e1, e2, e3]
  · simp only [pa3, runOps, Op.sem, vupd_apply]; norm_num
  · simp only [pa3, runOps, Op.sem, vupd_apply]; norm_num [e3, r18]
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [pa3, runOps, Op.sem, vupd_apply]
    simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.2.2.2.2]

set_option maxHeartbeats 4000000 in
theorem pa4_eff (σ : St) (nk V Wb : ℕ) (e1 : σ 1 rNK = nk) (e0 : σ 1 rZERO = 0) (b1 : nk ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) (hV : 20 ≤ V) :
    okOps K Wb low pa4 σ ∧ runOps low pa4 σ 1 rE = 0 ∧ runOps low pa4 σ 1 rER = nk ∧
      runOps low pa4 σ 1 rFND = 0 ∧ runOps low pa4 σ 1 rFK = 0 ∧ runOps low pa4 σ 1 rNF = 20 ∧
      (∀ j, j ∉ [rE, rER, rFND, rFK, rNF] → runOps low pa4 σ 1 j = σ 1 j) := by
  have wa : ∀ x : ℤ, |x| ≤ V → wordLen x ≤ Wb := fun x h => wl_le (by rw [abs_le] at h; omega) hVW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pa4, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [e1, e0]
    all_goals (and_intros <;> first | assumption | omega | (apply wa; assumption) |
      (apply wa; rw [abs_of_nonneg (by positivity)]; push_cast; omega) | (apply wa; norm_num; omega))
  all_goals try (simp only [pa4, runOps, Op.sem, vupd_apply]; norm_num [e1, e0]; done)
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  simp only [pa4, runOps, Op.sem, vupd_apply]
  simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2]

theorem keyL_nonneg (X : ℕ → ℤ) (n w L : ℕ) (τ : ℤ) (b : ℕ) (hb : ∀ u < n, |X (b + u)| ≤ 1) :
    0 < Ssh X n τ + dotv X n b := by
  have h1 := dotv_abs X n b n le_rfl hb
  have h2 : ∑ u ∈ Finset.range n, |X (3 + u)| ≤ ∑ u ∈ Finset.range n, X (3 + u) * X (3 + u) :=
    Finset.sum_le_sum fun u _ => abs_le_mul_self _
  have h3 := mul_self_nonneg τ
  rw [abs_le] at h1
  unfold Ssh; linarith

theorem keyR_nonneg (X : ℕ → ℤ) (n : ℕ) (τ : ℤ) (b : ℕ) (hb : ∀ u < n, |X (b + u)| ≤ 1) :
    0 < Ssh X n τ + τ - dotv X n b := by
  have h1 := dotv_abs X n b n le_rfl hb
  have h2 : ∑ u ∈ Finset.range n, |X (3 + u)| ≤ ∑ u ∈ Finset.range n, X (3 + u) * X (3 + u) :=
    Finset.sum_le_sum fun u _ => abs_le_mul_self _
  have h3 := abs_le_mul_self τ
  rw [abs_le] at h1 h3
  unfold Ssh; linarith

theorem Ssh_bounds (X : ℕ → ℤ) (n : ℕ) (τ : ℤ) :
    1 ≤ Ssh X n τ ∧ ∑ u ∈ Finset.range n, |X (3 + u)| + |τ| + 1 ≤ Ssh X n τ := by
  have h2 : ∑ u ∈ Finset.range n, |X (3 + u)| ≤ ∑ u ∈ Finset.range n, X (3 + u) * X (3 + u) :=
    Finset.sum_le_sum fun u _ => abs_le_mul_self _
  have h0 : 0 ≤ ∑ u ∈ Finset.range n, |X (3 + u)| := Finset.sum_nonneg fun u _ => abs_nonneg _
  have h3 := abs_le_mul_self τ
  have h4 := abs_nonneg τ
  unfold Ssh; constructor <;> linarith

set_option maxHeartbeats 16000000 in
theorem VT_phB (X : ℕ → ℤ) (n w L NL NR : ℕ) (τ : ℤ) (V Wb : ℕ) (σA : St)
    (hn : 1 ≤ n) (h2w : 2 * w ≤ n / 3) (hL : L = n + 6 + NL * n + NR * n) (hK : 20 < K)
    (hX2 : ∀ i, σA 2 i = X i) (hfr : ∀ t i, t ≠ 1 → t ≠ 2 → σA t i = 0)
    (hR : PassRegs (pLof n w L (Ssh X n τ)) σA) (eI : σA 1 rI = 0) (eIR : σA 1 rIR = NL)
    (eNK : σA 1 rNK = 0) (eLB0 : σA 1 rLB0 = ((n + 7 : ℕ) : ℤ))
    (eRB0 : σA 1 rRB0 = ((n + 7 + NL * n : ℕ) : ℤ)) (eTAU : σA 1 rTAU = τ) (eNR : σA 1 rNR = NR)
    (hA1 : ∀ i < NL, ∀ u < n, |X (n + 7 + i * n + u)| ≤ 1)
    (hB1 : ∀ i < NR, ∀ u < n, |X (n + 7 + NL * n + i * n + u)| ≤ 1)
    (recL : ∀ i < NL, ∀ u < n / 3, X (n + 7 + i * n + u) = 0 ∨ X (n + 7 + i * n + u) = 1)
    (recR : ∀ i < NR, ∀ u < n / 3, X (n + 7 + NL * n + i * n + u) = -1 ∨
      X (n + 7 + NL * n + i * n + u) = 0 ∨ X (n + 7 + NL * n + i * n + u) = 1)
    (hV : 5 * Mof L n (Ssh X n τ) * Mof L n (Ssh X n τ) ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hW : 10 ≤ Wb) :
    VT K low phB (fun σ => σ = σA)
      (fun _ σ' => ∃ σ1 σ2, TwoPass X (pLof n w L (Ssh X n τ)) (pRof n w L NL (Ssh X n τ) τ)
        σA σ1 σ2 NL NR ∧ (∀ t, t ≠ 1 → σ' t = σ2 t) ∧ 0 ≤ σ1 1 rNK ∧
        (∀ t i, 20 ≤ t → σ' t i = 0) ∧ (∀ i, σ' 0 i = 0) ∧
        CRegs n (n / 3) (n / 3 - 2 * w + n / 3) L (n + 7) (n + 7 + NL * n) (σ1 1 rNK).toNat σ')
      (fun _ => costB K Wb n w NL NR) := by
  obtain ⟨hS1, hSZ⟩ := Ssh_bounds X n τ
  set S := Ssh X n τ with hSdef
  obtain ⟨M, hMdef⟩ : ∃ M, M = Mof L n S := ⟨_, rfl⟩
  rw [← hMdef] at hV
  have eX : σA 2 = X := funext hX2
  have hτ0 := abs_nonneg τ
  have hZ0 : 0 ≤ ∑ u ∈ Finset.range n, |X (3 + u)| := Finset.sum_nonneg fun u _ => abs_nonneg _
  have hSt : (S.toNat : ℤ) = S := Int.toNat_of_nonneg (by omega)
  obtain ⟨P3, hP3⟩ : ∃ P3, P3 = 3 ^ (n / 3) := ⟨_, rfl⟩
  have hMe : M = L + P3 + 2 * S.toNat + 100 := by rw [hMdef, hP3]; rfl
  have h3M : 3 ^ (n / 3) ≤ M := by rw [← hP3]; omega
  have hLM : L + 100 ≤ M := by omega
  have hSM : S + S + 100 ≤ M := by
    have h2 : (M : ℤ) = (L : ℤ) + (P3 : ℤ) + 2 * ((S.toNat : ℕ) : ℤ) + 100 := by
      rw [hMe]; push_cast; ring
    rw [hSt] at h2; omega
  have hM1 : 1 ≤ M := by omega
  have hMV : M ≤ V := by
    have hMM : M ≤ M * M := Nat.le_mul_of_pos_left M hM1
    have hV' : 5 * (M * M) ≤ V := by rw [← Nat.mul_assoc]; exact hV
    clear_value S
    generalize M * M = mm at hV' hMM; omega
  have wa : ∀ x : ℤ, |x| ≤ V → wordLen x ≤ Wb := fun x h => wl_le (by rw [abs_le] at h; omega) hVW
  have wn : ∀ x : ℕ, x ≤ V → wordLen (x : ℤ) ≤ Wb := fun x h => wa _ (by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast h)
  have hNLn : NL ≤ NL * n := Nat.le_mul_of_pos_right _ hn
  have hNRn : NR ≤ NR * n := Nat.le_mul_of_pos_right _ hn
  have hn3 : n / 3 ≤ n := Nat.div_le_self _ _
  have hn2 : n / 3 - 2 * w + n / 3 ≤ n := by omega
  have kL : ∀ i < NL, 0 ≤ keyOf (pLof n w L S) X i := fun i hi => by
    have := keyL_nonneg X n w L τ (n + 7 + i * n) (hA1 i hi)
    simp only [keyOf, pLof]; linarith
  have kR : ∀ i < NR, 0 ≤ keyOf (pRof n w L NL S τ) X i := fun i hi => by
    have := keyR_nonneg X n τ (n + 7 + NL * n + i * n) (hB1 i hi)
    simp only [keyOf, pRof]; linarith
  have w0 : wordLen (0 : ℤ) ≤ Wb := wn 0 (by omega)
  have w1 : wordLen (1 : ℤ) ≤ Wb := wn 1 (by omega)
  have w2 : wordLen (2 : ℤ) ≤ Wb := wn 2 (by omega)
  have w3 : wordLen (3 : ℤ) ≤ Wb := wn 3 (by omega)
  have w6 : wordLen (6 : ℤ) ≤ Wb := wn 6 (by omega)
  have w7 : wordLen (7 : ℤ) ≤ Wb := wn 7 (by omega)
  have w10 : wordLen (10 : ℤ) ≤ Wb := wn 10 (by omega)
  have tL : Tags (pLof n w L S).TD (pLof n w L S).TC (pLof n w L S).TM (pLof n w L S).TO := by
    show Tags 4 10 8 12; constructor <;> decide
  have tR : Tags (pRof n w L NL S τ).TD (pRof n w L NL S τ).TC (pRof n w L NL S τ).TM
      (pRof n w L NL S τ).TO := by show Tags 5 11 9 13; constructor <;> decide
  have nL : 1 ≠ (pLof n w L S).TD ∧ 1 ≠ (pLof n w L S).TC ∧ 1 ≠ (pLof n w L S).TM ∧
      1 ≠ (pLof n w L S).TO := by simp [pLof]
  have nR : 1 ≠ (pRof n w L NL S τ).TD ∧ 1 ≠ (pRof n w L NL S τ).TC ∧ 1 ≠ (pRof n w L NL S τ).TM ∧
      1 ≠ (pRof n w L NL S τ).TO := by simp [pRof]
  unfold phB costB
  refine VT_pt (fun σ₀ e₀ => ?_)
  subst e₀

  have HL : PassH (pLof n w L S) σ₀ NL := ⟨tL, Or.inl ⟨rfl, rfl, rfl,
    fun k => hfr 10 k (by norm_num) (by norm_num)⟩, rfl,
    le_trans (Nat.mul_le_mul_left NL hn2) (by show NL * n ≤ L; omega), by show NL ≤ L; omega,
    fun x => hfr 7 x (by norm_num) (by norm_num), by rw [eX]; exact kL⟩
  have hPL := VT_passLoop (K := K) (low := low) (pLof n w L S) NL Wb σ₀ HL hR
    (PInv_init _ σ₀ (fun k => hfr 10 k (by norm_num) (by norm_num))
      (fun x => hfr 4 x (by norm_num) (by norm_num)) (fun _ => eNK)) eI eIR (by rw [eNK])
    (by omega) ⟨by show 2 ≤ 4; norm_num, by show 4 < K; omega⟩
    ⟨by show 2 ≤ 10; norm_num, by show 10 < K; omega⟩
    ⟨by show 2 ≤ 8; norm_num, by show 8 < K; omega⟩ ⟨by show 2 ≤ 12; norm_num, by show 12 < K; omega⟩
    w0 w1 w2 w3 w6 w7 w10
    (wn _ (by omega)) (wn _ (by show n + 7 ≤ V; omega)) (by show wordLen (1 : ℤ) ≤ Wb; exact w1) ?_
  swap
  · intro i hi c hc nk hnk v10 vD hv10 hvD
    simp only [eX] at hv10 ⊢
    have hin : i * n + n ≤ NL * n := by
      have := Nat.mul_le_mul_right n (show i + 1 ≤ NL by omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this
    rw [eNK] at hnk
    refine PassW_of Wb V M hVW hV hM1 _ X i c nk v10 vD (by simp only [pLof]; omega) (by omega)
      (by omega) (by simp at hnk; omega) (by simp only [pLof]; omega) (by simp only [pLof]; omega)
      (by simp only [pLof]; omega) (by simp only [pLof]; exact hA1 i hi) (by simp only [pLof]; omega)
      (by simp only [pLof]; rw [abs_of_nonneg (by omega)]; omega) (by simp only [pLof]; norm_num)
      (by simp only [pLof]; norm_num) (by simp only [pLof]; norm_num) (by simp only [pLof]; norm_num)
      (kL i hi) (by simp only [pLof]; omega) (by simp only [pLof]; omega)
      (by simp only [pLof]; omega) (by simp only [pLof]; omega) (by simp only [pLof]; omega)
      (by simp only [pLof]; omega) (by simp only [pLof]; omega) ?_ hvD
    rcases hv10 with h | h
    · rw [h, hfr 10 _ (by norm_num) (by norm_num)]; simp
    · rw [abs_of_nonneg h.1]; omega
  refine VT_stepG hPL rfl ?_
  rintro σ1 ⟨IL, eI1, eIR1⟩
  have k1 := PInv_reg1 IL nL
  have hR1 := PassRegs_keep hR IL nL
  obtain ⟨nk1, hnk1, enk1, hks1⟩ := IL.2.1 rfl
  have f1 : ∀ t j, t ≠ 1 → t ≠ 4 → t ≠ 10 → t ≠ 8 → t ≠ 12 → t ≠ 6 → σ1 t j = σ₀ t j :=
    fun t j h1 h4 h10 h8 h12 h6 => IL.1 t j (fun h => absurd h h1) h4 h10 h8 h12 h6

  obtain ⟨ok3, hRR, eI3, eIR3, k3⟩ := pa3_eff (K := K) (low := low) σ1 n w L NL NR V Wb S τ hR1
    (by rw [k1 _ (by decide)]; exact eRB0) (by rw [k1 _ (by decide)]; exact eTAU)
    (by rw [k1 _ (by decide)]; exact eNR) (by omega) (by rw [abs_of_nonneg (by omega)]; omega)
    (by omega) (by omega) hVW hW (by omega)
  refine VT_stepG (VT_ops (K := K) (low := low) Wb pa3 (by unfold pa3; decide)) ok3 ?_
  intro σB eB
  rw [← eB] at hRR eI3 eIR3 k3
  have fB : ∀ t, t ≠ 1 → σB t = σ1 t := fun t ht => funext fun i => by
    rw [eB]; exact runOps_frame low pa3 (by unfold pa3; decide) σ1 ht i
  have fB2 : ∀ t i, t ≠ 1 → t ≠ 4 → t ≠ 10 → t ≠ 8 → t ≠ 12 → t ≠ 6 → σB t i = σ₀ t i :=
    fun t i h1 h4 h10 h8 h12 h6 => by rw [fB t h1]; exact f1 t i h1 h4 h10 h8 h12 h6
  have eXB : σB 2 = X := funext fun i => by
    rw [fB2 2 i (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact hX2 i
  have eNKB : σB 1 rNK = nk1 := by rw [k3 _ (by decide), enk1]
  have HR : PassH (pRof n w L NL S τ) σB NR := ⟨tR, Or.inr ⟨rfl, rfl, by show (5 : ℕ) ≠ 10; decide,
    by show (11 : ℕ) ≠ 10; decide, by show (9 : ℕ) ≠ 10; decide, by show (13 : ℕ) ≠ 10; decide⟩, rfl,
    le_trans (Nat.mul_le_mul_left NR hn2) (by show NR * n ≤ L; omega), by show NR ≤ L; omega,
    fun x => by rw [fB2 7 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; exact hfr 7 x (by norm_num) (by norm_num), by rw [eXB]; exact kR⟩
  have hc10 : ∀ k, 0 ≤ σB 10 k ∧ σB 10 k ≤ NL := fun k => by
    rw [fB 10 (by norm_num)]; exact ⟨(IL.2.2.2.1 k).1, (IL.2.2.2.1 k).2.1⟩
  have hPR := VT_passLoop (K := K) (low := low) (pRof n w L NL S τ) NR Wb σB HR hRR
    (PInv_init _ σB (fun k => by
        show σB 11 k = 0
        rw [fB2 11 k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)]; exact hfr 11 k (by norm_num) (by norm_num))
      (fun x => by
        show σB 5 x = 0
        rw [fB2 5 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)]; exact hfr 5 x (by norm_num) (by norm_num))
      (fun h => by simp [pRof] at h)) eI3 eIR3 (by rw [eNKB]; omega)
    (by omega) ⟨by show 2 ≤ 5; norm_num, by show 5 < K; omega⟩
    ⟨by show 2 ≤ 11; norm_num, by show 11 < K; omega⟩
    ⟨by show 2 ≤ 9; norm_num, by show 9 < K; omega⟩ ⟨by show 2 ≤ 13; norm_num, by show 13 < K; omega⟩
    w0 w1 w2 w3 w6 w7 w10
    (wn _ (by omega)) (wn _ (by show n + 7 + NL * n ≤ V; omega)) (by show wordLen (0 : ℤ) ≤ Wb; exact w0) ?_
  swap
  · intro i hi c hc nk hnk v10 vD hv10 hvD
    simp only [eXB] at hv10 ⊢
    have hin : i * n + n ≤ NR * n := by
      have := Nat.mul_le_mul_right n (show i + 1 ≤ NR by omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this
    rw [eNKB] at hnk
    simp at hnk
    refine PassW_of Wb V M hVW hV hM1 _ X i c nk v10 vD (by simp only [pRof]; omega) (by omega)
      (by omega) (by omega) (by simp only [pRof]; omega) (by simp only [pRof]; omega)
      (by simp only [pRof]; omega) (by simp only [pRof]; exact hB1 i hi) (by simp only [pRof]; omega)
      (by simp only [pRof]; have := abs_add_le S τ; rw [abs_of_nonneg (by omega : (0:ℤ) ≤ S)] at this; omega)
      (by simp only [pRof]; norm_num)
      (by simp only [pRof]; norm_num) (by simp only [pRof]; norm_num) (by simp only [pRof]; norm_num)
      (kR i hi) (by simp only [pRof]; omega) (by simp only [pRof]; omega)
      (by simp only [pRof]; omega) (by simp only [pRof]; omega) (by simp only [pRof]; omega)
      (by simp only [pRof]; omega) (by simp only [pRof]; omega) ?_ hvD
    rcases hv10 with h | h
    · rw [h, abs_of_nonneg (hc10 _).1]; have := (hc10 (keyN (pRof n w L NL S τ) X i)).2; omega
    · rw [abs_of_nonneg h.1]; omega
  refine VT_stepG hPR rfl ?_
  rintro σ2 ⟨IR, eI2, eIR2⟩
  have k2 := PInv_reg1 IR nR
  have eNK2 : σ2 1 rNK = nk1 := by rw [(IR.2.2.1 (by simp [pRof])).1, eNKB]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20,
    r21⟩ := hRR
  obtain ⟨ok4, a1, a2, a3, a4, a5, k4⟩ := pa4_eff (K := K) (low := low) σ2 nk1 V Wb eNK2
    (by rw [k2 _ (by decide)]; exact r18) (by omega) hVW hW (by omega)
  refine VT_last (VT_ops (K := K) (low := low) Wb pa4 (by unfold pa4; decide)) ok4 ?_
  intro σ' e'
  rw [← e'] at a1 a2 a3 a4 a5 k4
  have f' : ∀ t, t ≠ 1 → σ' t = σ2 t := fun t ht => funext fun i => by
    rw [e']; exact runOps_frame low pa4 (by unfold pa4; decide) σ2 ht i
  have kk : ∀ j, j ∉ [rE, rER, rFND, rFK, rNF] → j ∉ Ebody ∧ j ≠ rI ∧ j ≠ rIR → σ' 1 j = σB 1 j :=
    fun j h1 h2 => by rw [k4 j h1, k2 j h2]
  refine ⟨σB, σ2, ⟨HL, HR, ⟨nk1, hnk1, eNKB, KSInv_frames fB nL.2.1.symm hks1⟩,
    fun k => ?_, eXB, IR, eX, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, fun i hi u hu => recL i hi u hu, fun i hi u hu => recR i hi u hu⟩, f',
    by rw [eNKB]; omega, fun t i ht => ?_, fun i => ?_, ?_⟩
  · have g := IL.2.2.2.1 k
    refine ⟨?_, ?_, GroupInv_frames fB tL g.2.2⟩
    · rw [fB _ nL.2.1.symm]; exact g.1
    · rw [fB _ nL.2.1.symm]; exact g.2.1
  · rw [f' t (by omega), IR.1 t i (fun h => by omega) (by show t ≠ 5; omega) (by show t ≠ 11; omega)
      (by show t ≠ 9; omega) (by show t ≠ 13; omega) (by omega),
      fB2 t i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hfr t i (by omega) (by omega)
  · rw [f' 0 (by omega), IR.1 0 i (fun h => by omega) (by show (0:ℕ) ≠ 5; omega)
      (by show (0:ℕ) ≠ 11; omega) (by show (0:ℕ) ≠ 9; omega) (by show (0:ℕ) ≠ 13; omega) (by omega),
      fB2 0 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hfr 0 i (by omega) (by omega)
  · simp only [pLof, pRof] at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21
    refine ⟨a1, by rw [a2, eNKB]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a5, a3, a4, ?_, ?_, ?_, ?_⟩
    · rw [kk _ (by decide) (by decide)]; exact r20
    · rw [kk _ (by decide) (by decide)]; exact r18
    · rw [kk _ (by decide) (by decide)]; exact r19
    · rw [kk _ (by decide) (by decide)]; exact r21
    · rw [kk _ (by decide) (by decide)]; exact r17
    · rw [kk _ (by decide) (by decide)]; exact r4
    · rw [kk _ (by decide) (by decide)]; exact r5
    · rw [kk _ (by decide) (by decide)]; exact r2
    · rw [kk _ (by decide) (by decide)]; exact r1
    · rw [kk _ (by decide) (by decide), k3 _ (by decide), k1 _ (by decide)]; exact eLB0
    · rw [kk _ (by decide) (by decide), k3 _ (by decide), k1 _ (by decide)]; exact eRB0

end PhB
end L28
end SubsetSumPartialMatch.SubsetSum

end SMainC


