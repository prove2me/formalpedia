-- Prove2me | Definitions.hex_fc.hex_2a.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U4
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_U4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:14:29.997794+00:00
-- url     : https://prove2.me/theorems/fc2a1bce-27a4-5233-b96a-fa6e4914ce81
-- title:
--   L28 library U4: phase A
-- statement:
--   Phase A of the Lemma 2.8 program: setup, input copy, parameter registers and the key shift $S=\sum z_i^2+\tau^2+1$, with its frame-view triple.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_2e.hex_cd.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U3
section SMainB

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

def RA (n w L NL NR : ℕ) (τ : ℤ) (σ : St) : Prop :=
  σ 1 rONE = 1 ∧ σ 1 rTI = 2 ∧ σ 1 rTHREE = 3 ∧ σ 1 rZERO = 0 ∧ σ 1 rC6 = 6 ∧ σ 1 rTCA = 10 ∧
  σ 1 rN = n ∧ σ 1 rTAU = τ ∧ σ 1 rL = L ∧ σ 1 rNL = NL ∧ σ 1 rNR = NR ∧
  σ 1 rM3 = ((n / 3 : ℕ) : ℤ) ∧ σ 1 rD = ((n / 3 - 2 * w : ℕ) : ℤ) ∧
  σ 1 rN2 = ((n / 3 - 2 * w + n / 3 : ℕ) : ℤ) ∧
  σ 1 rLB0 = ((n + 7 : ℕ) : ℤ) ∧ σ 1 rRB0 = ((n + 7 + NL * n : ℕ) : ℤ)

section T
variable {K : ℕ} {low : ℕ → ℤ}
set_option maxHeartbeats 4000000 in
theorem pa1_eff (σ : St) (L n w NL NR V Wb : ℕ) (τ : ℤ)
    (h0 : σ 2 0 = L) (h1 : σ 2 1 = n) (h2 : σ 2 2 = τ) (h3 : σ 2 (n + 3) = w)
    (h5 : σ 2 (n + 5) = NL) (h6 : σ 2 (n + 6) = NR) (hK : 3 ≤ K)
    (hτ : -(V : ℤ) ≤ τ ∧ τ ≤ V) (hNLn : (n : ℤ) + 7 + NL * n ≤ L + 1) (hLV : L + 1 ≤ V) (hNR : NR ≤ V) (hNLV : NL ≤ V)
    (hw : 2 * w ≤ n / 3) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) (hV : 10 ≤ V) :
    okOps K Wb low pa1 σ ∧ RA n w L NL NR τ (runOps low pa1 σ) ∧
      runOps low pa1 σ 1 rBASE = 3 ∧ runOps low pa1 σ 1 rBASE2 = 3 ∧ runOps low pa1 σ 1 rT = 0 ∧
      runOps low pa1 σ 1 rTR = n ∧ runOps low pa1 σ 1 rACC = 0 := by
  have wa : ∀ x : ℤ, -(V : ℤ) ≤ x → x ≤ V → wordLen x ≤ Wb := fun x a b => wl_le (by omega) hVW
  have t3 : ((n : ℤ) + 3).toNat = n + 3 := by omega
  have t5 : ((n : ℤ) + 3 + 2).toNat = n + 5 := by omega
  have t5' : ((n : ℤ) + 5).toNat = n + 5 := by omega
  have t6 : ((n : ℤ) + 3 + 2 + 1).toNat = n + 6 := by omega
  have t6' : ((n : ℤ) + 6).toNat = n + 6 := by omega
  have hNL0 : (0 : ℤ) ≤ NL * n := by positivity
  refine ⟨?_, ?_⟩
  · simp only [pa1, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [h0, h1, h2, h3, h5, h6, t3, t5, t6, t5', t6']
    and_intros <;> first | assumption | omega | (apply wa <;> omega)
  · simp only [RA, pa1, runOps, Op.sem, vupd_apply]
    norm_num [h0, h1, h2, h3, h5, h6, t3, t5, t6, t5', t6']
    and_intros <;> first | rfl | omega | (push_cast; ring) | (push_cast; omega)

set_option maxHeartbeats 4000000 in
theorem pa2_eff (σ : St) (L n w NL NR V Wb : ℕ) (τ Z : ℤ) (hR : RA n w L NL NR τ σ)
    (hZ : σ 1 rACC = Z) (hZ0 : 0 ≤ Z) (hτ : -(V : ℤ) ≤ τ ∧ τ ≤ V) (hττ : τ * τ ≤ V)
    (hS : Z + τ * τ + 1 ≤ V) (hNLV : NL ≤ V) (hnV : (n : ℤ) + 7 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) (hV : 20 ≤ V) :
    okOps K Wb low pa2 σ ∧ (PassRegs (pLof n w L (Z + τ * τ + 1)) (runOps low pa2 σ) ∧
      runOps low pa2 σ 1 rI = 0 ∧ runOps low pa2 σ 1 rIR = NL ∧ runOps low pa2 σ 1 rNK = 0 ∧
      runOps low pa2 σ 1 rLB0 = ((n + 7 : ℕ) : ℤ) ∧
      runOps low pa2 σ 1 rRB0 = ((n + 7 + NL * n : ℕ) : ℤ) ∧ runOps low pa2 σ 1 rTAU = τ ∧
      runOps low pa2 σ 1 rNR = NR) := by
  have wa : ∀ x : ℤ, -(V : ℤ) ≤ x → x ≤ V → wordLen x ≤ Wb := fun x a b => wl_le (by omega) hVW
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := hR
  have hτ0 : 0 ≤ τ * τ := mul_self_nonneg τ
  refine ⟨?_, ?_⟩
  · simp only [pa2, okOps, Op.ok, Op.sem, vupd_apply]
    norm_num [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, hZ]
    and_intros <;> first | assumption | omega | (apply wa <;> first | omega | nlinarith)
  · simp only [PassRegs, pLof, pa2, runOps, Op.sem, vupd_apply]
    norm_num [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, hZ]
    all_goals (and_intros <;> first | rfl | omega | (push_cast; ring) | (push_cast; omega))

theorem RA_agr {n w L NL NR : ℕ} {τ : ℤ} {σ σ' : St} (h : RA n w L NL NR τ σ)
    (hA : Agr σ σ' [rA, rX, rY, rACC, rT, rTR]) : RA n w L NL NR τ σ' := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hA 1 _ (by decide)]; assumption)

def costA (K Wb L n : ℕ) : ℝ := 16 * U K Wb + ((((L : ℝ) + 9) * (3 * U K Wb + oFor K Wb) +
  4 * oFor K Wb + 3 * U K Wb) + (((pa1.length : ℕ) : ℝ) * U K Wb + (((n : ℝ) * (6 * U K Wb +
  oFor K Wb) + 2 * oFor K Wb) + ((pa2.length : ℕ) : ℝ) * U K Wb)))

set_option maxHeartbeats 8000000 in
theorem VT_phA (inp : List ℤ) (n w NL NR : ℕ) (τ : ℤ) (V Wb : ℕ)
    (hL : inp.length = n + 6 + NL * n + NR * n) (hn : 1 ≤ n) (h2w : 2 * w ≤ n / 3)
    (hX1 : initMem inp 1 = n) (hX2 : initMem inp 2 = τ) (hXw : initMem inp (n + 3) = w)
    (hXNL : initMem inp (n + 5) = NL) (hXNR : initMem inp (n + 6) = NR)
    (hK : 8 * inp.length + 20 ≤ K) (hK' : 100 ≤ K)
    (hlowA : ∀ k, 1 ≤ k → k ≤ 9 → low (8 * inp.length - 1 + k) = initMem inp k)
    (hlowB : ∀ k, 10 ≤ k → k < 10 + inp.length → low k = initMem inp k)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V) (hV : 8 * inp.length + 20 ≤ V)
    (hSV : Ssh (initMem inp) n τ ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VT K low phA (fun σ => σ 1 10 = inp.length ∧ σ 1 44 = 0 ∧ ∀ t, t ≠ 1 → ∀ i, σ t i = 0)
      (fun _ σ' => (∀ i, σ' 2 i = initMem inp i) ∧ (∀ t i, t ≠ 1 → t ≠ 2 → σ' t i = 0) ∧
        PassRegs (pLof n w inp.length (Ssh (initMem inp) n τ)) σ' ∧ σ' 1 rI = 0 ∧
        σ' 1 rIR = NL ∧ σ' 1 rNK = 0 ∧ σ' 1 rLB0 = ((n + 7 : ℕ) : ℤ) ∧
        σ' 1 rRB0 = ((n + 7 + NL * n : ℕ) : ℤ) ∧ σ' 1 rTAU = τ ∧ σ' 1 rNR = NR)
      (fun _ => costA K Wb inp.length n) := by
  set L := inp.length with hLdef
  set X := initMem inp with hXdef
  have wa : ∀ x : ℤ, -(V : ℤ) ≤ x → x ≤ V → wordLen x ≤ Wb := fun x a b => wl_le (by omega) hVW
  have hXa : ∀ k, -(V : ℤ) ≤ X k ∧ X k ≤ V := fun k => by have := hinp k; omega
  have hsq : ∀ t ≤ n, 0 ≤ ∑ u ∈ Finset.range t, X (3 + u) * X (3 + u) ∧
      ∑ u ∈ Finset.range t, X (3 + u) * X (3 + u) ≤ V := fun t ht => by
    have h0 : 0 ≤ ∑ u ∈ Finset.range t, X (3 + u) * X (3 + u) :=
      Finset.sum_nonneg fun u _ => mul_self_nonneg _
    have h1 : ∑ u ∈ Finset.range t, X (3 + u) * X (3 + u) ≤ ∑ u ∈ Finset.range n, X (3 + u) * X (3 + u) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht)
        (fun u _ _ => mul_self_nonneg _)
    unfold Ssh at hSV
    have := mul_self_nonneg τ
    exact ⟨h0, by linarith⟩
  have hsq1 : ∀ u < n, 0 ≤ X (3 + u) * X (3 + u) ∧ X (3 + u) * X (3 + u) ≤ V := fun u hu => by
    have a := (hsq (u + 1) hu).2
    have b := (hsq u hu.le).1
    rw [Finset.sum_range_succ] at a
    exact ⟨mul_self_nonneg _, by linarith⟩
  have hττ : τ * τ ≤ V := by
    have := (hsq n le_rfl).1; unfold Ssh at hSV; linarith
  have hNLL : NL ≤ NL * n := Nat.le_mul_of_pos_right _ hn
  have hNRV : NR ≤ V := by have := hinp (n + 6); rw [hXNR] at this; simp at this; omega
  have hU := U_nonneg (K := K) Wb
  unfold phA
  unfold costA
  refine VT_pt (fun σ₀ hσ₀ => ?_)
  have hs := VT_setup (K := K) (low := low) L V Wb (by omega) hK' (by omega) hVW hW
  refine VT_stepG (P₁ := fun σ => σ 1 10 = (L : ℤ) ∧ σ 1 44 = 0 ∧ ∀ t, t ≠ 1 → ∀ i, σ t i = 0)
    hs hσ₀ ?_
  intro σ1 h1
  obtain ⟨hk1, h20, hz1⟩ := h1
  have hi := VT_in (K := K) (low := low) inp V Wb (by omega) hK hlowA hlowB hinp hV hVW hW
  refine VT_stepG (P₁ := fun σ => Kregs L σ ∧ σ 2 0 = L ∧ ∀ i, i ≠ 0 → σ 2 i = 0) hi
    ⟨hk1, h20, fun i hi => hz1 2 i (by norm_num) (fun h => hi h.2)⟩ ?_
  intro σ2 h2
  obtain ⟨-, hX2f, hfr2⟩ := h2
  have f2 : ∀ t i, t ≠ 1 → t ≠ 2 → σ2 t i = 0 := fun t i h1 h2 => by
    rw [hfr2 t i h1 h2]; exact hz1 t i h1 (fun h => h2 h.1)
  have e2 : σ2 2 = X := funext hX2f
  obtain ⟨ok1, R3, b3, b3', t3, tr3, acc3⟩ := pa1_eff (K := K) (low := low) σ2 L n w NL NR V Wb τ
    (by rw [e2]; rfl) (by rw [e2, hX1]) (by rw [e2, hX2]) (by rw [e2, hXw]) (by rw [e2, hXNL])
    (by rw [e2, hXNR]) (by omega) (hXa 2 |>.imp (by rw [hX2]; exact id) (by rw [hX2]; exact id))
    (by push_cast; omega) (by omega) hNRV (by omega) h2w hVW hW (by omega)
  refine VT_stepG (VT_ops (K := K) (low := low) Wb pa1 (by unfold pa1; decide)) ok1 ?_
  intro σ3 e3
  have fr3 : ∀ t, t ≠ 1 → σ3 t = σ2 t := fun t ht => funext fun i => by
    rw [e3]; exact runOps_frame low pa1 (by unfold pa1; decide) σ2 ht i
  rw [← e3] at R3 b3 b3' t3 tr3 acc3
  have e3X : σ3 2 = X := by rw [fr3 2 (by norm_num), e2]
  have hd := VT_dotLoop (K := K) (low := low) (Wb := Wb) 3 3 n (by norm_num) (by norm_num)
  refine VT_stepG hd ⟨R3.2.1, b3', b3, t3, tr3, R3.1, by omega, wa _ (by omega) (by omega),
    wa _ (by omega) (by omega), wa _ (by omega) (by omega), wa _ (by omega) (by omega),
    fun t ht => ⟨wa _ (by omega) (by omega), wa _ (by omega) (by omega), ?_⟩,
    fun t ht => ⟨?_, ?_, ?_⟩⟩ ?_
  · rw [acc3, zero_add, e3X]
    simp only [toNat_three_add]
    exact wa _ (by linarith [(hsq t ht).1]) (hsq t ht).2
  · rw [e3X, toNat_three_add]; exact wa _ (hXa _).1 (hXa _).2
  · rw [e3X, toNat_three_add]; exact wa _ (hXa _).1 (hXa _).2
  · rw [e3X, toNat_three_add]; exact wa _ (by linarith [(hsq1 t ht).1]) (hsq1 t ht).2
  intro σ4 ⟨hA4, hacc4⟩
  rw [acc3, zero_add, e3X] at hacc4
  simp only [toNat_three_add] at hacc4
  have R4 := RA_agr R3 hA4
  have fr4 : ∀ t, t ≠ 1 → σ4 t = σ3 t := fun t ht => funext fun i => hA4 t i (fun h => absurd h ht)
  obtain ⟨ok2, P5⟩ := pa2_eff (K := K) (low := low) σ4 L n w NL NR V Wb τ _ R4 hacc4 (hsq n le_rfl).1
    (hXa 2 |>.imp (by rw [hX2]; exact id) (by rw [hX2]; exact id)) hττ
    (by unfold Ssh at hSV; exact hSV) (by omega) (by omega) hVW hW (by omega)
  refine VT_last (VT_ops (K := K) (low := low) Wb pa2 (by unfold pa2; decide)) ok2 ?_
  intro σ5 e5
  rw [← e5] at P5
  have fr5 : ∀ t, t ≠ 1 → σ5 t = σ4 t := fun t ht => funext fun i => by
    rw [e5]; exact runOps_frame low pa2 (by unfold pa2; decide) σ4 ht i
  have fr : ∀ t, t ≠ 1 → σ5 t = σ2 t := fun t ht => by rw [fr5 t ht, fr4 t ht, fr3 t ht]
  refine ⟨fun i => by rw [fr 2 (by norm_num), e2], fun t i h1 h2 => by rw [fr t h1]; exact f2 t i h1 h2,
    ?_⟩
  unfold Ssh
  exact P5
end T
end L28
end SubsetSumPartialMatch.SubsetSum

end SMainB


