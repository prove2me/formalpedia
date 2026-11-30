-- Prove2me | Definitions.hex_0a.hex_80.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U7c
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_U7c
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:22:06.28644+00:00
-- url     : https://prove2.me/theorems/0a80fc17-3718-5b99-b63e-ee203e2323c4
-- title:
--   L28 library N: cost and instance bounds
-- statement:
--   Bounds of the program cost by $\mathrm{poly}(n+B(n))\,(1+C_q)(1+2^{(l+\varepsilon)n'}N_L+2^{(r+\varepsilon)n'}N_R)$, subexponential factors, a uniform constant for an admissible partial-match program, and the facts about surviving records from the left and right lists.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_83.hex_c3.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U6b
import Definitions.hex_07.hex_1b.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_V1
section SFinA

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

section CB
variable {K Wb : ℕ} {Ψ y : ℝ}

theorem oFor_nonneg' (K Wb : ℕ) : 0 ≤ oFor K Wb := by unfold oFor; positivity

theorem loopC_le (hu : U K Wb ≤ Ψ) (ho : oFor K Wb ≤ Ψ) {m k : ℕ} (hm : (m : ℝ) ≤ y)
    (hk : k ≤ 7) : loopC K Wb m k ≤ 8 * Ψ * y + 2 * Ψ := by
  unfold loopC
  have hu0 := U_nonneg (K := K) Wb; have ho0 := oFor_nonneg' K Wb
  have hk' : (k : ℝ) ≤ 7 := by exact_mod_cast hk
  have h0 := mul_le_mul hk' hu hu0 (by norm_num)
  have h1 : (k : ℝ) * U K Wb + oFor K Wb ≤ 8 * Ψ := by linarith
  have h2 : (m : ℝ) * (k * U K Wb + oFor K Wb) ≤ y * (8 * Ψ) :=
    mul_le_mul hm h1 (by positivity) (by linarith)
  linarith

theorem bodyCost_le (hu : U K Wb ≤ Ψ) (ho : oFor K Wb ≤ Ψ) (hy : 1 ≤ y) {n m3 d : ℕ}
    (hn : (n : ℝ) ≤ y) (hm : (m3 : ℝ) ≤ y) (hd : (d : ℝ) ≤ y) :
    bodyCost K Wb n m3 d ≤ 90 * Ψ * y := by
  unfold bodyCost
  have hu0 := U_nonneg (K := K) Wb
  have a1 := loopC_le hu ho hn (show 6 ≤ 7 by norm_num)
  have a2 := loopC_le hu ho hm (show 7 ≤ 7 by norm_num)
  have a3 := loopC_le hu ho hd (show 6 ≤ 7 by norm_num)
  have a4 := loopC_le hu ho hm (show 6 ≤ 7 by norm_num)
  have : Ψ ≤ Ψ * y := by nlinarith
  linarith

theorem costA_le (hu : U K Wb ≤ Ψ) (ho : oFor K Wb ≤ Ψ) (hy : 1 ≤ y) {L n : ℕ}
    (hn : (n : ℝ) ≤ y) : costA K Wb L n ≤ Ψ * (4 * L + 7 * y + 150) := by
  unfold costA
  have hu0 := U_nonneg (K := K) Wb; have ho0 := oFor_nonneg' K Wb
  have p1 : ((pa1.length : ℕ) : ℝ) ≤ 40 := by norm_num [pa1]
  have p2 : ((pa2.length : ℕ) : ℝ) ≤ 40 := by norm_num [pa2]
  have q1 := mul_le_mul p1 hu hu0 (by norm_num)
  have q2 := mul_le_mul p2 hu hu0 (by norm_num)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have r1 : ((L : ℝ) + 9) * (3 * U K Wb + oFor K Wb) ≤ ((L : ℝ) + 9) * (4 * Ψ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have r2 : (n : ℝ) * (6 * U K Wb + oFor K Wb) ≤ y * (7 * Ψ) :=
    mul_le_mul hn (by linarith) (by positivity) (by linarith)
  nlinarith

theorem costB_le (hu : U K Wb ≤ Ψ) (ho : oFor K Wb ≤ Ψ) (hy : 1 ≤ y) {n w NL NR : ℕ}
    (hn : (n : ℝ) ≤ y) : costB K Wb n w NL NR ≤ ((NL : ℝ) + NR) * (91 * Ψ * y) + 100 * Ψ := by
  unfold costB
  have hu0 := U_nonneg (K := K) Wb; have ho0 := oFor_nonneg' K Wb
  have h3 : ((n / 3 : ℕ) : ℝ) ≤ y := le_trans (by exact_mod_cast Nat.div_le_self n 3) hn
  have hd : ((n / 3 - 2 * w : ℕ) : ℝ) ≤ y := le_trans (by exact_mod_cast Nat.sub_le _ _) h3
  have hb := bodyCost_le hu ho hy hn h3 hd
  have p3 : ((pa3.length : ℕ) : ℝ) ≤ 40 := by norm_num [pa3]
  have p4 : ((pa4.length : ℕ) : ℝ) ≤ 40 := by norm_num [pa4]
  have q3 := mul_le_mul p3 hu hu0 (by norm_num)
  have q4 := mul_le_mul p4 hu hu0 (by norm_num)
  have hΨy : Ψ ≤ Ψ * y := by nlinarith
  have e1 : (NL : ℝ) * (bodyCost K Wb n (n / 3) (n / 3 - 2 * w) + oFor K Wb) ≤ NL * (91 * Ψ * y) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have e2 : (NR : ℝ) * (bodyCost K Wb n (n / 3) (n / 3 - 2 * w) + oFor K Wb) ≤ NR * (91 * Ψ * y) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  nlinarith

theorem mkCost_le (hu : U K Wb ≤ Ψ) (ho : oFor K Wb ≤ Ψ) (ha : A0 K ≤ Ψ) {na nb n2 : ℕ} {T : ℝ}
    (hT : 0 ≤ T) (hn2 : (n2 : ℝ) ≤ y) :
    mkCost K Wb na nb n2 T ≤ 34 * Ψ + ((na : ℝ) + nb) * (7 * Ψ * y) + Ψ * T := by
  unfold mkCost
  have hu0 := U_nonneg (K := K) Wb; have ho0 := oFor_nonneg' K Wb
  have e1 : ((na * n2 : ℕ) : ℝ) * (6 * U K Wb + oFor K Wb) ≤ na * (y * (7 * Ψ)) := by
    push_cast; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hn2 (by linarith) (by positivity) (by linarith))
      (Nat.cast_nonneg _)
  have e2 : ((nb * n2 : ℕ) : ℝ) * (6 * U K Wb + oFor K Wb) ≤ nb * (y * (7 * Ψ)) := by
    push_cast; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hn2 (by linarith) (by positivity) (by linarith))
      (Nat.cast_nonneg _)
  have e3 : 200 * (2 * (wordLen (K : ℤ) : ℝ) + 20) * T ≤ Ψ * T := by
    apply mul_le_mul_of_nonneg_right _ hT; unfold A0 at ha; exact_mod_cast ha
  nlinarith

theorem yesCost_le (hu : U K Wb ≤ Ψ) (ho : oFor K Wb ≤ Ψ) (ha : A0 K ≤ Ψ) (hy : 1 ≤ y)
    {m3 ca cb n2 n : ℕ} {T : ℝ} (hT : 0 ≤ T) (hm : (m3 : ℝ) ≤ y) (hn2 : (n2 : ℝ) ≤ y)
    (hn : (n : ℝ) ≤ y) :
    yesCost K Wb m3 ca cb n2 n T ≤ 200 * Ψ * y + ((ca : ℝ) + cb) * (14 * Ψ * y * y) +
      2 * Ψ * y * T + (cb : ℝ) * (30 * Ψ * y) := by
  unfold yesCost
  have hu0 := U_nonneg (K := K) Wb; have ho0 := oFor_nonneg' K Wb
  have hΨ : 0 ≤ Ψ := le_trans hu0 hu
  have hmk := mkCost_le hu ho ha (na := ca) (nb := cb) hT hn2
  have hmm : ((m3 + m3 : ℕ) : ℝ) ≤ 2 * y := by push_cast; linarith
  have hmk0 : 0 ≤ mkCost K Wb ca cb n2 T := by
    unfold mkCost; have := A0 K; positivity
  have e1 : ((m3 + m3 : ℕ) : ℝ) * ((11 * U K Wb + mkCost K Wb ca cb n2 T) + oFor K Wb) ≤
      (2 * y) * (12 * Ψ + (34 * Ψ + ((ca : ℝ) + cb) * (7 * Ψ * y) + Ψ * T)) :=
    mul_le_mul hmm (by linarith) (by positivity) (by positivity)
  have e2 : (n : ℝ) * (10 * U K Wb + oFor K Wb) ≤ y * (11 * Ψ) :=
    mul_le_mul hn (by linarith) (by positivity) (by positivity)
  have e3 : (cb : ℝ) * ((12 * U K Wb + ((n : ℝ) * (10 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
      (U K Wb + 2 * U K Wb)) + oFor K Wb) ≤ cb * (30 * Ψ * y) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith
  have hΨy : Ψ ≤ Ψ * y := by nlinarith
  nlinarith

theorem costG_le (hu : U K Wb ≤ Ψ) (ho : oFor K Wb ≤ Ψ) (ha : A0 K ≤ Ψ) (hy : 1 ≤ y)
    {n NL NR : ℕ} {Cq A B : ℝ} (hCq : 0 ≤ Cq) (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : (n : ℝ) ≤ y) :
    costG K Wb n NL NR Cq A B ≤ (NL : ℝ) * (43 * Ψ + Ψ * Cq) + ((NL : ℝ) + NR) * (7 * Ψ * y) +
      Ψ * Cq * (A * NL + B * NR) + 2 * Ψ := by
  unfold costG
  have hu0 := U_nonneg (K := K) Wb; have ho0 := oFor_nonneg' K Wb
  have ha0 : 0 ≤ A0 K := by unfold A0; positivity
  have hNL : (0 : ℝ) ≤ NL := Nat.cast_nonneg _
  have hNR : (0 : ℝ) ≤ NR := Nat.cast_nonneg _
  have e1 : (NL : ℝ) * (38 * U K Wb + 5 * oFor K Wb + A0 K * Cq) ≤ NL * (43 * Ψ + Ψ * Cq) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hNL
  have e2 : (((NL + NR) * n : ℕ) : ℝ) * (6 * U K Wb + oFor K Wb) ≤ ((NL : ℝ) + NR) * (y * (7 * Ψ)) := by
    push_cast; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hn (by linarith) (by positivity) (by linarith))
      (by positivity)
  have e3 : A0 K * Cq * (A * NL + B * NR) ≤ Ψ * Cq * (A * NL + B * NR) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hCq) (by positivity)
  nlinarith

theorem tot_le (hu : U K Wb ≤ Ψ) (ho : oFor K Wb ≤ Ψ) (ha : A0 K ≤ Ψ) (hy : 1 ≤ y)
    {L n w NL NR : ℕ} {Cq A B Cp Ce : ℝ} (hCq : 0 ≤ Cq) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hn : (n : ℝ) ≤ y) (hL : (L : ℝ) ≤ 7 * y * (1 + NL + NR)) (hCp : Cp ≤ Ψ) (hCe : Ce ≤ Ψ * y) :
    Cp + (costA K Wb L n + (costB K Wb n w NL NR + costC K Wb n w NL NR Cq A B)) + Ce ≤
      1000 * (Ψ * y ^ 2 * (1 + Cq)) * (1 + A * NL + B * NR) := by
  have hu0 := U_nonneg (K := K) Wb
  have hΨ : 0 ≤ Ψ := le_trans hu0 hu
  have h3 : ((n / 3 : ℕ) : ℝ) ≤ y := le_trans (by exact_mod_cast Nat.div_le_self n 3) hn
  have h2 : ((n / 3 - 2 * w + n / 3 : ℕ) : ℝ) ≤ y := by
    have : n / 3 - 2 * w + n / 3 ≤ n := by omega
    exact le_trans (by exact_mod_cast this) hn
  have cA := costA_le hu ho hy (L := L) hn
  have cB := costB_le hu ho hy (w := w) (NL := NL) (NR := NR) hn
  have cG := costG_le hu ho ha hy (n := n) (NL := NL) (NR := NR) (Cq := Cq) (A := A) (B := B) hCq (by linarith) (by linarith) hn
  have hNL : (0 : ℝ) ≤ NL := Nat.cast_nonneg _
  have hNR : (0 : ℝ) ≤ NR := Nat.cast_nonneg _
  unfold costC
  set P : ℝ := 1 + A * NL + B * NR with hP
  have mA : 0 ≤ A * NL := mul_nonneg (by linarith) hNL
  have mB : 0 ≤ B * NR := mul_nonneg (by linarith) hNR
  have lA : (NL : ℝ) ≤ A * NL := le_mul_of_one_le_left hNL hA
  have lB : (NR : ℝ) ≤ B * NR := le_mul_of_one_le_left hNR hB
  have hP1 : 1 ≤ P := by rw [hP]; linarith only [mA, mB]
  have hPL : (NL : ℝ) ≤ P := by rw [hP]; linarith only [mB, lA]
  have hPR : (NR : ℝ) ≤ P := by rw [hP]; linarith only [mA, lB]
  have hPAB : A * NL + B * NR ≤ P := by linarith
  have cY := yesCost_le hu ho ha hy (m3 := n / 3) (ca := NL) (cb := NR) (n2 := n / 3 - 2 * w + n / 3)
    (n := n) (T := Cq * P) (by positivity) h3 h2 hn
  set S := Ψ * y ^ 2 with hS
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
  have hyy : y ≤ y ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hy
  have s1 : Ψ ≤ S := by rw [hS]; exact le_mul_of_one_le_right hΨ hy2
  have s2 : Ψ * y ≤ S := by rw [hS]; exact mul_le_mul_of_nonneg_left hyy hΨ
  have hS0 : 0 ≤ S := by positivity
  have t1 : Ψ * y * NL ≤ S * P := le_trans (mul_le_mul s2 hPL hNL hS0) le_rfl
  have t2 : Ψ * y * NR ≤ S * P := mul_le_mul s2 hPR hNR hS0
  have t3 : Ψ * NL ≤ S * P := mul_le_mul s1 hPL hNL hS0
  have eS : Ψ * y * y = S := by rw [hS]; ring
  have t4 : Ψ * y * y * NL ≤ S * P := by
    rw [eS]; exact mul_le_mul_of_nonneg_left hPL hS0
  have t5 : Ψ * y * y * NR ≤ S * P := by
    rw [eS]; exact mul_le_mul_of_nonneg_left hPR hS0
  have t6 : Ψ * Cq * NL ≤ S * Cq * P := mul_le_mul (mul_le_mul_of_nonneg_right s1 hCq) hPL hNL
    (by positivity)
  have t7 : Ψ * Cq * (A * NL + B * NR) ≤ S * Cq * P := mul_le_mul (mul_le_mul_of_nonneg_right s1 hCq)
    hPAB (by positivity) (by positivity)
  have t8 : Ψ * y * (Cq * P) ≤ S * Cq * P :=
    le_of_le_of_eq (mul_le_mul_of_nonneg_right s2 (show 0 ≤ Cq * P by positivity)) (by ring)
  have t9 : S ≤ S * P := le_mul_of_one_le_right hS0 hP1
  have hΨL : Ψ * L ≤ Ψ * (7 * y * (1 + NL + NR)) := mul_le_mul_of_nonneg_left hL hΨ
  have z1 : 0 ≤ S * P := by positivity
  have z2 : 0 ≤ S * Cq * P := by positivity
  linarith only [z1, z2, cA, cB, cG, cY, hΨL, t1, t2, t3, t4, t5, t6, t7, t8, t9, s1, s2, hCp, hCe, hu]

end CB

end L28
end SubsetSumPartialMatch.SubsetSum

end SFinA
section SFinC

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

theorem left_val {n ℓ : ℕ} {a : Fin n → ℤ} (ha : a ∈ leftList n ℓ) (i : Fin n) :
    (a i = 0 ∨ a i = 1) ∧ (n / 3 + ℓ ≤ i.val → a i = 0) := by
  have h := Fintype.mem_piFinset.1 ha i
  split_ifs at h with hi
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact ⟨h, fun h' => absurd hi (by omega)⟩
  · simp only [Finset.mem_singleton] at h
    exact ⟨Or.inl h, fun _ => h⟩

theorem right_val {n ℓ w : ℕ} {b : Fin n → ℤ} (hb : b ∈ rightList n ℓ w) (i : Fin n) :
    (b i = -1 ∨ b i = 0 ∨ b i = 1) ∧ (n / 3 ≤ i.val → i.val < n / 3 + ℓ → b i = 0) ∧
      (n / 3 ≤ i.val → b i = 0 ∨ b i = 1) := by
  have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hb).1 i
  split_ifs at h with h1 h2
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact ⟨h, fun h' => absurd h1 (by omega), fun h' => absurd h1 (by omega)⟩
  · simp only [Finset.mem_singleton] at h
    exact ⟨Or.inr (Or.inl h), fun _ _ => h, fun _ => Or.inl h⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact ⟨Or.inr h, fun _ h' => absurd h' h2, fun _ => h⟩

theorem right_cnt {n ℓ w : ℕ} {b : Fin n → ℤ} (hb : b ∈ rightList n ℓ w) :
    (Finset.univ.filter fun i : Fin n => i.val < n / 3 ∧ b i ≠ 0).card = w :=
  (Finset.mem_filter.1 hb).2

theorem leftList_card (n ℓ : ℕ) : (leftList n ℓ).card ≤ 2 ^ n := by
  unfold leftList
  rw [Fintype.card_piFinset]
  have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin n))
    (fun i : Fin n => ((if i.val < n / 3 + ℓ then ({0, 1} : Finset ℤ) else {0})).card) 2
    (fun i _ => by split_ifs <;> simp)
  simpa using this

theorem rightList_card (n ℓ w : ℕ) : (rightList n ℓ w).card ≤ 4 ^ n := by
  unfold rightList
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Fintype.card_piFinset]
  have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin n))
    (fun i : Fin n => ((if i.val < n / 3 then ({-1, 0, 1} : Finset ℤ) else
      if i.val < n / 3 + ℓ then {0} else {0, 1})).card) 4
    (fun i _ => by
      split_ifs
      · exact le_trans (Finset.card_le_three) (by norm_num)
      · simp
      · exact le_trans (Finset.card_le_two) (by norm_num))
  simpa using this

theorem length_le_of_sub {α : Type} [DecidableEq α] {L : List α} {s : Finset α} (hL : L.Nodup)
    (h : ∀ x ∈ L, x ∈ s) : L.length ≤ s.card := by
  rw [← List.toFinset_card_of_nodup hL]
  exact Finset.card_le_card (fun x hx => h x (List.mem_toFinset.1 hx))

section Inst
variable {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w ℓ : ℕ) (LA LB : List (Fin n → ℤ))

theorem dotv_A (ia : ℕ) (hia : ia < LA.length) :
    dotv (XI z τ w ℓ LA LB) n (n + 7 + ia * n) = dot LA[ia] z := by
  unfold dotv dot
  rw [← Fin.sum_univ_eq_sum_range (fun u => XI z τ w ℓ LA LB (n + 7 + ia * n + u) *
    XI z τ w ℓ LA LB (3 + u)) n]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [XI_A z τ w ℓ LA LB ia u hia u.2, XI_z z τ w ℓ LA LB u u.2]

theorem dotv_B (ib : ℕ) (hib : ib < LB.length) :
    dotv (XI z τ w ℓ LA LB) n (n + 7 + LA.length * n + ib * n) = dot LB[ib] z := by
  unfold dotv dot
  rw [← Fin.sum_univ_eq_sum_range (fun u => XI z τ w ℓ LA LB (n + 7 + LA.length * n + ib * n + u) *
    XI z τ w ℓ LA LB (3 + u)) n]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [XI_B z τ w ℓ LA LB ib u hib u.2, XI_z z τ w ℓ LA LB u u.2]

variable (hLA : ∀ a ∈ LA, a ∈ leftList n ℓ) (hLB : ∀ b ∈ LB, b ∈ rightList n ℓ w)
include hLA hLB

theorem inst_hyps :
    (∀ i < LA.length, ∀ u < n, |XI z τ w ℓ LA LB (n + 7 + i * n + u)| ≤ 1) ∧
    (∀ i < LB.length, ∀ u < n, |XI z τ w ℓ LA LB (n + 7 + LA.length * n + i * n + u)| ≤ 1) ∧
    (∀ i < LA.length, ∀ u < n / 3, XI z τ w ℓ LA LB (n + 7 + i * n + u) = 0 ∨
      XI z τ w ℓ LA LB (n + 7 + i * n + u) = 1) ∧
    (∀ i < LB.length, ∀ u < n / 3, XI z τ w ℓ LA LB (n + 7 + LA.length * n + i * n + u) = -1 ∨
      XI z τ w ℓ LA LB (n + 7 + LA.length * n + i * n + u) = 0 ∨
      XI z τ w ℓ LA LB (n + 7 + LA.length * n + i * n + u) = 1) ∧
    (∀ ia < LA.length, ∀ ib < LB.length, ∀ u, n / 3 ≤ u → u < n →
      XI z τ w ℓ LA LB (n + 7 + ia * n + u) + XI z τ w ℓ LA LB (n + 7 + LA.length * n + ib * n + u) = 0 ∨
      XI z τ w ℓ LA LB (n + 7 + ia * n + u) + XI z τ w ℓ LA LB (n + 7 + LA.length * n + ib * n + u) = 1) ∧
    (∀ i < LB.length, ((Finset.range (n / 3)).filter fun u =>
      XI z τ w ℓ LA LB (n + 7 + LA.length * n + i * n + u) ≠ 0).card = w) := by
  refine ⟨fun i hi u hu => ?_, fun i hi u hu => ?_, fun i hi u hu => ?_, fun i hi u hu => ?_,
    fun ia hia ib hib u hu1 hu2 => ?_, fun i hi => ?_⟩
  · rw [XI_A z τ w ℓ LA LB i u hi hu]
    rcases (left_val (hLA _ (List.getElem_mem hi)) ⟨u, hu⟩).1 with h | h <;> rw [h] <;> norm_num
  · rw [XI_B z τ w ℓ LA LB i u hi hu]
    rcases (right_val (hLB _ (List.getElem_mem hi)) ⟨u, hu⟩).1 with h | h | h <;> rw [h] <;> norm_num
  · rw [XI_A z τ w ℓ LA LB i u hi (by omega)]
    exact (left_val (hLA _ (List.getElem_mem hi)) _).1
  · rw [XI_B z τ w ℓ LA LB i u hi (by omega)]
    exact (right_val (hLB _ (List.getElem_mem hi)) _).1
  · rw [XI_A z τ w ℓ LA LB ia u hia hu2, XI_B z τ w ℓ LA LB ib u hib hu2]
    have hl := left_val (hLA _ (List.getElem_mem hia)) ⟨u, hu2⟩
    have hr := right_val (hLB _ (List.getElem_mem hib)) ⟨u, hu2⟩
    by_cases hℓ : u < n / 3 + ℓ
    · rw [hr.2.1 hu1 hℓ]; rcases hl.1 with h | h <;> rw [h] <;> norm_num
    · rw [hl.2 (by simp; omega)]; rcases hr.2.2 hu1 with h | h <;> rw [h] <;> norm_num
  · have hc := right_cnt (hLB _ (List.getElem_mem hi))
    have hp := prefix_card n (n / 3) (Nat.div_le_self _ _)
      (fun u => XI z τ w ℓ LA LB (n + 7 + LA.length * n + i * n + u))
    rw [← hp]
    refine Eq.trans ?_ hc
    congr 1
    apply Finset.filter_congr
    intro j _
    rw [XI_B z τ w ℓ LA LB i j hi j.2]

theorem out_correct (out : List ℤ)
    (h : OutRes (XI z τ w ℓ LA LB) n LA.length LB.length τ out) :
    (∃ a ∈ LA, ∃ b ∈ LB, ∃ c, PairFormsSolution z τ a b c ∧ out = solutionWords c) ∨
      ((¬ ∃ a ∈ LA, ∃ b ∈ LB, ∃ c, PairFormsSolution z τ a b c) ∧ out = noSolutionWords) := by
  rcases h with ⟨ia, hia, ib, hib, ⟨hkey, hsum⟩, hout⟩ | ⟨hno, hout⟩
  · left
    have hab : ∀ u : Fin n, LA[ia] u + LB[ib] u = 0 ∨ LA[ia] u + LB[ib] u = 1 := fun u => by
      have := hsum u u.2
      rwa [XI_A z τ w ℓ LA LB ia u hia u.2, XI_B z τ w ℓ LA LB ib u hib u.2] at this
    refine ⟨LA[ia], List.getElem_mem hia, LB[ib], List.getElem_mem hib,
      fun u => decide (LA[ia] u + LB[ib] u = 1), ⟨?_, ?_⟩, ?_⟩
    · unfold leftKey rightKey
      rw [← dotv_A z τ w ℓ LA LB ia hia, ← dotv_B z τ w ℓ LA LB ib hib]; exact hkey
    · funext u
      simp only [boolVec, Pi.add_apply]
      rcases hab u with h | h <;> simp [h]
    · rw [hout]
      unfold solutionWords
      congr 1
      apply List.ext_getElem (by simp)
      intro t h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [XI_A z τ w ℓ LA LB ia t hia h1, XI_B z τ w ℓ LA LB ib t hib h1]
      rcases hab ⟨t, h1⟩ with h | h <;> simp [h]
  · right
    refine ⟨?_, hout⟩
    rintro ⟨a, ha, b, hb, c, hk, hs⟩
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
    apply hno
    refine ⟨ia, hia, ib, hib, ?_, fun u hu => ?_⟩
    · rw [dotv_A z τ w ℓ LA LB ia hia, dotv_B z τ w ℓ LA LB ib hib]
      unfold leftKey rightKey at hk; exact hk
    · rw [XI_A z τ w ℓ LA LB ia u hia hu, XI_B z τ w ℓ LA LB ib u hib hu]
      have := congrFun hs ⟨u, hu⟩
      simp only [boolVec, Pi.add_apply] at this
      rw [this]; split_ifs <;> simp

end Inst

end L28
end SubsetSumPartialMatch.SubsetSum

end SFinC
section SFinD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

theorem n2_eq (n w : ℕ) (h6 : 6 ∣ n) (hw : w ≤ n / 6) (hn : 0 < n) :
    ((n / 3 - 2 * w + n / 3 : ℕ) : ℝ) = paddedLength n (density n w) := by
  obtain ⟨k, rfl⟩ := h6
  have e : 6 * k / 3 = 2 * k := by omega
  have hw' : w ≤ k := by omega
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [e, show 2 * k - 2 * w + 2 * k = 4 * k - 2 * w by omega]
  unfold paddedLength density
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

theorem consts_le (n T K L Wb : ℕ) (hT : 2 ≤ T) (hn : n + 2 ≤ T) (hKL : Kof L = K)
    (hK : wordLen (K : ℤ) ≤ 12 * T + 5) (h12 : wordLen ((12 * K : ℕ) : ℤ) ≤ 12 * T + 9)
    (h10 : wordLen ((frameAddr K 0 10 : ℕ) : ℤ) ≤ 12 * T + 9)
    (h9 : wordLen ((frameAddr K 0 9 : ℕ) : ℤ) ≤ 12 * T + 9)
    (h13 : wordLen (((n + 13) * K : ℕ) : ℤ) ≤ 13 * T + 7) (hW : Wb = 8 * T + 11) :
    U K Wb ≤ 10 ^ 6 * (T : ℝ) ^ 2 ∧ oFor K Wb ≤ 10 ^ 6 * (T : ℝ) ^ 2 ∧
      A0 K ≤ 10 ^ 6 * (T : ℝ) ^ 2 ∧ (Cpro L Wb : ℝ) ≤ 10 ^ 6 * (T : ℝ) ^ 2 ∧
      (Cepi K Wb n : ℝ) ≤ 10 ^ 6 * (T : ℝ) ^ 2 := by
  have hT2 : T ≤ T ^ 2 := by nlinarith
  have pU : Pc K (3 * Wb) ≤ 13225 * T ^ 2 := by
    unfold Pc
    have := Nat.pow_le_pow_left (show wordLen (K : ℤ) + 3 * Wb + 120 ≤ 115 * T by omega) 2
    nlinarith
  have pO : Pc K (2 * Wb + 2) ≤ 10609 * T ^ 2 := by
    unfold Pc
    have := Nat.pow_le_pow_left (show wordLen (K : ℤ) + (2 * Wb + 2) + 120 ≤ 103 * T by omega) 2
    nlinarith
  have pC : Cpro L Wb ≤ 101250 * T ^ 2 := by
    unfold Cpro; rw [hKL]
    have := Nat.pow_le_pow_left (show wordLen ((12 * K : ℕ) : ℤ) + Wb + 30 ≤ 45 * T by omega) 2
    nlinarith
  have pE : Cepi K Wb n ≤ 100000 * T ^ 2 := by
    unfold Cepi Pc forCost
    have a7 : adrLen 7 = 4 := by decide
    have a4 : adrLen 4 = 4 := by decide
    rw [a7, a4]
    have wn := wordLen_natCast_le n
    have w0 := wordLen_natCast_le 0
    have s1 := Nat.pow_le_pow_left
      (show wordLen (K : ℤ) + wordLen ((n : ℕ) : ℤ) + 120 ≤ 76 * T by omega) 2
    have s2 := Nat.pow_le_pow_left
      (show wordLen (K : ℤ) + wordLen ((0 : ℕ) : ℤ) + 120 ≤ 76 * T by omega) 2
    have s3 : n * (7 * wordLen (((n + 13) * K : ℕ) : ℤ) + 2 * Wb + 300 +
        (3 * (4 + 4 + wordLen (n : ℤ)) + 5)) ≤ T * (400 * T) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hT0 : (0 : ℝ) ≤ (T : ℝ) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold U
    have : ((Pc K (3 * Wb) : ℕ) : ℝ) ≤ 13225 * (T : ℝ) ^ 2 := by exact_mod_cast pU
    linarith
  · unfold oFor
    have : ((Pc K (2 * Wb + 2) : ℕ) : ℝ) ≤ 10609 * (T : ℝ) ^ 2 := by exact_mod_cast pO
    linarith
  · unfold A0
    have : (wordLen (K : ℤ) : ℝ) ≤ 12 * T + 5 := by exact_mod_cast hK
    have : (T : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast hT2
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  · have : ((Cpro L Wb : ℕ) : ℝ) ≤ 101250 * (T : ℝ) ^ 2 := by exact_mod_cast pC
    linarith
  · have : ((Cepi K Wb n : ℕ) : ℝ) ≤ 100000 * (T : ℝ) ^ 2 := by exact_mod_cast pE
    linarith

theorem mw_abs {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w ℓ : ℕ) (LA LB : List (Fin n → ℤ)) (G : ℕ)
    (hn : n ≤ G) (hτ : τ.natAbs ≤ G) (hz : ∀ i, (z i).natAbs ≤ G) (hw : w ≤ G) (hℓ : ℓ ≤ G)
    (hNL : LA.length ≤ G) (hNR : LB.length ≤ G) (h1 : 1 ≤ G)
    (hLA : ∀ a ∈ LA, a ∈ leftList n ℓ) (hLB : ∀ b ∈ LB, b ∈ rightList n ℓ w) :
    ∀ x ∈ matchWords z τ w ℓ LA LB, x.natAbs ≤ G := by
  intro x hx
  rw [mw_eq] at hx
  rcases List.mem_append.1 hx with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simpa using hn
    · exact hτ
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h; exact hz i
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simpa
  rcases List.mem_append.1 h with h | h
  · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rcases (left_val (hLA a ha) i).1 with e | e <;> rw [e] <;> simpa
  · obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rcases (right_val (hLB b hb) i).1 with e | e | e <;> rw [e] <;> simpa

theorem initMem_abs (inp : List ℤ) (G : ℕ) (hL : inp.length ≤ G) (h : ∀ x ∈ inp, x.natAbs ≤ G) :
    ∀ k, (initMem inp k).natAbs ≤ G := by
  intro k
  cases k with
  | zero => show ((inp.length : ℤ)).natAbs ≤ G; simpa using hL
  | succ i =>
    show (inp.getD i 0).natAbs ≤ G
    by_cases hi : i < inp.length
    · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; simp

end L28
end SubsetSumPartialMatch.SubsetSum

end SFinD


