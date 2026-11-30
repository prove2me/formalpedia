-- Prove2me | Definitions.hex_7d.hex_8a.Def_CB_87
-- name    : CB_87
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:44:44.540375+00:00
-- url     : https://prove2.me/theorems/7d8a7bc3-8cc9-5d5f-8f26-018f11f2d723
-- title:
--   Coordinating Boundaries library, part 87
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COLWIT.CMain`, `Solutions.COLWIT.CFinal`, `Stub:CoordBoundaries.Throughput.M2.exists_col` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_86`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_61.hex_9f.Def_CB_86

section
namespace CoordBoundaries.Throughput.M2.CC
open Alg Smp
theorem unif_fail (n a : ℕ) (S : Finset ℕ) (hS : ∀ b ∈ S, b < n) (hcard : S.card ≤ 2 ^ a) :
    unif n (2 ^ a) (fun ρ => if colourful S ρ then 0 else 1) ≤ 1 - Real.exp (-(S.card : ℝ)) := by
  classical
  set L := 2 ^ a with hL
  have hL0 : 0 < L := by positivity
  let S' : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) ∈ S
  have hS'card : S'.card = S.card := by
    have : S'.map Fin.valEmbedding = S := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S',
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx; exact ⟨⟨x, hS x hx⟩, hx, rfl⟩
    rw [← this, Finset.card_map]
  have hiff : ∀ u : Fin n → Fin L, colourful S (List.ofFn (fun i => (u i : ℕ))) ↔
      ∀ i ∈ S', ∀ j ∈ S', u i = u j → i = j := by
    intro u
    have hget : ∀ b (hb : b < n), (List.ofFn (fun i => (u i : ℕ))).getD b 0 = (u ⟨b, hb⟩ : ℕ) := by
      intro b hb; simp [List.getD_eq_getElem?_getD, hb]
    constructor
    · intro h i hi j hj hij
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := h i hi j hj (by rw [hget i i.2, hget j j.2]; simp [hij])
      exact Fin.ext this
    · intro h b hb c hc hbc
      rw [hget b (hS b hb), hget c (hS c hc)] at hbc
      have := h ⟨b, hS b hb⟩ (by simp [S', hb]) ⟨c, hS c hc⟩ (by simp [S', hc]) (Fin.ext hbc)
      exact congrArg Fin.val this
  have hsum : ∑ u : Fin n → Fin L, (if colourful S (List.ofFn (fun i => (u i : ℕ))) then (0 : ℝ) else 1) =
      (L : ℝ) ^ n - (Fintype.card {u : Fin n → Fin L // ∀ i ∈ S', ∀ j ∈ S', u i = u j → i = j} : ℝ) := by
    have h1 : ∀ u : Fin n → Fin L, (if colourful S (List.ofFn (fun i => (u i : ℕ))) then (0 : ℝ) else 1) =
        1 - (if ∀ i ∈ S', ∀ j ∈ S', u i = u j → i = j then 1 else 0) := by
      intro u
      by_cases h : colourful S (List.ofFn fun i => (u i : ℕ))
      · rw [if_pos h, if_pos ((hiff u).1 h)]; norm_num
      · rw [if_neg h, if_neg (fun h' => h ((hiff u).2 h'))]; norm_num
    rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_sub_distrib, Finset.sum_boole]
    simp [Fintype.card_subtype]
  have hfr := frac_ge S' (by rw [hS'card]; exact hcard) hL0
  rw [hS'card] at hfr
  unfold unif
  rw [hsum, sub_div, div_self (by positivity)]
  linarith
theorem ind_ge {G : List (List ℕ)} (Ss : List (Finset ℕ)) :
    1 - (Ss.map (fun S => (G.map (fun ρ => if colourful S ρ then (0 : ℝ) else 1)).prod)).sum ≤
      (if ∀ S ∈ Ss, ∃ ρ ∈ G, colourful S ρ then 1 else 0) := by
  classical
  have hnn : ∀ S, 0 ≤ (G.map (fun ρ => if colourful S ρ then (0 : ℝ) else 1)).prod := by
    intro S
    apply List.prod_nonneg
    intro x hx
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> norm_num
  split_ifs with h
  · have : 0 ≤ (Ss.map (fun S => (G.map (fun ρ => if colourful S ρ then (0 : ℝ) else 1)).prod)).sum :=
      List.sum_nonneg (fun x hx => by obtain ⟨S, -, rfl⟩ := List.mem_map.1 hx; exact hnn S)
    linarith
  · push Not at h
    obtain ⟨S, hS, hno⟩ := h
    have h1 : (G.map (fun ρ => if colourful S ρ then (0 : ℝ) else 1)).prod = 1 := by
      apply List.prod_eq_one
      intro x hx
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hx
      simp [hno ρ hρ]
    have h2 := List.single_le_sum (l := Ss.map (fun S => (G.map (fun ρ =>
      if colourful S ρ then (0 : ℝ) else 1)).prod))
      (fun x hx => by obtain ⟨S, -, rfl⟩ := List.mem_map.1 hx; exact hnn S) _
      (List.mem_map.2 ⟨S, hS, rfl⟩)
    rw [h1] at h2
    linarith
theorem one_sub_pow_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    (1 - p) ^ r * (1 + r * p) ≤ 1 := by
  have h1 : 1 + r * p ≤ (1 + p) ^ r := one_add_mul_le_pow (by linarith) r
  have h2 : 0 ≤ (1 - p) ^ r := pow_nonneg (by linarith) r
  calc (1 - p) ^ r * (1 + r * p) ≤ (1 - p) ^ r * (1 + p) ^ r := mul_le_mul_of_nonneg_left h1 h2
    _ = (1 - p ^ 2) ^ r := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
theorem exp_le_four_pow (K : ℕ) : Real.exp K ≤ 4 ^ K := by
  have h := Real.exp_one_lt_d9
  calc Real.exp K = Real.exp 1 ^ K := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 4 ^ K := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) K
theorem guard_of (q K n fuel : ℕ) (hq : 1 ≤ q) (hK : 1 ≤ K) (hfuel : ((n + 2) * 2 ^ K) ^ (q + 4) ≤ fuel) :
    guard q K n fuel = true ∧ 4 ^ K * n * q ≤ ((n + 2) * 2 ^ K) ^ (q + 4) := by
  set B := (n + 2) * 2 ^ K with hB
  have hK2 : K < 2 ^ K := Nat.lt_two_pow_self
  have hB1 : 2 ^ K ≤ B := by rw [hB]; nlinarith [Nat.one_le_two_pow (n := K)]
  have hBn : n + 2 ≤ B := by rw [hB]; nlinarith [Nat.one_le_two_pow (n := K)]
  have hBB : B ≤ B ^ (q + 4) := Nat.le_self_pow (by omega) B
  have hKf : K ≤ fuel := by omega
  have hmin : min K fuel = K := min_eq_left hKf
  have hq2 : q ≤ (n + 2) ^ (q + 2) := by
    have := Nat.lt_two_pow_self (n := q)
    have : 2 ^ q ≤ (n + 2) ^ q := Nat.pow_le_pow_left (by omega) q
    have : (n + 2) ^ q ≤ (n + 2) ^ (q + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hmain : 4 ^ K * n * q * (n * K + 1) ≤ B ^ (q + 4) := by
    have e1 : n * K + 1 ≤ (n + 1) * 2 ^ K := by nlinarith
    have e2 : n * q * (n + 1) ≤ (n + 2) ^ (q + 4) := by
      have : (n + 2) ^ (q + 4) = (n + 2) ^ 2 * (n + 2) ^ (q + 2) := by rw [← pow_add]; ring_nf
      rw [this]
      have : n * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
      calc n * q * (n + 1) = (n * (n + 1)) * q := by ring
        _ ≤ (n + 2) ^ 2 * (n + 2) ^ (q + 2) := Nat.mul_le_mul this hq2
    have e3 : 4 ^ K * 2 ^ K ≤ (2 ^ K) ^ (q + 4) := by
      rw [show 4 = 2 ^ 2 by rfl, ← pow_mul, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    calc 4 ^ K * n * q * (n * K + 1) ≤ 4 ^ K * n * q * ((n + 1) * 2 ^ K) := Nat.mul_le_mul_left _ e1
      _ = (4 ^ K * 2 ^ K) * (n * q * (n + 1)) := by ring
      _ ≤ (2 ^ K) ^ (q + 4) * (n + 2) ^ (q + 4) := Nat.mul_le_mul e3 e2
      _ = B ^ (q + 4) := by rw [hB, mul_pow, mul_comm]
  have hR : 4 ^ K * n * q ≤ B ^ (q + 4) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hmain
  have ha := (colA_spec hK hKf).2.2
  refine ⟨?_, hR⟩
  unfold guard colR
  rw [hmin]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hK, hKf⟩, by omega⟩, by omega⟩, ?_⟩
  calc 4 ^ K * n * q * (n * colA K fuel) ≤ 4 ^ K * n * q * (n * K + 1) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ fuel := le_trans hmain hfuel
theorem col_prob (q : ℕ) (hq : 1 ≤ q) (n K fuel : ℕ) (hK : 1 ≤ K)
    (hfuel : ((n + 2) * 2 ^ K) ^ (q + 4) ≤ fuel) (R : ℕ) (hR : fuel ≤ R) (Ss : List (Finset ℕ))
    (hSs : Ss.length ≤ n) (hS : ∀ S ∈ Ss, S.card ≤ K ∧ ∀ a ∈ S, a < n) :
    1 - 1 / (q : ℝ) ≤ avgC R (fun cs =>
      if ∀ S ∈ Ss, ∃ ρ ∈ col (q, K, n, fuel, cs), ∀ a ∈ S, ∀ b ∈ S, ρ.getD a 0 = ρ.getD b 0 → a = b
      then 1 else 0) := by
  classical
  obtain ⟨hg, -⟩ := guard_of q K n fuel hq hK hfuel
  have hg' := hg
  unfold guard at hg'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg'
  obtain ⟨⟨⟨⟨-, hKf⟩, hnf⟩, hrf⟩, hrna⟩ := hg'
  set a := colA K fuel with ha
  set r := colR q K n fuel with hr
  have hrK : r = 4 ^ K * n * q := by rw [hr, colR, min_eq_left hKf]
  obtain ⟨hKa, haK, -⟩ := colA_spec hK hKf
  set p := Real.exp (-(K : ℝ)) with hp
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := by rw [hp]; exact Real.exp_le_one_iff.2 (by simp)
  let g : Finset ℕ → List ℕ → ℝ := fun S ρ => if colourful S ρ then 0 else 1
  have hpt : ∀ cs : List Bool, cs.length = R →
      1 - (Ss.map (fun S => ((genAll r n a cs).map (g S)).prod)).sum ≤
      (if ∀ S ∈ Ss, ∃ ρ ∈ col (q, K, n, fuel, cs), ∀ a ∈ S, ∀ b ∈ S, ρ.getD a 0 = ρ.getD b 0 → a = b
        then (1 : ℝ) else 0) := by
    intro cs _
    rw [col_eq q K n fuel cs hg, genAll_take n a r fuel cs hrna]
    exact ind_ge Ss
  have hstep1 := avgC_mono R _ _ hpt
  rw [avgC_sub_fun, avgC_const, avgC_list_sum] at hstep1
  have hterm : ∀ S ∈ Ss, avgC R (fun cs => ((genAll r n a cs).map (g S)).prod) ≤ (1 - p) ^ r := by
    intro S hS'
    obtain ⟨hcS, hlt⟩ := hS S hS'
    rw [avgC_prefix (r * (n * a)) R _ (fun x => by rw [genAll_take n a r _ x le_rfl])
      (le_trans hrna hR)]
    rw [genAll_avg n a (g S) r, genCol_avg a n (g S)]
    have hu := unif_fail n a S hlt (le_of_lt (lt_of_le_of_lt hcS hKa))
    have hu0 : 0 ≤ unif n (2 ^ a) (g S) := by
      unfold unif
      apply div_nonneg _ (by positivity)
      exact Finset.sum_nonneg fun u _ => by simp only [g]; split_ifs <;> norm_num
    have hpK : Real.exp (-(S.card : ℝ)) ≥ p := by
      rw [hp]; exact Real.exp_le_exp.2 (by have : (S.card : ℝ) ≤ K := by exact_mod_cast hcS
                                           linarith)
    exact pow_le_pow_left₀ hu0 (by linarith) r
  have hsumle : (Ss.map (fun S => avgC R (fun cs => ((genAll r n a cs).map (g S)).prod))).sum ≤
      Ss.length * (1 - p) ^ r := by
    have := List.sum_le_card_nsmul (Ss.map (fun S => avgC R (fun cs => ((genAll r n a cs).map (g S)).prod)))
      ((1 - p) ^ r) (fun x hx => by obtain ⟨S, hS', rfl⟩ := List.mem_map.1 hx; exact hterm S hS')
    simpa using this
  have hB := one_sub_pow_le p hp0 hp1 r
  have hrp : (n : ℝ) * q ≤ r * p := by
    rw [hrK]; push_cast
    have h4 : Real.exp K ≤ 4 ^ K := exp_le_four_pow K
    have h5 : (4 : ℝ) ^ K * p ≥ 1 := by
      rw [hp, Real.exp_neg]
      rw [ge_iff_le, le_mul_inv_iff₀ (Real.exp_pos _)]; simpa using h4
    have hnq : (0 : ℝ) ≤ n * q := by positivity
    nlinarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hfin : (Ss.length : ℝ) * (1 - p) ^ r ≤ 1 / q := by
    have hlen : (Ss.length : ℝ) ≤ n := by exact_mod_cast hSs
    have h1 : 0 ≤ (1 - p) ^ r := pow_nonneg (by linarith) r
    have h2 : (1 - p) ^ r * (1 + n * q) ≤ 1 := by
      calc (1 - p) ^ r * (1 + n * q) ≤ (1 - p) ^ r * (1 + r * p) :=
            mul_le_mul_of_nonneg_left (by linarith) h1
        _ ≤ 1 := hB
    rw [le_div_iff₀ hqpos]
    have h3 : (Ss.length : ℝ) * (1 - p) ^ r * q ≤ n * (1 - p) ^ r * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen h1) hqpos.le
    nlinarith
  linarith
end CoordBoundaries.Throughput.M2.CC
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp
namespace CC
theorem col_shape (x : ℕ × ℕ × ℕ × ℕ × List Bool) :
    ∀ ρ ∈ col x, ρ.length = x.2.2.1 ∧ ∀ c ∈ ρ, c < 2 * x.2.1 := by
  obtain ⟨q, K, n, fuel, cs⟩ := x
  intro ρ hρ
  by_cases hg : guard q K n fuel = true
  · have hg' := hg
    unfold guard at hg'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg'
    obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩ := hg'
    rw [col_eq q K n fuel cs hg] at hρ
    obtain ⟨cs', rfl⟩ := mem_genAll hρ
    obtain ⟨-, ha, -⟩ := colA_spec h1 h2
    refine ⟨genCol_length _ _ _, fun c hc => ?_⟩
    exact lt_of_lt_of_le (genCol_lt _ _ _ c hc) ha
  · unfold col at hρ
    simp only [hg] at hρ
    simp at hρ
theorem col_take (q K n fuel : ℕ) (cs : List Bool) :
    col (q, K, n, fuel, cs) = col (q, K, n, fuel, cs.take fuel) := by
  unfold col
  simp only [List.take_take, min_self]
theorem colR_le (q K n fuel : ℕ) : colR q K n fuel ≤ ((n + 2) * 2 ^ K) ^ (q + 4) := by
  set B := (n + 2) * 2 ^ K with hB
  have h2K : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hB1 : 2 ^ K ≤ B := by rw [hB]; nlinarith
  have hBn : n + 2 ≤ B := by rw [hB]; nlinarith
  have hq : q ≤ B ^ q := le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) q)
  have h4 : 4 ^ (min K fuel) ≤ B ^ 2 := by
    calc 4 ^ (min K fuel) ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)
      _ = (2 ^ K) ^ 2 := by rw [← pow_mul, show 4 = 2 ^ 2 by rfl, ← pow_mul, mul_comm]
      _ ≤ B ^ 2 := Nat.pow_le_pow_left hB1 2
  unfold colR
  calc 4 ^ (min K fuel) * n * q ≤ B ^ 2 * B * B ^ q :=
        Nat.mul_le_mul (Nat.mul_le_mul h4 (by omega)) hq
    _ = B ^ (q + 3) := by ring
    _ ≤ B ^ (q + 4) := Nat.pow_le_pow_right (by omega) (by omega)
theorem col_length (q K n fuel : ℕ) (cs : List Bool) :
    (col (q, K, n, fuel, cs)).length ≤ ((n + 2) * 2 ^ K) ^ (q + 4) := by
  by_cases hg : guard q K n fuel = true
  · rw [col_eq q K n fuel cs hg, genAll_length]
    exact colR_le q K n fuel
  · unfold col
    simp only [hg]
    simp
end CC
theorem exists_col' : ∃ col : ℕ × ℕ × ℕ × ℕ × List Bool → List (List ℕ),
    ComputableInPolyTime col (encPair encNat (encPair encNat (encPair encNat (encPair encUnary encBits))))
      encRho ∧
    (∀ x, ∀ ρ ∈ col x, ρ.length = x.2.2.1 ∧ ∀ c ∈ ρ, c < 2 * x.2.1) ∧
    (∀ q K n fuel cs, col (q, K, n, fuel, cs) = col (q, K, n, fuel, cs.take fuel)) ∧
    ∀ q : ℕ, 1 ≤ q → ∃ e : ℕ, ∀ n K fuel : ℕ,
      (∀ cs, (col (q, K, n, fuel, cs)).length ≤ ((n + 2) * 2 ^ K) ^ e) ∧
      (1 ≤ K → ((n + 2) * 2 ^ K) ^ e ≤ fuel → ∀ R, fuel ≤ R → ∀ Ss : List (Finset ℕ), Ss.length ≤ n →
        (∀ S ∈ Ss, S.card ≤ K ∧ ∀ a ∈ S, a < n) →
        1 - 1 / (q : ℝ) ≤ avgC R (fun cs =>
          if ∀ S ∈ Ss, ∃ ρ ∈ col (q, K, n, fuel, cs), ∀ a ∈ S, ∀ b ∈ S, ρ.getD a 0 = ρ.getD b 0 → a = b
          then 1 else 0)) :=
  ⟨CC.col, CC.col_poly, CC.col_shape, CC.col_take, fun q hq => ⟨q + 4, fun n K fuel =>
    ⟨CC.col_length q K n fuel, fun hK hfuel R hR Ss hSs hS =>
      CC.col_prob q hq n K fuel hK hfuel R hR Ss hSs hS⟩⟩⟩
end CoordBoundaries.Throughput.M2
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_col : ∃ col : ℕ × ℕ × ℕ × ℕ × List Bool → List (List ℕ),
    ComputableInPolyTime col (encPair encNat (encPair encNat (encPair encNat (encPair encUnary encBits))))
      encRho ∧
    (∀ x, ∀ ρ ∈ col x, ρ.length = x.2.2.1 ∧ ∀ c ∈ ρ, c < 2 * x.2.1) ∧
    (∀ q K n fuel cs, col (q, K, n, fuel, cs) = col (q, K, n, fuel, cs.take fuel)) ∧
    ∀ q : ℕ, 1 ≤ q → ∃ e : ℕ, ∀ n K fuel : ℕ,
      (∀ cs, (col (q, K, n, fuel, cs)).length ≤ ((n + 2) * 2 ^ K) ^ e) ∧
      (1 ≤ K → ((n + 2) * 2 ^ K) ^ e ≤ fuel → ∀ R, fuel ≤ R → ∀ Ss : List (Finset ℕ), Ss.length ≤ n →
        (∀ S ∈ Ss, S.card ≤ K ∧ ∀ a ∈ S, a < n) →
        1 - 1 / (q : ℝ) ≤ avgC R (fun cs =>
          if ∀ S ∈ Ss, ∃ ρ ∈ col (q, K, n, fuel, cs), ∀ a ∈ S, ∀ b ∈ S, ρ.getD a 0 = ρ.getD b 0 → a = b
          then 1 else 0)) := by
  first
  | exact @CoordBoundaries.Throughput.M2.exists_col'
  | exact CoordBoundaries.Throughput.M2.exists_col'
  | (apply CoordBoundaries.Throughput.M2.exists_col' <;> assumption)
end CoordBoundaries.Throughput.M2
end


