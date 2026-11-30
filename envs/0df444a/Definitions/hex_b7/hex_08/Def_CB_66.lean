-- Prove2me | Definitions.hex_b7.hex_08.Def_CB_66
-- name    : CB_66
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:29:17.345415+00:00
-- url     : https://prove2.me/theorems/b7084389-72ea-56c1-b22d-9d054623f63e
-- title:
--   Coordinating Boundaries library, part 66
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R4.Math` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Theorems.hex_48.hex_c6.Thm_CoordBoundaries_Throughput_theorem_3_5
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical
namespace CoordBoundaries.Throughput.R4
open Alg Smp M1
variable {I : Instance} {P : Partition I.T} {K : ℕ}
theorem prodProb_nonneg (s : ConfigSol I P K) (ω : Tuple I P) : 0 ≤ s.prodProb ω :=
  Finset.prod_nonneg fun B _ => s.x_nonneg B _
theorem sum_prodProb (s : ConfigSol I P K) : ∑ ω ∈ outcomes P K, s.prodProb ω = 1 := by
  unfold ConfigSol.prodProb outcomes
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_eq_one fun B _ => s.x_sum B
theorem prodProb_zero (s : ConfigSol I P K) (ω : Tuple I P) (h : ω ∉ outcomes P K) :
    s.prodProb ω = 0 := by
  unfold outcomes at h
  rw [Fintype.mem_piFinset] at h
  push Not at h
  obtain ⟨B, hB⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ B) (s.x_supp B _ hB)
theorem coupling (s : ConfigSol I P K) (μ : Tuple I P → ℝ) (hμ : IsLaw P K μ) :
    s.IsCoupling μ (fun w => s.prodProb w.1 * μ w.2) := by
  refine ⟨fun w => mul_nonneg (prodProb_nonneg s _) (hμ.1 _), fun w hw => ?_, fun ω _ => ?_,
    fun ω' _ => ?_⟩
  · show s.prodProb w.1 * μ w.2 = 0
    rw [Finset.mem_product, not_and_or] at hw
    rcases hw with h | h
    · rw [prodProb_zero s _ h, zero_mul]
    · rw [hμ.2.1 _ h, mul_zero]
  · simp only; rw [← Finset.mul_sum, hμ.2.2, mul_one]
  · simp only; rw [← Finset.sum_mul, sum_prodProb, one_mul]
theorem yj_nonneg (s : ConfigSol I P K) (j : Fin I.n) : 0 ≤ s.yj j :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun C _ => s.x_nonneg k C
theorem F_eq (s : ConfigSol I P K) : s.F = s.L + s.G := by
  unfold ConfigSol.F ConfigSol.L ConfigSol.G Partition.IsGlobal
  convert (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => P.IsLocal j) s.yj).symm
  all_goals exact Iff.rfl
theorem F_le_n (s : ConfigSol I P K) : s.F ≤ I.n := by
  unfold ConfigSol.F
  calc ∑ j, s.yj j ≤ ∑ _j : Fin I.n, (1 : ℝ) := Finset.sum_le_sum fun j _ => s.job_le j
    _ = I.n := by simp
theorem eta_eq (q : ℕ) : eta q = 1 / (q : ℝ) := rfl
theorem cand_bound (hI : I.Valid) {q : ℕ} (hq : 100 ≤ q) (hK : 1 ≤ K) (O : Sched I)
    (hO : P.Certifies q 1 K O) (s : ConfigSol I P K) (π : Finset (Fin P.len) → Tuple I P → ℝ)
    (hFC : s.FullConsistent π) (hF : ((scheduled O).card : ℝ) ≤ s.F)
    (X : Finset (Fin I.n × Fin I.n)) (side : Fin I.n → Bool) (μ : Tuple I P → ℝ)
    (hX : s.IsMaximalCrossMatching X) (hside : s.SideRule side) (hlaw : IsLaw P K μ)
    (hmarg : s.HasMarginals μ) (hsep : Separates P μ (s.coordSet X ∅)) :
    (13 / 17 - 8 / (q : ℝ)) * (1 - 2 / (q : ℝ)) * (OPT I : ℝ) ≤
      ∑ w ∈ outcomes P K ×ˢ outcomes P K,
        s.prodProb w.1 * μ w.2 * (max (s.Ax w.1) (s.Akeep side (s.coordSet X ∅) w.2) : ℝ) := by
  have hD1 : s.DenseBlocks 1 q := le_trans hO.2.2.2.2.2.1 hF
  have hD2 : s.DenseSuper q := le_trans hO.2.2.2.2.2.2 hF
  have hG := ((theorem_3_5 hI hq hK le_rfl s hD1 hD2).1 π hFC X hX side hside).2.2.2 μ hlaw hmarg
    hsep _ (coupling s μ hlaw)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq100 : (100 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 0 ≤ s.L := Finset.sum_nonneg fun j _ => yj_nonneg s j
  have hFeq := F_eq s
  have hOPT := hO.2.2.1
  rw [eta_eq] at hG hOPT
  have h8 : 8 / (q : ℝ) ≤ 8 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq100
  have h2 : 2 / (q : ℝ) ≤ 2 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq100
  have e8 : 8 * (1 / (q : ℝ)) * s.F = 8 / q * s.F := by ring
  have e2 : (1 - 2 * (1 / (q : ℝ))) = 1 - 2 / q := by ring
  rw [e2] at hOPT
  have hb : (13 / 17 - 8 / (q : ℝ)) * s.F ≤ s.L + 13 / 17 * s.G - 8 * (1 / (q : ℝ)) * s.F := by
    rw [e8, hFeq]; nlinarith
  have hc : 0 ≤ 13 / 17 - 8 / (q : ℝ) := by linarith
  calc (13 / 17 - 8 / (q : ℝ)) * (1 - 2 / (q : ℝ)) * (OPT I : ℝ)
      = (13 / 17 - 8 / (q : ℝ)) * ((1 - 2 / (q : ℝ)) * (OPT I : ℝ)) := by ring
    _ ≤ (13 / 17 - 8 / (q : ℝ)) * s.F := mul_le_mul_of_nonneg_left (hOPT.trans hF) hc
    _ ≤ _ := hb.trans hG
theorem card_small_finsets (n K : ℕ) :
    (Finset.univ.filter fun C : Finset (Fin n) => C.card ≤ K).card ≤ (n + 1) ^ K := by
  let f : (Fin K → Option (Fin n)) → Finset (Fin n) :=
    fun g => Finset.univ.biUnion fun i => (g i).toFinset
  have hsub : (Finset.univ.filter fun C : Finset (Fin n) => C.card ≤ K) ⊆ Finset.univ.image f := by
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun i => C.toList[(i : ℕ)]?, ?_⟩
    ext a
    simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def]
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.mem_toList.mp (List.mem_of_getElem? hi)
    · intro ha
      obtain ⟨i, hi, hia⟩ := List.getElem_of_mem (Finset.mem_toList.mpr ha)
      have : i < K := by rw [Finset.length_toList] at hi; omega
      exact ⟨⟨i, this⟩, by simp [List.getElem?_eq_getElem hi, hia]⟩
  calc _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin K → Option (Fin n))).card := Finset.card_image_le
    _ = (n + 1) ^ K := by simp
theorem cfg_len_le (cfg : CfgL) (hc : CfgOK I P K cfg) :
    ∀ l ∈ cfg, l.length ≤ (I.n + 1) ^ K := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  have hk' : k < P.len := by rw [← hc.1]; exact hk
  obtain ⟨hnd, hiff, -⟩ := hc.2 ⟨k, hk'⟩
  have hget : cfg.getD k [] = cfg[k] := by simp [List.getD_eq_getElem?_getD, hk]
  rw [hget] at hnd hiff
  rw [← List.length_map (f := fun c => jobsF I.n c.1), ← List.toFinset_card_of_nodup hnd]
  refine le_trans (Finset.card_le_card ?_) (card_small_finsets I.n K)
  intro C hC
  rw [List.mem_toFinset, List.mem_map] at hC
  obtain ⟨c, hc1, rfl⟩ := hC
  have hconf := (hiff _).2 ⟨c, hc1, rfl⟩
  simp only [Partition.configs, Finset.mem_filter, Finset.mem_univ, true_and] at hconf ⊢
  exact hconf.1
theorem cfg_sum_le (cfg : CfgL) (hc : CfgOK I P K cfg) :
    (cfg.map List.length).sum ≤ P.len * (I.n + 1) ^ K := by
  have h := List.sum_le_card_nsmul (cfg.map List.length) ((I.n + 1) ^ K) (by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact cfg_len_le cfg hc l hl)
  simpa [hc.1] using h
theorem len_le_n (hI : I.Valid) (hm : 1 ≤ I.m) {q : ℕ} (hq : 1 ≤ q) (s : ConfigSol I P K)
    (hD : s.DenseBlocks 1 q) : P.len ≤ I.n := by
  have hF := F_le_n s
  unfold ConfigSol.DenseBlocks at hD
  rw [eta_eq] at hD
  have hm' : (1 : ℝ) ≤ I.m := by exact_mod_cast hm
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ P.len := by positivity
  have : (P.len : ℝ) ≤ I.n := by
    have e : (I.m : ℝ) * ((1 : ℕ) : ℝ) * P.len / (1 / (q : ℝ)) = I.m * P.len * q := by
      field_simp; push_cast; ring
    rw [e] at hD
    nlinarith [mul_le_mul_of_nonneg_right hm' h0, mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ I.m) h0) (by linarith : (0:ℝ) ≤ q - 1)]
  exact_mod_cast this
theorem sq_le_two_pow (b : ℕ) (hb : 7 ≤ b) : b ^ 2 ≤ 2 ^ (b - 1) := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have : 2 ^ (b + 1 - 1) = 2 * 2 ^ (b - 1) := by
      rw [show b + 1 - 1 = (b - 1) + 1 by omega, pow_succ]; ring
    rw [this]; nlinarith
theorem coins_le (n len fuel : ℕ) (hlen : len ≤ n) (hf : (n + 2) ^ 8 ≤ fuel) :
    2 * len * Nat.log 2 fuel ≤ fuel := by
  set b := Nat.log 2 fuel
  have hf0 : fuel ≠ 0 := by have : 0 < (n + 2) ^ 8 := by positivity
                            omega
  have h1 : 2 ^ b ≤ fuel := Nat.pow_log_le_self 2 hf0
  have h2 : fuel < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) fuel
  have hn2 : 2 ≤ n + 2 := by omega
  have h256 : 2 ^ 8 ≤ fuel := le_trans (Nat.pow_le_pow_left hn2 8) hf
  have hb8 : 8 ≤ b := by
    by_contra hcon
    have : 2 ^ (b + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn : 4 * (n + 2) ^ 2 ≤ fuel := by
    have : 4 * (n + 2) ^ 2 ≤ (n + 2) ^ 8 := by
      have h6 : 4 ≤ (n + 2) ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hn2 6)
      calc 4 * (n + 2) ^ 2 ≤ (n + 2) ^ 6 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ h6
        _ = (n + 2) ^ 8 := by ring
    omega
  have hpow : 2 ^ (b + 1) = 4 * 2 ^ (b - 1) := by
    rw [show b + 1 = (b - 1) + 2 by omega, pow_add]; ring
  have hn' : n ^ 2 ≤ 2 ^ (b - 1) := by nlinarith
  have hb' := sq_le_two_pow b (by omega)
  have hb2 : 2 ^ b = 2 * 2 ^ (b - 1) := by
    rw [show b = (b - 1) + 1 by omega, pow_succ]; simp; ring
  have : 2 * n * b ≤ n ^ 2 + b ^ 2 := by nlinarith [sq_nonneg ((n : ℤ) - b)]
  calc 2 * len * b ≤ 2 * n * b := by gcongr
    _ ≤ 2 ^ b := by omega
    _ ≤ fuel := h1
theorem err_le (n len S K q fuel : ℕ) (hlen : len ≤ n) (hS : S ≤ len * (n + 1) ^ K) (hq : 0 < q)
    (hf : 4 * q * (n + 2) ^ (K + 3) ≤ fuel) :
    (2 * len * (S + 1) * n : ℝ) / 2 ^ Nat.log 2 fuel ≤ 1 / (q : ℝ) := by
  set b := Nat.log 2 fuel
  have h2 : fuel < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) fuel
  have hA : 2 * len * (S + 1) * n ≤ 2 * (n + 2) ^ (K + 3) := by
    have h1 : S + 1 ≤ (n + 2) ^ (K + 1) := by
      have : n * (n + 1) ^ K + 1 ≤ (n + 2) ^ (K + 1) := by
        calc n * (n + 1) ^ K + 1 ≤ (n + 1) * (n + 1) ^ K + (n + 1) ^ K := by
              gcongr <;> [omega; exact Nat.one_le_pow _ _ (by omega)]
          _ = (n + 2) * (n + 1) ^ K := by ring
          _ ≤ (n + 2) * (n + 2) ^ K := by gcongr; omega
          _ = (n + 2) ^ (K + 1) := by ring
      calc S + 1 ≤ len * (n + 1) ^ K + 1 := by omega
        _ ≤ n * (n + 1) ^ K + 1 := by gcongr
        _ ≤ _ := this
    calc 2 * len * (S + 1) * n ≤ 2 * n * (n + 2) ^ (K + 1) * n := by gcongr
      _ ≤ 2 * (n + 2) * (n + 2) ^ (K + 1) * (n + 2) := by gcongr <;> omega
      _ = 2 * (n + 2) ^ (K + 3) := by ring
  have hkey : (2 * len * (S + 1) * n) * q ≤ 2 ^ b := by
    have : 2 * (n + 2) ^ (K + 3) * q * 2 < 2 ^ b * 2 := by
      rw [← pow_succ]; nlinarith
    nlinarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (by positivity) hqr]
  have : ((2 * len * (S + 1) * n * q : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hkey
  push_cast at this
  linarith
end CoordBoundaries.Throughput.R4
end


