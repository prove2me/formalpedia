-- Prove2me | Definitions.hex_bb.hex_f0.Def_CB_79
-- name    : CB_79
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:53:09.91346+00:00
-- url     : https://prove2.me/theorems/bbf0dca5-e19d-508f-a641-78727c201f78
-- title:
--   Coordinating Boundaries library, part 79
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Correct` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_78`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_db.hex_44.Def_CB_78

section
open Classical
namespace CoordBoundaries.Throughput.CC
open Alg Alg.Exact Smp
theorem postL_ge (L : LInst) (K r n N : ℕ) (hist : List ℕ) (ℓ : ℕ) (hℓ : ℓ < r) :
    (solveRep L K (colsOf hist n ℓ) N).length ≤ (postL L K r n N hist).length := by
  have hs : feasB L (solveRep L K (colsOf hist n ℓ) N) = true :=
    (fold_better_gen L schOf _ [] (feasB_nil' L)).1
  obtain ⟨hf, -, h3⟩ := fold_better_gen L (fun ℓ => solveRep L K (colsOf hist n ℓ) N) (List.range r) []
    (feasB_nil' L)
  have := h3 ℓ (List.mem_range.2 hℓ)
  rw [clean_eq L _ hs] at this
  unfold postL; rw [clean_eq L _ hf]; exact this
theorem cc_correct (q : ℕ) (hq : 1 ≤ q) : ∀ I : Instance, I.Valid → ∀ k fuel R : ℕ, OPT I ≤ k →
    (I.n + 2) ^ (8 + 3 * q) * (I.T + 2) * 16 ^ k ≤ fuel → fuel ≤ R →
    (1 - 1 / (q : ℝ)) * (OPT I : ℝ) ≤
      avgC R (fun cs => ((ccAlg (q, k, fuel, ofInst I, cs)).length : ℝ)) := by
  intro I hI k fuel R hk hf hR
  rcases Nat.eq_zero_or_pos (OPT I) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]
    exact avgC_nonneg R _ (fun _ => Nat.cast_nonneg _)
  obtain ⟨ch, hlen, hnd, hmem, hpw⟩ := opt_chain I hI hpos
  set L := ofInst I with hLdef
  set n := L.2.length with hndef
  have hnI : n = I.n := ofInst_len I
  obtain ⟨a0, ha0⟩ : ∃ a, a ∈ ch := List.exists_mem_of_length_pos (by omega)
  have hn : 1 ≤ n := by have := (hmem a0 ha0).1; omega
  have hm : 0 < L.1 := by have := (hmem a0 ha0).2.1; omega
  have hk1 : 1 ≤ k := by omega
  have hf' : (n + 2) ^ (8 + 3 * q) * 16 ^ k ≤ fuel := by
    rw [hnI]
    calc (I.n + 2) ^ (8 + 3 * q) * 16 ^ k ≤ (I.n + 2) ^ (8 + 3 * q) * (I.T + 2) * 16 ^ k := by
          apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ fuel := hf
  obtain ⟨h2k, hTf, hX⟩ := fuel_facts q n k _ fuel hq hn hk1 rfl hf'
  have hK : kk k fuel = k := by
    unfold kk
    apply min_eq_right
    by_contra hc
    push Not at hc
    have := Nat.size_le.1 hc.le
    omega
  have hr : reps q k fuel = 2 * q * 3 ^ k := by
    unfold reps; apply min_eq_right
    have : 2 * q * 3 ^ k ≤ 2 * q * 3 ^ k * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hTd : draws (2 * q * 3 ^ k) n fuel = 2 * q * 3 ^ k * n := by
    unfold draws; exact min_eq_right hTf
  set T := 2 * q * 3 ^ k * n with hTdef
  have hb : bits T fuel = fuel / (T + 1) := by unfold bits; exact min_eq_right (Nat.div_le_self _ _)
  have hNm : masks k fuel = 2 ^ k := by unfold masks; apply min_eq_right; omega
  set r := 2 * q * 3 ^ k with hrdef
  set b := fuel / (T + 1) with hbdef
  have hfun : (fun cs => ((ccAlg (q, k, fuel, L, cs)).length : ℝ)) =
      fun cs => ((postL L k r n (2 ^ k) (runSeq (wtC k) b T [] cs)).length : ℝ) := by
    funext cs; rw [ccAlg_eq, hK, hr, ← hndef, hTd, hb, hNm]
  rw [hfun]
  set h : List ℕ → ℝ := fun l => ((postL L k r n (2 ^ k) l).length : ℝ) with hhdef
  have hW : ∀ hist, 0 < (wtC k hist).sum ∧ (wtC k hist).length ≤ k := fun hist =>
    ⟨by rw [wtC_sum k hk1]; omega, by rw [wtC_len k hk1]⟩
  have hM : ∀ l, |h l| ≤ (n : ℝ) := by
    intro l
    show |((postL L k r n (2 ^ k) l).length : ℝ)| ≤ n
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast len_le_of_feasB L _ (feasB_postL L k r n (2 ^ k) l)
  have hTR : T * b ≤ R := by
    have h1 : (T + 1) * b ≤ fuel := Nat.mul_div_le fuel (T + 1)
    have h2 : T * b ≤ (T + 1) * b := Nat.mul_le_mul_right _ (Nat.le_succ T)
    exact le_trans h2 (le_trans h1 hR)
  have hclose := runSeq_close' (wtC k) h n k b T R [] hW hM hTR
  set A := ch.map (·.1) with hAdef
  have hAlen : A.length = OPT I := by rw [hAdef, List.length_map, hlen]
  have hAn : ∀ j ∈ A, j < n := by
    intro j hj; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj; exact (hmem a ha).1
  have hφ : ∀ l, (if Ev k r n A l then (A.length : ℝ) else 0) ≤ h l := by
    intro l
    split_ifs with hev
    · obtain ⟨ℓ, hℓ, hnd', hlt'⟩ := hev
      have hok : ChainOK L k (colsOf l n ℓ) ch := by
        refine ⟨hmem, hpw, ?_, ?_⟩
        · rw [hAdef, List.map_map] at hnd'; exact hnd'
        · intro a ha; exact hlt' a.1 (List.mem_map.2 ⟨a, ha, rfl⟩)
      have h1 := solveRep_ge L k (colsOf l n ℓ) hm ch hok (2 ^ k) le_rfl
      have h2 := postL_ge L k r n (2 ^ k) l ℓ hℓ
      rw [hAlen, ← hlen]
      simp only [hhdef]
      exact_mod_cast le_trans h1 h2
    · exact Nat.cast_nonneg _
  have hideal := le_trans (prob_good n k r hk1 A hnd hAn (by omega))
    (idealSeq_mono (wtC k) _ h hφ (r * n) [])
  rw [hAlen] at hideal
  have hpow := one_sub_pow_le q k hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hbig : 2 * q * T * k * n ≤ b := by
    rw [hbdef, Nat.le_div_iff_mul_le (by omega)]; exact hX
  have hb2 : ((2 * q * T * k * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ b := by
    have := Nat.lt_two_pow_self (n := b)
    exact_mod_cast (le_trans hbig this.le)
  have herr : (T : ℝ) * k * n / 2 ^ b ≤ 1 / (2 * q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at hb2
    nlinarith
  have hOPT1 : (1 : ℝ) ≤ OPT I := by exact_mod_cast hpos
  have hT_eq : T = r * n := rfl
  rw [← hT_eq] at hideal
  have habs := (abs_le.1 hclose).1
  have hO : (0 : ℝ) ≤ OPT I := Nat.cast_nonneg _
  have key : (OPT I : ℝ) * (1 - (1 - 1 / 3 ^ k) ^ r) ≥ (OPT I : ℝ) * (1 - 1 / (2 * q)) :=
    mul_le_mul_of_nonneg_left (by linarith) hO
  have hfin : (1 - 1 / (q : ℝ)) * (OPT I) ≤ (OPT I : ℝ) * (1 - 1 / (2 * q)) - 1 / (2 * q) := by
    have hq0 : (0 : ℝ) < q := by linarith
    have : (OPT I : ℝ) / (2 * q) + 1 / (2 * q) ≤ (OPT I : ℝ) / q := by
      rw [← add_div, div_le_div_iff₀ (by positivity) hq0]; nlinarith
    have e1 : (1 - 1 / (q : ℝ)) * (OPT I) = OPT I - OPT I / q := by ring
    have e2 : (OPT I : ℝ) * (1 - 1 / (2 * q)) - 1 / (2 * q) = OPT I - (OPT I / (2 * q) + 1 / (2 * q)) := by ring
    rw [e1, e2]; linarith
  linarith
end CoordBoundaries.Throughput.CC
end


