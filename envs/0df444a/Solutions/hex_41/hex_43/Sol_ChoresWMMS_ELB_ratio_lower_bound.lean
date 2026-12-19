-- Prove2me | solution 1 for ChoresWMMS.ELB.ratio_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:55:29.83825+00:00
-- url     : https://prove2.me/submissions/ae6bb284-ffc3-478e-906e-f7a0e0f81e97

import Theorems.hex_6e.hex_7a.Thm_ChoresWMMS_ELB_wmms_bounds

open Finset ChoresWMMS ChoresWMMS.ELB

namespace EGL

theorem sum_nodes (K : ℕ) (F : ℕ → ℝ) :
    ∑ y : Node K, F (y.1 : ℕ) = ∑ b ∈ range K, (2 : ℝ) ^ b * F b := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun a => ((2 ^ a : ℕ) : ℝ) * F a) K]
  push_cast; rfl

theorem wmms_nonneg (t K : ℕ) (ht : 1 ≤ t) [NeZero K] (x : Node K) : 0 ≤ WMMS (inst t K) x := by
  have hg : 0 < g t := by
    unfold g; have : (0 : ℝ) < t := by exact_mod_cast ht
    have := one_div_pos.mpr this; linarith
  have hw : ∀ y : Node K, 0 < (inst t K).w y := by
    intro y; show 0 < weight t y; unfold weight; split_ifs
    · exact_mod_cast ht
    · exact div_pos (pow_pos hg _) (by positivity)
  unfold WMMS
  apply mul_nonneg (hw x).le
  apply Finset.le_inf'; intro A _
  unfold unfairness
  obtain ⟨y⟩ := (inferInstance : Nonempty (Node K))
  refine le_trans ?_ (Finset.le_sup' _ (mem_univ y))
  apply div_nonneg _ (hw y).le
  apply Finset.sum_nonneg; intro h _; show 0 ≤ cost x h; unfold cost; positivity

end EGL

open EGL in
theorem solution (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (β : ℝ) (A : Node K → Node K)
    (hA : IsApproxWMMS (inst t K) β A) :
    q t * K / (K + t - 1) ≤ β := by
  classical
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hq : 0 < q t := by
    unfold q g; apply pow_pos; have := one_div_pos.mpr htpos; linarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have ht4 : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have hden : (0 : ℝ) < K + t - 1 := by linarith
  have hcostpos : ∀ x h : Node K, 0 < cost x h := by intro x h; unfold cost; positivity
  have hbund : ∀ h : Node K, cost (A h) h ≤ (inst t K).cost (A h) (bundle A (A h)) := by
    intro h; unfold Instance.cost
    exact Finset.single_le_sum (f := fun k => cost (A h) k) (fun k _ => (hcostpos _ k).le)
      (by simp [bundle])
  -- β ≥ 0
  have hβ0 : 0 ≤ β := by
    by_contra hneg; push Not at hneg
    obtain ⟨h0⟩ := (inferInstance : Nonempty (Node K))
    have h1 := hA (A h0)
    have h2 := hbund h0
    have h3 := wmms_nonneg t K (by omega) (A h0)
    have h4 := hcostpos (A h0) h0
    nlinarith
  by_cases hβq : q t ≤ β
  · calc q t * K / (K + t - 1) ≤ q t := by
          rw [div_le_iff₀ hden]; nlinarith
      _ ≤ β := hβq
  push Not at hβq
  -- every recipient pays the price 1/2^b
  have hprice : ∀ h : Node K, cost (A h) h = 1 / 2 ^ (h.1 : ℕ) := by
    intro h
    unfold cost
    by_cases hle : ((A h).1 : ℕ) ≤ (h.1 : ℕ)
    · rw [max_eq_right hle]
    · exfalso
      push Not at hle
      have hb := wmms_bounds t ht K (A h)
      have ha0 : ((A h).1 : ℕ) ≠ 0 := by omega
      rw [if_neg ha0] at hb
      have h1 := hA (A h)
      have h2 := hbund h
      have hc : cost (A h) h = 1 / 2 ^ ((A h).1 : ℕ) := by
        unfold cost; rw [max_eq_left hle.le]
      have h2a : (0 : ℝ) < 2 ^ ((A h).1 : ℕ) := by positivity
      have : β * WMMS (inst t K) (A h) ≤ β * (1 / (q t * 2 ^ ((A h).1 : ℕ))) :=
        mul_le_mul_of_nonneg_left hb hβ0
      have hlt : β * (1 / (q t * 2 ^ ((A h).1 : ℕ))) < 1 / 2 ^ ((A h).1 : ℕ) := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) h2a]
        nlinarith
      linarith
  -- total recipient cost = K
  have htot : ∑ x : Node K, (inst t K).cost x (bundle A x) = K := by
    have : ∑ x : Node K, (inst t K).cost x (bundle A x) = ∑ h : Node K, cost (A h) h := by
      unfold Instance.cost bundle
      rw [← Finset.sum_fiberwise univ A (fun h => cost (A h) h)]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro h hh
      simp only [Finset.mem_filter] at hh; rw [hh.2]; rfl
    rw [this]
    simp_rw [hprice]
    rw [sum_nodes K (fun b => 1 / 2 ^ b)]
    simp
  -- sum of WMMS bounds
  have hsumW : ∑ x : Node K, WMMS (inst t K) x ≤ (t + (K - 1)) / q t := by
    calc ∑ x : Node K, WMMS (inst t K) x
        ≤ ∑ x : Node K, (fun b : ℕ => if b = 0 then (t : ℝ) / q t else 1 / (q t * 2 ^ b)) (x.1 : ℕ) :=
          Finset.sum_le_sum (fun x _ => wmms_bounds t ht K x)
      _ = ∑ b ∈ range K, (2 : ℝ) ^ b * (if b = 0 then (t : ℝ) / q t else 1 / (q t * 2 ^ b)) :=
          sum_nodes K (fun b : ℕ => if b = 0 then (t : ℝ) / q t else 1 / (q t * 2 ^ b))
      _ = (t + (K - 1)) / q t := by
          obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by have := NeZero.ne K; omega⟩
          subst hK'
          rw [Finset.sum_range_succ']
          simp only [if_pos, pow_zero, one_mul]
          have : ∀ b ∈ range K', (2 : ℝ) ^ (b + 1) * (if b + 1 = 0 then (t : ℝ) / q t
              else 1 / (q t * 2 ^ (b + 1))) = 1 / q t := by
            intro b _; rw [if_neg (by omega)]; field_simp
          rw [Finset.sum_congr rfl this]
          simp; field_simp; ring
  have hle : (K : ℝ) ≤ β * ((t + (K - 1)) / q t) := by
    calc (K : ℝ) = ∑ x : Node K, (inst t K).cost x (bundle A x) := htot.symm
      _ ≤ ∑ x : Node K, β * WMMS (inst t K) x :=
          Finset.sum_le_sum (fun x _ => hA x)
      _ = β * ∑ x : Node K, WMMS (inst t K) x := by rw [Finset.mul_sum]
      _ ≤ β * ((t + (K - 1)) / q t) := mul_le_mul_of_nonneg_left hsumW hβ0
  rw [div_le_iff₀ hden]
  rw [mul_div_assoc', le_div_iff₀ hq] at hle
  nlinarith
