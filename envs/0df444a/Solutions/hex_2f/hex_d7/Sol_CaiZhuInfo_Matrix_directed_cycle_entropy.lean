-- Prove2me | solution 1 for CaiZhuInfo.Matrix.directed_cycle_entropy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:56:37.907162+00:00
-- url     : https://prove2.me/submissions/66a65ec0-7fbf-4c5d-a4e3-f8c14a5d3bfb

import Mathlib
import Definitions.hex_75.hex_ed.Def_CaiZhuInfo_Matrix_LayerData

open Real
open CaiZhuInfo.Matrix

namespace CZ_CYC

lemma cd_val {n : ℕ} (s r : Fin n) :
    cycleDistance s r = if s.val ≤ r.val then r.val - s.val else r.val + n - s.val := by
  unfold cycleDistance
  have := r.isLt; have := s.isLt
  split_ifs with h
  · have e : r.val + n - s.val = (r.val - s.val) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

def cdF {n : ℕ} (s r : Fin n) : Fin n :=
  ⟨cycleDistance s r, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩

lemma cdF_inj_left {n : ℕ} (r : Fin n) : Function.Injective (fun s => cdF s r) := by
  intro s s' h
  have h' := congrArg Fin.val h
  simp only [cdF] at h'
  rw [cd_val, cd_val] at h'
  have := r.isLt; have := s.isLt; have := s'.isLt
  ext
  split_ifs at h' <;> omega

lemma cdF_inj_right {n : ℕ} (s : Fin n) : Function.Injective (fun r => cdF s r) := by
  intro r r' h
  have h' := congrArg Fin.val h
  simp only [cdF] at h'
  rw [cd_val, cd_val] at h'
  have := r.isLt; have := s.isLt; have := r'.isLt
  ext
  split_ifs at h' <;> omega

lemma negMulLog_le_gibbs {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) :
    negMulLog c ≤ c * (-log γ) + γ - c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp; linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hγ hc)
    rw [Real.log_div hγ.ne' hc.ne'] at h1
    have h2 : c * (log γ - log c) ≤ c * (γ / c - 1) := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * (γ / c - 1) = γ - c := by field_simp
    unfold negMulLog
    nlinarith

lemma gibbs {α : Type} [Fintype α] (c γ : α → ℝ) (hc : ∀ a, 0 ≤ c a)
    (hc1 : ∑ a, c a = 1) (hγ : ∀ a, 0 < γ a) (hγ1 : ∑ a, γ a ≤ 1) :
    ∑ a, negMulLog (c a) ≤ ∑ a, c a * (-log (γ a)) := by
  calc ∑ a, negMulLog (c a) ≤ ∑ a, (c a * (-log (γ a)) + γ a - c a) :=
        Finset.sum_le_sum fun a _ => negMulLog_le_gibbs (hc a) (hγ a)
    _ = ∑ a, c a * (-log (γ a)) + ∑ a, γ a - ∑ a, c a := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- Entropy of a mixture of permuted copies of a distribution is at least its entropy. -/
lemma mix_perm {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (σ : ι → α → α) (hσ : ∀ i, Function.Injective (σ i)) (c : α → ℝ)
    (hc : ∀ j, c j = ∑ i, ∑ a, w i * p a * (if σ i a = j then 1 else 0)) :
    ∑ a, negMulLog (p a) ≤ ∑ j, negMulLog (c j) := by
  let e : ι → α ≃ α := fun i => Equiv.ofBijective (σ i) (hσ i).bijective_of_finite
  have hq : ∀ i j, ∑ a, p a * (if σ i a = j then 1 else 0) = p ((e i).symm j) := by
    intro i j
    have : ∀ a, (σ i a = j) ↔ (a = (e i).symm j) := by
      intro a
      constructor
      · intro h; rw [← h]; exact ((e i).symm_apply_apply a).symm
      · intro h; rw [h]; exact (e i).apply_symm_apply j
    simp_rw [this, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']; simp
  have hcj : ∀ j, c j = ∑ i, w i • p ((e i).symm j) := by
    intro j
    rw [hc j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hq i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hjen : ∀ j, ∑ i, w i * negMulLog (p ((e i).symm j)) ≤ negMulLog (c j) := by
    intro j
    rw [hcj j]
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := w)
      (p := fun i => p ((e i).symm j)) (fun i _ => hw i) hw1 (fun i _ => Set.mem_Ici.2 (hp _))
    simpa [smul_eq_mul] using this
  calc ∑ a, negMulLog (p a) = ∑ i, w i * ∑ a, negMulLog (p a) := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ = ∑ i, w i * ∑ j, negMulLog (p ((e i).symm j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact (Equiv.sum_comp (e i).symm (fun a => negMulLog (p a))).symm
    _ = ∑ j, ∑ i, w i * negMulLog (p ((e i).symm j)) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, negMulLog (c j) := Finset.sum_le_sum fun j _ => hjen j


lemma sqrt2_facts : 0 < √2 / 2 ∧ √2 / 2 < 1 ∧ log (√2 / 2) = -(log 2 / 2) ∧
    (1 - √2 / 2) ^ 2 * (6 + 4 * √2) = 1 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < √2 := by positivity
  have hlt : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by positivity, by linarith, ?_, by nlinarith⟩
  rw [Real.log_div hpos.ne' (by norm_num), Real.log_sqrt (by norm_num)]
  ring

theorem core (n : ℕ) (hn : 0 < n) (p : Fin n → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) :
    ∑ s, negMulLog (p s) +
      log (∑ r, (2 : ℝ) ^ (-(∑ s, p s * (cycleDistance s r : ℝ)))) ≤
      log (6 + 4 * √2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set D : Fin n → ℝ := fun r => ∑ s, p s * (cycleDistance s r : ℝ) with hD
  set z : ℝ := ∑ r, (2 : ℝ) ^ (-(D r)) with hz
  have hzpos : 0 < z := Finset.sum_pos (fun r _ => by positivity) Finset.univ_nonempty
  set ν : Fin n → ℝ := fun r => (2 : ℝ) ^ (-(D r)) / z with hν
  have hν0 : ∀ r, 0 ≤ ν r := fun r => by positivity
  have hν1 : ∑ r, ν r = 1 := by
    simp only [hν]; rw [← Finset.sum_div, ← hz, div_self hzpos.ne']
  set c : Fin n → ℝ := fun j => ∑ s, ∑ r, p s * ν r * (if cdF s r = j then 1 else 0) with hc
  have H1 : ∑ s, negMulLog (p s) ≤ ∑ j, negMulLog (c j) := by
    refine mix_perm ν hν0 hν1 p hp (fun r s => cdF s r) (fun r => cdF_inj_left r) c ?_
    intro j
    simp only [hc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have H2 : ∑ r, negMulLog (ν r) ≤ ∑ j, negMulLog (c j) :=
    mix_perm p hp hp1 ν hν0 (fun s r => cdF s r) (fun s => cdF_inj_right s) c (fun j => rfl)
  set EC : ℝ := ∑ r, ν r * D r with hEC
  have Hν : ∑ r, negMulLog (ν r) = log 2 * EC + log z := by
    have : ∀ r, negMulLog (ν r) = log 2 * (ν r * D r) + log z * ν r := by
      intro r
      simp only [negMulLog, hν]
      rw [Real.log_div (by positivity) hzpos.ne', Real.log_rpow (by norm_num)]
      ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hν1, mul_one]
  have Hc1 : ∑ j, c j = 1 := by
    simp only [hc]
    rw [Finset.sum_comm]
    have : ∀ s, ∑ j : Fin n, ∑ r, p s * ν r * (if cdF s r = j then (1 : ℝ) else 0) = p s := by
      intro s
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.mul_sum, hν1, mul_one]
    simp_rw [this]; exact hp1
  have Hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ => by
    split_ifs <;> [exact mul_nonneg (mul_nonneg (hp s) (hν0 r)) zero_le_one; simp]
  have HEC : ∑ j, c j * (j.val : ℝ) = EC := by
    simp only [hc, hEC, hD]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ s, ∑ j : Fin n, ∑ r, p s * ν r * (if cdF s r = j then (1 : ℝ) else 0) * (j.val : ℝ) =
        ∑ r, p s * ν r * (cycleDistance s r : ℝ) := by
      intro s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rfl
    simp_rw [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  obtain ⟨ha0, ha1, hloga, hsq⟩ := sqrt2_facts
  set a : ℝ := √2 / 2
  set γ : Fin n → ℝ := fun j => (1 - a) * a ^ j.val with hγ
  have hγpos : ∀ j, 0 < γ j := fun j => mul_pos (by linarith) (pow_pos ha0 _)
  have hγ1 : ∑ j, γ j ≤ 1 := by
    simp only [hγ]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => a ^ i) n, mul_comm,
      geom_sum_mul_neg]
    have := pow_pos ha0 n; linarith
  have HG := gibbs c γ Hc0 Hc1 hγpos hγ1
  have hlogγ : ∀ j : Fin n, c j * (-log (γ j)) =
      c j * (-log (1 - a)) + (log 2 / 2) * (c j * (j.val : ℝ)) := by
    intro j
    simp only [hγ]
    rw [Real.log_mul (by linarith) (pow_pos ha0 _).ne', Real.log_pow, hloga]
    ring
  simp_rw [hlogγ] at HG
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Hc1, ← Finset.mul_sum, HEC] at HG
  have hlog6 : log (6 + 4 * √2) = -2 * log (1 - a) := by
    have h6 : (6 + 4 * √2) = ((1 - a) ^ 2)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsq)
    rw [h6, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hlog6]
  have : log z = ∑ r, negMulLog (ν r) - log 2 * EC := by rw [Hν]; ring
  rw [this]
  linarith


lemma mass_nonneg {α : Type} (P : PMF α) (a : α) : 0 ≤ mass P a := ENNReal.toReal_nonneg

lemma mass_sum {α : Type} [Fintype α] (P : PMF α) : ∑ a, mass P a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => P.apply_ne_top a)]
  have : ∑ a, P a = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional α)]; exact P.tsum_coe
  rw [this]; simp

lemma entropy_eq {α : Type} [Fintype α] (p : α → ℝ) :
    FuchsVdGraaf.entropy p = (∑ a, negMulLog (p a)) / log 2 := by
  unfold FuchsVdGraaf.entropy
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold negMulLog Real.logb
  ring

lemma two_rpow_div_log (x : ℝ) : (2 : ℝ) ^ (x / log 2) = exp x := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp

end CZ_CYC

open CZ_CYC in
theorem solution (n : ℕ) (hn : 0 < n) (P : PMF (Fin n)) :
    (2 : ℝ) ^ finiteEntropy P *
      (∑ r : Fin n, (2 : ℝ) ^ (-mean P (fun s => (cycleDistance s r : ℝ)))) ≤
      6 + 4 * Real.sqrt 2 := by
  have h := core n hn (mass P) (mass_nonneg P) (mass_sum P)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hz : 0 < ∑ r : Fin n, (2 : ℝ) ^ (-mean P (fun s => (cycleDistance s r : ℝ))) :=
    Finset.sum_pos (fun r _ => by positivity) Finset.univ_nonempty
  unfold finiteEntropy
  rw [entropy_eq, two_rpow_div_log]
  have h6 : (0 : ℝ) < 6 + 4 * √2 := by positivity
  rw [← Real.exp_log hz, ← Real.exp_add, ← Real.exp_log h6]
  exact Real.exp_le_exp.2 h
