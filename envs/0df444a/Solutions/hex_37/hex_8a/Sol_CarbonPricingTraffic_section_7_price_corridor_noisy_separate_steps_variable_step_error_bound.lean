-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_variable_step_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:32:20.02865+00:00
-- url     : https://prove2.me/submissions/739fbb25-95fe-4660-ab53-715112926e1f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_9f.hex_8a.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_linear_rate

namespace MNoisyVarStepC

theorem sqrt_sum_add_le {J : Type} [Fintype J] (f h : J → ℝ) :
    Real.sqrt (∑ j, (f j + h j) ^ 2) ≤ Real.sqrt (∑ j, f j ^ 2) + Real.sqrt (∑ j, h j ^ 2) := by
  have hF : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ j, f j * h j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, h j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfh : ∑ j, f j * h j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, h j ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j, (f j + h j) ^ 2 = ∑ j, f j ^ 2 + 2 * ∑ j, f j * h j + ∑ j, h j ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hH
  nlinarith

end MNoisyVarStepC

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηκ : ∀ k, η k * κ ≤ 1)
    (hηC : ∀ k, η k * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + η k * w j * (obs k j - B j)))) :
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2 / w j) ≤
        Real.sqrt (1 - η k * κ) * Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) + η k * Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ∧
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      (∏ k ∈ Finset.range n, Real.sqrt (1 - η k * κ)) * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        ∑ i ∈ Finset.range n, (∏ k ∈ Finset.Ico (i + 1) n, Real.sqrt (1 - η k * κ)) * (η i * Real.sqrt (∑ j, w j * (obs i j - Inst.totalExt (Inst.constExt g) j (xs (lam i))) ^ 2)) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_max (lo j) a (lo j) b
    rw [sub_self, abs_zero] at h1
    replace h1 : |max (lo j) a - max (lo j) b| ≤ |a - b| := h1.trans (max_le (abs_nonneg _) le_rfl)
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  set q : ℕ → ℝ := fun k => Real.sqrt (1 - η k * κ) with hq
  have hq0 : ∀ k, 0 ≤ q k := fun k => Real.sqrt_nonneg _
  set s : ℕ → ℝ := fun k => Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) with hs
  set e : ℕ → ℝ := fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) with he
  set nx : ℕ → J → ℝ := fun k j =>
    min (hi j) (max (lo j) (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    with hnx
  have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
    rw [div_pow, Real.sq_sqrt (hw j).le]
  have one : ∀ k, s (k + 1) ≤ q k * s k + η k * e k := by
    intro k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => min (hi j) (max (lo j)
        (l' j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs l') - B j)))) n
    have h := section_7_price_corridor_separate_steps_linear_rate N τ μ hμ hsm g B w
      hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ (η k) (hη k) (hηκ k) (hηC k) lam'
      (fun j => hnn k j) (fun n j => rfl) 1
    have hl1 : lam' 1 = nx k := rfl
    have hl0 : lam' 0 = lam k := rfl
    rw [hl1, hl0, pow_one] at h
    have hA : Real.sqrt (∑ j, ((nx k j - ls j) / Real.sqrt (w j)) ^ 2) ≤ q k * s k := by
      simp only [← hws]
      rw [hq, hs, ← Real.sqrt_mul (by linarith [hηκ k])]
      exact Real.sqrt_le_sqrt h
    have hsplit : ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j =
        ∑ j, ((nx k j - ls j) / Real.sqrt (w j) + (lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
    have hterm : ∀ j, (lam (k + 1) j - nx k j) ^ 2 / w j ≤
        η k ^ 2 * (w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by
      intro j
      have h1 := hclamp j (lam k j + η k * w j * (obs k j - B j))
        (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))
      rw [← hstep k j] at h1
      have h2 : (lam (k + 1) j - nx k j) ^ 2 ≤
          (η k * w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k)))) ^ 2 := by
        rw [← sq_abs, ← sq_abs (η k * w j * _)]
        refine pow_le_pow_left₀ (abs_nonneg _) (h1.trans (le_of_eq ?_)) 2
        congr 1
        ring
      rw [div_le_iff₀ (hw j)]
      calc (lam (k + 1) j - nx k j) ^ 2
          ≤ (η k * w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k)))) ^ 2 := h2
        _ = η k ^ 2 * (w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) * w j := by
          ring
    have hB2 : Real.sqrt (∑ j, ((lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2) ≤ η k * e k := by
      simp only [← hws]
      calc Real.sqrt (∑ j, (lam (k + 1) j - nx k j) ^ 2 / w j)
          ≤ Real.sqrt (η k ^ 2 *
              ∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by
            rw [Finset.mul_sum]
            exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
        _ = η k * e k := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hη k).le]
    have := MNoisyVarStepC.sqrt_sum_add_le (fun j => (nx k j - ls j) / Real.sqrt (w j))
      (fun j => (lam (k + 1) j - nx k j) / Real.sqrt (w j))
    change s (k + 1) ≤ _
    simp only [hs]
    rw [hsplit]
    linarith
  refine ⟨one, fun n => ?_⟩
  change s n ≤ (∏ k ∈ Finset.range n, q k) * s 0 +
    ∑ i ∈ Finset.range n, (∏ k ∈ Finset.Ico (i + 1) n, q k) * (η i * e i)
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := one n
    have h2 : q n * s n ≤ q n * ((∏ k ∈ Finset.range n, q k) * s 0 +
        ∑ i ∈ Finset.range n, (∏ k ∈ Finset.Ico (i + 1) n, q k) * (η i * e i)) :=
      mul_le_mul_of_nonneg_left ih (hq0 n)
    have hsum : ∑ i ∈ Finset.range (n + 1), (∏ k ∈ Finset.Ico (i + 1) (n + 1), q k) * (η i * e i) =
        q n * ∑ i ∈ Finset.range n, (∏ k ∈ Finset.Ico (i + 1) n, q k) * (η i * e i) + η n * e n := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [Finset.prod_Ico_succ_top (by omega)]
        ring
      · simp
    rw [hsum, Finset.prod_range_succ]
    have e2 : q n * ((∏ k ∈ Finset.range n, q k) * s 0 +
        ∑ i ∈ Finset.range n, (∏ k ∈ Finset.Ico (i + 1) n, q k) * (η i * e i)) + η n * e n =
        (∏ k ∈ Finset.range n, q k) * q n * s 0 +
          (q n * ∑ i ∈ Finset.range n, (∏ k ∈ Finset.Ico (i + 1) n, q k) * (η i * e i) + η n * e n) := by
      ring
    linarith
