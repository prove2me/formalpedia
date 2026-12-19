-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_diminishing_scale_lagrangian_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:53:27.676823+00:00
-- url     : https://prove2.me/submissions/0ca8966e-84d7-414e-9c01-6ae9447fe364

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_e1.hex_85.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_variable_scale_lagrangian_gap
import Theorems.hex_e6.hex_6c.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_variable_scale

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (c : ℝ) (hc : 0 < c) (hcC : c * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j * (obs k j - B j))))
    (M : ℝ) (hM : ∀ k, ∑ j, w j * (obs k j - B j) ^ 2 ≤ M)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
          Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar ≤
        (∑ j, (lam 0 j - ls j) ^ 2 / w j + c ^ 2 * M * (1 + Real.log n) +
          2 * (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) * S) / (2 * c * Real.sqrt n) := by
  intro n hn A xbar
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun k : ℕ => c / Real.sqrt ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hαk : ∀ k, α k = c / Real.sqrt ((k : ℝ) + 1) := fun k => by rw [hαdef]
  have hsq1 : ∀ k : ℕ, 1 ≤ Real.sqrt ((k : ℝ) + 1) := fun k => by
    rw [Real.one_le_sqrt]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hα : ∀ k, 0 < α k := fun k => by
    rw [hαk]; exact div_pos hc (lt_of_lt_of_le one_pos (hsq1 k))
  have hstep' : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j))) := by
    intro k j; rw [hαk]; exact hstep k j
  have hlh : ∀ j, lo j ≤ hi j := fun j => (h0 j).1.trans (h0 j).2
  have h0' : ∀ j, 0 ≤ lam 0 j := fun j => (hlo j).trans (h0 j).1
  have hS' : ∀ n, ∑ k ∈ Finset.range n, α k *
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S := by
    intro n; simp only [hαk]; exact hS n
  have hC0 : 0 ≤ ∑ j, w j * ∑ ip, g j ip ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hαle : ∀ k, α k ≤ c := fun k => by
    rw [hαk, div_le_iff₀ (lt_of_lt_of_le one_pos (hsq1 k))]
    nlinarith [hsq1 k]
  have hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ := fun k =>
    (mul_le_mul_of_nonneg_right (hαle k) hC0).trans hcC
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    have hbox : lo j ≤ lam k j := by
      cases k with
      | zero => exact (h0 j).1
      | succ k => rw [hstep k j]; exact le_min (hlh j) (le_max_left _ _)
    exact (hlo j).trans hbox
  have hAeq : A = ∑ k ∈ Finset.range n, α k := by simp only [A, hαk]
  have hxeq : xbar = fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) /
      ∑ k ∈ Finset.range n, α k := by
    funext ip; simp only [xbar, hαk, A]
  have hgap := (section_7_price_corridor_noisy_separate_steps_variable_scale_lagrangian_gap N τ Φ hΦ
    g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown α hα lam h0 obs hstep').2 n hn
  simp only [] at hgap
  rw [← hxeq, ← hAeq] at hgap
  -- lower bound on the accumulated step: A ≥ c √n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hAlow : c * Real.sqrt n ≤ A := by
    have hterm : ∀ k ∈ Finset.range n, c / Real.sqrt n ≤ α k := by
      intro k hk
      rw [hαk]
      have hk' : (k : ℝ) + 1 ≤ n := by
        have := Finset.mem_range.1 hk; exact_mod_cast this
      exact div_le_div_of_nonneg_left hc.le (lt_of_lt_of_le one_pos (hsq1 k))
        (Real.sqrt_le_sqrt hk')
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hAeq] at h
    have e : (n : ℝ) * (c / Real.sqrt n) = c * Real.sqrt n := by
      rw [mul_div_assoc', div_eq_iff hsn.ne']
      rw [mul_assoc, Real.mul_self_sqrt hnpos.le]; ring
    linarith
  -- upper bound on the accumulated squared steps: ∑ α_k² ≤ c² (1 + log n)
  have hharm : ∑ k ∈ Finset.range n, α k ^ 2 ≤ c ^ 2 * (1 + Real.log n) := by
    have e : ∑ k ∈ Finset.range n, α k ^ 2 = c ^ 2 * (harmonic n : ℝ) := by
      rw [harmonic]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hαk, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (sq_nonneg c)
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (hM 0)
  have hSq : ∑ k ∈ Finset.range n, α k ^ 2 * ∑ j, w j * (obs k j - B j) ^ 2 ≤
      c ^ 2 * M * (1 + Real.log n) := by
    calc ∑ k ∈ Finset.range n, α k ^ 2 * ∑ j, w j * (obs k j - B j) ^ 2
        ≤ ∑ k ∈ Finset.range n, α k ^ 2 * M :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM k) (sq_nonneg _)
      _ = (∑ k ∈ Finset.range n, α k ^ 2) * M := by rw [Finset.sum_mul]
      _ ≤ c ^ 2 * (1 + Real.log n) * M := mul_le_mul_of_nonneg_right hharm hM0
      _ = c ^ 2 * M * (1 + Real.log n) := by ring
  have hlog : 0 ≤ 1 + Real.log n := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn); linarith
  -- the noise correlation term
  have hS0 : 0 ≤ S := by simpa using hS' 0
  set r := Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hdist : ∀ m, Real.sqrt (∑ j, (lam m j - ls j) ^ 2 / w j) ≤ r + S := fun m =>
    ((section_7_price_corridor_noisy_separate_steps_variable_scale N τ μ hμ hsm g B w hw
      α hα hαC xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam h0' obs hstep') m).trans (by linarith [hS' m])
  -- weighted Cauchy–Schwarz
  have hwcs : ∀ (a b : J → ℝ), ∑ j, a j * b j ≤
      Real.sqrt (∑ j, a j ^ 2 / w j) * Real.sqrt (∑ j, w j * b j ^ 2) := by
    intro a b
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => a j / Real.sqrt (w j))
      (fun j => Real.sqrt (w j) * b j)
    have e1 : ∑ j, a j / Real.sqrt (w j) * (Real.sqrt (w j) * b j) = ∑ j, a j * b j :=
      Finset.sum_congr rfl fun j _ => by
        have := (Real.sqrt_pos.2 (hw j)).ne'
        field_simp
    have e2 : ∑ j, (a j / Real.sqrt (w j)) ^ 2 = ∑ j, a j ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [div_pow, Real.sq_sqrt (hw j).le]
    have e3 : ∑ j, (Real.sqrt (w j) * b j) ^ 2 = ∑ j, w j * b j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hw j).le]
    rw [e1, e2, e3] at h
    exact h
  have hT : ∑ k ∈ Finset.range n, α k * ∑ j, (lam k j - ls j) *
      (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ≤ (r + S) * S := by
    calc ∑ k ∈ Finset.range n, α k * ∑ j, (lam k j - ls j) *
          (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        ≤ ∑ k ∈ Finset.range n, (r + S) * (α k *
            Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hcs' := hwcs (fun j => lam k j - ls j)
            (fun j => obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k)))
          have hν : 0 ≤ Real.sqrt (∑ j, w j * (obs k j -
              Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := Real.sqrt_nonneg _
          have h2 := mul_le_mul_of_nonneg_right (hdist k) hν
          have h3 := mul_le_mul_of_nonneg_left (hcs'.trans h2) (hα k).le
          linarith
      _ = (r + S) * ∑ k ∈ Finset.range n, α k *
            Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ (r + S) * S := mul_le_mul_of_nonneg_left (hS' n) (by linarith)
  have hR0 : 0 ≤ ∑ j, (lam 0 j - ls j) ^ 2 / w j + c ^ 2 * M * (1 + Real.log n) + 2 * (r + S) * S := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => div_nonneg (sq_nonneg (lam 0 j - ls j)) (hw j).le
    have : 0 ≤ c ^ 2 * M * (1 + Real.log n) := mul_nonneg (mul_nonneg (sq_nonneg c) hM0) hlog
    have : 0 ≤ 2 * (r + S) * S := by positivity
    linarith
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
      Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar := ⟨_, rfl⟩
  rw [← hLg] at hgap ⊢
  have h1 : A * Lg ≤ (∑ j, (lam 0 j - ls j) ^ 2 / w j + c ^ 2 * M * (1 + Real.log n) +
      2 * (r + S) * S) / 2 := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt Lg 0 with hneg | hpos
  · have := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity : (0 : ℝ) ≤ 2 * c * Real.sqrt n)
    linarith
  · have h2 := mul_le_mul_of_nonneg_left hAlow hpos.le
    have e : Lg * (2 * c * Real.sqrt n) = 2 * (Lg * (c * Real.sqrt n)) := by ring
    have e2 : Lg * A = A * Lg := by ring
    linarith
