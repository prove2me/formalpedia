-- Prove2me | solution 1 for SubstitutePricing.Mixed.eq_32_34
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:05:18.320142+00:00
-- url     : https://prove2.me/submissions/2dc1f128-4822-45af-8fc4-1b1dbed3dc40

import Definitions.hex_5c.hex_17.Def_SubstitutePricing_Mixed_Model
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

private theorem mixed_margin_generic {I : Type*} [DecidableEq I]
    (S : Finset I) (a δ r : I → ℝ) (μ T C : ℝ) (hμ : 0 < μ) (hT : 0 < T)
    (hmax : IsMaxOn (fun v : I → ℝ =>
      ((∑ i ∈ S, Real.exp ((a i - v i) / μ) * (v i - δ i)) + C) /
        ((∑ i ∈ S, Real.exp ((a i - v i) / μ)) + T)) Set.univ r) :
    ∀ k ∈ S, r k = δ k +
      (μ * ((∑ i ∈ S, Real.exp ((a i - r i) / μ)) + T) + C) / T := by
  let w : (I → ℝ) → I → ℝ := fun v i => Real.exp ((a i - v i) / μ)
  let D : (I → ℝ) → ℝ := fun v => (∑ i ∈ S, w v i) + T
  let N : (I → ℝ) → ℝ := fun v => (∑ i ∈ S, w v i * (v i - δ i)) + C
  have hD : 0 < D r := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)) hT
  have hmargin : ∀ k ∈ S, r k - δ k = μ + N r / D r := by
    intro k hk
    let W : ℝ → ℝ := fun s => Real.exp ((a k - s) / μ)
    let Drest : ℝ := (∑ i ∈ S.erase k, w r i) + T
    let Nrest : ℝ := (∑ i ∈ S.erase k, w r i * (r i - δ i)) + C
    have hdexpr : ∀ s, D (Function.update r k s) = W s + Drest := by
      intro s
      dsimp [D, Drest]
      rw [← Finset.add_sum_erase S (fun i => w (Function.update r k s) i) hk]
      have he : (∑ i ∈ S.erase k, w (Function.update r k s) i) =
          ∑ i ∈ S.erase k, w r i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [w, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [he]
      simp only [w, Function.update_self, W]
      ring
    have hnexpr : ∀ s, N (Function.update r k s) = W s * (s - δ k) + Nrest := by
      intro s
      dsimp [N, Nrest]
      rw [← Finset.add_sum_erase S (fun i => w (Function.update r k s) i *
        (Function.update r k s i - δ i)) hk]
      have he : (∑ i ∈ S.erase k, w (Function.update r k s) i *
          (Function.update r k s i - δ i)) = ∑ i ∈ S.erase k, w r i * (r i - δ i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [w, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [he]
      simp only [w, Function.update_self, W]
      ring
    have hdcur : W (r k) + Drest = D r := by
      simpa only [Function.update_eq_self] using (hdexpr (r k)).symm
    have hncur : W (r k) * (r k - δ k) + Nrest = N r := by
      simpa only [Function.update_eq_self] using (hnexpr (r k)).symm
    have hw : HasDerivAt W (-(W (r k)) / μ) (r k) := by
      convert (((hasDerivAt_id (r k)).const_sub (a k)).div_const μ).exp using 1 <;>
        dsimp [W] <;> ring
    have hn := (hw.mul ((hasDerivAt_id (r k)).sub_const (δ k))).add_const Nrest
    have hd := hw.add_const Drest
    have hquot := hn.div hd (show W (r k) + Drest ≠ 0 by rw [hdcur]; exact ne_of_gt hD)
    have hloc : IsLocalMax (fun s => (W s * (s - δ k) + Nrest) / (W s + Drest)) (r k) := by
      apply Filter.Eventually.of_forall
      intro s
      have h := hmax (Set.mem_univ (Function.update r k s))
      change N (Function.update r k s) / D (Function.update r k s) ≤ N r / D r at h
      rw [hnexpr, hdexpr] at h
      simpa only [hncur, hdcur] using h
    have heq := hloc.hasDerivAt_eq_zero hquot
    simp only [Pi.mul_apply, id_eq, hdcur, hncur, mul_one] at heq
    have hmune : μ ≠ 0 := ne_of_gt hμ
    have hdne : D r ≠ 0 := ne_of_gt hD
    have hnumeq : W (r k) * (μ * D r - (r k - δ k) * D r + N r) = 0 := by
      field_simp [hmune, hdne] at heq
      nlinarith only [heq]
    have hcore : μ * D r - (r k - δ k) * D r + N r = 0 :=
      (mul_eq_zero.mp hnumeq).resolve_left (Real.exp_ne_zero _)
    calc
      r k - δ k = (μ * D r + N r) / D r :=
        (eq_div_iff hdne).2 (by nlinarith only [hcore])
      _ = μ + N r / D r := by rw [add_div, mul_div_cancel_right₀ μ hdne]
  let c : ℝ := μ + N r / D r
  have hnval : N r = c * (D r - T) + C := by
    dsimp [N, D]
    simp only [add_sub_cancel_right]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hmargin i hi]
    dsimp [c]
    ring
  have hcD : c * D r = μ * D r + N r := by
    dsimp [c]
    field_simp [ne_of_gt hD]
  have hcT : c * T = μ * D r + C := by nlinarith only [hnval, hcD]
  intro k hk
  have h := hmargin k hk
  change r k - δ k = c at h
  change r k = δ k + (μ * D r + C) / T
  rw [← hcT, mul_div_cancel_right₀ c (ne_of_gt hT)]
  linarith

open SubstitutePricing.Mixed

set_option maxHeartbeats 800000 in
theorem solution (M : Model) (hM : M.Assumptions) (x : Fin M.n → ℕ) (δ : Fin M.n → ℝ)
    (r : Fin M.n → ℝ) (hr : IsMaxOn (M.xiD x δ) Set.univ r) :
    ∀ k ∈ M.S1 x, r k = δ k +
      (M.μ / ((1 + M.Θ x) * M.P0 x (M.mix r)) +
        (∑ j ∈ M.S2 x, M.θ j * (M.rfix j - δ j)) / (1 + M.Θ x)) := by
  classical
  let E : ℝ := Real.exp (M.u0 / M.μ)
  let T : ℝ := 1 + M.Θ x
  let C : ℝ := ∑ j ∈ M.S2 x, M.θ j * (M.rfix j - δ j)
  let w : (Fin M.n → ℝ) → Fin M.n → ℝ :=
    fun v i => Real.exp (((M.a i - M.u0) - v i) / M.μ)
  let D : (Fin M.n → ℝ) → ℝ := fun v => (∑ i ∈ M.S1 x, w v i) + T
  have hE : E ≠ 0 := Real.exp_ne_zero _
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le))
  have hD : ∀ v, 0 < D v := fun v => add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)) hT
  have hpart : M.S1 x ∪ M.S2 x = M.S x := by
    ext i
    by_cases hi : i ∈ M.dyn <;> simp [Model.S1, Model.S2, hi]
  have hdisj : Disjoint (M.S1 x) (M.S2 x) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).2
  have hexpdyn : ∀ v i, i ∈ M.S1 x →
      Real.exp ((M.a i - M.mix v i) / M.μ) = E * w v i := by
    intro v i hi
    have hidyn := (Finset.mem_inter.mp hi).2
    simp only [Model.mix, if_pos hidyn]
    rw [show (M.a i - v i) / M.μ = M.u0 / M.μ +
      ((M.a i - M.u0) - v i) / M.μ by ring, Real.exp_add]
  have hexpfix : ∀ v j, j ∈ M.S2 x →
      Real.exp ((M.a j - M.mix v j) / M.μ) = E * M.θ j := by
    intro v j hj
    have hjdyn := (Finset.mem_sdiff.mp hj).2
    simp only [Model.mix, if_neg hjdyn]
    rw [show (M.a j - M.rfix j) / M.μ = M.u0 / M.μ +
      (M.a j - M.rfix j - M.u0) / M.μ by ring, Real.exp_add]
    rfl
  have hden : ∀ v, M.den x (M.mix v) = E * D v := by
    intro v
    unfold Model.den
    rw [← hpart, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl (hexpdyn v), Finset.sum_congr rfl (hexpfix v)]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    dsimp [E, D, T, Model.Θ]
    ring
  have hp0 : ∀ v, M.P0 x (M.mix v) = 1 / D v := by
    intro v
    unfold Model.P0
    rw [hden]
    change E / (E * D v) = 1 / D v
    field_simp [hE]
  have hpdyn : ∀ v i, i ∈ M.S1 x → M.P x (M.mix v) i = w v i / D v := by
    intro v i hi
    have his : i ∈ M.S x := (Finset.mem_inter.mp hi).1
    simp only [Model.P, if_pos his]
    rw [hexpdyn v i hi, hden]
    field_simp [hE]
  have hpfix : ∀ v j, j ∈ M.S2 x → M.P x (M.mix v) j = M.θ j / D v := by
    intro v j hj
    have hjs : j ∈ M.S x := (Finset.mem_sdiff.mp hj).1
    simp only [Model.P, if_pos hjs]
    rw [hexpfix v j hj, hden]
    field_simp [hE]
  have hxi : ∀ v, M.xiD x δ v =
      M.lam * ((∑ i ∈ M.S1 x, w v i * (v i - δ i)) + C) / D v := by
    intro v
    have hdyn : (∑ i ∈ M.S1 x, M.lam * M.P x (M.mix v) i * (v i - δ i)) =
        M.lam * (∑ i ∈ M.S1 x, w v i * (v i - δ i)) / D v := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hpdyn v i hi]
      ring
    have hfix : (∑ j ∈ M.S2 x, M.lam * M.P x (M.mix v) j * (M.rfix j - δ j)) =
        M.lam * C / D v := by
      dsimp [C]
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hpfix v j hj]
      ring
    unfold Model.xiD
    rw [hdyn, hfix]
    ring
  have hmax : IsMaxOn (fun v : Fin M.n → ℝ =>
      ((∑ i ∈ M.S1 x, Real.exp (((M.a i - M.u0) - v i) / M.μ) * (v i - δ i)) + C) /
        ((∑ i ∈ M.S1 x, Real.exp (((M.a i - M.u0) - v i) / M.μ)) + T)) Set.univ r := by
    intro v _
    have h := hr (Set.mem_univ v)
    change M.xiD x δ v ≤ M.xiD x δ r at h
    change ((∑ i ∈ M.S1 x, w v i * (v i - δ i)) + C) / D v ≤
      ((∑ i ∈ M.S1 x, w r i * (r i - δ i)) + C) / D r
    rw [hxi v, hxi r] at h
    apply (mul_le_mul_iff_of_pos_left hM.lam_pos).mp
    simpa only [mul_div_assoc] using h
  have hgeneric := mixed_margin_generic (M.S1 x) (fun i => M.a i - M.u0) δ r
    M.μ T C hM.mu_pos hT hmax
  intro k hk
  have hkval := hgeneric k hk
  change r k = δ k + (M.μ * D r + C) / T at hkval
  rw [hkval, hp0]
  change δ k + (M.μ * D r + C) / T = δ k + (M.μ / (T * (1 / D r)) + C / T)
  field_simp [ne_of_gt hT, ne_of_gt (hD r)]
  <;> ring
