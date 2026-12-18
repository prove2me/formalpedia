-- Prove2me | solution 1 for MatDiffQ.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:38:23.0868+00:00
-- url     : https://prove2.me/submissions/b401f7be-9149-49c1-a04f-5fc3db2d4490

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix
open scoped Matrix.Norms.L2Operator
open MatDiffQ
open Set

section l24

variable {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)

private lemma expT_diag (s : ℝ) (d : ι → ℂ) :
    expT s (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp ((s : ℂ) * d i)) := by
  unfold expT mexp
  have h : (s : ℂ) • Matrix.diagonal d = Matrix.diagonal (fun i => (s : ℂ) * d i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  rw [Complex.exp_eq_exp_ℂ]

private lemma expT_A (s θ : ℝ) : expT s (Atheta i₀ θ) =
    Matrix.diagonal (fun i => if i = i₀ then ((Real.exp (-(s * Real.sin θ)) : ℝ) : ℂ)
      else ((Real.exp (-s) : ℝ) : ℂ)) := by
  unfold Atheta
  rw [expT_diag]
  congr 1
  funext i
  split_ifs <;> push_cast <;> ring_nf

private lemma norm_expT_A (s θ : ℝ) (hs : 0 ≤ s) (hθ : Real.sin θ ≤ 1) :
    specNorm (expT s (Atheta i₀ θ)) = Real.exp (-(s * Real.sin θ)) := by
  rw [show specNorm (expT s (Atheta i₀ θ)) = ‖expT s (Atheta i₀ θ)‖ from rfl, expT_A,
    Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply pi_norm_le_iff_of_nonneg (Real.exp_pos _).le |>.2
    intro i
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      nlinarith
  · have := norm_le_pi_norm (fun i => if i = i₀ then ((Real.exp (-(s * Real.sin θ)) : ℝ) : ℂ)
      else ((Real.exp (-s) : ℝ) : ℂ)) i₀
    simp only [if_true] at this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    exact this

private lemma int_exp (c t : ℝ) (hc : c ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(s * c)) = (1 - Real.exp (-(t * c))) / c := by
  have h1 : (fun s => Real.exp (-(s * c))) = fun s => Real.exp ((-c) * s) := by
    funext s; ring_nf
  rw [h1, intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (neg_ne_zero.2 hc),
    integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring_nf

private lemma L_eq (θ t : ℝ) (ht : 0 < t) (hθ : Real.sin θ ≤ 1) :
    ∫ s in (0 : ℝ)..t, specNorm (expT s (Atheta i₀ θ)) =
      ∫ s in (0 : ℝ)..t, Real.exp (-(s * Real.sin θ)) := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.le] at hs
  exact norm_expT_A i₀ s θ hs.1 hθ

private lemma entry_eq (θ t : ℝ) :
    braket (Pi.single i₀ 1) (solX (Atheta i₀ θ) 0 1 0 t) (Pi.single i₀ 1) =
      ((∫ s in (0 : ℝ)..t, Real.exp (-(s * Real.sin θ)) : ℝ) : ℂ) := by
  have hct : (Atheta i₀ θ)ᴴ = Atheta i₀ θ := by
    unfold Atheta
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply]
    split_ifs
    · rw [star_neg, Complex.star_def, Complex.conj_ofReal]
    · rw [star_neg, star_one]
  have h0 : ∀ u : ℝ, expT u (0 : Matrix ι ι ℂ) = 1 := by
    intro u; simp [expT, mexp]
  have hX : solX (Atheta i₀ θ) 0 1 0 t = matInt (fun s => expT (t - s) (Atheta i₀ θ)) 0 t := by
    unfold solX
    simp only [hct, h0, Matrix.mul_one, Matrix.mul_zero, add_zero]
  rw [hX]
  have hb : ∀ M : Matrix ι ι ℂ, braket (Pi.single i₀ 1) M (Pi.single i₀ 1) = M i₀ i₀ := by
    intro M
    simp [braket, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hb]
  unfold matInt
  simp only [expT_A, Matrix.diagonal_apply_eq, if_true]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  have := intervalIntegral.integral_comp_sub_left (fun x => Real.exp (-(x * Real.sin θ))) t
    (a := 0) (b := t)
  simp only [sub_self, sub_zero] at this
  exact this

private lemma conc (c x : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * (1 - Real.exp (-x)) ≤ 1 - Real.exp (-(c * x)) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-x)) (sub_nonneg.2 hc1) hc0
    (by ring : (1 - c) + c = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have e : -(c * x) = c * -x := by ring
  rw [e]
  linarith

private lemma gpos (k u : ℝ) (hk1 : 112 / 100 < k) (hk2 : k ≤ 2) (hu : 0 < u) :
    0 < (1 - Real.exp (-u)) - (1 - Real.exp (-(k * u))) / k - 6 / 100 * (1 - Real.exp (-u)) ^ 2 := by
  set g : ℝ → ℝ := fun u => (1 - Real.exp (-u)) - (1 - Real.exp (-(k * u))) / k -
    6 / 100 * (1 - Real.exp (-u)) ^ 2 with hg
  have hk0 : 0 < k := by linarith
  have hd : ∀ x, HasDerivAt g (Real.exp (-x) - Real.exp (-(k * x)) -
      12 / 100 * (1 - Real.exp (-x)) * Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := by
      have := (hasDerivAt_neg x).exp
      simpa using this
    have h2 : HasDerivAt (fun x => Real.exp (-(k * x))) (-k * Real.exp (-(k * x))) x := by
      have e : (fun x => Real.exp (-(k * x))) = (fun x => Real.exp ((-k) * x)) := by
        funext y; ring_nf
      rw [e]
      have := ((hasDerivAt_id x).const_mul (-k)).exp
      simp only [id, mul_one] at this
      convert this using 1
      ring_nf
    have := ((h1.const_sub 1).sub ((h2.const_sub 1).div_const k)).sub
      (((h1.const_sub 1).pow 2).const_mul (6 / 100))
    have hk0' : k ≠ 0 := hk0.ne'
    refine this.congr_deriv ?_
    push_cast
    field_simp
    ring
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hx
      rw [(hd x).deriv]
      have hc := conc (k - 1) x (by linarith) (by linarith)
      have he : Real.exp (-(k * x)) = Real.exp (-x) * Real.exp (-((k - 1) * x)) := by
        rw [← Real.exp_add]; ring_nf
      have hex : Real.exp (-x) < 1 := by
        rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
        exact Real.exp_lt_exp.2 (by linarith)
      have hpos : 0 < Real.exp (-x) := Real.exp_pos _
      have h3 : 0 < (k - 1 - 12 / 100) * (1 - Real.exp (-x)) := mul_pos (by linarith) (by linarith)
      rw [he]
      have key : Real.exp (-x) - Real.exp (-x) * Real.exp (-((k - 1) * x)) -
          12 / 100 * (1 - Real.exp (-x)) * Real.exp (-x) =
          Real.exp (-x) * ((1 - Real.exp (-((k - 1) * x))) - 12 / 100 * (1 - Real.exp (-x))) := by
        ring
      rw [key]
      apply mul_pos hpos
      nlinarith
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu.le) hu
  simp only [hg, neg_zero, mul_zero, Real.exp_zero, sub_self, zero_div, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at this
  exact this

private lemma sin_ge (δ θ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ Real.pi / 16) (hθ1 : 2 * δ < θ)
    (hθ2 : θ ≤ Real.pi - 2 * δ) : Real.sin (2 * δ) ≤ Real.sin θ := by
  have hpi := Real.pi_pos
  rcases le_or_gt θ (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hθ1.le
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma gap (δ θ t : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ Real.pi / 16) (ht : 0 < t)
    (hθ1 : 2 * δ < θ) (hθ2 : θ ≤ Real.pi - 2 * δ) :
    2 * (3 * (∫ s in (0 : ℝ)..t, Real.exp (-(s * Real.sin δ))) ^ 2 * Real.sin δ / 100) <
      (∫ s in (0 : ℝ)..t, Real.exp (-(s * Real.sin δ))) -
        ∫ s in (0 : ℝ)..t, Real.exp (-(s * Real.sin θ)) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  set a := Real.sin δ with ha
  have ha0 : 0 < a := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set k := 2 * Real.cos δ with hk
  have hcos : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have hk1 : 112 / 100 < k := by nlinarith
  have hk2 : k ≤ 2 := by have := Real.cos_le_one δ; linarith
  have hk0 : 0 < k := by linarith
  have hsθ : k * a ≤ Real.sin θ := by
    have := sin_ge δ θ hδ hδ' hθ1 hθ2
    rw [Real.sin_two_mul] at this
    rw [hk, ha]; linarith
  have hmono : ∫ s in (0 : ℝ)..t, Real.exp (-(s * Real.sin θ)) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-(s * (k * a))) := by
    apply intervalIntegral.integral_mono_on ht.le
    · exact (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).intervalIntegrable _ _
    · exact (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).intervalIntegrable _ _
    · intro s hs
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hsθ hs.1
      linarith
  rw [int_exp a t ha0.ne'] at ⊢
  rw [int_exp (k * a) t (by positivity)] at hmono
  have hg := gpos k (t * a) hk1 hk2 (by positivity)
  have e : -(t * (k * a)) = -(k * (t * a)) := by ring
  rw [e] at hmono
  set E1 := 1 - Real.exp (-(t * a)) with hE1
  set Ek := 1 - Real.exp (-(k * (t * a))) with hEk
  have hlhs : 2 * (3 * (E1 / a) ^ 2 * a / 100) = 6 / 100 * E1 ^ 2 / a := by
    field_simp
    ring
  rw [hlhs]
  have hrhs : E1 / a - Ek / (k * a) = (E1 - Ek / k) / a := by
    field_simp
  have : 6 / 100 * E1 ^ 2 / a < E1 / a - Ek / (k * a) := by
    rw [hrhs, div_lt_div_iff_of_pos_right ha0]
    linarith
  linarith

end l24

/-- **Lemma 24** (arXiv:2605.16195v1, p. 52). Let `A_θ = −sin θ |0⟩⟨0| − ∑_{n≠0} |n⟩⟨n|`,
`X_θ(t) = ∫₀ᵗ ds e^{(t−s)A_θ}` (the solution (2) with `C = 1`, `B = D = 0`), `0 < δ ≤ π/16`,
`t > 0`, `L_θ = ∫₀ᵗ ds ‖e^{sA_θ}‖` and `ϵ_δ = 3 L_δ² sin δ / 100`; let either (i) `θ = δ` or
(ii) `θ ∈ (2δ, π − 2δ]`. Then
(a) `⟨0|X_θ(t)|0⟩ = L_θ = (1 − e^{−t sin θ})/sin θ`;
(b) in case (ii), `L_δ − L_θ > 2ϵ_δ`;
(c) hence an estimate `z` with `|z − ⟨0|X_θ(t)|0⟩| ≤ ϵ_δ` determines the case:
`Re z ≥ L_δ − ϵ_δ` in case (i) and `Re z < L_δ − ϵ_δ` in case (ii). -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (δ t : ℝ) (hδ : 0 < δ)
    (hδ' : δ ≤ Real.pi / 16) (ht : 0 < t) :
    let L : ℝ → ℝ := fun θ => ∫ s in (0 : ℝ)..t, specNorm (expT s (Atheta i₀ θ))
    let εδ : ℝ := 3 * L δ ^ 2 * Real.sin δ / 100
    let entry : ℝ → ℂ := fun θ => braket (Pi.single i₀ 1) (solX (Atheta i₀ θ) 0 1 0 t) (Pi.single i₀ 1)
    (∀ θ : ℝ, (θ = δ ∨ (2 * δ < θ ∧ θ ≤ Real.pi - 2 * δ)) →
      entry θ = (L θ : ℂ) ∧ L θ = (1 - Real.exp (-(t * Real.sin θ))) / Real.sin θ) ∧
    (∀ θ : ℝ, 2 * δ < θ → θ ≤ Real.pi - 2 * δ → 2 * εδ < L δ - L θ) ∧
    (∀ (θ : ℝ) (z : ℂ), (θ = δ ∨ (2 * δ < θ ∧ θ ≤ Real.pi - 2 * δ)) → ‖z - entry θ‖ ≤ εδ →
      (θ = δ → L δ - εδ ≤ z.re) ∧ (2 * δ < θ ∧ θ ≤ Real.pi - 2 * δ → z.re < L δ - εδ)) := by
  intro L εδ entry
  have hpi := Real.pi_pos
  have hLeq : ∀ θ, L θ = ∫ s in (0 : ℝ)..t, Real.exp (-(s * Real.sin θ)) :=
    fun θ => L_eq i₀ θ t ht (Real.sin_le_one θ)
  have hentry : ∀ θ, entry θ = ((∫ s in (0 : ℝ)..t, Real.exp (-(s * Real.sin θ)) : ℝ) : ℂ) :=
    fun θ => entry_eq i₀ θ t
  have hsinpos : ∀ θ, (θ = δ ∨ (2 * δ < θ ∧ θ ≤ Real.pi - 2 * δ)) → 0 < Real.sin θ := by
    intro θ hθ
    rcases hθ with h | ⟨h1, h2⟩
    · rw [h]; exact Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hgap : ∀ θ, 2 * δ < θ → θ ≤ Real.pi - 2 * δ → 2 * εδ < L δ - L θ := by
    intro θ h1 h2
    have := gap δ θ t hδ hδ' ht h1 h2
    show 2 * (3 * L δ ^ 2 * Real.sin δ / 100) < L δ - L θ
    rw [hLeq δ, hLeq θ]
    exact this
  refine ⟨?_, hgap, ?_⟩
  · intro θ hθ
    refine ⟨by rw [hentry, hLeq], ?_⟩
    rw [hLeq, int_exp (Real.sin θ) t (hsinpos θ hθ).ne']
  · intro θ z hθ hz
    have hre : |z.re - L θ| ≤ εδ := by
      have : z.re - L θ = (z - entry θ).re := by
        rw [hentry, ← hLeq]
        simp
      rw [this]
      exact (Complex.abs_re_le_norm _).trans hz
    constructor
    · intro h
      rw [h] at hre
      have := abs_le.1 hre
      linarith [this.1]
    · rintro ⟨h1, h2⟩
      have h3 := hgap θ h1 h2
      have h4 := abs_le.1 hre
      linarith [h4.2]
