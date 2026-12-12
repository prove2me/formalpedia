-- Prove2me | solution 1 for GaussMixGated.ExactReal.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-12T10:13:58.004679+00:00
-- url     : https://prove2.me/submissions/fb4c81f5-fcca-4aa9-8012-1d6dc13ef8ee

import Mathlib
import Definitions.hex_d2.hex_07.Def_GaussMixGated_ExactReal_Jet

/-!
# Lemma 3.1 (jet moments)

Let `X = u + √v G`, `G ∼ N(0, I_n)`, `M = E ‖F(X)‖²` and `J = J_F`.

* `M ≤ E J(X)`: the zeroth term of the jet is `‖F‖²`.
* `E J(X) ≤ 2^q M`: for a polynomial `f` of degree at most `d`, `v E |∇f(X)|² ≤ d E f(X)²`
  (`reverse_poincare`, proved with the Ornstein–Uhlenbeck operator and integration by parts).
  Iterating gives `v^h E ‖D^h f(X)‖² ≤ q (q-1) ⋯ (q-h+1) E f(X)²`, and the weights `1 / h!` turn
  these factors into binomial coefficients.
* `E J(X)⁻² ≤ e^{12 q} M⁻²`: `J` is a polynomial with `J ≥ c₀ > 0` and `|∇J|² ≤ (4 q / v) J²`
  (`grad_Jp`). Both properties survive the heat flow `J_t`. Interpolating `E (J_t)⁻²` between
  `(E J)⁻²` and `E J⁻²` and using `(u⁻²)'' = 6 u⁻⁴` gives `E J⁻² ≤ e^{3 · 4q} (E J)⁻²`
  (`inv_sq_bound`).

Everything is done with polynomials, so the heat flow is the finite sum
`∑ k, (s² (1 - t²) / 2)^k / k! · Δ^k p`.
-/

open MeasureTheory ProbabilityTheory

namespace GaussMixGated.ExactReal.JetMomentsProof

open GaussMixGated.ExactReal

noncomputable section

section

/-! ### Functions of polynomial growth and Gaussian integrals -/

instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

/-- `f t x` is bounded by a polynomial in `‖x‖`, uniformly in `t ∈ [0, 1]`. -/
def PG {n : ℕ} (f : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |f t x| ≤ C * (1 + ‖x‖) ^ k

namespace PG

variable {n : ℕ} {f g : ℝ → (Fin n → ℝ) → ℝ}

lemma one_le (x : Fin n → ℝ) : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)

lemma of_bdd {C : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |f t x| ≤ C) : PG f := by
  refine ⟨max C 0, le_max_right _ _, 0, fun t ht x => ?_⟩
  rw [pow_zero, mul_one]
  exact (h t ht x).trans (le_max_left _ _)

lemma const (c : ℝ) : PG (fun _ (_ : Fin n → ℝ) => c) := of_bdd (C := |c|) fun _ _ _ => le_rfl

lemma coord (m : Fin n) : PG (fun _ (x : Fin n → ℝ) => x m) := by
  refine ⟨1, zero_le_one, 1, fun t _ x => ?_⟩
  rw [one_mul, pow_one, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm x m).trans (le_add_of_nonneg_left zero_le_one)

lemma mul (hf : PG f) (hg : PG g) : PG (fun t x => f t x * g t x) := by
  obtain ⟨C, hC, k, hb⟩ := hf
  obtain ⟨D, hD, l, hb'⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, k + l, fun t ht x => ?_⟩
  rw [abs_mul, pow_add]
  calc |f t x| * |g t x| ≤ (C * (1 + ‖x‖) ^ k) * (D * (1 + ‖x‖) ^ l) :=
        mul_le_mul (hb t ht x) (hb' t ht x) (abs_nonneg _) (by positivity)
    _ = C * D * ((1 + ‖x‖) ^ k * (1 + ‖x‖) ^ l) := by ring

lemma add (hf : PG f) (hg : PG g) : PG (fun t x => f t x + g t x) := by
  obtain ⟨C, hC, k, hb⟩ := hf
  obtain ⟨D, hD, l, hb'⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, k + l, fun t ht x => ?_⟩
  have h1 : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ (k + l) :=
    pow_le_pow_right₀ (one_le x) (Nat.le_add_right k l)
  have h2 : (1 + ‖x‖) ^ l ≤ (1 + ‖x‖) ^ (k + l) :=
    pow_le_pow_right₀ (one_le x) (Nat.le_add_left l k)
  calc |f t x + g t x| ≤ |f t x| + |g t x| := abs_add_le _ _
    _ ≤ C * (1 + ‖x‖) ^ k + D * (1 + ‖x‖) ^ l := add_le_add (hb t ht x) (hb' t ht x)
    _ ≤ C * (1 + ‖x‖) ^ (k + l) + D * (1 + ‖x‖) ^ (k + l) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hD)
    _ = (C + D) * (1 + ‖x‖) ^ (k + l) := by ring

lemma sub (hf : PG f) (hg : PG g) : PG (fun t x => f t x - g t x) := by
  have h := hf.add ((const (n := n) (-1)).mul hg)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → (Fin n → ℝ) → ℝ} (h : ∀ i, PG (f i)) :
    PG (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (n := n) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end PG

/-- Powers of `1 + ‖x‖` are Gaussian integrable. -/
lemma integrable_growth (n k : ℕ) :
    Integrable (fun x : Fin n → ℝ => (1 + ‖x‖) ^ k) (gaussVec n) := by
  have h1 : MemLp (fun x : Fin n → ℝ => x) (k : ENNReal) (gaussVec n) := by
    rw [memLp_pi_iff]
    intro i
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (ENNReal.natCast_ne_top k)
    exact h.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  have h2 : MemLp (fun x : Fin n → ℝ => 1 + ‖x‖) (k : ENNReal) (gaussVec n) :=
    (memLp_const (1 : ℝ)).add h1.norm
  refine h2.integrable_norm_pow'.congr (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]

lemma PG.integrable {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} (h : PG f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hc : Continuous (f t)) : Integrable (f t) (gaussVec n) := by
  obtain ⟨C, hC, k, hb⟩ := h
  exact ((integrable_growth n k).const_mul C).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb t ht x)

/-! ### Gaussian integration by parts -/

/-- Integration by parts for `N(0, 1)`: `E[G f(G)] = E[f'(G)]`. -/
lemma ibp_one {f f' : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (f' r) r)
    (h1 : Integrable f (gaussianReal 0 1)) (h2 : Integrable (fun r => r * f r) (gaussianReal 0 1))
    (h3 : Integrable f' (gaussianReal 0 1)) :
    ∫ r, r * f r ∂gaussianReal 0 1 = ∫ r, f' r ∂gaussianReal 0 1 := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have key : ∀ g : ℝ → ℝ, Integrable g (gaussianReal 0 1) →
      Integrable fun r => g r * gaussianPDFReal 0 1 r := by
    intro g hg
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
    simpa only [toReal_gaussianPDF] using hg
  have hρ : ∀ r, HasDerivAt (gaussianPDFReal 0 1) (-(r * gaussianPDFReal 0 1 r)) r := by
    intro r
    have h0 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-r) r := by
      have h := (((hasDerivAt_id r).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
      refine h.congr_deriv ?_
      simp
      ring
    rw [gaussianPDFReal_def]
    refine (h0.exp.const_mul _).congr_deriv ?_
    ring
  have hF : ∀ r, HasDerivAt (fun r => f r * gaussianPDFReal 0 1 r)
      (f' r * gaussianPDFReal 0 1 r - r * f r * gaussianPDFReal 0 1 r) r := by
    intro r
    refine ((hf r).mul (hρ r)).congr_deriv ?_
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hF ((key _ h3).sub (key _ h2)) (key _ h1)
  rw [integral_sub (key _ h3) (key _ h2)] at h0
  have e : ∀ g : ℝ → ℝ, ∫ r, g r ∂gaussianReal 0 1 = ∫ r, g r * gaussianPDFReal 0 1 r := by
    intro g
    rw [integral_gaussianReal_eq_integral_smul hv]
    exact integral_congr_ae (ae_of_all _ fun r => by simp only [smul_eq_mul]; ring)
  rw [e, e]
  linarith

/-- Integration by parts for `N(0, I_n)`: `E[G_m φ(G)] = E[∂_m φ(G)]`. -/
lemma ibp {n : ℕ} (m : Fin n) {φ φ' : (Fin n → ℝ) → ℝ}
    (hd : ∀ x r, HasDerivAt (fun r => φ (Function.update x m r)) (φ' (Function.update x m r)) r)
    (h1 : Integrable φ (gaussVec n)) (h2 : Integrable (fun x => x m * φ x) (gaussVec n))
    (h3 : Integrable φ' (gaussVec n)) :
    ∫ x, x m * φ x ∂gaussVec n = ∫ x, φ' x ∂gaussVec n := by
  cases n with
  | zero => exact m.elim0
  | succ k =>
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) m).symm
        ((gaussianReal 0 1).prod (gaussVec k)) (gaussVec (k + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) m).symm _
    have hes : ∀ p : ℝ × (Fin k → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) m).symm p =
          Function.update (m.insertNth (0 : ℝ) p.2 : Fin (k + 1) → ℝ) m p.1 := by
      intro p
      rw [Fin.update_insertNth]
      rfl
    have hint : ∀ G : (Fin (k + 1) → ℝ) → ℝ, Integrable G (gaussVec (k + 1)) →
        Integrable (fun p : ℝ × (Fin k → ℝ) =>
          G (Function.update (m.insertNth (0 : ℝ) p.2 : Fin (k + 1) → ℝ) m p.1))
          ((gaussianReal 0 1).prod (gaussVec k)) := by
      intro G hG
      have h := hmp.integrable_comp_of_integrable hG
      refine h.congr (ae_of_all _ fun p => ?_)
      simp only [Function.comp_apply, hes]
    have hI : ∀ G : (Fin (k + 1) → ℝ) → ℝ, Integrable G (gaussVec (k + 1)) →
        ∫ x, G x ∂gaussVec (k + 1) = ∫ z, ∫ r,
          G (Function.update (m.insertNth (0 : ℝ) z : Fin (k + 1) → ℝ) m r)
            ∂gaussianReal 0 1 ∂gaussVec k := by
      intro G hG
      rw [← integral_prod_symm _ (hint G hG), ← hmp.integral_comp']
      exact integral_congr_ae (ae_of_all _ fun p => by simp only [hes])
    rw [hI _ h2, hI _ h3]
    refine integral_congr_ae ?_
    filter_upwards [(hint _ h1).prod_left_ae, (hint _ h2).prod_left_ae, (hint _ h3).prod_left_ae]
      with z hz1 hz2 hz3
    simp only [Function.update_self] at hz2 ⊢
    exact ibp_one (hd (m.insertNth (0 : ℝ) z : Fin (k + 1) → ℝ)) hz1 hz2 hz3

end

section

/-! ### Polynomials: chain rule, commuting partial derivatives, degrees -/

/-- Real polynomials in `n` variables. -/
abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℝ

/-- Chain rule along a curve. -/
lemma hasDerivAt_eval {n : ℕ} (p : Pol n) {c : ℝ → Fin n → ℝ} {c' : Fin n → ℝ} {t : ℝ}
    (hc : ∀ i, HasDerivAt (fun r => c r i) (c' i) t) :
    HasDerivAt (fun r => MvPolynomial.eval (c r) p)
      (∑ i, c' i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.mul (hc i)).congr_deriv ?_
    have hX : ∀ j, MvPolynomial.eval (c t) (MvPolynomial.pderiv j (MvPolynomial.X i : Pol n)) =
        if j = i then 1 else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h)]; simp [h]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, hX]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mul_comm (c' i)]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by ring) rfl

lemma pderiv_comm {n : ℕ} (i j : Fin n) (p : Pol n) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    have hX : ∀ a b : Fin n, MvPolynomial.pderiv a (MvPolynomial.pderiv b
        (MvPolynomial.X k : Pol n)) = 0 := by
      intro a b
      by_cases h : k = b
      · subst h; simp
      · rw [MvPolynomial.pderiv_X_of_ne h, map_zero]
    simp only [MvPolynomial.pderiv_mul, map_add, hp, hX, mul_zero]
    ring

lemma totalDegree_pderiv_le {n : ℕ} (i : Fin n) {p : Pol n} {d : ℕ} (h : p.totalDegree ≤ d + 1) :
    (MvPolynomial.pderiv i p).totalDegree ≤ d := by
  classical
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hm' : m + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
  have h1 := (MvPolynomial.le_totalDegree hm').trans h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  omega

lemma pderiv_eq_zero {n : ℕ} (i : Fin n) {p : Pol n} (h : p.totalDegree = 0) :
    MvPolynomial.pderiv i p = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h, MvPolynomial.pderiv_C]

/-! ### The Laplacian and its powers -/

/-- The Laplacian on polynomials. -/
def lap {n : ℕ} : Pol n →ₗ[ℝ] Pol n :=
  ∑ i, (MvPolynomial.pderiv i).toLinearMap ∘ₗ (MvPolynomial.pderiv i).toLinearMap

lemma lap_apply {n : ℕ} (p : Pol n) :
    lap p = ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) := by
  simp [lap, LinearMap.sum_apply]

lemma lap_pderiv {n : ℕ} (m : Fin n) (p : Pol n) :
    lap (MvPolynomial.pderiv m p) = MvPolynomial.pderiv m (lap p) := by
  rw [lap_apply, lap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_comm i m p, pderiv_comm i m]

lemma lap_pow_pderiv {n : ℕ} (m : Fin n) (k : ℕ) (p : Pol n) :
    (lap ^ k) (MvPolynomial.pderiv m p) = MvPolynomial.pderiv m ((lap ^ k) p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, lap_pderiv, ih]

lemma lap_nilpotent {n : ℕ} (d : ℕ) :
    ∀ p : Pol n, p.totalDegree ≤ d → (lap ^ (d + 1)) p = 0 := by
  induction d with
  | zero =>
    intro p hp
    rw [zero_add, pow_one, lap_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv_eq_zero i (Nat.le_zero.1 hp), map_zero]
  | succ d ih =>
    intro p hp
    rw [pow_succ, Module.End.mul_apply]
    refine ih _ ?_
    rw [lap_apply]
    refine (MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_)
    exact (totalDegree_pderiv_le i ((totalDegree_pderiv_le i hp).trans (Nat.le_succ d)))

lemma lap_pow_eq_zero {n : ℕ} {p : Pol n} {K : ℕ} (h : p.totalDegree < K) : (lap ^ K) p = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  exact lap_nilpotent m p (by omega)

/-! ### The heat flow along the interpolation -/

/-- `A y s K p t x = ∑_{k<K} (s² (1 - t²)/2)^k / k! · (Δ^k p)(y + s t x)`: the heat flow of `p` at
time `s² (1 - t²)`, evaluated at `y + s t x`. -/
def A {n : ℕ} (y : Fin n → ℝ) (s : ℝ) (K : ℕ) (p : Pol n) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (s ^ 2 * (1 - t ^ 2) / 2) ^ k / (k.factorial : ℝ) *
    MvPolynomial.eval (y + (s * t) • x) ((lap ^ k) p)

variable {n : ℕ} {y : Fin n → ℝ} {s : ℝ} {K : ℕ}

lemma A_sum (p : Fin n → Pol n) (t : ℝ) (x : Fin n → ℝ) :
    A y s K (∑ m, p m) t x = ∑ m, A y s K (p m) t x := by
  unfold A
  simp only [map_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma A_one (p : Pol n) (hK : 0 < K) (x : Fin n → ℝ) :
    A y s K p 1 x = MvPolynomial.eval (y + s • x) p := by
  unfold A
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_range.2 hK) h

lemma A_zero (p : Pol n) (x : Fin n → ℝ) : A y s K p 0 x = A y s K p 0 0 := by
  unfold A
  simp

/-- The time derivative of the heat flow along the interpolation. -/
lemma hasDerivAt_A {p : Pol n} (hK : (lap ^ K) p = 0) (t : ℝ) (x : Fin n → ℝ) :
    HasDerivAt (fun t => A y s K p t x)
      (s * ∑ m, x m * A y s K (MvPolynomial.pderiv m p) t x - s ^ 2 * t * A y s K (lap p) t x)
      t := by
  have hc : ∀ k : ℕ, HasDerivAt (fun t : ℝ => (s ^ 2 * (1 - t ^ 2) / 2) ^ k / (k.factorial : ℝ))
      ((k : ℝ) * (s ^ 2 * (1 - t ^ 2) / 2) ^ (k - 1) * (-(s ^ 2 * t)) / (k.factorial : ℝ)) t := by
    intro k
    have h1 : HasDerivAt (fun t : ℝ => s ^ 2 * (1 - t ^ 2) / 2) (-(s ^ 2 * t)) t := by
      have h := (((hasDerivAt_id t).pow 2).const_sub 1 |>.const_mul (s ^ 2)).div_const 2
      refine (h.congr_deriv ?_)
      simp
      ring
    exact (h1.pow k).div_const _
  have he : ∀ k : ℕ, HasDerivAt
      (fun t : ℝ => MvPolynomial.eval (y + (s * t) • x) ((lap ^ k) p))
      (∑ m, s * x m * MvPolynomial.eval (y + (s * t) • x)
        ((lap ^ k) (MvPolynomial.pderiv m p))) t := by
    intro k
    simp only [lap_pow_pderiv]
    refine hasDerivAt_eval _ fun i => ?_
    have h := (((hasDerivAt_id t).const_mul s).mul_const (x i)).const_add (y i)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    · simp
    · simp
  have hsum := HasDerivAt.fun_sum (u := Finset.range K) fun k _ => (hc k).mul (he k)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have h2 : ∑ k ∈ Finset.range K, (s ^ 2 * (1 - t ^ 2) / 2) ^ k / (k.factorial : ℝ) *
      ∑ m, s * x m * MvPolynomial.eval (y + (s * t) • x) ((lap ^ k) (MvPolynomial.pderiv m p)) =
      s * ∑ m, x m * A y s K (MvPolynomial.pderiv m p) t x := by
    unfold A
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∑ k ∈ Finset.range K, ((k : ℝ) * (s ^ 2 * (1 - t ^ 2) / 2) ^ (k - 1) *
      (-(s ^ 2 * t)) / (k.factorial : ℝ)) *
        MvPolynomial.eval (y + (s * t) • x) ((lap ^ k) p) =
      -(s ^ 2 * t * A y s K (lap p) t x) := by
    unfold A
    rcases K with _ | K
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have hlast : (lap ^ K) (lap p) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ, hK]
      rw [hlast, map_zero, mul_zero, add_zero]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hf : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hk2 : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [pow_succ (lap : Pol n →ₗ[ℝ] Pol n) k, Module.End.mul_apply, hf, Nat.add_sub_cancel]
      push_cast
      field_simp
  rw [h1, h2]
  ring

/-- The spatial derivative of the heat flow along the interpolation. -/
lemma hasDerivAt_A_update (p : Pol n) (t : ℝ) (x : Fin n → ℝ) (m : Fin n) (r : ℝ) :
    HasDerivAt (fun r => A y s K p t (Function.update x m r))
      (s * t * A y s K (MvPolynomial.pderiv m p) t (Function.update x m r)) r := by
  have he : ∀ k : ℕ, HasDerivAt
      (fun r : ℝ => MvPolynomial.eval (y + (s * t) • Function.update x m r) ((lap ^ k) p))
      (s * t * MvPolynomial.eval (y + (s * t) • Function.update x m r)
        ((lap ^ k) (MvPolynomial.pderiv m p))) r := by
    intro k
    have h : HasDerivAt
        (fun r : ℝ => MvPolynomial.eval (y + (s * t) • Function.update x m r) ((lap ^ k) p))
        (∑ i, (if i = m then s * t else 0) *
          MvPolynomial.eval (y + (s * t) • Function.update x m r)
            (MvPolynomial.pderiv i ((lap ^ k) p))) r := by
      refine hasDerivAt_eval _ fun i => ?_
      by_cases hi : i = m
      · subst hi
        have h := ((hasDerivAt_id r).const_mul (s * t)).const_add (y i)
        refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
        · simp
        · simp
      · refine (hasDerivAt_const r (y i + s * t * x i)).congr_deriv ?_ |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r => ?_)
        · simp [hi]
        · simp [hi]
    refine h.congr_deriv ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, lap_pow_pderiv]
  have hsum := HasDerivAt.fun_sum (u := Finset.range K) fun k _ =>
    (he k).const_mul ((s ^ 2 * (1 - t ^ 2) / 2) ^ k / (k.factorial : ℝ))
  refine hsum.congr_deriv ?_
  unfold A
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma continuous_A (p : Pol n) (t : ℝ) : Continuous fun x => A y s K p t x := by
  unfold A
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact (MvPolynomial.continuous_eval _).comp (continuous_const.add (continuous_id.const_smul (s * t)))

lemma continuous_A_time (p : Pol n) (x : Fin n → ℝ) : Continuous fun t => A y s K p t x := by
  unfold A
  refine continuous_finsetSum _ fun k _ => Continuous.mul (by fun_prop) ?_
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const))

end

section

variable {n : ℕ} {y : Fin n → ℝ} {s : ℝ} {K : ℕ}

/-! ### The interpolation formula -/

lemma pg_eval (y : Fin n → ℝ) (s : ℝ) (p : Pol n) :
    PG (fun t x => MvPolynomial.eval (y + (s * t) • x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using PG.const (n := n) a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    have h : PG (fun t (x : Fin n → ℝ) => y i + (s * t) * x i) := by
      refine (PG.const (y i)).add (PG.mul ?_ (PG.coord i))
      refine PG.of_bdd (C := |s|) fun t ht _ => ?_
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg s) ht.2
    simpa using h

lemma integrable_eval (y : Fin n → ℝ) (s : ℝ) (p : Pol n) :
    Integrable (fun x => MvPolynomial.eval (y + s • x) p) (gaussVec n) := by
  have h := (pg_eval y s p).integrable (t := 1) ⟨zero_le_one, le_rfl⟩
    ((MvPolynomial.continuous_eval _).comp
      (continuous_const.add (continuous_id.const_smul (s * 1))))
  simpa only [mul_one] using h

lemma pg_A (p : Pol n) : PG (fun t x => A y s K p t x) := by
  unfold A
  refine PG.sum _ fun k => PG.mul ?_ (pg_eval y s _)
  refine PG.of_bdd (C := (s ^ 2 / 2) ^ k / (k.factorial : ℝ)) fun t ht _ => ?_
  have h0 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  have h1 : 0 ≤ s ^ 2 * (1 - t ^ 2) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) zero_le_two
  rw [abs_of_nonneg (div_nonneg (pow_nonneg h1 k) (Nat.cast_nonneg _))]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 ?_ k) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg t)]

/-- **Interpolation.** For `h(t) = E Φ(A_t p (G))`, with `A_t p` the heat flow of `p` at time
`s² (1 - t²)`, the second-order terms cancel by the heat equation and integration by parts, and
`h'(t) = s² t · E[Φ''(A_t p) ∑_m (A_t ∂_m p)²]`. -/
theorem interp (y : Fin n → ℝ) (s : ℝ) (K : ℕ) (p : Pol n) (hK : (lap ^ K) p = 0)
    (Φ Φ' Φ'' : ℝ → ℝ) (S : Set ℝ) (C : ℝ)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, A y s K p t x ∈ S)
    (hΦ : ∀ u ∈ S, HasDerivAt Φ (Φ' u) u) (hΦ' : ∀ u ∈ S, HasDerivAt Φ' (Φ'' u) u)
    (hc'' : ContinuousOn Φ'' S) (hb : PG (fun t x => Φ (A y s K p t x)))
    (hb' : ∀ u ∈ S, |Φ' u| ≤ C) (hb'' : ∀ u ∈ S, |Φ'' u| ≤ C) :
    ContinuousOn (fun t => ∫ x, Φ (A y s K p t x) ∂gaussVec n) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => ∫ x, Φ (A y s K p t x) ∂gaussVec n)
      (∫ x, s ^ 2 * t * (Φ'' (A y s K p t x) *
        ∑ m, A y s K (MvPolynomial.pderiv m p) t x ^ 2) ∂gaussVec n) t := by
  have hΦc : ContinuousOn Φ S := fun u hu => (hΦ u hu).continuousAt.continuousWithinAt
  have hΦ'c : ContinuousOn Φ' S := fun u hu => (hΦ' u hu).continuousAt.continuousWithinAt
  have hcomp : ∀ {f : ℝ → ℝ}, ContinuousOn f S → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x => f (A y s K p t x) := fun hf t ht =>
    hf.comp_continuous (continuous_A p t) (hS t ht)
  have pg' : PG (fun t x => Φ' (A y s K p t x)) := PG.of_bdd fun t ht x => hb' _ (hS t ht x)
  have pg'' : PG (fun t x => Φ'' (A y s K p t x)) := PG.of_bdd fun t ht x => hb'' _ (hS t ht x)
  constructor
  · obtain ⟨D, hD, k, hbd⟩ := hb
    refine continuousOn_of_dominated (bound := fun x => D * (1 + ‖x‖) ^ k) ?_ ?_ ?_ ?_
    · exact fun t ht => (hcomp hΦc t ht).aestronglyMeasurable
    · exact fun t ht => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbd t ht x
    · exact (integrable_growth n k).const_mul D
    · exact ae_of_all _ fun x =>
        hΦc.comp (continuous_A_time p x).continuousOn fun t ht => hS t ht x
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  -- the pointwise time derivative
  obtain ⟨dF, hdF⟩ : ∃ dF : ℝ → (Fin n → ℝ) → ℝ, dF = fun t x => Φ' (A y s K p t x) *
      (s * ∑ m, x m * A y s K (MvPolynomial.pderiv m p) t x -
        s ^ 2 * t * A y s K (lap p) t x) := ⟨_, rfl⟩
  have pgt : PG (fun t (_ : Fin n → ℝ) => s ^ 2 * t) := by
    refine PG.of_bdd (C := s ^ 2) fun t ht _ => ?_
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg s) ht.1)]
    exact mul_le_of_le_one_right (sq_nonneg s) ht.2
  have pgdF : PG dF := by
    rw [hdF]
    exact pg'.mul (((PG.const s).mul
      (PG.sum Finset.univ fun m => (PG.coord m).mul (pg_A _))).sub (pgt.mul (pg_A _)))
  have hcsum : ∀ t, Continuous fun x : Fin n → ℝ =>
      ∑ m, x m * A y s K (MvPolynomial.pderiv m p) t x := fun t =>
    continuous_finsetSum _ fun m _ => (continuous_apply m).mul (continuous_A _ t)
  have hdFc : Continuous (dF t) := by
    rw [hdF]
    exact (hcomp hΦ'c t ht').mul ((continuous_const.mul (hcsum t)).sub
      (continuous_const.mul (continuous_A _ t)))
  have hder : HasDerivAt (fun t => ∫ x, Φ (A y s K p t x) ∂gaussVec n)
      (∫ x, dF t x ∂gaussVec n) t := by
    obtain ⟨D, hD, k, hbd⟩ := pgdF
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x => Φ (A y s K p t x)) (F' := dF) (s := Set.Ioo (0 : ℝ) 1)
      (bound := fun x => D * (1 + ‖x‖) ^ k) (Ioo_mem_nhds ht.1 ht.2) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact (hcomp hΦc r (Set.Ioo_subset_Icc_self hr)).aestronglyMeasurable
    · exact hb.integrable ht' (hcomp hΦc t ht')
    · exact hdFc.aestronglyMeasurable
    · exact ae_of_all _ fun x r hr => by
        rw [Real.norm_eq_abs]; exact hbd r (Set.Ioo_subset_Icc_self hr) x
    · exact (integrable_growth n k).const_mul D
    · refine ae_of_all _ fun x r hr => ?_
      rw [hdF]
      exact (hΦ _ (hS r (Set.Ioo_subset_Icc_self hr) x)).comp r (hasDerivAt_A hK r x)
  refine hder.congr_deriv ?_
  -- integration by parts in every coordinate
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → (Fin n → ℝ) → ℝ, φ = fun m x =>
      Φ' (A y s K p t x) * A y s K (MvPolynomial.pderiv m p) t x := ⟨_, rfl⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : Fin n → (Fin n → ℝ) → ℝ, φ' = fun m x =>
      Φ'' (A y s K p t x) * (s * t * A y s K (MvPolynomial.pderiv m p) t x) *
        A y s K (MvPolynomial.pderiv m p) t x + Φ' (A y s K p t x) *
        (s * t * A y s K (MvPolynomial.pderiv m (MvPolynomial.pderiv m p)) t x) := ⟨_, rfl⟩
  have i0 : ∀ m, Integrable (φ m) (gaussVec n) := fun m => by
    rw [hφ]
    exact (pg'.mul (pg_A (MvPolynomial.pderiv m p))).integrable ht'
      ((hcomp hΦ'c t ht').mul (continuous_A _ t))
  have i1 : ∀ m, Integrable (fun x => x m * φ m x) (gaussVec n) := fun m => by
    rw [hφ]
    exact ((PG.coord m).mul (pg'.mul (pg_A (MvPolynomial.pderiv m p)))).integrable ht'
      ((continuous_apply m).mul ((hcomp hΦ'c t ht').mul (continuous_A _ t)))
  have pgst : PG (fun t (_ : Fin n → ℝ) => s * t) := by
    refine PG.of_bdd (C := |s|) fun t ht _ => ?_
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg s) ht.2
  have i2 : ∀ m, Integrable (φ' m) (gaussVec n) := fun m => by
    rw [hφ']
    exact (((pg''.mul (pgst.mul (pg_A (MvPolynomial.pderiv m p)))).mul
      (pg_A (MvPolynomial.pderiv m p))).add (pg'.mul (pgst.mul
        (pg_A (MvPolynomial.pderiv m (MvPolynomial.pderiv m p)))))).integrable ht'
      ((((hcomp hc'' t ht').mul (continuous_const.mul (continuous_A _ t))).mul
        (continuous_A _ t)).add ((hcomp hΦ'c t ht').mul
          (continuous_const.mul (continuous_A _ t))))
  have i3 : Integrable (fun x => s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x))
      (gaussVec n) :=
    (pgt.mul (pg'.mul (pg_A (lap p)))).integrable ht'
      (continuous_const.mul ((hcomp hΦ'c t ht').mul (continuous_A _ t)))
  have hibp : ∀ m, ∫ x, x m * φ m x ∂gaussVec n = ∫ x, φ' m x ∂gaussVec n := by
    intro m
    refine ibp m (fun x r => ?_) (i0 m) (i1 m) (i2 m)
    rw [hφ, hφ']
    exact ((hΦ' _ (hS t ht' _)).comp r (hasDerivAt_A_update p t x m r)).mul
      (hasDerivAt_A_update (MvPolynomial.pderiv m p) t x m r)
  calc ∫ x, dF t x ∂gaussVec n
      = ∫ x, (s * ∑ m, x m * φ m x -
          s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x)) ∂gaussVec n := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hdF, hφ, Finset.mul_sum, mul_sub]
        refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun m _ => by ring) (by ring)
    _ = s * ∑ m, ∫ x, x m * φ m x ∂gaussVec n -
          ∫ x, s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x) ∂gaussVec n := by
        rw [integral_sub ((integrable_finsetSum _ fun m _ => i1 m).const_mul s) i3,
          integral_const_mul s, integral_finsetSum _ fun m _ => i1 m]
    _ = s * ∑ m, ∫ x, φ' m x ∂gaussVec n -
          ∫ x, s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x) ∂gaussVec n := by
        rw [Finset.sum_congr rfl fun m _ => hibp m]
    _ = ∫ x, (s * ∑ m, φ' m x -
          s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x)) ∂gaussVec n := by
        rw [integral_sub ((integrable_finsetSum _ fun m _ => i2 m).const_mul s) i3,
          integral_const_mul s, integral_finsetSum _ fun m _ => i2 m]
    _ = ∫ x, s ^ 2 * t * (Φ'' (A y s K p t x) *
          ∑ m, A y s K (MvPolynomial.pderiv m p) t x ^ 2) ∂gaussVec n := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have e1 : ∑ m, φ' m x = s * t * (Φ'' (A y s K p t x) *
            ∑ m, A y s K (MvPolynomial.pderiv m p) t x ^ 2) + s * t * (Φ' (A y s K p t x) *
            ∑ m, A y s K (MvPolynomial.pderiv m (MvPolynomial.pderiv m p)) t x) := by
          rw [hφ', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        simp only [e1, lap_apply, A_sum]
        ring

/-! ### The heat flow as a Gaussian average -/

/-- `E p(y + s G) = ∑_k (s²/2)^k/k! (Δ^k p)(y)`. -/
theorem integral_eval (y : Fin n → ℝ) (s : ℝ) {K : ℕ} {p : Pol n} (hK0 : 0 < K)
    (hK : (lap ^ K) p = 0) :
    ∫ x, MvPolynomial.eval (y + s • x) p ∂gaussVec n = A y s K p 0 0 := by
  obtain ⟨hc, hd⟩ := interp y s K p hK (fun u => u) (fun _ => 1) (fun _ => 0) Set.univ 1
    (fun _ _ _ => Set.mem_univ _) (fun u _ => hasDerivAt_id' u) (fun u _ => hasDerivAt_const u 1)
    continuousOn_const (pg_A p) (fun _ _ => by simp) (fun _ _ => by simp)
  obtain ⟨c, _, hc2⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one hc hd
  simp only [zero_mul, mul_zero, integral_zero, sub_zero, div_one] at hc2
  have h1 : ∫ x, A y s K p 1 x ∂gaussVec n = ∫ x, A y s K p 0 x ∂gaussVec n := by linarith
  simp only [A_one p hK0] at h1
  rw [h1, integral_congr_ae (ae_of_all _ fun x => A_zero p x)]
  simp

lemma A_eq_integral {p : Pol n} (hK0 : 0 < K) (hK : (lap ^ K) p = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → ℝ) :
    A y s K p t x = ∫ z, MvPolynomial.eval ((y + (s * t) • x) + (s * Real.sqrt (1 - t ^ 2)) • z) p
      ∂gaussVec n := by
  have h1 : 0 ≤ 1 - t ^ 2 := by linarith [pow_le_one₀ (n := 2) ht.1 ht.2]
  rw [integral_eval _ _ hK0 hK]
  unfold A
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, Real.sq_sqrt h1]
  simp

/-! ### The inverse second moment of a positive polynomial with bounded logarithmic gradient -/

/-- If `P ≥ c₀ > 0` and `|∇P|² ≤ L P²`, then `E P(y + sG)^{-2} ≤ e^{3 L s²} (E P(y + sG))^{-2}`. -/
theorem inv_sq_bound (P : Pol n) {c₀ L : ℝ} (hc₀ : 0 < c₀)
    (hP : ∀ x, c₀ ≤ MvPolynomial.eval x P)
    (hL : ∀ x, ∑ m, MvPolynomial.eval x (MvPolynomial.pderiv m P) ^ 2 ≤
      L * MvPolynomial.eval x P ^ 2) (y : Fin n → ℝ) (s : ℝ) :
    ∫ x, ((MvPolynomial.eval (y + s • x) P)⁻¹) ^ 2 ∂gaussVec n ≤
      Real.exp (3 * L * s ^ 2) *
        ((∫ x, MvPolynomial.eval (y + s • x) P ∂gaussVec n)⁻¹) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 < K ∧ (lap ^ K) P = 0 :=
    ⟨P.totalDegree + 1, Nat.succ_pos _, lap_pow_eq_zero (Nat.lt_succ_self _)⟩
  have hKm : ∀ m, (lap ^ K) (MvPolynomial.pderiv m P) = 0 := fun m => by
    rw [lap_pow_pderiv, hK, map_zero]
  -- the heat flow stays above `c₀`
  have hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, c₀ ≤ A y s K P t x := by
    intro t ht x
    rw [A_eq_integral hK0 hK ht x]
    calc c₀ = ∫ _, c₀ ∂gaussVec n := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integrable_eval _ _ P) fun z => hP _
  -- and keeps the logarithmic gradient bound
  have hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2 ≤ L * A y s K P t x ^ 2 := by
    intro t ht x
    obtain ⟨a, ha⟩ : ∃ a, a = A y s K P t x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin n → ℝ, b = fun m => A y s K (MvPolynomial.pderiv m P) t x :=
      ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : (Fin n → ℝ) → Fin n → ℝ, w = fun z =>
      (y + (s * t) • x) + (s * Real.sqrt (1 - t ^ 2)) • z := ⟨_, rfl⟩
    have ha0 : 0 < a := ha ▸ lt_of_lt_of_le hc₀ (hA t ht x)
    have ha1 : a = ∫ z, MvPolynomial.eval (w z) P ∂gaussVec n := by
      rw [ha, hw, A_eq_integral hK0 hK ht x]
    have hb1 : ∀ m, b m = ∫ z, MvPolynomial.eval (w z) (MvPolynomial.pderiv m P)
        ∂gaussVec n := fun m => by
      rw [hb, hw]; exact A_eq_integral hK0 (hKm m) ht x
    have hiP : Integrable (fun z => MvPolynomial.eval (w z) P) (gaussVec n) := by
      rw [hw]; exact integrable_eval _ _ _
    have him : ∀ m, Integrable (fun z => MvPolynomial.eval (w z) (MvPolynomial.pderiv m P))
        (gaussVec n) := fun m => by rw [hw]; exact integrable_eval _ _ _
    obtain ⟨G, hG⟩ : ∃ G, G = ∑ m, b m ^ 2 := ⟨_, rfl⟩
    have hpt : ∀ z, 2 * ∑ m, b m * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) ≤
        (G / a + a * L) * MvPolynomial.eval (w z) P := by
      intro z
      have he : 0 < MvPolynomial.eval (w z) P := lt_of_lt_of_le hc₀ (hP _)
      obtain ⟨e, he'⟩ : ∃ e, e = MvPolynomial.eval (w z) P := ⟨_, rfl⟩
      rw [← he'] at he ⊢
      have h1 : ∀ m, 2 * (b m * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P)) ≤
          e / a * b m ^ 2 + a / e * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) ^ 2 := by
        intro m
        obtain ⟨d, hd⟩ : ∃ d, d = MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) := ⟨_, rfl⟩
        rw [← hd]
        have h2 : e / a * b m ^ 2 + a / e * d ^ 2 - 2 * (b m * d) =
            (e * b m - a * d) ^ 2 / (a * e) := by
          field_simp
          ring
        have h3 : 0 ≤ (e * b m - a * d) ^ 2 / (a * e) := by positivity
        linarith
      calc 2 * ∑ m, b m * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P)
          = ∑ m, 2 * (b m * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P)) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ m, (e / a * b m ^ 2 +
              a / e * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) ^ 2) :=
            Finset.sum_le_sum fun m _ => h1 m
        _ = e / a * G + a / e *
              ∑ m, MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hG]
        _ ≤ e / a * G + a / e * (L * e ^ 2) := by
            have h4 := hL (w z)
            rw [← he'] at h4
            have h5 : 0 ≤ a / e := by positivity
            linarith [mul_le_mul_of_nonneg_left h4 h5]
        _ = (G / a + a * L) * e := by field_simp
    have hint := integral_mono ((integrable_finsetSum Finset.univ fun m _ =>
      (him m).const_mul (b m)).const_mul 2) (hiP.const_mul (G / a + a * L)) hpt
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun m _ =>
      (him m).const_mul (b m)] at hint
    simp only [integral_const_mul, ← hb1, ← ha1] at hint
    have e1 : ∑ m, b m * b m = G := by rw [hG]; exact Finset.sum_congr rfl fun m _ => by ring
    have e2 : (G / a + a * L) * a = G + L * a ^ 2 := by field_simp
    rw [e1, e2] at hint
    have hfin : ∑ m, b m ^ 2 ≤ L * a ^ 2 := by rw [← hG]; linarith
    rw [hb, ha] at hfin
    exact hfin
  -- the interpolation with `Φ(u) = u^{-2}`
  have hpos : ∀ u ∈ Set.Ici c₀, (0 : ℝ) < u := fun u hu => lt_of_lt_of_le hc₀ hu
  have hinv : ∀ u ∈ Set.Ici c₀, 0 ≤ u⁻¹ ∧ u⁻¹ ≤ c₀⁻¹ := fun u hu =>
    ⟨inv_nonneg.2 (hpos u hu).le, inv_anti₀ hc₀ hu⟩
  have hc₀' : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have hΦ : ∀ u ∈ Set.Ici c₀, HasDerivAt (fun u : ℝ => u⁻¹ ^ 2) (-2 * u⁻¹ ^ 3) u := by
    intro u hu
    refine ((hasDerivAt_inv (hpos u hu).ne').pow 2).congr_deriv ?_
    have := (hpos u hu).ne'
    norm_num
    field_simp
  have hΦ' : ∀ u ∈ Set.Ici c₀, HasDerivAt (fun u : ℝ => -2 * u⁻¹ ^ 3) (6 * u⁻¹ ^ 4) u := by
    intro u hu
    refine (((hasDerivAt_inv (hpos u hu).ne').pow 3).const_mul (-2)).congr_deriv ?_
    have := (hpos u hu).ne'
    norm_num
    field_simp
    norm_num
  have hcont : ContinuousOn (fun u : ℝ => 6 * u⁻¹ ^ 4) (Set.Ici c₀) :=
    continuousOn_const.mul ((continuousOn_inv₀.mono fun u hu => (hpos u hu).ne').pow 4)
  have pgΦ : PG (fun t x => (A y s K P t x)⁻¹ ^ 2) := by
    refine PG.of_bdd (C := c₀⁻¹ ^ 2) fun t ht x => ?_
    have h := hinv _ (hA t ht x)
    rw [abs_of_nonneg (pow_nonneg h.1 2)]
    exact pow_le_pow_left₀ h.1 h.2 2
  obtain ⟨hcts, hder⟩ := interp y s K P hK (fun u => u⁻¹ ^ 2) (fun u => -2 * u⁻¹ ^ 3)
    (fun u => 6 * u⁻¹ ^ 4) (Set.Ici c₀) (2 * c₀⁻¹ ^ 3 + 6 * c₀⁻¹ ^ 4) hA hΦ hΦ' hcont pgΦ
    (fun u hu => by
      have h := hinv u hu
      have h2 : |(-2 : ℝ)| = 2 := by norm_num
      rw [abs_mul, h2, abs_of_nonneg (pow_nonneg h.1 3)]
      have h3 := pow_le_pow_left₀ h.1 h.2 3
      have h4 : 0 ≤ c₀⁻¹ ^ 4 := by positivity
      linarith)
    (fun u hu => by
      have h := hinv u hu
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg h.1 4))]
      have h3 := pow_le_pow_left₀ h.1 h.2 4
      have h4 : 0 ≤ c₀⁻¹ ^ 3 := by positivity
      linarith)
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun t => ∫ x, (A y s K P t x)⁻¹ ^ 2 ∂gaussVec n := ⟨_, rfl⟩
  have hH' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ d, HasDerivAt H d t ∧ d ≤ 6 * L * s ^ 2 * t * H t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    refine ⟨_, hH ▸ hder t ht, ?_⟩
    have hAne : ∀ x, A y s K P t x ≠ 0 := fun x => (lt_of_lt_of_le hc₀ (hA t ht' x)).ne'
    have hAc : Continuous fun x => (A y s K P t x)⁻¹ := (continuous_A P t).inv₀ hAne
    have i1 : Integrable (fun x => (A y s K P t x)⁻¹ ^ 2) (gaussVec n) :=
      pgΦ.integrable ht' (hAc.pow 2)
    have pg4 : PG (fun t x => 6 * (A y s K P t x)⁻¹ ^ 4) := by
      refine PG.of_bdd (C := 6 * c₀⁻¹ ^ 4) fun t ht x => ?_
      have h := hinv _ (hA t ht x)
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg h.1 4))]
      have h3 := pow_le_pow_left₀ h.1 h.2 4
      linarith
    have pgt : PG (fun t (_ : Fin n → ℝ) => s ^ 2 * t) := by
      refine PG.of_bdd (C := s ^ 2) fun t ht _ => ?_
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg s) ht.1)]
      exact mul_le_of_le_one_right (sq_nonneg s) ht.2
    have pgsq : PG (fun t x => ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2) := by
      refine PG.sum _ fun m => ?_
      simpa only [sq] using (pg_A (MvPolynomial.pderiv m P)).mul (pg_A (MvPolynomial.pderiv m P))
    have i2 : Integrable (fun x => s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4 *
        ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2)) (gaussVec n) :=
      (pgt.mul (pg4.mul pgsq)).integrable ht' (continuous_const.mul
        ((continuous_const.mul (hAc.pow 4)).mul
          (continuous_finsetSum _ fun m _ => (continuous_A _ t).pow 2)))
    have hmono := integral_mono i2 (i1.const_mul (6 * L * s ^ 2 * t)) fun x => by
      have hx := hgrad t ht' x
      have hne := hAne x
      have h0 : 0 ≤ s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4) := by
        have := ht.1.le
        positivity
      calc s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4 *
            ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2)
          = s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4) *
            ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2 := by ring
        _ ≤ s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4) * (L * A y s K P t x ^ 2) :=
            mul_le_mul_of_nonneg_left hx h0
        _ = 6 * L * s ^ 2 * t * (A y s K P t x)⁻¹ ^ 2 := by
            field_simp
    rw [integral_const_mul (6 * L * s ^ 2 * t)] at hmono
    rw [hH]
    exact hmono
  -- Grönwall: `t ↦ e^{-3 L s² t²} H(t)` is antitone
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-(3 * L * s ^ 2 * t ^ 2)))
      (Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * (-(6 * L * s ^ 2 * t))) t := by
    intro t
    refine HasDerivAt.exp ?_
    refine (((hasDerivAt_pow 2 t).const_mul (3 * L * s ^ 2)).neg).congr_deriv ?_
    norm_num
    ring
  have hanti : AntitoneOn (fun t => Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * H t) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · refine ContinuousOn.mul (Continuous.continuousOn ?_) (hH ▸ hcts)
      exact continuous_iff_continuousAt.2 fun t => (hexp t).continuousAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, _⟩ := hH' t ht
      exact ((hexp t).mul hd).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hd'⟩ := hH' t ht
      have hdd := ((hexp t).mul hd).deriv
      have hfun : (fun t => Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * H t) =
        (fun t => Real.exp (-(3 * L * s ^ 2 * t ^ 2))) * H := rfl
      rw [hfun, hdd]
      have he := Real.exp_pos (-(3 * L * s ^ 2 * t ^ 2))
      have : Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * (-(6 * L * s ^ 2 * t)) * H t +
          Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * d =
          Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * (d - 6 * L * s ^ 2 * t * H t) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
  have hfinal := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    zero_le_one
  simp only [one_pow, mul_one, zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero,
    one_mul] at hfinal
  have h1 : H 1 = ∫ x, ((MvPolynomial.eval (y + s • x) P)⁻¹) ^ 2 ∂gaussVec n := by
    rw [hH]
    simp only [A_one P hK0]
  have h0 : H 0 = ((∫ x, MvPolynomial.eval (y + s • x) P ∂gaussVec n)⁻¹) ^ 2 := by
    rw [hH, integral_eval y s hK0 hK]
    simp only [A_zero P (K := K) (y := y) (s := s)]
    simp
  rw [← h1, ← h0]
  have hee : Real.exp (3 * L * s ^ 2) * Real.exp (-(3 * L * s ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc H 1 = Real.exp (3 * L * s ^ 2) * (Real.exp (-(3 * L * s ^ 2)) * H 1) := by
        rw [← mul_assoc, hee, one_mul]
    _ ≤ Real.exp (3 * L * s ^ 2) * H 0 :=
        mul_le_mul_of_nonneg_left hfinal (Real.exp_pos _).le

end

section

variable {n r : ℕ}

/-! ### Iterated partial derivatives -/

/-- Iterated partial derivatives: `md p h i = ∂_{i 0} ⋯ ∂_{i (h-1)} p`. -/
def md (p : Pol n) : (h : ℕ) → (Fin h → Fin n) → Pol n
  | 0, _ => p
  | h + 1, i => MvPolynomial.pderiv (i 0) (md p h (Fin.tail i))

lemma md_cons (p : Pol n) (h : ℕ) (m : Fin n) (i : Fin h → Fin n) :
    md p (h + 1) (Fin.cons m i : Fin (h + 1) → Fin n) = MvPolynomial.pderiv m (md p h i) := by
  rw [md, Fin.cons_zero, Fin.tail_cons]

lemma md_pderiv (m : Fin n) (p : Pol n) (h : ℕ) (i : Fin h → Fin n) :
    md (MvPolynomial.pderiv m p) h i = MvPolynomial.pderiv m (md p h i) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [md, md, ih, pderiv_comm]

lemma sum_md_succ (p : Pol n) (h : ℕ) (f : Pol n → ℝ) :
    ∑ i : Fin (h + 1) → Fin n, f (md p (h + 1) i) =
      ∑ i : Fin h → Fin n, ∑ m, f (MvPolynomial.pderiv m (md p h i)) := by
  rw [← (Fin.consEquiv fun _ : Fin (h + 1) => Fin n).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
    congrArg f (md_cons p h m i)

lemma totalDegree_md_le {d : ℕ} {p : Pol n} (hp : p.totalDegree ≤ d) (h : ℕ)
    (i : Fin h → Fin n) : (md p h i).totalDegree ≤ d - h := by
  induction h with
  | zero => simpa [md] using hp
  | succ h ih =>
    rw [md]
    by_cases h0 : d - h = 0
    · rw [pderiv_eq_zero _ (Nat.le_zero.1 (h0 ▸ ih (Fin.tail i)))]
      simp
    · refine totalDegree_pderiv_le _ ((ih (Fin.tail i)).trans ?_)
      omega

lemma md_eq_zero {d : ℕ} {p : Pol n} (hp : p.totalDegree ≤ d) (i : Fin (d + 1) → Fin n) :
    md p (d + 1) i = 0 := by
  rw [md]
  refine pderiv_eq_zero _ (Nat.le_zero.1 ?_)
  simpa using totalDegree_md_le hp d (Fin.tail i)

open scoped ContDiff in
lemma contDiff_eval (p : Pol n) : ContDiff ℝ ∞ (fun z : Fin n → ℝ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℝ i)

lemma fderiv_eval (p : Pol n) (x : Fin n → ℝ) (m : Fin n) :
    fderiv ℝ (fun z : Fin n → ℝ => MvPolynomial.eval z p) x (Pi.single m 1) =
      MvPolynomial.eval x (MvPolynomial.pderiv m p) := by
  have hf : HasFDerivAt (fun z : Fin n → ℝ => MvPolynomial.eval z p)
      (fderiv ℝ (fun z : Fin n → ℝ => MvPolynomial.eval z p) x) x :=
    ((contDiff_eval p).differentiable (by simp) x).hasFDerivAt
  have hc : HasDerivAt (fun r : ℝ => x + r • (Pi.single m 1 : Fin n → ℝ)) (Pi.single m 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single m 1 : Fin n → ℝ)).const_add x
  have h1 := hf.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have h2 := hasDerivAt_eval p (c := fun r : ℝ => x + r • (Pi.single m 1 : Fin n → ℝ))
    (c' := Pi.single m 1) (t := 0) fun i => (hasDerivAt_pi.1 hc) i
  rw [h1.unique h2]
  simp [Pi.single_apply]

lemma iteratedFDeriv_eval (p : Pol n) (h : ℕ) (x : Fin n → ℝ) (i : Fin h → Fin n) :
    iteratedFDeriv ℝ h (fun z : Fin n → ℝ => MvPolynomial.eval z p) x
      (fun l => Pi.single (i l) 1) = MvPolynomial.eval x (md p h i) := by
  induction h generalizing x with
  | zero => simp [md]
  | succ h ih =>
    have hd : DifferentiableAt ℝ
        (iteratedFDeriv ℝ h fun z : Fin n → ℝ => MvPolynomial.eval z p) x :=
      (contDiff_eval p).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top h) x
    have hfun : (fun y => iteratedFDeriv ℝ h (fun z : Fin n → ℝ => MvPolynomial.eval z p) y
        (Fin.tail fun l => (Pi.single (i l) 1 : Fin n → ℝ))) =
        fun y => MvPolynomial.eval y (md p h (Fin.tail i)) :=
      funext fun y => ih y (Fin.tail i)
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply hd, hfun,
      fderiv_eval, md]

/-! ### The jet energy as a polynomial -/

lemma frobSq_eq (F : PolyMap n r) (h : ℕ) (x : Fin n → ℝ) :
    frobSq F h x = ∑ j, ∑ i : Fin h → Fin n, MvPolynomial.eval x (md (F j) h i) ^ 2 := by
  unfold frobSq derivApply
  simp only [iteratedFDeriv_eval]

lemma frobSq_nonneg (F : PolyMap n r) (h : ℕ) (x : Fin n → ℝ) : 0 ≤ frobSq F h x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The jet energy `J_F` as a polynomial. -/
def Jp (F : PolyMap n r) (q : ℕ) (v : ℝ) : Pol n :=
  ∑ h ∈ Finset.range (q + 1), MvPolynomial.C (v ^ h / (h.factorial : ℝ)) *
    ∑ a : Fin r × (Fin h → Fin n), md (F a.1) h a.2 ^ 2

lemma eval_Jp (F : PolyMap n r) (q : ℕ) (v : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (Jp F q v) = jet F q v x := by
  unfold Jp jet
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_sum, frobSq_eq, Fintype.sum_prod_type]
  simp only [map_pow]

lemma jet_nonneg (F : PolyMap n r) (q : ℕ) {v : ℝ} (hv : 0 < v) (x : Fin n → ℝ) :
    0 ≤ jet F q v x :=
  Finset.sum_nonneg fun h _ => mul_nonneg (by positivity) (frobSq_nonneg F h x)

/-! ### The logarithmic gradient of the jet energy -/

lemma frobSq_succ (F : PolyMap n r) (h : ℕ) (x : Fin n → ℝ) :
    ∑ m, ∑ a : Fin r × (Fin h → Fin n),
      MvPolynomial.eval x (MvPolynomial.pderiv m (md (F a.1) h a.2)) ^ 2 =
      frobSq F (h + 1) x := by
  rw [Finset.sum_comm, frobSq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (sum_md_succ (F j) h fun p => MvPolynomial.eval x p ^ 2).symm

lemma shift_bound (F : PolyMap n r) {q : ℕ} (hF : F.DegLE q) {v : ℝ} (hv : 0 < v)
    (x : Fin n → ℝ) :
    ∑ h ∈ Finset.range (q + 1), v ^ h / (h.factorial : ℝ) * frobSq F (h + 1) x ≤
      q / v * jet F q v x := by
  have h0 : frobSq F (q + 1) x = 0 := by
    rw [frobSq_eq]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    rw [md_eq_zero (hF j)]
    simp
  unfold jet
  rw [Finset.sum_range_succ, h0, mul_zero, add_zero, Finset.sum_range_succ', mul_add,
    Finset.mul_sum]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun h hh => ?_) ?_
  · have hq : (h + 1 : ℝ) ≤ q := by exact_mod_cast Finset.mem_range.1 hh
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (frobSq_nonneg F (h + 1) x)
    have hf : ((h + 1).factorial : ℝ) = (h + 1 : ℝ) * (h.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk : (0 : ℝ) < h + 1 := by positivity
    have hk2 : (0 : ℝ) < h.factorial := by positivity
    have e : (q : ℝ) / v * (v ^ (h + 1) / ((h + 1).factorial : ℝ)) =
        q / (h + 1) * (v ^ h / (h.factorial : ℝ)) := by
      rw [hf]
      field_simp
      ring
    rw [e]
    exact le_mul_of_one_le_left (by positivity) ((one_le_div hk).2 hq)
  · have := frobSq_nonneg F 0 x
    positivity

/-- `|∇J_F|² ≤ (4q/v) J_F²`. -/
lemma grad_Jp (F : PolyMap n r) {q : ℕ} (hF : F.DegLE q) {v : ℝ} (hv : 0 < v) (x : Fin n → ℝ) :
    ∑ m, MvPolynomial.eval x (MvPolynomial.pderiv m (Jp F q v)) ^ 2 ≤
      4 * (q / v) * MvPolynomial.eval x (Jp F q v) ^ 2 := by
  have hJ : 0 ≤ jet F q v x := jet_nonneg F q hv x
  have h1 : ∀ m, MvPolynomial.eval x (MvPolynomial.pderiv m (Jp F q v)) =
      2 * ∑ h ∈ Finset.range (q + 1), v ^ h / (h.factorial : ℝ) *
        ∑ a : Fin r × (Fin h → Fin n), MvPolynomial.eval x (md (F a.1) h a.2) *
          MvPolynomial.eval x (MvPolynomial.pderiv m (md (F a.1) h a.2)) := by
    intro m
    unfold Jp
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, map_sum, map_sum, mul_left_comm,
      Finset.mul_sum (a := (2 : ℝ))]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.pderiv_pow]
    simp
    ring
  have h2 : ∀ m, MvPolynomial.eval x (MvPolynomial.pderiv m (Jp F q v)) ^ 2 ≤
      4 * (jet F q v x * ∑ h ∈ Finset.range (q + 1), v ^ h / (h.factorial : ℝ) *
        ∑ a : Fin r × (Fin h → Fin n),
          MvPolynomial.eval x (MvPolynomial.pderiv m (md (F a.1) h a.2)) ^ 2) := by
    intro m
    have h3 : (∑ h ∈ Finset.range (q + 1), v ^ h / (h.factorial : ℝ) *
        ∑ a : Fin r × (Fin h → Fin n), MvPolynomial.eval x (md (F a.1) h a.2) *
          MvPolynomial.eval x (MvPolynomial.pderiv m (md (F a.1) h a.2))) ^ 2 ≤
        (∑ h ∈ Finset.range (q + 1), v ^ h / (h.factorial : ℝ) * frobSq F h x) *
        ∑ h ∈ Finset.range (q + 1), v ^ h / (h.factorial : ℝ) *
          ∑ a : Fin r × (Fin h → Fin n),
            MvPolynomial.eval x (MvPolynomial.pderiv m (md (F a.1) h a.2)) ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun h _ => ?_) (fun h _ => ?_)
        fun h _ => ?_
      · exact mul_nonneg (by positivity) (frobSq_nonneg F h x)
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · have h4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × (Fin h → Fin n)))
          (fun a => MvPolynomial.eval x (md (F a.1) h a.2))
          (fun a => MvPolynomial.eval x (MvPolynomial.pderiv m (md (F a.1) h a.2)))
        have h5 : ∑ a : Fin r × (Fin h → Fin n), MvPolynomial.eval x (md (F a.1) h a.2) ^ 2 =
            frobSq F h x := by rw [frobSq_eq, Fintype.sum_prod_type]
        rw [h5] at h4
        rw [mul_pow]
        calc _ ≤ (v ^ h / (h.factorial : ℝ)) ^ 2 * _ :=
              mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
          _ = _ := by ring
    rw [h1, mul_pow]
    have h6 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h6]
    exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  calc ∑ m, MvPolynomial.eval x (MvPolynomial.pderiv m (Jp F q v)) ^ 2
      ≤ ∑ m, 4 * (jet F q v x * ∑ h ∈ Finset.range (q + 1), v ^ h / (h.factorial : ℝ) *
        ∑ a : Fin r × (Fin h → Fin n),
          MvPolynomial.eval x (MvPolynomial.pderiv m (md (F a.1) h a.2)) ^ 2) :=
        Finset.sum_le_sum fun m _ => h2 m
    _ = 4 * (jet F q v x * ∑ h ∈ Finset.range (q + 1), v ^ h / (h.factorial : ℝ) *
          frobSq F (h + 1) x) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.mul_sum, frobSq_succ]
    _ ≤ 4 * (jet F q v x * (q / v * jet F q v x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (shift_bound F hF hv x) hJ)
          (by norm_num)
    _ = 4 * (q / v) * MvPolynomial.eval x (Jp F q v) ^ 2 := by rw [eval_Jp]; ring

/-! ### The jet energy of a nonzero map is bounded below -/

lemma exists_pderiv_ne_zero {p : Pol n} (hp : p.totalDegree ≠ 0) :
    ∃ m, MvPolynomial.pderiv m p ≠ 0 := by
  classical
  rw [Ne, MvPolynomial.totalDegree_eq_zero_iff] at hp
  push Not at hp
  obtain ⟨s, hs, m, hm⟩ := hp
  refine ⟨m, fun h => ?_⟩
  have h1 := congrArg (MvPolynomial.coeff (s - Finsupp.single m 1)) h
  rw [MvPolynomial.coeff_pderiv, Finsupp.sub_add_single_one_cancel hm,
    MvPolynomial.coeff_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact MvPolynomial.mem_support_iff.1 hs h2
  · have h3 : (0 : ℝ) < ((s - Finsupp.single m 1 : Fin n →₀ ℕ) m : ℝ) + 1 := by positivity
    exact h3.ne' h2

/-- Some iterated partial derivative of a nonzero polynomial is a nonzero constant. -/
lemma exists_md_const (d : ℕ) : ∀ p : Pol n, p ≠ 0 → p.totalDegree ≤ d →
    ∃ h ≤ d, ∃ i : Fin h → Fin n, ∃ c : ℝ, c ≠ 0 ∧ md p h i = MvPolynomial.C c := by
  have hbase : ∀ p : Pol n, p ≠ 0 → p.totalDegree = 0 →
      ∃ c : ℝ, c ≠ 0 ∧ p = MvPolynomial.C c := by
    intro p hp hd
    have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hd
    exact ⟨_, fun h0 => hp (by rw [h, h0, map_zero]), h⟩
  induction d with
  | zero =>
    intro p hp hd
    obtain ⟨c, hc, he⟩ := hbase p hp (Nat.le_zero.1 hd)
    exact ⟨0, le_rfl, Fin.elim0, c, hc, he⟩
  | succ d ih =>
    intro p hp hd
    by_cases h0 : p.totalDegree = 0
    · obtain ⟨c, hc, he⟩ := hbase p hp h0
      exact ⟨0, Nat.zero_le _, Fin.elim0, c, hc, he⟩
    · obtain ⟨m, hm⟩ := exists_pderiv_ne_zero h0
      obtain ⟨h, hh, i, c, hc, he⟩ := ih _ hm (totalDegree_pderiv_le m hd)
      exact ⟨h + 1, Nat.succ_le_succ hh, Fin.cons m i, c, hc, by rw [md_cons, ← md_pderiv, he]⟩

lemma exists_lower (F : PolyMap n r) {q : ℕ} (hF : F.DegLE q) (hF0 : F ≠ 0) {v : ℝ}
    (hv : 0 < v) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x, c₀ ≤ MvPolynomial.eval x (Jp F q v) := by
  obtain ⟨j, hj⟩ : ∃ j, F j ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (funext h)
  obtain ⟨h, hh, i, c, hc, he⟩ := exists_md_const q (F j) hj (hF j)
  refine ⟨v ^ h / (h.factorial : ℝ) * c ^ 2, by positivity, fun x => ?_⟩
  rw [eval_Jp]
  unfold jet
  have h1 : c ^ 2 ≤ frobSq F h x := by
    rw [frobSq_eq]
    calc c ^ 2 = MvPolynomial.eval x (md (F j) h i) ^ 2 := by rw [he, MvPolynomial.eval_C]
      _ ≤ ∑ i : Fin h → Fin n, MvPolynomial.eval x (md (F j) h i) ^ 2 :=
          Finset.single_le_sum (f := fun i => MvPolynomial.eval x (md (F j) h i) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => ∑ i : Fin h → Fin n, MvPolynomial.eval x (md (F j) h i) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  calc v ^ h / (h.factorial : ℝ) * c ^ 2 ≤ v ^ h / (h.factorial : ℝ) * frobSq F h x :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := Finset.single_le_sum (f := fun h => v ^ h / (h.factorial : ℝ) * frobSq F h x)
        (fun k _ => mul_nonneg (by positivity) (frobSq_nonneg F k x))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hh))

end

section

variable {n r : ℕ} {y : Fin n → ℝ} {s : ℝ}

/-! ### Gaussian expectation as a linear functional on polynomials -/

/-- `E p(y + s G)` as a linear functional of `p`. -/
def Ex (y : Fin n → ℝ) (s : ℝ) : Pol n →ₗ[ℝ] ℝ where
  toFun p := ∫ x, MvPolynomial.eval (y + s • x) p ∂gaussVec n
  map_add' p q := by
    simp only [map_add]
    exact integral_add (integrable_eval y s p) (integrable_eval y s q)
  map_smul' c p := by
    simp only [MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _

lemma Ex_apply (p : Pol n) : Ex y s p = ∫ x, MvPolynomial.eval (y + s • x) p ∂gaussVec n := rfl

lemma Ex_C_mul (c : ℝ) (p : Pol n) : Ex y s (MvPolynomial.C c * p) = c * Ex y s p := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

lemma Ex_sq_nonneg (p : Pol n) : 0 ≤ Ex y s (p ^ 2) := by
  rw [Ex_apply]
  refine integral_nonneg fun x => ?_
  simp only [map_pow]
  exact sq_nonneg _

/-- Integration by parts for polynomials: `E[(X_m - y_m) p(X)] = s² E[∂_m p(X)]`,
`X = y + s G`. -/
lemma Ex_X_mul (m : Fin n) (p : Pol n) :
    Ex y s ((MvPolynomial.X m - MvPolynomial.C (y m)) * p) =
      s ^ 2 * Ex y s (MvPolynomial.pderiv m p) := by
  have hd : ∀ x r, HasDerivAt
      (fun r => MvPolynomial.eval (y + s • Function.update x m r) p)
      (s * MvPolynomial.eval (y + s • Function.update x m r) (MvPolynomial.pderiv m p)) r := by
    intro x r
    have h := hasDerivAt_A_update (y := y) (s := s) (K := 1) p 1 x m r
    simp only [A_one _ one_pos, mul_one] at h
    exact h
  have hi : Integrable (fun x : Fin n → ℝ => x m * MvPolynomial.eval (y + s • x) p)
      (gaussVec n) := by
    have h := ((PG.coord m).mul (pg_eval y s p)).integrable (t := 1) ⟨zero_le_one, le_rfl⟩
      ((continuous_apply m).mul ((MvPolynomial.continuous_eval _).comp
        (continuous_const.add (continuous_id.const_smul (s * 1)))))
    simpa only [mul_one] using h
  have h := ibp m (φ := fun x => MvPolynomial.eval (y + s • x) p)
    (φ' := fun x => s * MvPolynomial.eval (y + s • x) (MvPolynomial.pderiv m p)) hd
    (integrable_eval y s p) hi ((integrable_eval y s _).const_mul s)
  rw [Ex_apply, Ex_apply]
  calc ∫ x, MvPolynomial.eval (y + s • x) ((MvPolynomial.X m - MvPolynomial.C (y m)) * p)
        ∂gaussVec n
      = ∫ x, s * (x m * MvPolynomial.eval (y + s • x) p) ∂gaussVec n := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
    _ = s ^ 2 * ∫ x, MvPolynomial.eval (y + s • x) (MvPolynomial.pderiv m p) ∂gaussVec n := by
        rw [integral_const_mul, h, integral_const_mul]
        ring

/-! ### The Ornstein–Uhlenbeck operator and the reverse Poincaré inequality -/

/-- `s²` times the negative Ornstein–Uhlenbeck generator centred at `y`:
`f ↦ ∑_m (X_m - y_m) ∂_m f - s² Δ f`. -/
def ou (y : Fin n → ℝ) (s : ℝ) (f : Pol n) : Pol n :=
  ∑ m, (MvPolynomial.X m - MvPolynomial.C (y m)) * MvPolynomial.pderiv m f -
    MvPolynomial.C (s ^ 2) * lap f

lemma Ex_mul_ou (g f : Pol n) :
    Ex y s (g * ou y s f) =
      s ^ 2 * ∑ m, Ex y s (MvPolynomial.pderiv m g * MvPolynomial.pderiv m f) := by
  have e : g * ou y s f = ∑ m, (MvPolynomial.X m - MvPolynomial.C (y m)) *
      (g * MvPolynomial.pderiv m f) - MvPolynomial.C (s ^ 2) * (g * lap f) := by
    unfold ou
    rw [mul_sub, Finset.mul_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun m _ => by ring) (by ring)
  rw [e, map_sub, map_sum, Ex_C_mul]
  simp only [Ex_X_mul, MvPolynomial.pderiv_mul, map_add]
  rw [lap_apply, Finset.mul_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma pderiv_ou (i : Fin n) (f : Pol n) :
    MvPolynomial.pderiv i (ou y s f) =
      ou y s (MvPolynomial.pderiv i f) + MvPolynomial.pderiv i f := by
  have h : ∀ m, MvPolynomial.pderiv i ((MvPolynomial.X m - MvPolynomial.C (y m)) *
      MvPolynomial.pderiv m f) = (MvPolynomial.X m - MvPolynomial.C (y m)) *
      MvPolynomial.pderiv m (MvPolynomial.pderiv i f) +
        if m = i then MvPolynomial.pderiv m f else 0 := by
    intro m
    rw [MvPolynomial.pderiv_mul, map_sub, MvPolynomial.pderiv_C, sub_zero, pderiv_comm i m]
    by_cases hm : m = i
    · subst hm
      rw [MvPolynomial.pderiv_X_self, if_pos rfl]
      ring
    · rw [MvPolynomial.pderiv_X_of_ne hm, if_neg hm]
      ring
  unfold ou
  rw [map_sub, map_sum, MvPolynomial.pderiv_C_mul, ← lap_pderiv]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Reverse Poincaré inequality: `s² E|∇f(X)|² ≤ d E f(X)²` for `deg f ≤ d`. -/
theorem reverse_poincare (d : ℕ) : ∀ f : Pol n, f.totalDegree ≤ d →
    s ^ 2 * ∑ i, Ex y s (MvPolynomial.pderiv i f ^ 2) ≤ d * Ex y s (f ^ 2) := by
  induction d with
  | zero =>
    intro f hf
    simp [pderiv_eq_zero _ (Nat.le_zero.1 hf)]
  | succ d ih =>
    intro f hf
    obtain ⟨E, hE⟩ : ∃ E, E = s ^ 2 * ∑ i, Ex y s (MvPolynomial.pderiv i f ^ 2) := ⟨_, rfl⟩
    have h1 : Ex y s (f * ou y s f) = E := by
      rw [Ex_mul_ou, hE]
      simp only [sq]
    have e1 : Ex y s (ou y s f ^ 2) = s ^ 2 * ∑ i, Ex y s
        (MvPolynomial.pderiv i f * ou y s (MvPolynomial.pderiv i f)) + E := by
      rw [sq, Ex_mul_ou, hE, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pderiv_ou, ← map_add]
      congr 1
      ring
    have e2 : ∑ i, Ex y s (MvPolynomial.pderiv i f * ou y s (MvPolynomial.pderiv i f)) ≤
        ∑ i, d * Ex y s (MvPolynomial.pderiv i f ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Ex_mul_ou]
      have := ih (MvPolynomial.pderiv i f) (totalDegree_pderiv_le i hf)
      simpa only [sq] using this
    have h2 : Ex y s (ou y s f ^ 2) ≤ (d + 1) * E := by
      have e3 := mul_le_mul_of_nonneg_left e2 (sq_nonneg s)
      rw [← Finset.mul_sum, mul_left_comm, ← hE] at e3
      rw [e1]
      linarith
    have h3 := Ex_sq_nonneg (y := y) (s := s)
      (MvPolynomial.C ((d : ℝ) + 1) * f - ou y s f)
    have e4 : (MvPolynomial.C ((d : ℝ) + 1) * f - ou y s f) ^ 2 =
        MvPolynomial.C (((d : ℝ) + 1) ^ 2) * f ^ 2 -
          MvPolynomial.C (2 * ((d : ℝ) + 1)) * (f * ou y s f) + ou y s f ^ 2 := by
      have hC2 : (MvPolynomial.C (2 : ℝ) : Pol n) = 2 := map_ofNat _ 2
      rw [map_pow, map_mul, hC2]
      ring
    rw [e4, map_add, map_sub, Ex_C_mul, Ex_C_mul, h1] at h3
    have hd : (0 : ℝ) < d + 1 := by positivity
    have h4 : ((d : ℝ) + 1) * E ≤ (d + 1) * ((d + 1) * Ex y s (f ^ 2)) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hd
    rw [hE] at h5
    push_cast
    exact h5

/-- `s^{2h} E‖D^h f(X)‖² ≤ q (q-1) ⋯ (q-h+1) E f(X)²` for `deg f ≤ q`. -/
lemma iterated_bound (q : ℕ) {f : Pol n} (hf : f.totalDegree ≤ q) (h : ℕ) :
    (s ^ 2) ^ h * ∑ i : Fin h → Fin n, Ex y s (md f h i ^ 2) ≤
      q.descFactorial h * Ex y s (f ^ 2) := by
  induction h with
  | zero => simp [md]
  | succ h ih =>
    rw [sum_md_succ f h fun p => Ex y s (p ^ 2), pow_succ, mul_assoc, Finset.mul_sum]
    have h1 : ∑ i : Fin h → Fin n, s ^ 2 * ∑ m, Ex y s (MvPolynomial.pderiv m (md f h i) ^ 2) ≤
        ∑ i : Fin h → Fin n, ((q - h : ℕ) : ℝ) * Ex y s (md f h i ^ 2) :=
      Finset.sum_le_sum fun i _ => reverse_poincare (q - h) _ (totalDegree_md_le hf h i)
    rw [← Finset.mul_sum (a := ((q - h : ℕ) : ℝ))] at h1
    calc _ ≤ (s ^ 2) ^ h * (((q - h : ℕ) : ℝ) * ∑ i : Fin h → Fin n, Ex y s (md f h i ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((q - h : ℕ) : ℝ) * ((s ^ 2) ^ h * ∑ i : Fin h → Fin n, Ex y s (md f h i ^ 2)) := by
          ring
      _ ≤ ((q - h : ℕ) : ℝ) * (q.descFactorial h * Ex y s (f ^ 2)) :=
          mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ = _ := by rw [Nat.descFactorial_succ]; push_cast; ring

/-- `E J_F(X) ≤ 2^q E‖F(X)‖²`. -/
lemma Ex_Jp_le (F : PolyMap n r) {q : ℕ} (hF : F.DegLE q) (y : Fin n → ℝ) (s : ℝ) :
    Ex y s (Jp F q (s ^ 2)) ≤ 2 ^ q * Ex y s (∑ j, F j ^ 2) := by
  unfold Jp
  rw [map_sum]
  have h1 : ∀ h ∈ Finset.range (q + 1), Ex y s (MvPolynomial.C ((s ^ 2) ^ h /
      (h.factorial : ℝ)) * ∑ a : Fin r × (Fin h → Fin n), md (F a.1) h a.2 ^ 2) ≤
      (q.choose h : ℝ) * Ex y s (∑ j, F j ^ 2) := by
    intro h _
    rw [Ex_C_mul, map_sum, Fintype.sum_prod_type, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 := iterated_bound (y := y) (s := s) q (hF j) h
    have hfac : (0 : ℝ) < h.factorial := by positivity
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
    push_cast at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hfac]
    linarith
  calc _ ≤ ∑ h ∈ Finset.range (q + 1), (q.choose h : ℝ) * Ex y s (∑ j, F j ^ 2) :=
        Finset.sum_le_sum h1
    _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        rfl

lemma momentM_eq (F : PolyMap n r) (v : ℝ) (u : Fin n → ℝ) :
    momentM F v u = Ex u (Real.sqrt v) (∑ j, F j ^ 2) := by
  rw [Ex_apply]
  unfold momentM sqNorm PolyMap.eval
  simp only [map_sum, map_pow]

end

end

end GaussMixGated.ExactReal.JetMomentsProof

open MeasureTheory GaussMixGated.ExactReal GaussMixGated.ExactReal.JetMomentsProof

theorem solution {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (hF0 : F ≠ 0)
    (v : ℝ) (hv : 0 < v) (u : Fin n → ℝ) :
    momentM F v u ≤ ∫ g, jet F q v (u + Real.sqrt v • g) ∂gaussVec n ∧
    ∫ g, jet F q v (u + Real.sqrt v • g) ∂gaussVec n ≤ 2 ^ q * momentM F v u ∧
    ∫⁻ g, ENNReal.ofReal ((jet F q v (u + Real.sqrt v • g))⁻¹ ^ 2) ∂gaussVec n ≤
      ENNReal.ofReal (Real.exp (12 * q) / momentM F v u ^ 2) := by
  have hs : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hM := momentM_eq F v u
  simp only [← eval_Jp]
  obtain ⟨c₀, hc₀, hlow⟩ := exists_lower F hF hF0 hv
  have hpos : ∀ x, 0 < MvPolynomial.eval x (Jp F q v) := fun x => lt_of_lt_of_le hc₀ (hlow x)
  -- the moment is at most the mean jet energy: the zeroth term of the jet
  have h1 : momentM F v u ≤ ∫ g, MvPolynomial.eval (u + Real.sqrt v • g) (Jp F q v)
      ∂gaussVec n := by
    rw [hM, Ex_apply]
    refine integral_mono (integrable_eval _ _ _) (integrable_eval _ _ _) fun x => ?_
    have h0 : ∀ z, MvPolynomial.eval z (∑ j, F j ^ 2) = frobSq F 0 z := by
      intro z
      rw [frobSq_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [md]
    simp only [h0, eval_Jp]
    unfold jet
    have h3 := Finset.single_le_sum
      (f := fun h => v ^ h / (h.factorial : ℝ) * frobSq F h (u + Real.sqrt v • x))
      (fun k _ => mul_nonneg (by positivity) (frobSq_nonneg F k _))
      (Finset.mem_range.2 (Nat.succ_pos q))
    simpa using h3
  have h2 : ∫ g, MvPolynomial.eval (u + Real.sqrt v • g) (Jp F q v) ∂gaussVec n ≤
      2 ^ q * momentM F v u := by
    have h := Ex_Jp_le F hF u (Real.sqrt v)
    rw [hs, ← hM] at h
    exact h
  refine ⟨h1, h2, ?_⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ g, MvPolynomial.eval (u + Real.sqrt v • g) (Jp F q v)
      ∂gaussVec n := ⟨_, rfl⟩
  have hI0 : c₀ ≤ I := by
    rw [hI]
    calc c₀ = ∫ _, c₀ ∂gaussVec n := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integrable_eval _ _ _) fun z => hlow _
  rw [← hI] at h1 h2
  have hM0 : 0 < momentM F v u := by
    have h : 0 < 2 ^ q * momentM F v u := lt_of_lt_of_le hc₀ (hI0.trans h2)
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h
  have hcont : Continuous fun g : Fin n → ℝ =>
      (MvPolynomial.eval (u + Real.sqrt v • g) (Jp F q v))⁻¹ ^ 2 :=
    (((MvPolynomial.continuous_eval _).comp
      (continuous_const.add (continuous_id.const_smul (Real.sqrt v)))).inv₀
        fun g => (hpos _).ne').pow 2
  have hint : Integrable (fun g : Fin n → ℝ =>
      (MvPolynomial.eval (u + Real.sqrt v • g) (Jp F q v))⁻¹ ^ 2) (gaussVec n) := by
    refine (integrable_const (c₀⁻¹ ^ 2)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_nonneg.2 (hpos _).le) (inv_anti₀ hc₀ (hlow _)) 2
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun g => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := inv_sq_bound (Jp F q v) hc₀ hlow (grad_Jp F hF hv) u (Real.sqrt v)
  rw [← hI, hs] at h4
  have e : 3 * (4 * ((q : ℝ) / v)) * v = 12 * q := by
    field_simp
    ring
  rw [e] at h4
  refine h4.trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (inv_nonneg.2 (hM0.le.trans h1)) (inv_anti₀ hM0 h1) 2
