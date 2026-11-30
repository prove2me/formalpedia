-- Prove2me | solution 1 for BourgainUnion.Euclidean.Route.heat_resolvent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:45.745691+00:00
-- url     : https://prove2.me/submissions/654d3f2e-a98d-468e-91a7-c0d8afb95791

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Definitions.hex_ea.hex_bb.Def_BourgainUnion_Euclidean_GraphModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

open Matrix BourgainUnion.Euclidean

namespace HEATaux

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- spectral data of a real symmetric matrix -/
lemma spectral_exists (S : Matrix B B ℝ) (hS : S.IsHermitian) :
    ∃ U : Matrix B B ℝ, ∃ lam : B → ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      S = U * diagonal lam * Uᵀ := by
  have h := hS.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at h
  refine ⟨(hS.eigenvectorUnitary : Matrix B B ℝ), hS.eigenvalues, ?_, ?_, ?_⟩
  · have := Unitary.coe_mul_star_self hS.eigenvectorUnitary
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using this
  · have := Unitary.coe_star_mul_self hS.eigenvectorUnitary
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using this
  · conv_lhs => rw [h]
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    congr 2

/-- The matrix `U diag(μ) Uᵀ`. -/
def E (U : Matrix B B ℝ) (μ : B → ℝ) : Matrix B B ℝ := U * diagonal μ * Uᵀ

lemma E_apply (U : Matrix B B ℝ) (μ : B → ℝ) (b c : B) :
    E U μ b c = ∑ k, U b k * μ k * U c k := by
  simp [E, Matrix.mul_apply, Matrix.diagonal]

lemma E_mul (U : Matrix B B ℝ) (hU : Uᵀ * U = 1) (μ ν : B → ℝ) :
    E U μ * E U ν = E U (fun k => μ k * ν k) := by
  simp only [E]
  calc U * diagonal μ * Uᵀ * (U * diagonal ν * Uᵀ)
      = U * diagonal μ * (Uᵀ * U) * diagonal ν * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal μ * diagonal ν) * Uᵀ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [diagonal_mul_diagonal]

lemma E_add (U : Matrix B B ℝ) (μ ν : B → ℝ) :
    E U μ + E U ν = E U (fun k => μ k + ν k) := by
  simp only [E, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma E_one (U : Matrix B B ℝ) (hU : U * Uᵀ = 1) : E U (fun _ => 1) = 1 := by
  simp only [E]
  rw [show diagonal (fun _ : B => (1:ℝ)) = 1 from rfl, Matrix.mul_one, hU]

lemma E_transpose (U : Matrix B B ℝ) (μ : B → ℝ) : (E U μ)ᵀ = E U μ := by
  simp [E, Matrix.transpose_mul, Matrix.mul_assoc]

/-- quadratic form of `E` on Hilbert-valued vectors -/
lemma E_quad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Matrix B B ℝ) (μ : B → ℝ) (y : B → H) :
    ∑ b, ∑ c, E U μ b c * @inner ℝ _ _ (y b) (y c) =
      ∑ k, μ k * ‖∑ b, U b k • y b‖ ^ 2 := by
  have hn : ∀ k, ‖∑ b, U b k • y b‖ ^ 2 = ∑ b, ∑ c, U b k * U c k * @inner ℝ _ _ (y b) (y c) := by
    intro k
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [inner_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hn, E_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ b, ∑ c, ∑ k, U b k * μ k * U c k * @inner ℝ _ _ (y b) (y c)
      = ∑ b, ∑ k, ∑ c, U b k * μ k * U c k * @inner ℝ _ _ (y b) (y c) :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    _ = ∑ k, ∑ b, ∑ c, U b k * μ k * U c k * @inner ℝ _ _ (y b) (y c) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun c _ => ?_)))
        ring

/-- laplacian as degree minus adjacency -/
lemma laplacian_eq (w : B → B → ℝ) (hw0 : ∀ b, w b b = 0) :
    laplacian w = diagonal (fun b => ∑ j, w b j) - Matrix.of w := by
  ext b c
  by_cases h : b = c
  · subst h; simp [laplacian, hw0]
  · simp [laplacian, h]

/-- Dirichlet form identity -/
lemma laplacian_quad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : B → B → ℝ) (hw0 : ∀ b, w b b = 0) (hws : ∀ b c, w b c = w c b) (z : B → H) :
    ∑ b, ∑ c, laplacian w b c * @inner ℝ _ _ (z b) (z c) =
      (1/2) * ∑ b, ∑ c, w b c * ‖z b - z c‖ ^ 2 := by
  have h1 : ∀ b c, ‖z b - z c‖ ^ 2 = ‖z b‖^2 + ‖z c‖^2 - 2 * @inner ℝ _ _ (z b) (z c) := by
    intro b c
    rw [@norm_sub_sq_real]; ring
  set A := ∑ b, ∑ c, w b c * ‖z b‖ ^ 2
  set A' := ∑ b, ∑ c, w b c * ‖z c‖ ^ 2
  set C := ∑ b, ∑ c, w b c * @inner ℝ _ _ (z b) (z c)
  have hAA : A' = A := by
    simp only [A, A']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
    rw [hws]
  have hR : ∑ b, ∑ c, w b c * ‖z b - z c‖ ^ 2 = A + A' - 2 * C := by
    simp only [A, A', C, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
    rw [h1]; ring
  have hL : ∑ b, ∑ c, laplacian w b c * @inner ℝ _ _ (z b) (z c) = A - C := by
    rw [laplacian_eq w hw0]
    simp only [A, C, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_mul, real_inner_self_eq_norm_sq]
  rw [hL, hR, hAA]; ring

lemma pow_nonneg_entries (M : Matrix B B ℝ) (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) :
    ∀ i j, 0 ≤ (M ^ n) i j := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (hM k j))

lemma exp_nonneg_entries (M : Matrix B B ℝ) (hM : ∀ i j, 0 ≤ M i j) :
    ∀ i j, 0 ≤ (NormedSpace.exp M) i j := by
  intro i j
  rw [NormedSpace.exp_eq_tsum_rat]
  by_cases hs : Summable (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • M ^ n)
  · let g : Matrix B B ℝ →+ ℝ :=
      { toFun := fun A => A i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hg : Continuous g := continuous_id.matrix_elem i j
    have h2 := hs.hasSum.map g hg
    refine h2.nonneg (fun n => ?_)
    show 0 ≤ (((n.factorial : ℚ)⁻¹) • M ^ n) i j
    rw [Matrix.smul_apply, Rat.smul_def]
    exact mul_nonneg (by positivity) (pow_nonneg_entries M hM n i j)
  · show 0 ≤ (∑' n : ℕ, ((n.factorial : ℚ)⁻¹) • M ^ n) i j
    rw [tsum_eq_zero_of_not_summable hs]
    simp


lemma exp_diag_real (v : B → ℝ) :
    NormedSpace.exp (diagonal v) = diagonal (fun k => Real.exp (v k)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]

lemma exp_conj_of (P Q X : Matrix B B ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    NormedSpace.exp (P * X * Q) = P * NormedSpace.exp X * Q := by
  have hu : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have := Matrix.exp_conj P X hu
  rwa [hinv] at this

/-- Spectral setup for the heat matrix. -/
lemma setup (w : B → B → ℝ) (hw0 : ∀ b, w b b = 0) (hws : ∀ b c, w b c = w c b)
    (hwn : ∀ b c, 0 ≤ w b c) (s : B → ℝ) (hs : ∀ b, 0 < s b) :
    ∃ r : B → ℝ, ∃ U : Matrix B B ℝ, ∃ lam : B → ℝ,
      (∀ b, 0 < r b) ∧ (∀ b, r b * r b = s b) ∧ U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ k, 0 ≤ lam k) ∧
      diagonal (fun b => (r b)⁻¹) * laplacian w * diagonal (fun b => (r b)⁻¹) = E U lam ∧
      ∀ t : ℝ, heatMatrix w s t =
        diagonal (fun b => (r b)⁻¹) * E U (fun k => Real.exp (-t * lam k)) * diagonal r := by
  set r : B → ℝ := fun b => Real.sqrt (s b) with hrdef
  have hr : ∀ b, 0 < r b := fun b => Real.sqrt_pos.2 (hs b)
  have hrr : ∀ b, r b * r b = s b := fun b => Real.mul_self_sqrt (hs b).le
  set Di := diagonal (fun b => (r b)⁻¹)
  set Dh := diagonal r
  have hDiDh : Di * Dh = 1 := by
    simp only [Di, Dh, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext b; exact inv_mul_cancel₀ (hr b).ne'
  have hDhDi : Dh * Di = 1 := by
    simp only [Di, Dh, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext b; exact mul_inv_cancel₀ (hr b).ne'
  set L := laplacian w
  have hLT : Lᵀ = L := by
    ext b c; simp only [L, Matrix.transpose_apply, laplacian]
    by_cases h : b = c
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), hws]
  set S := Di * L * Di
  have hSH : S.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [S, Matrix.transpose_mul, hLT, Di, diagonal_transpose, Matrix.mul_assoc]
  obtain ⟨U, lam, hUU, hUtU, hS⟩ := spectral_exists S hSH
  refine ⟨r, U, lam, hr, hrr, hUU, hUtU, ?_, hS, ?_⟩
  · -- nonnegativity of eigenvalues
    intro k
    have hdiag : Uᵀ * S * U = diagonal lam := by
      rw [hS]; simp only [E, Matrix.mul_assoc]
      rw [hUtU, Matrix.mul_one, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
    have hk : lam k = ∑ b, ∑ c, laplacian w b c *
        @inner ℝ _ _ ((r b)⁻¹ * U b k) ((r c)⁻¹ * U c k) := by
      have := congrFun (congrFun hdiag k) k
      rw [Matrix.diagonal_apply_eq] at this
      rw [← this]
      simp only [S, Di, L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum, real_inner_eq_re_inner,
        RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
      ring
    rw [hk, laplacian_quad w hw0 hws]
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ =>
      mul_nonneg (hwn b c) (sq_nonneg _)))
  · intro t
    have hK : (-t) • (diagonal (fun b => (s b)⁻¹) * L) =
        Di * (U * diagonal (fun k => -t * lam k) * Uᵀ) * Dh := by
      have h1 : diagonal (fun b => (s b)⁻¹) = Di * Di := by
        simp only [Di, diagonal_mul_diagonal]; congr 1; funext b
        rw [← hrr b, mul_inv]
      have h2 : U * diagonal (fun k => -t * lam k) * Uᵀ = (-t) • S := by
        rw [hS]
        rw [show diagonal (fun k => -t * lam k) = (-t) • diagonal lam by
          rw [← diagonal_smul]; rfl]
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [h2, h1]
      simp only [S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hDiDh, Matrix.mul_one]
    unfold heatMatrix
    rw [hK, exp_conj_of Di Dh _ hDiDh hDhDi]
    have hUinv : NormedSpace.exp (U * diagonal (fun k => -t * lam k) * Uᵀ) =
        U * diagonal (fun k => Real.exp (-t * lam k)) * Uᵀ := by
      rw [exp_conj_of U Uᵀ _ hUU hUtU, exp_diag_real]
    rw [hUinv]
    rfl

end HEATaux

open HEATaux in
theorem solution {B : Type*} [Fintype B] [DecidableEq B]
    (G : ClusterDecomp.WGraph B) (hG : Loopless G) (s : B → ℝ) (hs : ∀ b, 0 < s b) :
    (∀ b c, MeasureTheory.IntegrableOn
      (fun t => Real.exp (-t) * heatMatrix G.w s t b c) (Set.Ioi 0)) ∧
    (laplacian G.w + Matrix.diagonal s) *
      Matrix.of (fun b c => (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * heatMatrix G.w s t b c) / s c)
      = 1 := by
  have hw0 : ∀ b, G.w b b = 0 := hG
  obtain ⟨r, U, lam, hr, hrr, hUU, hUtU, hlam, hS, hP⟩ :=
    setup G.w hw0 G.symm G.nonneg s hs
  set Di := diagonal (fun b => (r b)⁻¹)
  set Dh := diagonal r
  have hDiDh : Di * Dh = 1 := by
    simp only [Di, Dh, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext b; exact inv_mul_cancel₀ (hr b).ne'
  have hDhDi : Dh * Di = 1 := by
    simp only [Di, Dh, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext b; exact mul_inv_cancel₀ (hr b).ne'
  have hneg : ∀ k, -(1 + lam k) < 0 := fun k => by linarith [hlam k]
  have hfun : ∀ b c, (fun t => Real.exp (-t) * heatMatrix G.w s t b c) =
      fun t => ∑ k, ((r b)⁻¹ * U b k * U c k * r c) * Real.exp (-(1 + lam k) * t) := by
    intro b c; funext t
    rw [hP t]
    simp only [Di, Dh, Matrix.mul_diagonal, Matrix.diagonal_mul, E_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show -(1 + lam k) * t = -t + (-t * lam k) by ring, Real.exp_add]
    ring
  have hint : ∀ b c, MeasureTheory.IntegrableOn
      (fun t => Real.exp (-t) * heatMatrix G.w s t b c) (Set.Ioi 0) := by
    intro b c
    rw [hfun]
    exact MeasureTheory.integrable_finset_sum _
      (fun k _ => (integrableOn_exp_mul_Ioi (hneg k) 0).const_mul _)
  refine ⟨hint, ?_⟩
  have hval : ∀ b c, (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * heatMatrix G.w s t b c) =
      ∑ k, ((r b)⁻¹ * U b k * U c k * r c) * (1 + lam k)⁻¹ := by
    intro b c
    rw [hfun, MeasureTheory.integral_finset_sum _
      (fun k _ => (integrableOn_exp_mul_Ioi (hneg k) 0).const_mul _)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (hneg k)]
    have : (1 + lam k) ≠ 0 := by linarith [hlam k]
    field_simp
    simp
  have hof : Matrix.of (fun b c => (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * heatMatrix G.w s t b c) / s c)
      = Di * E U (fun k => (1 + lam k)⁻¹) * Di := by
    ext b c
    rw [Matrix.of_apply, hval]
    simp only [Di, Matrix.mul_diagonal, Matrix.diagonal_mul, E_apply, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hrr c]
    have := (hr c).ne'
    field_simp
  have hL : laplacian G.w + Matrix.diagonal s = Dh * E U (fun k => lam k + 1) * Dh := by
    rw [← E_add, ← hS, E_one U hUU, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dh Di, hDhDi, Matrix.one_mul, hDiDh, Matrix.mul_one]
    · rw [Matrix.mul_one]
      simp only [Dh, diagonal_mul_diagonal]; congr 1; funext b; exact (hrr b).symm
  rw [hof, hL]
  calc Dh * E U (fun k => lam k + 1) * Dh * (Di * E U (fun k => (1 + lam k)⁻¹) * Di)
      = Dh * (E U (fun k => lam k + 1) * E U (fun k => (1 + lam k)⁻¹)) * Di := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Dh Di, hDhDi, Matrix.one_mul]
    _ = 1 := by
        rw [E_mul U hUtU]
        have : (fun k => (lam k + 1) * (1 + lam k)⁻¹) = fun _ => (1:ℝ) := by
          funext k
          have : (1 + lam k) ≠ 0 := by linarith [hlam k]
          rw [add_comm]; exact mul_inv_cancel₀ this
        rw [this, E_one U hUU, Matrix.mul_one, hDhDi]
