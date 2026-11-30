-- Prove2me | solution 1 for BourgainUnion.Euclidean.claim_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:19.221094+00:00
-- url     : https://prove2.me/submissions/bec91e27-0625-4f8d-a607-d2a8189cdbd8

import Mathlib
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

namespace HEATaux
variable {B : Type*} [Fintype B] [DecidableEq B]

lemma lap_rowsum (w : B → B → ℝ) (hw0 : ∀ b, w b b = 0) (b : B) :
    ∑ c, laplacian w b c = 0 := by
  rw [laplacian_eq w hw0]
  simp [Matrix.sub_apply, Matrix.diagonal_apply, Finset.sum_sub_distrib]

lemma heat_nonneg (w : B → B → ℝ) (hw0 : ∀ b, w b b = 0) (hwn : ∀ b c, 0 ≤ w b c)
    (s : B → ℝ) (hs : ∀ b, 0 < s b) (t : ℝ) (ht : 0 ≤ t) (b c : B) :
    0 ≤ heatMatrix w s t b c := by
  set K := diagonal (fun b => (s b)⁻¹) * laplacian w
  set α : ℝ := ∑ b, (s b)⁻¹ * ∑ j, w b j
  have hKe : ∀ b c, K b c = (s b)⁻¹ * laplacian w b c := by
    intro b c; simp [K, Matrix.diagonal_mul]
  have hN : ∀ b c, 0 ≤ (t • (α • (1 : Matrix B B ℝ) - K)) b c := by
    intro b c
    rw [Matrix.smul_apply, smul_eq_mul]
    apply mul_nonneg ht
    rw [Matrix.sub_apply, Matrix.smul_apply, hKe, Matrix.one_apply]
    by_cases h : b = c
    · subst h
      simp only [if_true, smul_eq_mul, mul_one, laplacian]
      have : (s b)⁻¹ * ∑ j, w b j ≤ α :=
        Finset.single_le_sum (f := fun b => (s b)⁻¹ * ∑ j, w b j)
          (fun i _ => mul_nonneg (inv_nonneg.2 (hs i).le) (Finset.sum_nonneg (fun j _ => hwn i j)))
          (Finset.mem_univ b)
      linarith
    · simp only [if_neg h, smul_eq_mul, mul_zero, laplacian]
      have := mul_nonneg (inv_nonneg.2 (hs b).le) (hwn b c)
      linarith
  have hsplit : (-t) • K = ((-t) * α) • (1 : Matrix B B ℝ) + t • (α • (1 : Matrix B B ℝ) - K) := by
    rw [smul_sub, smul_smul, mul_comm t α]
    rw [show ((-t) * α) • (1 : Matrix B B ℝ) = - ((α * t) • (1 : Matrix B B ℝ)) by
      rw [← neg_smul]; ring_nf]
    rw [neg_smul]; abel
  have hcomm : Commute (((-t) * α) • (1 : Matrix B B ℝ)) (t • (α • (1 : Matrix B B ℝ) - K)) :=
    (Commute.one_left _).smul_left _
  unfold heatMatrix
  rw [show (-t) • (diagonal (fun b => (s b)⁻¹) * laplacian w) = (-t) • K from rfl, hsplit,
    Matrix.exp_add_of_commute _ _ hcomm]
  rw [show ((-t) * α) • (1 : Matrix B B ℝ) = diagonal (fun _ => (-t) * α) by
    rw [← diagonal_one, ← diagonal_smul]; congr 1; funext x; simp, exp_diag_real, Matrix.diagonal_mul]
  exact mul_nonneg (Real.exp_pos _).le (exp_nonneg_entries _ hN b c)

end HEATaux

open HEATaux in
theorem solution {B : Type*} [Fintype B] [DecidableEq B]
    (G : ClusterDecomp.WGraph B) (hG : Loopless G) (s : B → ℝ) (hs : ∀ b, 0 < s b)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ b c, 0 ≤ heatMatrix G.w s t b c) ∧
    (∀ b, ∑ c, heatMatrix G.w s t b c = 1) ∧
    Matrix.diagonal s * heatMatrix G.w s t =
      (heatMatrix G.w s t).transpose * Matrix.diagonal s ∧
    (∀ b, ∑ c, heatMatrix G.w s t c b * s c = s b) ∧
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (z : B → H),
      (∑ b, ∑ c, s b * heatMatrix G.w s t b c * ‖z b - z c‖^2) ≤
        2*t*((1/2)*∑ b, ∑ c, G.w b c * ‖z b - z c‖^2)) := by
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
  set μ : B → ℝ := fun k => Real.exp (-t * lam k)
  set P := heatMatrix G.w s t
  have hPe : P = Di * E U μ * Dh := hP t
  have hPapp : ∀ b c, P b c = (r b)⁻¹ * E U μ b c * r c := by
    intro b c; rw [hPe]; simp [Di, Dh, Matrix.mul_diagonal, Matrix.diagonal_mul]
  -- E μ fixes r
  have hSr : (Di * laplacian G.w * Di) *ᵥ r = 0 := by
    have h1 : Di *ᵥ r = fun _ => 1 := by
      funext b; simp [Di, Matrix.mulVec_diagonal, inv_mul_cancel₀ (hr b).ne']
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
    have h2 : laplacian G.w *ᵥ (fun _ => (1:ℝ)) = 0 := by
      funext b; simp [Matrix.mulVec, dotProduct, lap_rowsum G.w hw0 b]
    rw [h2, Matrix.mulVec_zero]
  have hq : ∀ k, lam k * (Uᵀ *ᵥ r) k = 0 := by
    have h3 : (Uᵀ * (Di * laplacian G.w * Di)) *ᵥ r = 0 := by
      rw [← Matrix.mulVec_mulVec, hSr, Matrix.mulVec_zero]
    rw [hS] at h3
    simp only [E] at h3
    rw [show Uᵀ * (U * diagonal lam * Uᵀ) = diagonal lam * Uᵀ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, Matrix.one_mul],
      ← Matrix.mulVec_mulVec] at h3
    intro k
    have := congrFun h3 k
    simpa [Matrix.mulVec_diagonal] using this
  have hEr : E U μ *ᵥ r = r := by
    simp only [E]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have : diagonal μ *ᵥ (Uᵀ *ᵥ r) = Uᵀ *ᵥ r := by
      funext k
      rw [Matrix.mulVec_diagonal]
      by_cases h0 : (Uᵀ *ᵥ r) k = 0
      · rw [h0, mul_zero]
      · have : lam k = 0 := by
          rcases mul_eq_zero.1 (hq k) with h | h
          · exact h
          · exact absurd h h0
        simp [μ, this]
    rw [this, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hrow : ∀ b, ∑ c, P b c = 1 := by
    intro b
    have : ∑ c, P b c = (r b)⁻¹ * ∑ c, E U μ b c * r c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ => ?_); rw [hPapp]; ring
    rw [this]
    have h2 : ∑ c, E U μ b c * r c = r b := by
      have := congrFun hEr b
      simpa [Matrix.mulVec, dotProduct] using this
    rw [h2, inv_mul_cancel₀ (hr b).ne']
  have hsym : Matrix.diagonal s * P = P.transpose * Matrix.diagonal s := by
    have hs' : Matrix.diagonal s = Dh * Dh := by
      simp only [Dh, diagonal_mul_diagonal]; congr 1; funext b; exact (hrr b).symm
    have hDit : Diᵀ = Di := diagonal_transpose _
    have hDht : Dhᵀ = Dh := diagonal_transpose _
    rw [hPe, hs', Matrix.transpose_mul, Matrix.transpose_mul, hDit, hDht, E_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dh Di, hDhDi, Matrix.one_mul, ← Matrix.mul_assoc Di Dh, hDiDh,
      Matrix.one_mul]
  have hcol : ∀ b, ∑ c, P c b * s c = s b := by
    intro b
    have : ∀ c, P c b * s c = P b c * s b := by
      intro c
      have := congrFun (congrFun hsym c) b
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply] at this
      linarith
    simp_rw [this, ← Finset.sum_mul, hrow, one_mul]
  refine ⟨fun b c => heat_nonneg G.w hw0 G.nonneg s hs t ht b c, hrow, hsym, hcol, ?_⟩
  intro H _ _ _ z
  set y : B → H := fun b => r b • z b
  have hyy : ∀ b c, @inner ℝ _ _ (y b) (y c) = r b * r c * @inner ℝ _ _ (z b) (z c) := by
    intro b c; simp only [y, real_inner_smul_left, real_inner_smul_right]; ring
  -- quadratic forms
  have hm1 : ∑ b, s b * ‖z b‖ ^ 2 = ∑ k, ‖∑ b, U b k • y b‖ ^ 2 := by
    have := E_quad U (fun _ => 1) y
    rw [E_one U hUU] at this
    simp only [one_mul, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hyy, real_inner_self_eq_norm_sq, hrr]
  have hmm : ∑ b, ∑ c, s b * P b c * @inner ℝ _ _ (z b) (z c) =
      ∑ k, μ k * ‖∑ b, U b k • y b‖ ^ 2 := by
    rw [← E_quad]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
    rw [hyy, hPapp, ← hrr b]
    field_simp
  have hml : (1/2) * ∑ b, ∑ c, G.w b c * ‖z b - z c‖^2 =
      ∑ k, lam k * ‖∑ b, U b k • y b‖ ^ 2 := by
    rw [← laplacian_quad G.w hw0 G.symm z, ← E_quad, ← hS]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
    rw [hyy]
    simp only [Di, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h1 := (hr b).ne'
    have h2 := (hr c).ne'
    field_simp
  have hexp : ∑ b, ∑ c, s b * P b c * ‖z b - z c‖ ^ 2 =
      2 * ∑ b, s b * ‖z b‖ ^ 2 - 2 * ∑ b, ∑ c, s b * P b c * @inner ℝ _ _ (z b) (z c) := by
    have h1 : ∀ b c, ‖z b - z c‖ ^ 2 = ‖z b‖^2 + ‖z c‖^2 - 2 * @inner ℝ _ _ (z b) (z c) := by
      intro b c; rw [@norm_sub_sq_real]; ring
    have hA : ∑ b, ∑ c, s b * P b c * ‖z b‖ ^ 2 = ∑ b, s b * ‖z b‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum, hrow, mul_one]
    have hB : ∑ b, ∑ c, s b * P b c * ‖z c‖ ^ 2 = ∑ b, s b * ‖z b‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [← Finset.sum_mul, ← hcol c]
      congr 1
      refine Finset.sum_congr rfl (fun b _ => ?_); ring
    have : ∑ b, ∑ c, s b * P b c * ‖z b - z c‖ ^ 2 =
        ∑ b, ∑ c, s b * P b c * ‖z b‖ ^ 2 + ∑ b, ∑ c, s b * P b c * ‖z c‖ ^ 2 -
          2 * ∑ b, ∑ c, s b * P b c * @inner ℝ _ _ (z b) (z c) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
      rw [h1]; ring
    rw [this, hA, hB]; ring
  rw [hexp, hm1, hmm, hml, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hm : 0 ≤ ‖∑ b, U b k • y b‖ ^ 2 := sq_nonneg _
  have he : 1 - t * lam k ≤ Real.exp (-t * lam k) := by
    have := Real.add_one_le_exp (-t * lam k); linarith
  simp only [μ]
  nlinarith
