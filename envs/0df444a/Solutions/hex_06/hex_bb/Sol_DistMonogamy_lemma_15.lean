-- Prove2me | solution 1 for DistMonogamy.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:34:40.560515+00:00
-- url     : https://prove2.me/submissions/64f82261-0fae-4c62-b08b-a08d50e68946

import Mathlib
import Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix
open scoped InnerProductSpace

namespace DistMonogamy
namespace L15

/-- Rayleigh lower bound `λ_min ‖a‖² ≤ aᵀ A a` for a real symmetric matrix. -/
lemma rayleigh {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (a : n → ℝ) : (⨅ i, hA.eigenvalues i) * (a ⬝ᵥ a) ≤ a ⬝ᵥ (A *ᵥ a) := by
  set b := hA.eigenvectorBasis
  set x : EuclideanSpace ℝ n := WithLp.toLp 2 a with hxdef
  set c : n → ℝ := fun i => inner ℝ (b i) x with hcdef
  have hax : a = ∑ i, c i • ⇑(b i) := by
    have h := congrArg WithLp.ofLp (b.sum_repr' x).symm
    simpa [c] using h
  have hc : ∀ i, a ⬝ᵥ ⇑(b i) = c i := by
    intro i
    simp only [c, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hxdef]
  have hmul : A *ᵥ a = ∑ i, (c i * hA.eigenvalues i) • ⇑(b i) := by
    conv_lhs => rw [hax]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul]
  have hAa : a ⬝ᵥ (A *ᵥ a) = ∑ i, hA.eigenvalues i * c i ^ 2 := by
    rw [hmul, dotProduct_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dotProduct_smul, hc, smul_eq_mul]
    ring
  have haa : a ⬝ᵥ a = ∑ i, c i ^ 2 := by
    have h := b.sum_inner_mul_inner x x
    have hxx : inner ℝ x x = a ⬝ᵥ a := by
      simp only [hxdef, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [← hxx, ← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [c]
    rw [real_inner_comm x (b i)]
    ring
  rw [hAa, haa, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact ciInf_le (Finite.bddBelow_range _) i

/-- Cauchy–Schwarz for a positive semidefinite symmetric bilinear form. -/
lemma cs_form {n : Type*} [Fintype n] (P : Matrix n n ℝ) (hP : ∀ a, 0 ≤ a ⬝ᵥ (P *ᵥ a))
    (hsym : Pᵀ = P) (u v : n → ℝ) :
    (u ⬝ᵥ (P *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (P *ᵥ u)) * (v ⬝ᵥ (P *ᵥ v)) := by
  have hvu : v ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have hq : ∀ t : ℝ, 0 ≤ (v ⬝ᵥ (P *ᵥ v)) * (t * t) + (2 * (u ⬝ᵥ (P *ᵥ v))) * t +
      (u ⬝ᵥ (P *ᵥ u)) := by
    intro t
    have h := hP (u + t • v)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hvu] at h
    nlinarith [h]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma lambdaMin_adj :
    lambdaMin (G.adjMatrix ℝ) = ⨅ i, (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues i := by
  rw [lambdaMin, dif_pos (G.isHermitian_adjMatrix (R := ℝ))]

lemma adj_quad_ge (a : V → ℝ) :
    lambdaMin (G.adjMatrix ℝ) * (a ⬝ᵥ a) ≤ a ⬝ᵥ (G.adjMatrix ℝ *ᵥ a) := by
  rw [lambdaMin_adj]
  exact rayleigh _ _ a

lemma adj_row_sum (D : ℕ) (hreg : G.IsRegularOfDegree D) :
    G.adjMatrix ℝ *ᵥ (fun _ => (1 : ℝ)) = fun _ => (D : ℝ) := by
  funext v
  have h := SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (α := ℝ) (a := 1) (v := v)
  rw [hreg v, mul_one] at h
  exact h

lemma adj_transpose : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := G.isSymm_adjMatrix

/-- the real quadratic-form bound `(∑ a)² − c aᵀAa ≤ c s ‖a‖²`, `c = N/(D+s)` -/
lemma real_bound (D : ℕ) (hreg : G.IsRegularOfDegree D) (hs : 0 < -lambdaMin (G.adjMatrix ℝ))
    (a : V → ℝ) :
    (∑ i, a i) ^ 2 - (Fintype.card V : ℝ) / (D + -lambdaMin (G.adjMatrix ℝ)) *
        (a ⬝ᵥ (G.adjMatrix ℝ *ᵥ a)) ≤
      (Fintype.card V : ℝ) / (D + -lambdaMin (G.adjMatrix ℝ)) *
        (-lambdaMin (G.adjMatrix ℝ)) * (a ⬝ᵥ a) := by
  set s := -lambdaMin (G.adjMatrix ℝ) with hsdef
  set A := G.adjMatrix ℝ with hAdef
  set P : Matrix V V ℝ := A + s • (1 : Matrix V V ℝ) with hPdef
  have hDs : 0 < (D : ℝ) + s := by positivity
  have hPa : ∀ u, u ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (A *ᵥ u) + s * (u ⬝ᵥ u) := by
    intro u
    rw [hPdef, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hPpsd : ∀ u, 0 ≤ u ⬝ᵥ (P *ᵥ u) := by
    intro u
    rw [hPa]
    have := adj_quad_ge G u
    rw [← hAdef] at this
    linarith
  have hPsym : Pᵀ = P := by
    rw [hPdef, transpose_add, transpose_smul, transpose_one, hAdef, adj_transpose]
  have h1 : ∀ u : V → ℝ, (fun _ => (1 : ℝ)) ⬝ᵥ (P *ᵥ u) = (D + s) * ∑ i, u i := by
    intro a
    rw [dotProduct_mulVec, ← mulVec_transpose, hPsym, hPdef, add_mulVec, smul_mulVec,
      one_mulVec, hAdef, adj_row_sum G D hreg]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have h11 : (fun _ => (1 : ℝ)) ⬝ᵥ (P *ᵥ (fun _ => (1 : ℝ))) = (D + s) * Fintype.card V := by
    rw [h1]
    simp
  have hcs := cs_form P hPpsd hPsym (fun _ => 1) a
  rw [h1 a, h11, hPa] at hcs
  -- `(D+s)² (∑a)² ≤ (D+s) N (aAa + s‖a‖²)`
  have hN : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have key : (∑ i, a i) ^ 2 ≤ (Fintype.card V : ℝ) / (D + s) *
      (a ⬝ᵥ (A *ᵥ a) + s * (a ⬝ᵥ a)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hDs]
    have h2 : ((D : ℝ) + s) * ((D + s) * (∑ i, a i) ^ 2) ≤
        ((D : ℝ) + s) * (Fintype.card V * (a ⬝ᵥ (A *ᵥ a) + s * (a ⬝ᵥ a))) := by
      nlinarith [hcs]
    have h3 := le_of_mul_le_mul_left h2 hDs
    linarith
  nlinarith [key]

end Graph

section Graph2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma row_sum (D : ℕ) (hreg : G.IsRegularOfDegree D) (i : V) :
    ∑ j, G.adjMatrix ℝ i j = D := by
  have h := congrFun (adj_row_sum G D hreg) i
  simpa [mulVec, dotProduct] using h

lemma col_sum (D : ℕ) (hreg : G.IsRegularOfDegree D) (j : V) :
    ∑ i, G.adjMatrix ℝ i j = D := by
  rw [← row_sum G D hreg j]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [SimpleGraph.adjMatrix_apply, G.adj_comm]

/-- the complex quadratic-form bound, applied coordinatewise -/
lemma complex_bound (D : ℕ) (hreg : G.IsRegularOfDegree D)
    (hs : 0 < -lambdaMin (G.adjMatrix ℝ)) (z : V → ℂ) :
    (∑ i, ∑ j, (((1 : ℝ) - (Fintype.card V : ℝ) / (D + -lambdaMin (G.adjMatrix ℝ)) *
        G.adjMatrix ℝ i j : ℝ) : ℂ) * (star (z i) * z j)).re ≤
      (Fintype.card V : ℝ) / (D + -lambdaMin (G.adjMatrix ℝ)) * (-lambdaMin (G.adjMatrix ℝ)) *
        ∑ i, ‖z i‖ ^ 2 := by
  set c := (Fintype.card V : ℝ) / (D + -lambdaMin (G.adjMatrix ℝ))
  set s := -lambdaMin (G.adjMatrix ℝ)
  set a : V → ℝ := fun i => (z i).re
  set b : V → ℝ := fun i => (z i).im
  have hQ : ∀ u : V → ℝ, ∑ i, ∑ j, (1 - c * G.adjMatrix ℝ i j) * (u i * u j) =
      (∑ i, u i) ^ 2 - c * (u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u)) := by
    intro u
    rw [sq, Finset.sum_mul_sum]
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hre : (∑ i, ∑ j, (((1 : ℝ) - c * G.adjMatrix ℝ i j : ℝ) : ℂ) * (star (z i) * z j)).re =
      ∑ i, ∑ j, (1 - c * G.adjMatrix ℝ i j) * (a i * a j) +
        ∑ i, ∑ j, (1 - c * G.adjMatrix ℝ i j) * (b i * b j) := by
    simp only [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, a, b]
    ring
  have hnorm : ∑ i, ‖z i‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hre, hQ, hQ, hnorm]
  have ha := real_bound G D hreg hs a
  have hb := real_bound G D hreg hs b
  linarith

end Graph2

theorem main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) (hreg : G.IsRegularOfDegree D)
    (hs : 0 < -lambdaMin (G.adjMatrix ℝ)) (μ : ℝ) (hμ : 0 ≤ μ) :
    theta G μ ≤
      (Fintype.card V : ℝ) / (D + -lambdaMin (G.adjMatrix ℝ)) *
        (-lambdaMin (G.adjMatrix ℝ) + μ * D) := by
  set s := -lambdaMin (G.adjMatrix ℝ) with hsdef
  set c := (Fintype.card V : ℝ) / (D + s) with hcdef
  have hc0 : 0 ≤ c := by positivity
  apply Real.sSup_le _ (by positivity)
  rintro t ⟨m, v, ψ, ⟨hv1, hv2⟩, hψ, rfl⟩
  set x : V → ℂ := fun i => inner ℂ (v i) ψ with hxdef
  have hx : ∀ i, ‖inner ℂ ψ (v i)‖ = ‖x i‖ := fun i => norm_inner_symm _ _
  simp only [hx]
  set T := ∑ i, ‖x i‖ ^ 2 with hTdef
  set w : EuclideanSpace ℂ (Fin m) := ∑ i, x i • v i with hwdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hψw : inner ℂ ψ w = (T : ℂ) := by
    simp only [hwdef, inner_sum, inner_smul_right, hTdef]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← inner_conj_symm ψ (v i)]
    show x i * (starRingEnd ℂ) (x i) = _
    rw [Complex.mul_conj']
  have hT_le : T ≤ ‖w‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) ψ w
    rw [hψw, hψ, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self T).trans h
  -- `‖w‖² = Re ∑ᵢⱼ x̄ᵢ xⱼ ⟨vᵢ, vⱼ⟩`
  have hww : ‖w‖ ^ 2 = (∑ i, ∑ j, star (x i) * x j * inner ℂ (v i) (v j)).re := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
    have h2 : inner ℂ w w = ∑ j, ∑ i, star (x i) * x j * inner ℂ (v i) (v j) := by
      simp only [hwdef, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      simp only [Complex.star_def]
      ring
    rw [Finset.sum_comm] at h2
    rw [← h2, h]
    norm_cast
  -- coordinates of the vectors `xᵢ vᵢ`
  have hG : ∀ i j, star (x i) * x j * inner ℂ (v i) (v j) =
      ∑ k, star (x i * v i k) * (x j * v j k) := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Finset.mul_sum, star_mul, Pi.star_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  -- split `1 = (1 − c A) + c A`
  have hsplit : (∑ i, ∑ j, star (x i) * x j * inner ℂ (v i) (v j)).re =
      ∑ k, (∑ i, ∑ j, (((1 : ℝ) - c * G.adjMatrix ℝ i j : ℝ) : ℂ) *
          (star (x i * v i k) * (x j * v j k))).re +
        ∑ i, ∑ j, c * G.adjMatrix ℝ i j * (star (x i) * x j * inner ℂ (v i) (v j)).re := by
    have h3 : ∀ i j, (star (x i) * x j * inner ℂ (v i) (v j)).re =
        (1 - c * G.adjMatrix ℝ i j) * (star (x i) * x j * inner ℂ (v i) (v j)).re +
          c * G.adjMatrix ℝ i j * (star (x i) * x j * inner ℂ (v i) (v j)).re := by
      intro i j
      ring
    simp only [Complex.re_sum]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h3 i j))]
    simp only [Finset.sum_add_distrib]
    congr 1
    simp only [hG, Complex.re_sum, Finset.mul_sum, Complex.re_ofReal_mul]
    calc ∑ i, ∑ j, ∑ k, (1 - c * G.adjMatrix ℝ i j) * (star (x i * v i k) * (x j * v j k)).re
        = ∑ i, ∑ k, ∑ j, (1 - c * G.adjMatrix ℝ i j) * (star (x i * v i k) * (x j * v j k)).re :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k, ∑ i, ∑ j, (1 - c * G.adjMatrix ℝ i j) *
            (star (x i * v i k) * (x j * v j k)).re := Finset.sum_comm
  -- the first part: `c s T`
  have hpart1 : ∑ k, (∑ i, ∑ j, (((1 : ℝ) - c * G.adjMatrix ℝ i j : ℝ) : ℂ) *
      (star (x i * v i k) * (x j * v j k))).re ≤ c * s * T := by
    calc ∑ k, (∑ i, ∑ j, (((1 : ℝ) - c * G.adjMatrix ℝ i j : ℝ) : ℂ) *
          (star (x i * v i k) * (x j * v j k))).re
        ≤ ∑ k, c * s * ∑ i, ‖x i * v i k‖ ^ 2 :=
          Finset.sum_le_sum (fun k _ => complex_bound G D hreg hs (fun i => x i * v i k))
      _ = c * s * T := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hvi : ∑ k, ‖v i k‖ ^ 2 = 1 := by
            have := EuclideanSpace.norm_sq_eq (v i)
            rw [hv1 i] at this
            simpa using this.symm
          simp only [norm_mul, mul_pow, ← Finset.mul_sum, hvi, mul_one]
  -- the second part: `c μ D T`
  have hpart2 : ∑ i, ∑ j, c * G.adjMatrix ℝ i j * (star (x i) * x j * inner ℂ (v i) (v j)).re ≤
      c * μ * D * T := by
    have hterm : ∀ i j, c * G.adjMatrix ℝ i j * (star (x i) * x j * inner ℂ (v i) (v j)).re ≤
        c * μ / 2 * (G.adjMatrix ℝ i j * ‖x i‖ ^ 2 + G.adjMatrix ℝ i j * ‖x j‖ ^ 2) := by
      intro i j
      by_cases hij : G.Adj i j
      · have hA : G.adjMatrix ℝ i j = 1 := by simp [SimpleGraph.adjMatrix_apply, hij]
        rw [hA]
        have h4 : (star (x i) * x j * inner ℂ (v i) (v j)).re ≤ ‖x i‖ * ‖x j‖ * μ := by
          refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, norm_star]
          have := hv2 i j hij
          have h5 : 0 ≤ ‖x i‖ * ‖x j‖ := by positivity
          nlinarith
        have h6 : ‖x i‖ * ‖x j‖ ≤ (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
        have h7 : 0 ≤ c * μ := by positivity
        nlinarith
      · have hA : G.adjMatrix ℝ i j = 0 := by simp [SimpleGraph.adjMatrix_apply, hij]
        rw [hA]
        simp
    calc ∑ i, ∑ j, c * G.adjMatrix ℝ i j * (star (x i) * x j * inner ℂ (v i) (v j)).re
        ≤ ∑ i, ∑ j, c * μ / 2 * (G.adjMatrix ℝ i j * ‖x i‖ ^ 2 +
            G.adjMatrix ℝ i j * ‖x j‖ ^ 2) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = c * μ / 2 * (∑ i, ∑ j, G.adjMatrix ℝ i j * ‖x i‖ ^ 2 +
            ∑ i, ∑ j, G.adjMatrix ℝ i j * ‖x j‖ ^ 2) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
      _ = c * μ * D * T := by
          have e1 : ∑ i, ∑ j, G.adjMatrix ℝ i j * ‖x i‖ ^ 2 = D * T := by
            simp_rw [← Finset.sum_mul, row_sum G D hreg, hTdef, ← Finset.mul_sum]
          have e2 : ∑ i, ∑ j, G.adjMatrix ℝ i j * ‖x j‖ ^ 2 = D * T := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul, col_sum G D hreg, hTdef, ← Finset.mul_sum]
          rw [e1, e2]
          ring
  have hfinal : T ^ 2 ≤ c * (s + μ * D) * T := by
    have h8 : T ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hT0 hT_le 2
    rw [hww, hsplit] at h8
    nlinarith [hpart1, hpart2]
  have hC : 0 ≤ c * (s + μ * D) := by positivity
  rcases eq_or_lt_of_le hT0 with h0 | hpos
  · rw [← h0]
    exact hC
  · nlinarith [hfinal]

end L15
end DistMonogamy

open DistMonogamy

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) (hreg : G.IsRegularOfDegree D)
    (hs : 0 < -lambdaMin (G.adjMatrix ℝ)) (μ : ℝ) (hμ : 0 ≤ μ) :
    theta G μ ≤
      (Fintype.card V : ℝ) / (D + -lambdaMin (G.adjMatrix ℝ)) *
        (-lambdaMin (G.adjMatrix ℝ) + μ * D) :=
  L15.main G D hreg hs μ hμ
