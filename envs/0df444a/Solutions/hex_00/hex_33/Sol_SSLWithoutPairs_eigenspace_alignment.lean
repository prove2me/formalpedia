-- Prove2me | solution 1 for SSLWithoutPairs.eigenspace_alignment
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:03:12.944343+00:00
-- url     : https://prove2.me/submissions/fd45ee65-dcf3-458d-bd15-c0ecd1f17c7f

import Mathlib
import Definitions.hex_35.hex_94.Def_SSLWithoutPairs_Basic

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace SSLWithoutPairs

theorem _root_.solution {d : ℕ} (αp σ η : ℝ) (hαp : 0 < αp) (hη : 0 ≤ η) (τ : ℝ → ℝ)
    (F Wp : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hF : ∀ t : ℝ, 0 ≤ t → (F t).PosSemidef) (hWp : ∀ t : ℝ, 0 ≤ t → (Wp t)ᵀ = Wp t)
    (hdWp : HasMatDerivOn Wp (fun t => symFlowWp αp σ η (τ t) (Wp t) (F t)))
    (hdF : HasMatDerivOn F (fun t => symFlowF σ η (τ t) (Wp t) (F t))) :
    HasMatDerivOn (fun t => commutator (F t) (Wp t))
      (fun t => -(commutator (F t) (Wp t) * alignK αp σ η (τ t) (F t) (Wp t)) -
        alignK αp σ η (τ t) (F t) (Wp t) * commutator (F t) (Wp t)) ∧
    ∀ lam0 : ℝ, 0 < lam0 → (∀ t : ℝ, 0 ≤ t → lam0 ≤ minEig (alignK αp σ η (τ t) (F t) (Wp t))) →
      ∀ t : ℝ, 0 ≤ t → frobNorm (commutator (F t) (Wp t)) ≤
        Real.exp (-2 * lam0 * t) * frobNorm (commutator (F 0) (Wp 0)) := by
  classical
  let C := fun t => commutator (F t) (Wp t)
  let K := fun t => alignK αp σ η (τ t) (F t) (Wp t)
  have prodD (A A' B B' : ℝ → Matrix (Fin d) (Fin d) ℝ)
      (ha : HasMatDerivOn A A') (hb : HasMatDerivOn B B') :
      HasMatDerivOn (fun t => A t * B t) (fun t => A' t * B t + A t * B' t) := by
    intro t ht i j
    simp only [Matrix.mul_apply, Matrix.add_apply]
    exact (HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun k _ => (ha t ht i k).mul (hb t ht k j))).congr_deriv (by rw [Finset.sum_add_distrib])
  have hc : HasMatDerivOn C (fun t => -(C t * K t) - K t * C t) := by
    intro t ht i j
    apply ((prodD _ _ _ _ hdF hdWp t ht i j).sub
      (prodD _ _ _ _ hdWp hdF t ht i j)).congr_deriv
    change (_ - _ : Matrix (Fin d) (Fin d) ℝ) i j = _
    apply congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j)
    have h : 1 + σ^2 ≠ 0 := by positivity
    have cancel : (1 + σ^2) * (τ t / (1 + σ^2)) = τ t := by field_simp
    dsimp [C,K,symFlowF,symFlowWp,commutator,alignK]
    simp only [smul_add, smul_sub, smul_smul, cancel]
    simp only [mul_add, add_mul, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      mul_one, one_mul, mul_assoc, smul_add, smul_sub, smul_smul, neg_add_rev, neg_sub]
    module
  refine ⟨hc, ?_⟩
  intro lam0 hl hm
  have kh (t : ℝ) (ht : 0 ≤ t) : (K t).IsHermitian := by
    change (K t)ᴴ = K t
    simp [K, alignK, Matrix.conjTranspose_mul, hWp t ht, (show (F t)ᵀ = F t by simpa using (hF t ht).isHermitian.eq)]
  have ray (t : ℝ) (ht : 0 ≤ t) (v : Fin d → ℝ) :
      lam0 * sqNorm (v) ≤ v ⬝ᵥ (K t *ᵥ v) := by
    let B := K t - Matrix.scalar (Fin d) lam0
    have hb : B.IsHermitian := (kh t ht).sub (Matrix.isHermitian_diagonal _)
    have hp : B.PosSemidef := hb.posSemidef_iff_eigenvalues_nonneg.mpr (by
      intro i
      have hr : B.charpoly.IsRoot (hb.eigenvalues i) := by
        rw [← Polynomial.mem_roots B.charpoly_monic.ne_zero, hb.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, rfl⟩
      have hr' : (K t).charpoly.IsRoot (hb.eigenvalues i + lam0) := by
        have eqB : B.charpoly = _ := Matrix.charpoly_sub_scalar (K t) lam0
        rw [Polynomial.IsRoot, eqB, Polynomial.eval_comp] at hr
        simpa [Polynomial.IsRoot] using hr
      have h := (hm t ht).trans (csInf_le (Polynomial.finite_setOfPred_isRoot
        (K t).charpoly_monic.ne_zero).bddBelow hr')
      change 0 ≤ hb.eigenvalues i
      linarith)
    have hh := hp.dotProduct_mulVec_nonneg (v)
    simpa [B, Matrix.sub_mulVec, Matrix.scalar, Matrix.mulVec_diagonal, dotProduct,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sqNorm, Finset.mul_sum,
      pow_two, mul_left_comm, sub_nonneg] using hh
  let Q := fun t => ∑ i, sqNorm (C t i)
  have energy (t : ℝ) (ht : 0 ≤ t) :
      2 * lam0 * Q t ≤ ∑ i, ∑ j, C t i j * ((C t * K t + K t * C t) i j) := by
    have row := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ray t ht (C t i))
    have col := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ray t ht (fun i => C t i j))
    have symm : (K t)ᵀ = K t := by simpa using (kh t ht).eq
    have roweq (i j : Fin d) : (K t *ᵥ C t i) j = (C t * K t) i j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k j) symm
      change K t j k = K t k j at h
      rw [h, mul_comm]
    simp only [dotProduct, roweq, ← Finset.mul_sum] at row
    have col' : lam0 * Q t ≤ ∑ i, ∑ j, C t i j * ((K t * C t) i j) := by
      simp only [sqNorm, ← Finset.mul_sum, dotProduct, Matrix.mulVec] at col
      rw [Finset.sum_comm (f := fun j i => C t i j ^ 2),
        Finset.sum_comm (f := fun j i => C t i j * ∑ k, K t i k * C t k j)] at col
      exact col
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    dsimp [Q] at *
    linarith
  let R := fun t => ∑ i, ∑ j, C t i j * ((C t * K t + K t * C t) i j)
  have dq (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt Q (-2 * R t) (Set.Ici 0) t := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ => (hc t ht i j).pow 2))
    apply h.congr_deriv
    simp only [R, Finset.mul_sum, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
      Nat.cast_ofNat, Nat.reduceSub, pow_one]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  let E := fun t => Real.exp (4*lam0*t) * Q t
  let D := fun t => Real.exp (4*lam0*t) * (4*lam0*Q t - 2*R t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt E (D t) (Set.Ici 0) t := by
    apply ((((hasDerivAt_id t).const_mul (4*lam0)).exp.hasDerivWithinAt).mul (dq t ht)).congr_deriv
    dsimp [D]; ring
  have ha : AntitoneOn E (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) (fun t ht =>
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
          have h : 2*lam0*Q t ≤ R t := energy t (interior_subset ht)
          linarith))
  intro t ht
  have h := ha (show (0:ℝ) ∈ Set.Ici 0 from by simp) ht ht
  simp [E] at h
  have hm' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(4*lam0*t))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm'
  have he : Real.exp (-(4*lam0*t)) = Real.exp (-2*lam0*t)^2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  rw [he] at hm'
  simpa [frobNorm, Q, sqNorm, C, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    using Real.sqrt_le_sqrt hm'

end SSLWithoutPairs
