-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P09.feedback_finite_covariant
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:26:21.189662+00:00
-- url     : https://prove2.me/submissions/95d95e95-e735-45ab-8125-41dc1ee7cb53
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9c.hex_40.Thm_QAlgorithms_Papers_Independent_Dependency50_P09_feedback_finite_regularized
import Theorems.hex_f5.hex_c4.Thm_QAlgorithms_Papers_Independent_Dependency50_P09_bicovariant_regularized_bound

noncomputable section

open scoped Matrix ComplexConjugate
open QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open Matrix

attribute [local instance] Classical.propDecidable Classical.decEq

namespace PointFeedback

private lemma conj_reindex {I J I' J' : Type} [Fintype I] [Fintype I']
    (e : I' ≃ I) (f : J' ≃ J) (K : Matrix J I ℂ) (X : Op I') :
    conjSuperop (K.submatrix f e) X = (conjSuperop K (X.submatrix e.symm e.symm)).submatrix f f := by
  have hX : (X.submatrix e.symm e.symm).submatrix e e = X := by ext; simp
  unfold conjSuperop
  rw [← Matrix.submatrix_mul_equiv _ _ f e f, ← Matrix.submatrix_mul_equiv _ _ f e e, hX]
  rfl

private lemma pointMap_channel {a d : ℕ} {N : Superop (Fin a) (Fin d)} (hN : IsChannel N) :
    IsChannel (pointMap N) := by
  obtain ⟨m, K, hK, hN⟩ := hN
  let e : Fin a × Fin 1 ≃ Fin a := Equiv.prodUnique _ _
  let f : Fin 1 × Fin d ≃ Fin d := Equiv.uniqueProd _ _
  refine ⟨m, fun j => (K j).submatrix f e, ?_, ?_⟩
  · unfold IsKrausFamily at hK ⊢
    calc
      _ = (∑ j, (K j)ᴴ * K j).submatrix e e := by
        ext i i'
        simp only [Matrix.sum_apply, Matrix.submatrix_apply]
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun X : Op (Fin a × Fin 1) => X i i')
          (Matrix.submatrix_mul_equiv (K j)ᴴ (K j) e f e)
      _ = 1 := by rw [hK, Matrix.submatrix_one _ e.injective]
  · intro X
    ext p q
    have hX : (fun i j => X (i, 0) (j, 0)) = X.submatrix e.symm e.symm := rfl
    change N (fun i j => X (i, 0) (j, 0)) p.2 q.2 = _
    rw [hX, hN]
    simp only [krausApply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact (congrArg (fun Z : Op (Fin 1 × Fin d) => Z p q) (conj_reindex e f (K j) X)).symm

private lemma conj_matrixUnits {I : Type} [Fintype I] [DecidableEq I] (K X : Op I) :
    ∑ i, ∑ j, X i j • conjSuperop K (Matrix.single i j 1) = conjSuperop K X := by
  unfold conjSuperop
  calc
    _ = ∑ i, ∑ j, (K * (X i j • Matrix.single i j 1)) * Kᴴ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = K * (∑ i, ∑ j, Matrix.single i j (X i j)) * Kᴴ := by
      simp only [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by rw [← Matrix.matrix_eq_sum_single X]

private lemma tensor_unitary_right_trivial {I : Type} [Fintype I]
    (U : Matrix.unitaryGroup I ℂ) (X : Op (I × Fin 1)) :
    (fun i j => tensorAction (unitaryChannel U) (unitaryChannel 1) X (i, 0) (j, 0)) =
      unitaryChannel U (fun i j => X (i, 0) (j, 0)) := by
  classical
  ext i j
  have h := congrArg (fun Y : Op I => Y i j)
    (conj_matrixUnits (U : Op I) (fun x y => X (x, 0) (y, 0)))
  simpa [tensorAction, unitaryChannel, conjSuperop, Fin.sum_univ_one,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply] using h

private lemma tensor_unitary_left_trivial {I : Type} [Fintype I]
    (U : Matrix.unitaryGroup I ℂ) (X : Op (Fin 1 × I)) :
    tensorAction (unitaryChannel 1) (unitaryChannel U) X =
      fun p q => unitaryChannel U (fun i j => X (0, i) (0, j)) p.2 q.2 := by
  classical
  ext p q
  have hp : p.1 = 0 := Subsingleton.elim _ _
  have hq : q.1 = 0 := Subsingleton.elim _ _
  have h := congrArg (fun Y : Op I => Y p.2 q.2)
    (conj_matrixUnits (U : Op I) (fun x y => X (0, x) (0, y)))
  simpa [tensorAction, unitaryChannel, conjSuperop, Fin.sum_univ_one,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, hp, hq] using h

private lemma pointMap_bicovariant {a d : ℕ} {N : Superop (Fin a) (Fin d)}
    (hcov : HasPointDesign N) : HasBiDesign (pointMap N) := by
  rcases hcov with ⟨g, gg, U, V, hU, hV, hdesign, hN⟩
  let _ := gg
  let singletonGroup : Group (Fin 1) := finOneEquiv.group
  refine ⟨g, 1, gg, singletonGroup, U, fun _ => 1, fun _ => 1, fun p => V p.1,
    hU, ?_, ?_, ?_, hdesign, ?_, ?_⟩
  · exact ⟨rfl, fun _ _ => (one_mul 1).symm⟩
  · exact ⟨rfl, fun _ _ => (one_mul 1).symm⟩
  · exact ⟨hV.1, fun x y => hV.2 x.1 y.1⟩
  · intro X
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    simp [hi, hj, unitaryChannel, conjSuperop, Matrix.trace]
  · intro x y X
    ext p q
    change N (fun i j => tensorAction (unitaryChannel (U x)) (unitaryChannel 1) X
      (i, 0) (j, 0)) p.2 q.2 =
      tensorAction (unitaryChannel 1) (unitaryChannel (V x)) (pointMap N X) p q
    rw [tensor_unitary_right_trivial, tensor_unitary_left_trivial]
    exact congrArg (fun L : Op (Fin d) => L p.2 q.2) (hN x (fun i j => X (i, 0) (j, 0)))

end PointFeedback

/-- Apply the regularized converse after adding singleton ports to the point channel. -/
theorem solution {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (N : Superop (Fin a) (Fin d)) (hN : IsChannel N)
    (hcov : HasPointDesign N)
    (n : ℕ) (hn : 0 < n) (epsilon alpha : ℝ)
    (hepsilon : 0 ≤ epsilon ∧ epsilon < 1)
    (halpha : 1 < alpha) :
    feedbackFinite N n epsilon ≤ pointUpsilon (sandwichedD alpha) N +
      (((1 : ℝ)/n : ℝ) : EReal) * penalty alpha epsilon := by
  let : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have h := feedback_finite_regularized ha hd N hN n hn epsilon alpha hepsilon halpha
  have hpoint := PointFeedback.pointMap_channel hN
  have hsingle := bicovariant_regularized_bound (pointMap N) (by
    have hdec : @instDecidableEqProd (Fin a) (Fin 1) (Classical.decEq _) (Classical.decEq _) =
        @instDecidableEqProd (Fin a) (Fin 1) (instDecidableEqFin a) (instDecidableEqFin 1) :=
      Subsingleton.elim _ _
    change @IsChannel _ _ _ _ (@instDecidableEqProd _ _ (Classical.decEq _) (Classical.decEq _)) _
    rw [hdec]
    exact hpoint) (PointFeedback.pointMap_bicovariant hcov) alpha halpha
  exact h.trans (add_le_add_left hsingle _)
