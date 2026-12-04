-- Prove2me | solution 1 for PPRInstOpt.UnknownN.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:52:05.626375+00:00
-- url     : https://prove2.me/submissions/25019f89-fba7-4b35-a1d8-8bce9c9298ad

import Mathlib
import Definitions.hex_cd.hex_58.Def_PPRInstOpt_UnknownN_Graph

open scoped BigOperators

namespace PPRInstOpt.UnknownN.L51

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {V : Type} [Fintype V] [DecidableEq V]

instance geomInst : HasSummableGeomSeries (Matrix V V ℝ) := by
  have : CompleteSpace (Matrix V V ℝ) := FiniteDimensional.complete ℝ _
  infer_instance

lemma entry_tsum (A : Matrix V V ℝ) (hs : Summable fun k : ℕ => A ^ k) (i j : V) :
    (∑' k : ℕ, A ^ k) i j = ∑' k : ℕ, (A ^ k) i j := by
  have h1 : Summable (fun k : ℕ => (A ^ k : V → V → ℝ)) := hs
  have e1 := tsum_apply (x := i) h1
  have e2 := tsum_apply (x := j) (Pi.summable.1 h1 i)
  exact (congrFun e1 j).trans e2

lemma norm_le_of_rows (A : Matrix V V ℝ) (c : ℝ) (hc : 0 ≤ c) (h0 : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j ≤ c) : ‖A‖ ≤ c := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (⟨c, hc⟩ : NNReal) := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    push_cast
    have : ∀ j, ‖A i j‖ = A i j := fun j => Real.norm_of_nonneg (h0 i j)
    simp only [this]; exact hr i
  exact_mod_cast this

lemma pow_nonneg' (A : Matrix V V ℝ) (h0 : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j := by
  induction k with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih i x) (h0 x j)

lemma tsum_entry_nonneg (A : Matrix V V ℝ) (h0 : ∀ i j, 0 ≤ A i j) (hA : ‖A‖ < 1) (i j : V) :
    0 ≤ (∑' k : ℕ, A ^ k) i j := by
  have hs := summable_geometric_of_norm_lt_one hA
  rw [entry_tsum A hs]
  exact tsum_nonneg fun k => pow_nonneg' A h0 k i j

omit [Fintype V] in
lemma transMat_nonneg (G : PPRInstOpt.UnknownN.Digraph V) (i j : V) : 0 ≤ transMat G i j := by
  unfold transMat; split_ifs <;> positivity

lemma transMat_row (G : PPRInstOpt.UnknownN.Digraph V) (i : V) : ∑ j, transMat G i j = 1 := by
  unfold transMat
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfil : (Finset.univ.filter fun j => j ∈ G.outList i) = (G.outList i).toFinset := by
    ext j; simp
  rw [hfil, List.toFinset_card_of_nodup (G.outList_nodup i)]
  have : (G.outList i).length ≠ 0 := by
    simpa [List.length_eq_zero_iff] using G.outList_ne_nil i
  unfold Digraph.dout
  field_simp

end PPRInstOpt.UnknownN.L51

open PPRInstOpt.UnknownN PPRInstOpt.UnknownN.L51 in
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (G : PPRInstOpt.UnknownN.Digraph V) (u v w : V) :
    ppr α G u w * ppr α G w v ≤ ppr α G u v := by
  set M : Matrix V V ℝ := (1 - α) • transMat G with hM
  have hMn : ∀ i j, 0 ≤ M i j := fun i j => by
    simp only [hM, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by linarith) (transMat_nonneg G i j)
  have hMr : ∀ i, ∑ j, M i j = 1 - α := fun i => by
    simp only [hM, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, transMat_row, mul_one]
  have hMnorm : ‖M‖ < 1 :=
    lt_of_le_of_lt (norm_le_of_rows M (1 - α) (by linarith) hMn fun i => (hMr i).le)
      (by linarith)
  set T : Matrix V V ℝ := fun x y => if x = w then 0 else M x y with hT
  have hTn : ∀ i j, 0 ≤ T i j := fun i j => by
    simp only [hT]; split_ifs
    · exact le_refl 0
    · exact hMn i j
  have hTnorm : ‖T‖ < 1 := by
    refine lt_of_le_of_lt (norm_le_of_rows T (1 - α) (by linarith) hTn fun i => ?_)
      (by linarith)
    simp only [hT]; split_ifs
    · simp; linarith
    · exact (hMr i).le
  set R := ∑' k : ℕ, M ^ k with hR
  set S := ∑' k : ℕ, T ^ k with hS
  have hRn := tsum_entry_nonneg M hMn hMnorm
  have hSn := tsum_entry_nonneg T hTn hTnorm
  have h1 : (1 - M) * R = 1 := mul_neg_geom_series M hMnorm
  have h2 : R * (1 - M) = 1 := geom_series_mul_neg M hMnorm
  have h3 : S * (1 - T) = 1 := geom_series_mul_neg T hTnorm
  -- ppr = α R
  have hppr : ∀ a b, ppr α G a b = α * R a b := by
    intro a b
    have hs := summable_geometric_of_norm_lt_one hMnorm
    rw [hR, entry_tsum M hs, ← tsum_mul_left]
    unfold ppr
    congr 1; ext k
    rw [hM, smul_pow, Matrix.smul_apply, smul_eq_mul]; ring
  -- row sums of R are 1/α
  have hRrow : ∀ a, α * ∑ b, R a b = 1 := by
    intro a
    have hv : (1 - M).mulVec (fun _ => (1 : ℝ)) = fun _ => α := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_one,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, hMr]
      ring
    have := congrArg (fun X : Matrix V V ℝ => X.mulVec (fun _ => (1 : ℝ)) a) h2
    simp only [← Matrix.mulVec_mulVec, hv, Matrix.one_mulVec] at this
    simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm] using this
  have hRww : α * R w w ≤ 1 := by
    rw [← hRrow w]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun b _ => hRn w b) (Finset.mem_univ w)) hα0.le
  -- R = S + S E R, E = row w of M
  set E : Matrix V V ℝ := fun x y => if x = w then M w y else 0 with hE
  have hME : M = T + E := by
    ext x y
    show M x y = (if x = w then 0 else M x y) + (if x = w then M w y else 0)
    split_ifs with h <;> simp [h]
  have hkey : R = S + S * E * R := by
    have hA : (1 - T) * R = 1 + E * R := by
      rw [show (1 : Matrix V V ℝ) - T = (1 - M) + E by rw [hME]; abel, add_mul, h1]
    have : S * ((1 - T) * R) = S + S * E * R := by rw [hA]; noncomm_ring
    rwa [← mul_assoc, h3, one_mul] at this
  have hMR : M * R = R - 1 := by rw [← h1]; noncomm_ring
  have hentry : ∀ b, R u b = S u b + S u w * (R w b - (1 : Matrix V V ℝ) w b) := by
    intro b
    have := congrFun (congrFun hkey u) b
    rw [this, mul_assoc, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single w]
    · congr 1
      have : (E * R) w b = (M * R) w b := by rw [Matrix.mul_apply, Matrix.mul_apply]; simp [hE]
      rw [this, hMR, Matrix.sub_apply]
    · intro x _ hx; rw [Matrix.mul_apply]; simp [hE, hx]
    · simp
  have hRw : R u w = S u w * R w w := by
    rw [hentry w]; simp only [Matrix.one_apply, if_true]; ring
  have hRv : S u w * R w v ≤ R u v := by
    rw [hentry v]
    by_cases hv : w = v
    · subst hv; simp only [Matrix.one_apply, if_true]; nlinarith
    · simp only [Matrix.one_apply, hv, if_false, sub_zero]
      linarith [hSn u v]
  have hSR : 0 ≤ α * (S u w * R w v) :=
    mul_nonneg hα0.le (mul_nonneg (hSn u w) (hRn w v))
  rw [hppr, hppr, hppr, hRw]
  calc α * (S u w * R w w) * (α * R w v) = (α * R w w) * (α * (S u w * R w v)) := by ring
    _ ≤ 1 * (α * (S u w * R w v)) := mul_le_mul_of_nonneg_right hRww hSR
    _ ≤ α * R u v := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hRv hα0.le
