-- Prove2me | solution 1 for TwoReLULayers.DepthCollapse.affine_and_binary_max_network
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:54.849491+00:00
-- url     : https://prove2.me/submissions/b1de4b40-6ec9-4f0f-bec0-4c9451c2637b

import Definitions.hex_34.hex_83.Def_TwoReLULayers_DepthCollapse_Construction

open TwoReLULayers.DepthCollapse

noncomputable section

private def coord (R : Subfield ℝ) {n : ℕ} (i : Fin n) : AffineScalar R n :=
  ⟨fun j => if i = j then 1 else 0, 0⟩

private lemma coord_eval (R : Subfield ℝ) {n : ℕ} (i : Fin n) (x : E n) :
    (coord R i).eval x = x i := by
  simp only [coord, AffineScalar.eval]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

private lemma pad_relu (R : Subfield ℝ) {n : ℕ} (y : E n) :
    relu (affineEval (coord R) (relu y)) = relu y := by
  ext i
  change max 0 ((coord R i).eval (relu y)) = max 0 (y i)
  rw [coord_eval]
  exact max_eq_right (le_max_left 0 (y i))

private lemma max_affines {R : Subfield ℝ} {n : ℕ} (a b : AffineScalar R n) :
    (fun x => max (a.eval x) (b.eval x)) ∈ ReLU2 R n := by
  let negA : AffineScalar R n := ⟨fun i => -a.weight i, -a.bias⟩
  let diff : AffineScalar R n := ⟨fun i => b.weight i - a.weight i, b.bias - a.bias⟩
  let first : AffineR R n 3 := ![a, negA, diff]
  let out : AffineScalar R 3 := ⟨![1, -1, 1], 0⟩
  refine ⟨⟨3, 3, first, coord R, out⟩, ?_⟩
  intro x
  have hneg : negA.eval x = -a.eval x := by
    simp [negA, AffineScalar.eval, Finset.sum_neg_distrib, add_comm]
  have hdiff : diff.eval x = b.eval x - a.eval x := by
    simp [diff, AffineScalar.eval, sub_mul, Finset.sum_sub_distrib]
    ring
  have hout (y : E 3) : out.eval y = y 0 - y 1 + y 2 := by
    simp [out, AffineScalar.eval, Fin.sum_univ_three, sub_eq_add_neg]
  change max (a.eval x) (b.eval x) =
    out.eval (relu (affineEval (coord R) (relu (affineEval first x))))
  rw [pad_relu, hout]
  change max (a.eval x) (b.eval x) =
    max 0 (a.eval x) - max 0 (negA.eval x) + max 0 (diff.eval x)
  rw [hneg, hdiff, max_comm 0 (a.eval x), max_comm 0 (-a.eval x),
    max_zero_sub_max_neg_zero_eq_self, add_max, add_zero, add_comm _ (b.eval x - a.eval x),
    sub_add_cancel]

theorem solution (R : Subfield ℝ) :
    (∀ n : ℕ, 1 ≤ n → ∀ a : AffineScalar R n, a.eval ∈ ReLU2 R n) ∧
    (maxCoord : E 1 → ℝ) ∈ ReLU2 R 1 ∧
    (maxCoord : E 2 → ℝ) ∈ ReLU2 R 2 := by
  have aff {n : ℕ} (a : AffineScalar R n) : a.eval ∈ ReLU2 R n := by
    simpa only [max_self] using max_affines a a
  refine ⟨fun _ _ a => aff a, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := aff (coord R (0 : Fin 1))
    refine ⟨N, fun x => ?_⟩
    rw [← hN, coord_eval]
    simp [maxCoord, Fin.range_fin_succ]
  · obtain ⟨N, hN⟩ := max_affines (coord R (0 : Fin 2)) (coord R 1)
    refine ⟨N, fun x => ?_⟩
    rw [← hN]
    simp [coord_eval, maxCoord, Fin.range_fin_succ, Fin.tail]

end
