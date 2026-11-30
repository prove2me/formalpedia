-- Prove2me | solution 1 for PINNNeuralTangent.pinn_training_dynamics
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:07:10.713255+00:00
-- url     : https://prove2.me/submissions/e3b79d7a-9a26-40d2-b18e-cc199993c508

import Mathlib
import Definitions.hex_80.hex_08.Def_PINNNeuralTangent_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

namespace PINNNeuralTangent

theorem _root_.solution {d : ℕ} {P : Type*} [Fintype P] [DecidableEq P] {Nb Nr : ℕ}
    (Ω : Set (Fin d → ℝ)) (hΩ : Bornology.IsBounded Ω)
    (Lop : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → (P → ℝ) → ℝ)
    (f g : (Fin d → ℝ) → ℝ) (xb : Fin Nb → Fin d → ℝ) (xr : Fin Nr → Fin d → ℝ)
    (hxb : ∀ i, xb i ∈ frontier Ω) (hxr : ∀ j, xr j ∈ Ω)
    (hu : ∀ i, Differentiable ℝ (bdryOutputs u xb i))
    (hLu : ∀ j, Differentiable ℝ (opOutputs Lop u xr j))
    (T : ℝ) (hT : 0 < T) (θ : ℝ → P → ℝ)
    (hθ : IsGradFlow (pinnLoss (bdryOutputs u xb) (opOutputs Lop u xr)
      (fun i => g (xb i)) (fun j => f (xr j))) θ T) :
    (∀ t, ntkBlock (opOutputs Lop u xr) (bdryOutputs u xb) (θ t) =
      (ntkBlock (bdryOutputs u xb) (opOutputs Lop u xr) (θ t)).transpose) ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt
        (fun s => Sum.elim (fun i => u (xb i) (θ s)) (fun j => opOutput Lop u (xr j) (θ s)))
        (-(pinnNTK (bdryOutputs u xb) (opOutputs Lop u xr) (θ t)).mulVec
          (Sum.elim (fun i => u (xb i) (θ t) - g (xb i))
            (fun j => opOutput Lop u (xr j) (θ t) - f (xr j))))
        (Set.Icc 0 T) t := by
  classical
  constructor
  · intro t
    ext i j
    simp [ntkBlock, mul_comm]
  intro t ht
  let U := bdryOutputs u xb
  let R := opOutputs Lop u xr
  let Y : Fin Nb ⊕ Fin Nr → (P → ℝ) → ℝ := Sum.elim U R
  let c : Fin Nb ⊕ Fin Nr → ℝ := Sum.elim (fun i => g (xb i)) (fun j => f (xr j))
  let q := θ t
  let L := pinnLoss U R (fun i => g (xb i)) (fun j => f (xr j))
  have dy (i) : Differentiable ℝ (Y i) := by cases i with
    | inl i => exact hu i
    | inr j => exact hLu j
  have slice (F : (P → ℝ) → ℝ) (h : Differentiable ℝ F) (p : P) :
      HasDerivAt (fun s => F (Function.update q p s))
        (fderiv ℝ F q (Pi.single p 1)) (q p) := by
    have H := (h (Function.update q p (q p))).hasFDerivAt.comp_hasDerivAt (q p)
      (hasDerivAt_update q p (q p))
    simpa [Function.comp_def] using H
  have pd_eq (i) (p) : pd (Y i) q p = fderiv ℝ (Y i) q (Pi.single p 1) :=
    (slice _ (dy i) p).deriv
  have loss (p) : pd L q p = ∑ i, (Y i q - c i) * pd (Y i) q p := by
    have H (i) := (((slice _ (dy i) p).sub_const (c i)).pow 2)
    have A := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => H i)).const_mul (1/2 : ℝ)
    have eqL : L = fun z => (1/2 : ℝ) * ∑ i, (Y i z - c i)^2 := by
      funext z
      simp [L, pinnLoss, Fintype.sum_sum_type, Y, c, mul_add]
    have A' := A.deriv
    simp only [Pi.pow_apply, Function.update_eq_self] at A'
    change deriv (fun s => L (Function.update q p s)) (q p) = _
    rw [eqL]
    dsimp only
    rw [A', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pd_eq]
    simp
    ring
  have decomp (v : P → ℝ) : v = ∑ p, v p • Pi.single p (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have outputs (s) : (Sum.elim (fun i => u (xb i) (θ s)) (fun j => opOutput Lop u (xr j) (θ s))) = fun i => Y i (θ s) := by
    funext i
    cases i <;> rfl
  have residual : (Sum.elim (fun i => u (xb i) (θ t) - g (xb i))
      (fun j => opOutput Lop u (xr j) (θ t) - f (xr j))) = fun j => Y j q - c j := by
    funext j
    cases j <;> rfl
  simp_rw [outputs, residual]
  apply hasDerivWithinAt_pi.mpr
  intro i
  have H := ((dy i q).hasFDerivAt.comp_hasDerivWithinAt t (hθ t ht))
  change HasDerivWithinAt (fun s => Y i (θ s)) _ _ _
  suffices heq : -(∑ j, pinnNTK U R q i j * (Y j q - c j)) =
    fderiv ℝ (Y i) q (fun p => -pd L q p) by
    change HasDerivWithinAt _ (-(∑ j, pinnNTK U R q i j * (Y j q - c j))) _ _
    rw [heq]
    exact H
  rw [decomp (fun p => -pd L q p), map_sum]
  simp only [map_smul, smul_eq_mul, ← pd_eq, loss, neg_mul, Finset.sum_neg_distrib]
  congr 1
  have block (j) : pinnNTK U R q i j = ∑ p, pd (Y i) q p * pd (Y j) q p := by
    cases i <;> cases j <;> rfl
  simp_rw [block, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro j _
  ring

end PINNNeuralTangent
