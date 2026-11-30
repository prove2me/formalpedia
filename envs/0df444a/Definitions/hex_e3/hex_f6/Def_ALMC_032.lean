-- Prove2me | Definitions.hex_e3.hex_f6.Def_ALMC_032
-- name    : ALMC_032
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:26:05.354095+00:00
-- url     : https://prove2.me/theorems/e3f633f4-5ab9-59aa-905a-2d38222e554e
-- title:
--   Almost-linear modular composition library, part 032
-- statement:
--   Part `ALMC_032` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.BasisCoordinateFlatten` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_013`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_f4.hex_9f.Def_ALMC_013

section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic
variable {P : Type} [Fintype P]
def flattenBlockCircuit (n q : ℕ)
    (C : Circuit (P ⊕ (Fin n × Fin q)) (Fin n × Fin q)) :
    Circuit (P ⊕ Fin (n * q)) (Fin (n * q)) :=
  Circuit.comp
    (Circuit.wire fun z : P ⊕ (Fin n × Fin q) =>
      Sum.elim (Sum.inl : P → P ⊕ Fin (n * q))
        (fun ij => Sum.inr (finProdFinEquiv ij)) z)
    (Circuit.comp C (Circuit.wire fun t : Fin (n * q) => finProdFinEquiv.symm t))
theorem flattenBlockCircuit_eval {R : Type*} [Ring R] (n q : ℕ)
    (C : Circuit (P ⊕ (Fin n × Fin q)) (Fin n × Fin q))
    (d : P → R) (x : Fin (n * q) → R) :
    (flattenBlockCircuit (P := P) n q C).eval (Sum.elim d x) =
      flatten (fun i j =>
        C.eval (Sum.elim d (fun ij => unflatten x ij.1 ij.2)) (i, j)) := by
  have hinput : (fun z : P ⊕ (Fin n × Fin q) =>
      (Sum.elim d x) (Sum.elim (Sum.inl : P → P ⊕ Fin (n * q))
        (fun ij => Sum.inr (finProdFinEquiv ij)) z)) =
      Sum.elim d (fun ij => unflatten x ij.1 ij.2) := by
    funext z
    cases z <;> rfl
  funext t
  change (Circuit.comp
      (Circuit.wire fun z : P ⊕ (Fin n × Fin q) =>
        Sum.elim (Sum.inl : P → P ⊕ Fin (n * q))
          (fun ij => Sum.inr (finProdFinEquiv ij)) z)
      (Circuit.comp C (Circuit.wire fun t : Fin (n * q) => finProdFinEquiv.symm t))).eval
      (Sum.elim d x) t = _
  rw [Circuit.eval_comp, Circuit.eval_comp]
  change C.eval (fun z : P ⊕ (Fin n × Fin q) =>
      (Sum.elim d x) (Sum.elim (Sum.inl : P → P ⊕ Fin (n * q))
        (fun ij => Sum.inr (finProdFinEquiv ij)) z)) (finProdFinEquiv.symm t) = _
  rw [hinput]
  rfl
theorem flattenBlockCircuit_additions (n q : ℕ)
    (C : Circuit (P ⊕ (Fin n × Fin q)) (Fin n × Fin q)) :
    (flattenBlockCircuit (P := P) n q C).additions = C.additions := by
  simp [flattenBlockCircuit, Circuit.additions]
theorem flattenBlockCircuit_negations (n q : ℕ)
    (C : Circuit (P ⊕ (Fin n × Fin q)) (Fin n × Fin q)) :
    (flattenBlockCircuit (P := P) n q C).negations = C.negations := by
  simp [flattenBlockCircuit, Circuit.negations]
theorem flattenBlockCircuit_multiplications (n q : ℕ)
    (C : Circuit (P ⊕ (Fin n × Fin q)) (Fin n × Fin q)) :
    (flattenBlockCircuit (P := P) n q C).multiplications = C.multiplications := by
  simp [flattenBlockCircuit, Circuit.multiplications]
theorem flattenBlockCircuit_constantBits (n q : ℕ)
    (C : Circuit (P ⊕ (Fin n × Fin q)) (Fin n × Fin q)) :
    (flattenBlockCircuit (P := P) n q C).constantBits = C.constantBits := by
  simp [flattenBlockCircuit, Circuit.constantBits]
theorem flattenBlockCircuit_cost (n q : ℕ)
    (C : Circuit (P ⊕ (Fin n × Fin q)) (Fin n × Fin q)) :
    (flattenBlockCircuit (P := P) n q C).cost = C.cost := by
  simp [Circuit.cost, flattenBlockCircuit_additions, flattenBlockCircuit_negations,
    flattenBlockCircuit_multiplications]
end AlmostLinear
end


