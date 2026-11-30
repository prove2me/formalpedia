-- Prove2me | Definitions.hex_34.hex_b2.Def_ALMC_037
-- name    : ALMC_037
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:53:49.122053+00:00
-- url     : https://prove2.me/theorems/34b2b1b6-4242-5647-9ba8-580678731d56
-- title:
--   Almost-linear modular composition library, part 037
-- statement:
--   Part `ALMC_037` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.BasisCoordinateProgram` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_031`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_1b.hex_e5.Def_ALMC_031

section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
theorem basisCoordinateCircuit_ring_independent (R S : Type u) [CommRing R] [CommRing S]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    basisCoordinateCircuit R L es h hh = basisCoordinateCircuit S L es h hh := rfl
theorem basisCoordinateCircuit_smul {R : Type u} [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (d : BasisCoordinateFixed L es h → R) (c : R) (x : Block (2 ^ es.sum) L → R) :
    (basisCoordinateCircuit R L es h hh).eval (Sum.elim d (c • x)) =
      c • (basisCoordinateCircuit R L es h hh).eval (Sum.elim d x) := by
  simp only [basisCoordinateCircuit, coordinateSolveCircuit_eval]
  have hrhs : (basisMixedAction R L es h hh L).eval (Sum.elim d (c • x)) =
      c • (basisMixedAction R L es h hh L).eval (Sum.elim d x) :=
    momentActionCircuit_smul _ _ _ _ _ _ _ _ _ _ _
  rw [hrhs]
  exact solve_moment_smul _ _ _ _ _ _ _ _ _ _ _ _
noncomputable def basisCoordinateFlatCircuit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Circuit (BasisCoordinateFixed L es h ⊕ Fin (2 ^ es.sum * L)) (Fin (2 ^ es.sum * L)) :=
  flattenBlockCircuit (2 ^ es.sum) L (basisCoordinateCircuit R L es h hh)
theorem basisCoordinateFlatCircuit_homogeneous (K : Type u) [CommRing K]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Circuit.RightHomogeneous.{u} (basisCoordinateFlatCircuit K L es h hh) := by
  intro S _ d c x
  change (basisCoordinateFlatCircuit S L es h hh).eval (Sum.elim d (fun i => c * x i)) =
    fun j => c * (basisCoordinateFlatCircuit S L es h hh).eval (Sum.elim d x) j
  simp only [basisCoordinateFlatCircuit, flattenBlockCircuit_eval]
  have hs := basisCoordinateCircuit_smul L es h hh d c
    (fun ij => unflatten x ij.1 ij.2)
  change (basisCoordinateCircuit S L es h hh).eval
    (Sum.elim d (fun ij => c * unflatten x ij.1 ij.2)) =
      fun ij => c * (basisCoordinateCircuit S L es h hh).eval
        (Sum.elim d (fun ij => unflatten x ij.1 ij.2)) ij at hs
  funext t
  exact congrFun hs (finProdFinEquiv.symm t)
noncomputable def basisCoordinateParameterCount (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) : ℕ :=
  Fintype.card (basisCoordinateFlatCircuit R L es h hh).Tape
noncomputable def basisCoordinatePreparation (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Circuit (BasisCoordinateFixed L es h) (Fin (basisCoordinateParameterCount R L es h hh)) :=
  Circuit.parameterPreparation.{u} (basisCoordinateFlatCircuit R L es h hh)
noncomputable def basisCoordinateProgram (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    LinearStraightLine.Program (basisCoordinateParameterCount R L es h hh)
      (2 ^ es.sum * L) (2 ^ es.sum * L) :=
  Circuit.linearizedProgram.{u} (basisCoordinateFlatCircuit R L es h hh)
theorem basisCoordinateParameterCount_eq (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    basisCoordinateParameterCount R L es h hh =
      2 * (basisCoordinateCircuit R L es h hh).multiplications := by
  have hc := Circuit.tape_card (basisCoordinateFlatCircuit R L es h hh)
  rw [basisCoordinateFlatCircuit, flattenBlockCircuit_multiplications] at hc
  exact hc
theorem basisCoordinatePreparation_cost (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinatePreparation R L es h hh).cost = (basisCoordinateCircuit R L es h hh).cost := by
  exact (Circuit.parameterPreparation_cost.{u} (basisCoordinateFlatCircuit R L es h hh)).trans
    (flattenBlockCircuit_cost _ _ _)
theorem basisCoordinatePreparation_multiplications (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinatePreparation R L es h hh).multiplications =
      (basisCoordinateCircuit R L es h hh).multiplications := by
  exact (Circuit.parameterPreparation_multiplications.{u}
    (basisCoordinateFlatCircuit R L es h hh)).trans (flattenBlockCircuit_multiplications _ _ _)
theorem basisCoordinatePreparation_constantBits (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinatePreparation R L es h hh).constantBits =
      (basisCoordinateCircuit R L es h hh).constantBits := by
  exact (Circuit.parameterPreparation_constantBits.{u}
    (basisCoordinateFlatCircuit R L es h hh)).trans (flattenBlockCircuit_constantBits _ _ _)
theorem basisCoordinateProgram_cost (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateProgram R L es h hh).cost =
      (basisCoordinateCircuit R L es h hh).additions +
        (basisCoordinateCircuit R L es h hh).negations +
          3 * (basisCoordinateCircuit R L es h hh).multiplications := by
  have hc := Circuit.linearizedProgram_cost.{u} (basisCoordinateFlatCircuit R L es h hh)
  simp only [basisCoordinateFlatCircuit, flattenBlockCircuit_additions,
    flattenBlockCircuit_negations, flattenBlockCircuit_multiplications] at hc
  exact hc
theorem basisCoordinateProgram_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateProgram R L es h hh).cost ≤ 3 * (basisCoordinateCircuit R L es h hh).cost := by
  rw [basisCoordinateProgram_cost]
  unfold Circuit.cost
  omega
theorem basisCoordinateProgram_multiplications (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateProgram R L es h hh).compile.multiplications =
      2 * (basisCoordinateCircuit R L es h hh).multiplications := by
  have hc := Circuit.linearizedProgram_multiplications.{u} (basisCoordinateFlatCircuit R L es h hh)
  rw [basisCoordinateFlatCircuit, flattenBlockCircuit_multiplications] at hc
  exact hc
theorem basisCoordinateProgram_constantBits (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateProgram R L es h hh).compile.constantBits = 0 :=
  LinearStraightLine.Program.compile_constantBits _
theorem basisCoordinatePreparedForward_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinatePreparation R L es h hh).cost +
      (basisCoordinateProgram R L es h hh).cost ≤
        4 * (basisCoordinateCircuit R L es h hh).cost := by
  rw [basisCoordinatePreparation_cost]
  have hp := basisCoordinateProgram_cost_le R L es h hh
  omega
theorem basisCoordinateProgram_eval {R : Type u} [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (d : BasisCoordinateFixed L es h → R) (x : Fin (2 ^ es.sum * L) → R) :
    (basisCoordinateProgram R L es h hh).eval ((basisCoordinatePreparation R L es h hh).eval d) x =
      (basisCoordinateFlatCircuit R L es h hh).eval (Sum.elim d x) :=
  Circuit.linearizedProgram_correct _ (basisCoordinateFlatCircuit_homogeneous R L es h hh) d x
private theorem quotientFlat_injective {R : Type u} [CommRing R] (n q : ℕ) :
    Function.Injective (fun x : Fin (n * q) → R => toBlocks (unflatten (r := n) (q := q) x)) := by
  intro x y hxy
  have hu : unflatten x = unflatten y := by
    funext i
    exact toTruncated_injective q (congrFun hxy i)
  simpa only [flatten_unflatten] using congrArg flatten hu
theorem basisCoordinateFlatCircuit_quotient {R : Type u} [CommRing R]
    (L : ℕ) (hL : 0 < L) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ)
    (x : Fin (2 ^ es.sum * L) → R) :
    toBlocks (unflatten ((basisCoordinateFlatCircuit R L es h hh).eval
      (Sum.elim (Sum.elim a M) x))) =
        basisChange (2 ^ es.sum) L a es b h *ᵥ toBlocks (unflatten x) := by
  rw [basisCoordinateFlatCircuit, flattenBlockCircuit_eval, unflatten_flatten]
  exact basisCoordinateCircuit_correct L hL es h hh a b M hM
    (fun ij => unflatten x ij.1 ij.2)
theorem basisCoordinateProgram_coefficientMap {R : Type u} [CommRing R]
    (L : ℕ) (hL : 0 < L) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ)
    (x : Fin (2 ^ es.sum * L) → R) :
    (basisCoordinateProgram R L es h hh).eval
      ((basisCoordinatePreparation R L es h hh).eval (Sum.elim a M)) x =
        coefficientMap (matrixCoefficients (basisChange (2 ^ es.sum) L a es b h)) x := by
  rw [basisCoordinateProgram_eval]
  apply quotientFlat_injective (2 ^ es.sum) L
  dsimp only
  rw [basisCoordinateFlatCircuit_quotient L hL es h hh a b M hM, coefficientMap_quotient]
end AlmostLinear
end


