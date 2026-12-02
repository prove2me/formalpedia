-- Prove2me | solution 1 for GlobalTheory.WildChar.pow_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:41:02.092432+00:00
-- url     : https://prove2.me/submissions/8ea71f01-aef0-47d7-ac6e-1d1ceddb8da0

import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_bb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterTrivialAtWildOfCoprimePow
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.WildChar
theorem _root_.solution {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (A : ValuationSubring Ω)
    (τ : Gal(Ω/F)) (hτ : ∀ y : Ω, y ≠ 0 → A.valuation (τ y / y - 1) < 1) (y : Ω) (hy : y ≠ 0) :
    ∀ i : ℕ, A.valuation ((τ ^ i) y - y) < A.valuation y  := by
  have hτ' : ∀ z : Ω, z ≠ 0 → A.valuation (τ z - z) < A.valuation z := by
    intro z hz
    have h1 := hτ z hz
    have hv : 0 < A.valuation z := (Valuation.pos_iff _).2 hz
    have e : τ z - z = (τ z / z - 1) * z := by field_simp
    rw [e, map_mul]
    calc A.valuation (τ z / z - 1) * A.valuation z < 1 * A.valuation z := mul_lt_mul_of_pos_right h1 hv
      _ = A.valuation z := one_mul _
  intro i
  induction i with
  | zero =>
    rw [pow_zero, AlgEquiv.one_apply, sub_self, map_zero]
    exact (Valuation.pos_iff _).2 hy
  | succ i ih =>
    have hz : (τ ^ i) y ≠ 0 := by
      intro h0
      rw [h0] at ih
      simp at ih
    have heq : A.valuation ((τ ^ i) y) = A.valuation y := by
      have h3 : (τ ^ i) y = y + ((τ ^ i) y - y) := by ring
      rw [h3]
      exact Valuation.map_add_eq_of_lt_left _ ih
    have e : (τ ^ (i + 1)) y - y = (τ ((τ ^ i) y) - (τ ^ i) y) + ((τ ^ i) y - y) := by
      rw [pow_succ', AlgEquiv.mul_apply]; ring
    rw [e]
    calc A.valuation ((τ ((τ ^ i) y) - (τ ^ i) y) + ((τ ^ i) y - y))
        ≤ max (A.valuation (τ ((τ ^ i) y) - (τ ^ i) y)) (A.valuation ((τ ^ i) y - y)) := Valuation.map_add _ _ _
      _ < A.valuation y := max_lt (by rw [← heq]; exact hτ' _ hz) ih

