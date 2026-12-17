-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.Orbit.sub_one_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:39:41.337485+00:00
-- url     : https://prove2.me/submissions/fe690ac7-9738-493a-a5bd-ef9d356ca6e9

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_1d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosed
import Definitions.hex_cf.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObjectStatement
import Definitions.hex_c6.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_EqOfSpecializes
import Definitions.hex_02.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnramifiedPrimeIdempotent
import Definitions.hex_01.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Orbit
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] {p : ℕ} (hp : p.Prime) {ζ : O}
    (h : IsPrimitiveRoot ζ p) : ∃ u : O, IsUnit u ∧ (ζ - 1) ^ (p - 1) = u * (p : O) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hev := congrArg (Polynomial.eval 1) (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h)
  rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
  have hassoc : ∀ w ∈ primitiveRoots p O, Associated (ζ - 1) (1 - w) := by
    intro w hw
    rw [mem_primitiveRoots hp.pos] at hw
    obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one hw.pow_eq_one
    have hi := (h.pow_iff_coprime hp.pos i).1 hw
    have h2 := h.associated_sub_one_pow_sub_one_of_coprime hi
    rw [← neg_sub (ζ ^ i) 1]
    exact h2.neg_right
  have hprod : Associated ((ζ - 1) ^ (primitiveRoots p O).card)
      (∏ w ∈ primitiveRoots p O, (1 - w)) := by
    rw [← Finset.prod_const]
    exact Associated.prod _ _ _ hassoc
  rw [h.card_primitiveRoots, Nat.totient_prime hp] at hprod
  obtain ⟨u, hu⟩ := hprod
  refine ⟨↑u⁻¹, Units.isUnit _, ?_⟩
  rw [hev, ← hu, _root_.mul_left_comm, Units.inv_mul, _root_.mul_one]
