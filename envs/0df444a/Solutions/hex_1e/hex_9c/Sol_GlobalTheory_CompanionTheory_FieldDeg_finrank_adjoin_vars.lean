-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FieldDeg.finrank_adjoin_vars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:54:54.246196+00:00
-- url     : https://prove2.me/submissions/a1c90005-20cd-44da-a5dd-c45e1fd318b9

import Mathlib
import Definitions.hex_f6.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_BasisExtend
import Definitions.hex_eb.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankAdjoinVarsField
import Theorems.hex_6a.hex_9f.Thm_GlobalTheory_CompanionTheory_FieldDeg_finrank_fraction_over_adjoin_X_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FieldDeg
open ReciprocityTheory.ChartRestriction.G.T0.VariableBasisExtension
namespace GlobalTheory.CompanionTheory.FieldDeg
theorem _root_.solution : ∀ (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] (fn : Ω₀ →+* Ω) (I : Type) (d : ℕ), 0 < d → (letI := fn.toAlgebra; Module.finrank Ω₀ Ω = d) → letI := ((algebraMap Ω (FractionRing (MvPolynomial I Ω))).comp fn).toAlgebra; Module.finrank (IntermediateField.adjoin Ω₀ (Set.range fun q : I => algebraMap (MvPolynomial I Ω) (FractionRing (MvPolynomial I Ω)) (MvPolynomial.X q))) (FractionRing (MvPolynomial I Ω)) = d := by
  intro Ω₀ Ω _ _ fn I d hd hfin
  letI : Algebra Ω₀ Ω := fn.toAlgebra
  haveI : FiniteDimensional Ω₀ Ω := Module.finite_of_finrank_pos (hfin ▸ hd)
  letI : Algebra Ω₀ (FractionRing (MvPolynomial I Ω)) :=
    ((algebraMap Ω (FractionRing (MvPolynomial I Ω))).comp fn).toAlgebra
  exact (finrank_fraction_over_adjoin_X_eq Ω₀ Ω I rfl).trans hfin
end GlobalTheory.CompanionTheory.FieldDeg
