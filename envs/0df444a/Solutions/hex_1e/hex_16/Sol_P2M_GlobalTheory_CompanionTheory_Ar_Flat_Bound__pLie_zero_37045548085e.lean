-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__pLie_zero_37045548085e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:54:59.512767+00:00
-- url     : https://prove2.me/submissions/32115ba0-5290-49ff-9c83-593c55de375d

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_92.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HBBound
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
import Definitions.hex_59.hex_2f.Def_Development_AutomorphicSpectrum_RootSurvey_GeometrySurvey_ExistsTopDegreeCoefficientFormAndEqOnTopForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
omit [Fintype Ψ] [DecidableEq Ψ]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
theorem _root_.solution {j : ℕ} (hj : j ≤ N) (s : Ψ ⊕ Ψ) : (pLie j 0 s : RP Ψ N) = C (rk N j s) := by
  have hc : (Finset.univ.filter fun i : Fin N => (i : ℕ) < j).card = j := by
    rw [Fin.card_filter_val_lt]; omega
  have hc' : (Finset.univ.filter fun i : Fin N => j ≤ (i : ℕ)).card = N - j := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun i : Fin N => (i : ℕ) < j)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at this
    omega
  cases s with
  | inl τ => simp [pLie, pkLow, rk, hc]
  | inr τ => simp [pLie, rk, hc', Nat.cast_sub hj]
end GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
