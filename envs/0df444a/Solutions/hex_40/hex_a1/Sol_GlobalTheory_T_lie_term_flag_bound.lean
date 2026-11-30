-- Prove2me | solution 1 for GlobalTheory.T.lie_term_flag_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:13.569817+00:00
-- url     : https://prove2.me/submissions/826a90db-3023-451e-906b-f8df6c57d6ad

import Mathlib
import Definitions.hex_b9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LieTermFlagBound
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_af.hex_04.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LieTermFlagBoundStatement
import Theorems.hex_52.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_Top_kappa_bound_of_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (u : Wt Ψ N) (g : ℝ) (Q : Ψ → ℕ → RP Ψ N), 1 ≤ j → j < N → WeightHyp j u g → IsDecomp (linRoot u ^ (dimFl Ψ N + 1)) Q → ∀ (τ : Ψ) (σ : Ψ ⊕ Ψ) (k : ℕ), 2 ≤ k → k ≤ N → |k * degFl (pLie j (k - 1) σ * Q τ k)| ≤ ((dimFl Ψ N : ℝ) + 1) * flagDeg u * ((min j (N - j) : ℕ) * (2 ^ (k - 1) / (k.factorial : ℝ)) * ((⨆ i, u τ i) - ⨅ i, u τ i) * (N * (1 + 2 * (‖u‖ / g))) ^ (k - 1)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.kappa_bound_of_decomp | exact GlobalTheory.CompanionTheory.Ar.Top.kappa_bound_of_decomp | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.kappa_bound_of_decomp <;> assumption)
end _root_.GlobalTheory.T
