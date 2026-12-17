-- Prove2me | solution 1 for GlobalTheory.T.kaehler_potential_comparison_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:13:08.081607+00:00
-- url     : https://prove2.me/submissions/8f12ceba-02d7-40e7-b539-e9e102121f68

import Mathlib
import Definitions.hex_48.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KaehlerPotentialComparisonDomain
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_0d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KaehlerPotentialComparisonDomainStatement
import Theorems.hex_bc.hex_83.Thm_GlobalTheory_KaeLaws_inv_and_bound
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s) (a : Pt D.what₂.Tau j (N - j) → Pt D.what₂.Tau j (N - j) →ₗ[ℂ] Pt D.what₂.Tau j (N - j) →ₗ⋆[ℂ] ℂ), (∀ z ∈ DomI D.what₂.Tau j (N - j), ∀ ξ ζ, a z ζ ξ = starRingEnd ℂ (a z ξ ζ)) → (∀ W φ, IsPotential (manifold s.T.Z κ.σ₀) (x.kae κ.σ₀) W φ → ∀ z ∈ DomI D.what₂.Tau j (N - j), s.toCpt L k z ∈ W → ∀ ξ, (a z ξ ξ).re = ddc (φ ∘ s.toCpt L k) z ξ) → (∀ g ∈ gammaU (s.fd k) s.j_le (s.lab L k), ∀ z ∈ DomI D.what₂.Tau j (N - j), ∀ ξ ζ, a (moebI g z) (fun t => tanAct (g t) (z t) (ξ t)) (fun t => tanAct (g t) (z t) (ζ t)) = a z ξ ζ) ∧ ∀ i, ∀ z ∈ DomI D.what₂.Tau j (N - j), ∀ ξ, 2 * x.m * x.cst * |ddc (fun w => Real.exp 1 - Real.log (x.nrm κ.σ₀ i (s.toCpt L k w) ^ 2)) z ξ| ≤ Real.exp 1 * (a z ξ ξ).re := by
  first | exact @GlobalTheory.KaeLaws.inv_and_bound | exact GlobalTheory.KaeLaws.inv_and_bound | (intros; apply GlobalTheory.KaeLaws.inv_and_bound <;> assumption)
end _root_.GlobalTheory.T
