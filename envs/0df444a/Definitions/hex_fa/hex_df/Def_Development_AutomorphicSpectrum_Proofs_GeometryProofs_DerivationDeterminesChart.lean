-- Prove2me | Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:01:07.875174+00:00
-- url     : https://prove2.me/theorems/fadfcb5e-3dee-5b20-bc2c-79aaa4e0181e
-- title:
--   Derivation Determines Chart
-- statement:
--   Definitions and structural lemmas for Derivation Determines Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
section Poly
variable {R ι : Type} [CommRing R]
def dirDeriv [Fintype ι] (ψ : R →+* ℂ) (x v : ι → ℂ) (p : MvPolynomial ι R) : ℂ :=
  ∑ i, eval₂ ψ x (pderiv i p) * v i
def dualEval (ψ : R →+* ℂ) (x v : ι → ℂ) : MvPolynomial ι R →+* DualNumber ℂ :=
  eval₂Hom ((TrivSqZeroExt.inlHom ℂ ℂ).comp ψ)
    (fun i => TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (v i))
end Poly
section Pres
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
end Pres
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
section Family
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
end Family
section Embed
variable {σ : Type} [Fintype σ] {g : ℕ}
end Embed
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart


