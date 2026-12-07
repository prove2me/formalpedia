-- Prove2me | Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteNonemptyOffCharts
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteNonemptyOffCharts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:39:25.687151+00:00
-- url     : https://prove2.me/theorems/8b47c481-78cf-5f9d-a627-3def38cae871
-- title:
--   Finite Nonempty Off Charts
-- statement:
--   Definitions and structural lemmas for Finite Nonempty Off Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteNonemptyOffCharts.lean

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjOrigin
open ProjSpace
def origin {R K : Type} [CommRing R] [Field K] (N : ℕ) (φ : R →+* K) : Sp K ⟶ PSpace R N :=
  spMap (eval₂Hom φ fun _ : {j : Fin (N + 1) // j ≠ 0} => 0) ≫ chartι R N 0
end GlobalTheory.ProjOrigin


