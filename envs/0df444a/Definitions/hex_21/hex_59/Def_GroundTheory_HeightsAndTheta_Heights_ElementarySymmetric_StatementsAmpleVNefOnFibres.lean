-- Prove2me | Definitions.hex_21.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsAmpleVNefOnFibres
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsAmpleVNefOnFibres
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:48:22.408913+00:00
-- url     : https://prove2.me/theorems/21599df4-0353-4bf9-9a8b-4083dc895b16
-- title:
--   Statements Ample VNef On Fibres
-- statement:
--   Definitions and structural lemmas for Statements Ample VNef On Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StatementsAmpleVNefOnFibres.lean

import Mathlib
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
def AmpleVNefOnFibres.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
    (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (a : K → ℤ),
    (∀ ℓ : ℕ, ℓ.Prime → KH.AmpleV (ZMod ℓ) (fibreIdeal ℓ y) a) → NefOnFibres (mCoordIdeal y) a
end
end GroundTheory.Heights₂.Heights.Targets


