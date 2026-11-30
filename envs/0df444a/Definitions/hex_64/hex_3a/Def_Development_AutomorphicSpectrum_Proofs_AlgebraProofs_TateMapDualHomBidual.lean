-- Prove2me | Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:34:16.448615+00:00
-- url     : https://prove2.me/theorems/643a7cf7-a823-56ce-a551-49b43c714160
-- title:
--   Tate Map Dual Hom Bidual
-- statement:
--   Definitions and structural lemmas for Tate Map Dual Hom Bidual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TateMapDualHomBidual.lean

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
namespace GlobalTheory.CompanionTheory.Ar.HT.Lagr
section Rank
variable {O : Type} [CommRing O] [IsDomain O]
variable {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]
end Rank
section Tate
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
end Tate
end GlobalTheory.CompanionTheory.Ar.HT.Lagr
namespace GlobalTheory.CompanionTheory.Ar.HT
open AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField GlobalTheory.CompanionTheory.Ar
  GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi Lagr
end GlobalTheory.CompanionTheory.Ar.HT


