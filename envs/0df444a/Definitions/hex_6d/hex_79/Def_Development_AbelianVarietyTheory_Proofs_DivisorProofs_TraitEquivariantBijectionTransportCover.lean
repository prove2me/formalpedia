-- Prove2me | Definitions.hex_6d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitEquivariantBijectionTransportCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitEquivariantBijectionTransportCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:33:12.247567+00:00
-- url     : https://prove2.me/theorems/6d79cb63-48f6-5f32-a5f6-37b6e27036fd
-- title:
--   Trait Equivariant Bijection Transport Cover
-- statement:
--   Definitions and structural lemmas for Trait Equivariant Bijection Transport Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitEquivariantBijectionTransportCover.lean

import Mathlib
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Definitions.hex_cb.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEquivPoints
import Definitions.hex_50.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitTransport
import Definitions.hex_54.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportSymmetricLiftsThetaGroupTraitStatement
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


