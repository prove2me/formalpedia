-- Prove2me | Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitEquivariantBijectionTransportCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitEquivariantBijectionTransportCoverStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T22:46:23.176604+00:00
-- url     : https://prove2.me/theorems/b46c4086-e329-5ad4-907d-e799cde4da2d
-- title:
--   Trait Equivariant Bijection Transport Cover Statement
-- statement:
--   Definitions and structural lemmas for Trait Equivariant Bijection Transport Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitEquivariantBijectionTransportCoverStatement.lean

import Mathlib
import Definitions.hex_6d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitEquivariantBijectionTransportCover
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


