-- Prove2me | Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitInverseExpansionEquivariantLabels
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitInverseExpansionEquivariantLabels
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:24:55.879993+00:00
-- url     : https://prove2.me/theorems/a25db1c3-6264-5b72-a47b-76c4125ef7ff
-- title:
--   Trait Inverse Expansion Equivariant Labels
-- statement:
--   Definitions and structural lemmas for Trait Inverse Expansion Equivariant Labels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitInverseExpansionEquivariantLabels.lean

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_d0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivariantInverseThetaExpansionStatement
import Definitions.hex_ad.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibreIsoGenericFibreCoverStatement
import Definitions.hex_3d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionLabelsGenericFibreTraitStatement
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitEquivariantBijectionTransportCoverStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitSectionIntegralExpansionMemRangeInverseExpaStatement
import Definitions.hex_4c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitMulClauseOfGeneratesIffNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


