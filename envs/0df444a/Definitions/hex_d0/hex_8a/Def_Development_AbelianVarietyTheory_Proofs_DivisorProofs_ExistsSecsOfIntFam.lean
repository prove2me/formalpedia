-- Prove2me | Definitions.hex_d0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecsOfIntFam
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecsOfIntFam
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T02:50:03.52992+00:00
-- url     : https://prove2.me/theorems/d08adf09-bc97-5890-9334-b45d5a30142f
-- title:
--   Exists Secs Of Int Fam
-- statement:
--   Definitions and structural lemmas for Exists Secs Of Int Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecsOfIntFam.lean

import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_61.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailRest
import Definitions.hex_e3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapThetaExpansionAllTraitsStatement
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOriginNormalisationUnitAtTraitsStatement
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSectionNormalisedUnitAtTraitsStatement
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


