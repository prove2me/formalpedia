-- Prove2me | Definitions.hex_24.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingGaloisTransportDeeperLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingGaloisTransportDeeperLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T02:56:48.493456+00:00
-- url     : https://prove2.me/theorems/24e2ba08-0b7f-5703-9c09-c5cb4e6a1506
-- title:
--   Unitary Labelling Galois Transport Deeper Level
-- statement:
--   Definitions and structural lemmas for Unitary Labelling Galois Transport Deeper Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLabellingGaloisTransportDeeperLevel.lean

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLabAlt
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearLabelActionOfGaloisDeeperStatement
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingTransportGaloisConjugateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UPoinc
end GlobalTheory.UPoinc


