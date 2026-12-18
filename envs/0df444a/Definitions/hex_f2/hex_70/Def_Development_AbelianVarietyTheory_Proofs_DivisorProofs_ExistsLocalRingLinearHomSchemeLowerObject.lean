-- Prove2me | Definitions.hex_f2.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalRingLinearHomSchemeLowerObject
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalRingLinearHomSchemeLowerObject
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:39:05.018854+00:00
-- url     : https://prove2.me/theorems/f2704ddc-79da-53a0-9c11-0623d2e15645
-- title:
--   Exists Local Ring Linear Hom Scheme Lower Object
-- statement:
--   Definitions and structural lemmas for Exists Local Ring Linear Hom Scheme Lower Object, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalRingLinearHomSchemeLowerObject.lean

import Mathlib
import Definitions.hex_b0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseSchOfHomScheme
import Definitions.hex_43.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomSchemeLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UCanon
end GlobalTheory.UCanon


