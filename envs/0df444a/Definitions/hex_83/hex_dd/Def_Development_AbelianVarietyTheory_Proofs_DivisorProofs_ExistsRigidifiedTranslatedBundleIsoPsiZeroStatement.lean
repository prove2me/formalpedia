-- Prove2me | Definitions.hex_83.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedTranslatedBundleIsoPsiZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedTranslatedBundleIsoPsiZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:13:14.612156+00:00
-- url     : https://prove2.me/theorems/83ddfb60-c966-5180-9022-f51ba29f5525
-- title:
--   Exists Rigidified Translated Bundle Iso Psi Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Rigidified Translated Bundle Iso Psi Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRigidifiedTranslatedBundleIsoPsiZeroStatement.lean

import Mathlib
import Definitions.hex_29.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedTranslatedBundleIsoPsiZero
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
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


