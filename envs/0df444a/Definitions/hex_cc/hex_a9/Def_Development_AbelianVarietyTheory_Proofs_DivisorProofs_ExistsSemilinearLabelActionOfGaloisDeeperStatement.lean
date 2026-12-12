-- Prove2me | Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearLabelActionOfGaloisDeeperStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearLabelActionOfGaloisDeeperStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:29:48.70148+00:00
-- url     : https://prove2.me/theorems/cca96249-9115-5512-be5b-f3aad648b4d1
-- title:
--   Exists Semilinear Label Action Of Galois Deeper Statement
-- statement:
--   Definitions and structural lemmas for Exists Semilinear Label Action Of Galois Deeper Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearLabelActionOfGaloisDeeperStatement.lean

import Mathlib
import Definitions.hex_5b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearLabelActionOfGaloisDeeper
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLabAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory


