-- Prove2me | Definitions.hex_e3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupDividingLabelPersistsDeeperLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupDividingLabelPersistsDeeperLevelStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T02:18:45.716593+00:00
-- url     : https://prove2.me/theorems/e3e537df-6381-5ea4-a6f1-e41c5c5f05c5
-- title:
--   Theta Setup Dividing Label Persists Deeper Level Statement
-- statement:
--   Definitions and structural lemmas for Theta Setup Dividing Label Persists Deeper Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSetupDividingLabelPersistsDeeperLevelStatement.lean

import Mathlib
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupDividingLabelPersistsDeeperLevel
import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory


