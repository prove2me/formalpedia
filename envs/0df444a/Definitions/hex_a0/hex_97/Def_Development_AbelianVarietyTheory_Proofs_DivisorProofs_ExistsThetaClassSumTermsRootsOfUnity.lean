-- Prove2me | Definitions.hex_a0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaClassSumTermsRootsOfUnity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaClassSumTermsRootsOfUnity
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T03:22:16.604168+00:00
-- url     : https://prove2.me/theorems/a0971512-7337-58eb-82fc-969e11c7e4eb
-- title:
--   Exists Theta Class Sum Terms Roots Of Unity
-- statement:
--   Definitions and structural lemmas for Exists Theta Class Sum Terms Roots Of Unity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaClassSumTermsRootsOfUnity.lean

import Mathlib
import Definitions.hex_07.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTerms
import Definitions.hex_67.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperLevelValuesEqClassSumsPrescribedNormsStatement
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


