-- Prove2me | Definitions.hex_25.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaClassSumTermsRootsOfUnityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaClassSumTermsRootsOfUnityStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:27:29.685535+00:00
-- url     : https://prove2.me/theorems/25cdc9eb-7795-50b1-a565-3b9463cf31cb
-- title:
--   Exists Theta Class Sum Terms Roots Of Unity Statement
-- statement:
--   Definitions and structural lemmas for Exists Theta Class Sum Terms Roots Of Unity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaClassSumTermsRootsOfUnityStatement.lean

import Mathlib
import Definitions.hex_a0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaClassSumTermsRootsOfUnity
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


