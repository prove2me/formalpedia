-- Prove2me | Definitions.hex_95.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartDescendsOfThetaTermsRatiosStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartDescendsOfThetaTermsRatiosStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T03:09:21.841984+00:00
-- url     : https://prove2.me/theorems/95df53bf-0858-5dbb-b541-11ae1951a4b3
-- title:
--   Abelian Part Descends Of Theta Terms Ratios Statement
-- statement:
--   Definitions and structural lemmas for Abelian Part Descends Of Theta Terms Ratios Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianPartDescendsOfThetaTermsRatiosStatement.lean

import Mathlib
import Definitions.hex_28.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartDescendsOfThetaTermsRatios
import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep


