-- Prove2me | Definitions.hex_68.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeIsogenyFamilyPullbackCorrespondenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeIsogenyFamilyPullbackCorrespondenceStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:58:49.135508+00:00
-- url     : https://prove2.me/theorems/689a53a1-8cdf-50e6-b054-c11cd7fff625
-- title:
--   Exists Hecke Isogeny Family Pullback Correspondence Statement
-- statement:
--   Definitions and structural lemmas for Exists Hecke Isogeny Family Pullback Correspondence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeIsogenyFamilyPullbackCorrespondenceStatement.lean

import Mathlib
import Definitions.hex_b1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeIsogenyFamilyPullbackCorrespondence
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)


