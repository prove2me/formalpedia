-- Prove2me | Definitions.hex_1e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGeneratorHeckeIsogenyLineBundleQuotientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGeneratorHeckeIsogenyLineBundleQuotientStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:41:47.743295+00:00
-- url     : https://prove2.me/theorems/1e7f847b-9e41-54d9-ae5c-b837dfd4db45
-- title:
--   Exists Generator Hecke Isogeny Line Bundle Quotient Statement
-- statement:
--   Definitions and structural lemmas for Exists Generator Hecke Isogeny Line Bundle Quotient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGeneratorHeckeIsogenyLineBundleQuotientStatement.lean

import Mathlib
import Definitions.hex_32.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGeneratorHeckeIsogenyLineBundleQuotient
import Definitions.hex_74.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HkLiftIsPullback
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


