-- Prove2me | Definitions.hex_bd.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeUniversalIsogenyOnFibresPreservesOriginStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeUniversalIsogenyOnFibresPreservesOriginStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:06:12.715802+00:00
-- url     : https://prove2.me/theorems/bd4102ef-0166-5c44-b835-43d2cb2ea582
-- title:
--   Hecke Universal Isogeny On Fibres Preserves Origin Statement
-- statement:
--   Definitions and structural lemmas for Hecke Universal Isogeny On Fibres Preserves Origin Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeUniversalIsogenyOnFibresPreservesOriginStatement.lean

import Mathlib
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeUniversalIsogenyOnFibresPreservesOrigin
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


