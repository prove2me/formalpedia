-- Prove2me | Definitions.hex_e4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEtaleCoverListingHeckeKernelSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEtaleCoverListingHeckeKernelSchemeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T23:48:21.70893+00:00
-- url     : https://prove2.me/theorems/e46195bc-dd37-5081-b24a-5cb3c56fd35d
-- title:
--   Exists Etale Cover Listing Hecke Kernel Scheme Statement
-- statement:
--   Definitions and structural lemmas for Exists Etale Cover Listing Hecke Kernel Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsEtaleCoverListingHeckeKernelSchemeStatement.lean

import Mathlib
import Definitions.hex_59.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEtaleCoverListingHeckeKernelScheme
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


