-- Prove2me | Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteEtaleAlgebraPullbackAffine
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteEtaleAlgebraPullbackAffine
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:10:55.567965+00:00
-- url     : https://prove2.me/theorems/e77954a9-5191-5123-8312-25a62c8cdb16
-- title:
--   Exists Finite Etale Algebra Pullback Affine
-- statement:
--   Definitions and structural lemmas for Exists Finite Etale Algebra Pullback Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteEtaleAlgebraPullbackAffine.lean

import Mathlib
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
namespace GlobalTheory.HeckeEx
end GlobalTheory.HeckeEx


