-- Prove2me | Definitions.hex_48.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelSumEqCardTorsionMulTraceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelSumEqCardTorsionMulTraceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:22:20.434694+00:00
-- url     : https://prove2.me/theorems/48e0bfbe-77ef-5095-a22e-6da097aab354
-- title:
--   Hecke Kernel Sum Eq Card Torsion Mul Trace Statement
-- statement:
--   Definitions and structural lemmas for Hecke Kernel Sum Eq Card Torsion Mul Trace Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeKernelSumEqCardTorsionMulTraceStatement.lean

import Mathlib
import Definitions.hex_2b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelSumEqCardTorsionMulTrace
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


