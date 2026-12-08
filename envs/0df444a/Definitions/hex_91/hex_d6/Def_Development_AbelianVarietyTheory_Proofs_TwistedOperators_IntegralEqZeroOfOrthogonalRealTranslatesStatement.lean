-- Prove2me | Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqZeroOfOrthogonalRealTranslatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqZeroOfOrthogonalRealTranslatesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T01:07:09.666475+00:00
-- url     : https://prove2.me/theorems/91d65874-298a-5460-b08a-db945eb8618a
-- title:
--   Integral Eq Zero Of Orthogonal Real Translates Statement
-- statement:
--   Definitions and structural lemmas for Integral Eq Zero Of Orthogonal Real Translates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqZeroOfOrthogonalRealTranslatesStatement.lean

import Mathlib
import Definitions.hex_85.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqZeroOfOrthogonalRealTranslates
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


