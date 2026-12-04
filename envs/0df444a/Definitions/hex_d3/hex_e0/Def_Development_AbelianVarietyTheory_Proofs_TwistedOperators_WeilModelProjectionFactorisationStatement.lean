-- Prove2me | Definitions.hex_d3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelProjectionFactorisationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelProjectionFactorisationStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:13:10.883306+00:00
-- url     : https://prove2.me/theorems/d3e09964-28e1-5572-82b4-82bcb7122bc5
-- title:
--   Weil Model Projection Factorisation Statement
-- statement:
--   Definitions and structural lemmas for Weil Model Projection Factorisation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilModelProjectionFactorisationStatement.lean

import Mathlib
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelProjectionFactorisation
import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels


