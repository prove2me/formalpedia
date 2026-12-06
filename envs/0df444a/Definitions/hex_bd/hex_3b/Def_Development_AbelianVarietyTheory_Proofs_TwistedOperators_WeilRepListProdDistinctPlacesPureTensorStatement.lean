-- Prove2me | Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepListProdDistinctPlacesPureTensorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepListProdDistinctPlacesPureTensorStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T21:18:34.74827+00:00
-- url     : https://prove2.me/theorems/bd3b0933-5bc1-5763-a05c-00b39b50c10e
-- title:
--   Weil Rep List Prod Distinct Places Pure Tensor Statement
-- statement:
--   Definitions and structural lemmas for Weil Rep List Prod Distinct Places Pure Tensor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepListProdDistinctPlacesPureTensorStatement.lean

import Mathlib
import Definitions.hex_3d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepListProdDistinctPlacesPureTensor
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
open scoped Classical


