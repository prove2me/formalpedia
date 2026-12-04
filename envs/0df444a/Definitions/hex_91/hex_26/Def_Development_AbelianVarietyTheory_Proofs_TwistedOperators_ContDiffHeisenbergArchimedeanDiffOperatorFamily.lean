-- Prove2me | Definitions.hex_91.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffHeisenbergArchimedeanDiffOperatorFamily
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffHeisenbergArchimedeanDiffOperatorFamily
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:31:25.130791+00:00
-- url     : https://prove2.me/theorems/91262958-1b1c-5bfc-832a-eda7eb246cf2
-- title:
--   Cont Diff Heisenberg Archimedean Diff Operator Family
-- statement:
--   Definitions and structural lemmas for Cont Diff Heisenberg Archimedean Diff Operator Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffHeisenbergArchimedeanDiffOperatorFamily.lean

import Mathlib
import Definitions.hex_57.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DOpDef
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
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
open GlobalTheory.HeisOrbit


