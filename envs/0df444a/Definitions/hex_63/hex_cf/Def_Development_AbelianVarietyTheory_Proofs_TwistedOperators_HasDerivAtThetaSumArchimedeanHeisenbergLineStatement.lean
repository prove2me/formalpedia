-- Prove2me | Definitions.hex_63.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumArchimedeanHeisenbergLineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumArchimedeanHeisenbergLineStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:23:17.267322+00:00
-- url     : https://prove2.me/theorems/63cf9bb9-d95e-5a3f-9fd9-05c13326b33d
-- title:
--   Has Deriv At Theta Sum Archimedean Heisenberg Line Statement
-- statement:
--   Definitions and structural lemmas for Has Deriv At Theta Sum Archimedean Heisenberg Line Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtThetaSumArchimedeanHeisenbergLineStatement.lean

import Mathlib
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumArchimedeanHeisenbergLine
import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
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


