-- Prove2me | Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationsForTriple
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationsForTriple
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:36:23.789342+00:00
-- url     : https://prove2.me/theorems/0a9478ab-40ef-56f1-9b9e-4836d5101b1c
-- title:
--   Weil Representations For Triple
-- statement:
--   Definitions and structural lemmas for Weil Representations For Triple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepresentationsForTriple.lean

import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_1a.hex_49.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ExistsNeZeroOfIsMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.SquareComm.WeilOfTriple
end GlobalTheory.SquareComm.WeilOfTriple
end


