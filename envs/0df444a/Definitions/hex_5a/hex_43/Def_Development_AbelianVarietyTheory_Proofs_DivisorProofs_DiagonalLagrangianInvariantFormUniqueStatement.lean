-- Prove2me | Definitions.hex_5a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalLagrangianInvariantFormUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalLagrangianInvariantFormUniqueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:17:00.161309+00:00
-- url     : https://prove2.me/theorems/5a4398ae-d336-5834-8737-a116167ec6e9
-- title:
--   Diagonal Lagrangian Invariant Form Unique Statement
-- statement:
--   Definitions and structural lemmas for Diagonal Lagrangian Invariant Form Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalLagrangianInvariantFormUniqueStatement.lean

import Mathlib
import Definitions.hex_7b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalLagrangianInvariantFormUnique
import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF


