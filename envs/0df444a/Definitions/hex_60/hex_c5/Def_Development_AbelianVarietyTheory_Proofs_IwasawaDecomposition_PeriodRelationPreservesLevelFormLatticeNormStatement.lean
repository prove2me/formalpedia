-- Prove2me | Definitions.hex_60.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelationPreservesLevelFormLatticeNormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelationPreservesLevelFormLatticeNormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T16:45:01.969476+00:00
-- url     : https://prove2.me/theorems/60c5f71a-1998-5870-93b1-6cd97fcea46f
-- title:
--   Period Relation Preserves Level Form Lattice Norm Statement
-- statement:
--   Definitions and structural lemmas for Period Relation Preserves Level Form Lattice Norm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelationPreservesLevelFormLatticeNormStatement.lean

import Mathlib
import Definitions.hex_22.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelationPreservesLevelFormLatticeNorm
import Mathlib
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReadPk
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Rows
open scoped TensorProduct InnerProductSpace ComplexOrder
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.Mem.Col2.starE


