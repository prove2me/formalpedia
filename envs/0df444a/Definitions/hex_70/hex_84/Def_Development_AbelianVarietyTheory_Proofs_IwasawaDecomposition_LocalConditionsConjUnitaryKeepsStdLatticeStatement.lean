-- Prove2me | Definitions.hex_70.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLatticeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T12:51:36.208168+00:00
-- url     : https://prove2.me/theorems/7084bb1c-1de7-5fd4-88f8-ef70cd37eaaf
-- title:
--   Local Conditions Conj Unitary Keeps Std Lattice Statement
-- statement:
--   Definitions and structural lemmas for Local Conditions Conj Unitary Keeps Std Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalConditionsConjUnitaryKeepsStdLatticeStatement.lean

import Mathlib
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLattice
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


