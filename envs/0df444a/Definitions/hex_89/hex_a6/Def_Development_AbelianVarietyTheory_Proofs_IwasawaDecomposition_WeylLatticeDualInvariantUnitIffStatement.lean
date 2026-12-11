-- Prove2me | Definitions.hex_89.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnitIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnitIffStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T05:33:45.014133+00:00
-- url     : https://prove2.me/theorems/89a6de98-2bac-5dcd-bede-0958038d0e91
-- title:
--   Weyl Lattice Dual Invariant Unit Iff Statement
-- statement:
--   Definitions and structural lemmas for Weyl Lattice Dual Invariant Unit Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualInvariantUnitIffStatement.lean

import Mathlib
import Definitions.hex_d2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnitIff
import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_49.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


