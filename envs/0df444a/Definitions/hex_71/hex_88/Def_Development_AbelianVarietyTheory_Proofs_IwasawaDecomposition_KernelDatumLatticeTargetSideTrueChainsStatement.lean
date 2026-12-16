-- Prove2me | Definitions.hex_71.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelDatumLatticeTargetSideTrueChainsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelDatumLatticeTargetSideTrueChainsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:47:54.610935+00:00
-- url     : https://prove2.me/theorems/7188dd19-0c51-55b8-a490-55709794f0b7
-- title:
--   Kernel Datum Lattice Target Side True Chains Statement
-- statement:
--   Definitions and structural lemmas for Kernel Datum Lattice Target Side True Chains Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelDatumLatticeTargetSideTrueChainsStatement.lean

import Mathlib
import Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelDatumLatticeTargetSideTrueChains
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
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


