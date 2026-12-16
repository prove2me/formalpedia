-- Prove2me | Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelDatumLatticeTargetSideTrueChains
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelDatumLatticeTargetSideTrueChains
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:48:58.162025+00:00
-- url     : https://prove2.me/theorems/93431f53-949c-5983-af95-b7c2579ee0ac
-- title:
--   Kernel Datum Lattice Target Side True Chains
-- statement:
--   Definitions and structural lemmas for Kernel Datum Lattice Target Side True Chains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelDatumLatticeTargetSideTrueChains.lean

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalisationFormLatticeIffClassValuesWeylLatticeStatement
import Definitions.hex_86.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientFieldFormValueMemPolynomialModelStatement
import Definitions.hex_c3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientFieldFormOfPolynomialModelValueStatement
import Definitions.hex_de.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemLocalisedWeylLatticeIffTargetPairingIntegralStatement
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
namespace GlobalTheory.Mem.Col2.TC
end GlobalTheory.Mem.Col2.TC


