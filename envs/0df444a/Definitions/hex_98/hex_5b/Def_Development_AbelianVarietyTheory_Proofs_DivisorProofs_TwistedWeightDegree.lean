-- Prove2me | Definitions.hex_98.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedWeightDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedWeightDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:12:29.27879+00:00
-- url     : https://prove2.me/theorems/985b0fa9-5a6a-57b6-bb67-ee5d1f596d51
-- title:
--   Twisted Weight Degree
-- statement:
--   Definitions and structural lemmas for Twisted Weight Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedWeightDegree.lean

import Mathlib
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_60.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistingSectionPreservesHermitianLatticesRanksStatement
import Definitions.hex_e6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormSupLatticeDegreeTwistLowerBoundStatement
import Definitions.hex_8a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentRanksDegreesAddWithMassesStatement
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentsPeterssonOrthogonalAndMassesStatement
import Definitions.hex_f5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsSupLatticeSplitOverComponentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.Proof.TwistedWeightDegree
end GlobalTheory.Proof.TwistedWeightDegree


