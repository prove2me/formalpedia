-- Prove2me | Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepQOfReindex
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepQOfReindex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:17:11.929741+00:00
-- url     : https://prove2.me/theorems/86daab08-8a74-5836-9a7d-64e032e7feba
-- title:
--   Step QOf Reindex
-- statement:
--   Definitions and structural lemmas for Step QOf Reindex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepQOfReindex.lean

import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_65.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianClassConditionOfChartClasses
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenCongruenceSubgroupPreservesPrincipalLatticeStatement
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
noncomputable section
namespace GlobalTheory.ChartQ
open scoped TensorProduct
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end Gen
end GlobalTheory.ChartQ


