-- Prove2me | Definitions.hex_82.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianColumnsGeneratorsBaseLatticesFunctional
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianColumnsGeneratorsBaseLatticesFunctional
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:09:22.336502+00:00
-- url     : https://prove2.me/theorems/824fc219-b361-5509-b51f-1a9f7873b975
-- title:
--   Hermitian Columns Generators Base Lattices Functional
-- statement:
--   Definitions and structural lemmas for Hermitian Columns Generators Base Lattices Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianColumnsGeneratorsBaseLatticesFunctional.lean

import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_8f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLatticeStepZeroAddConjGeneratorDualSelfDualStatement
import Definitions.hex_62.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartBaseLatticeSupDualSelfDualStatement
import Definitions.hex_a9.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevelFunctionalsIntermediateStepsTrueColumnStatement
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalChartLastStepClassesStatement
import Definitions.hex_91.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroLevelTypePrimeOrientationFramesFunctionaStatement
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


