-- Prove2me | Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianStepLevelOfChartFormsLevel
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianStepLevelOfChartFormsLevel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:11:37.830516+00:00
-- url     : https://prove2.me/theorems/465a6e29-db3e-5dee-a366-08c1b4b9f31b
-- title:
--   Hermitian Step Level Of Chart Forms Level
-- statement:
--   Definitions and structural lemmas for Hermitian Step Level Of Chart Forms Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianStepLevelOfChartFormsLevel.lean

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_20.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeUnramifiedUniformizer
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_7a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValNatCastLtOne
import Definitions.hex_3f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UlocOfTrivDisc
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ULocDualHformOne
import Definitions.hex_1a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelActsTriviallyOnDiscriminantGroupStatement
import Definitions.hex_db.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryScalarEqOneModOfFixesSimpleModuleStatement
import Definitions.hex_a4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDvdOfAdicValuationLtOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.Lv
section Build
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end Build
end GlobalTheory.Mem.Col2.Lv
namespace GlobalTheory.Mem.Col2.Lv
section W
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end W
end GlobalTheory.Mem.Col2.Lv
end


