-- Prove2me | Definitions.hex_46.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointUnitaryNormalisesLevel
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointUnitaryNormalisesLevel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T21:05:54.890074+00:00
-- url     : https://prove2.me/theorems/46bcb673-cd1e-5467-bac0-da63561ca024
-- title:
--   Admissible Base Point Unitary Normalises Level
-- statement:
--   Definitions and structural lemmas for Admissible Base Point Unitary Normalises Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleBasePointUnitaryNormalisesLevel.lean

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_03.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLastRowDivisibleStabilizesLatticesStatement
import Definitions.hex_55.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionEqBasePiMulIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.ChEx
section Small
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable [StarRing E]
end Small
end GlobalTheory.Mem.Col2.ChEx


