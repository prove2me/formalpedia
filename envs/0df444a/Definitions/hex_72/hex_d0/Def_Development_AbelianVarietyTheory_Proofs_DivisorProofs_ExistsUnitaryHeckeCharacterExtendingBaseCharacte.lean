-- Prove2me | Definitions.hex_72.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:05:16.392289+00:00
-- url     : https://prove2.me/theorems/72d0ede9-66d7-5d5a-9596-0369c64f5b42
-- title:
--   Exists Unitary Hecke Character Extending Base Characte
-- statement:
--   Definitions and structural lemmas for Exists Unitary Hecke Character Extending Base Characte, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryHeckeCharacterExtendingBaseCharacte.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_5e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInfStatement
import Definitions.hex_0f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSmulMemAdelesFiniteMultipleOfTensorCongruStatement
import Definitions.hex_67.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIntegralTensorAdeleMultiplesStatement
import Definitions.hex_db.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinityStatement
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerOfAlgebraMapMemAdelesFiniteMultipleStatement
import Definitions.hex_7b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatLeFourOfDvdOfEmbeddingsLeFourStatement
import Definitions.hex_2b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open GlobalTheory.HeckeExtend
noncomputable section
namespace GlobalTheory.HeckeExtend
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.HeckeExtend
end


