-- Prove2me | Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPreservingOperatorLocalStructure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPreservingOperatorLocalStructure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:37:34.721513+00:00
-- url     : https://prove2.me/theorems/207fd4aa-49c6-52ab-adcf-fb470d7d8bed
-- title:
--   Schwartz Preserving Operator Local Structure
-- statement:
--   Definitions and structural lemmas for Schwartz Preserving Operator Local Structure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzPreservingOperatorLocalStructure.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocalStatement
import Definitions.hex_8d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalPointModelEvalStatement
import Definitions.hex_59.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorMemSchwartzAdelicStatement
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharContinuousNontrivialStatement
import Definitions.hex_34.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanTranslatesOfNonzeroSchwartzStatement
import Definitions.hex_49.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeScalarActionStatement
import Definitions.hex_7b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepScalarCharOfSignatureStatement
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
namespace GlobalTheory.FinComm
section Pure
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
end Pure
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.FinComm


