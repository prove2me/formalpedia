-- Prove2me | Definitions.hex_5f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionRestrictedProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionRestrictedProduct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:53:27.876501+00:00
-- url     : https://prove2.me/theorems/5fa98fc1-10de-5d8e-9379-31ad9debac55
-- title:
--   Weil Action Restricted Product
-- statement:
--   Definitions and structural lemmas for Weil Action Restricted Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionRestrictedProduct.lean

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.HeisPure
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.HeisPure


