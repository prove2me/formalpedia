-- Prove2me | Definitions.hex_a4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:00:24.178528+00:00
-- url     : https://prove2.me/theorems/a47ca926-a6e5-5b0d-80ad-7ce422d5b574
-- title:
--   Archimedean Normal Form Unitary
-- statement:
--   Definitions and structural lemmas for Archimedean Normal Form Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanNormalFormUnitary.lean

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
namespace GlobalTheory.ThKUTrUnit
open Matrix
end GlobalTheory.ThKUTrUnit


