-- Prove2me | Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:50:11.744746+00:00
-- url     : https://prove2.me/theorems/845756e7-c7be-4efb-aa71-6de89a752d15
-- title:
--   Translation Dilation Stable Radial Element
-- statement:
--   Definitions and structural lemmas for Translation Dilation Stable Radial Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationDilationStableRadialElement.lean

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
namespace GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def dilF (Φ : k → ℂ) (z : k) : k → ℂ := fun x => Φ (z * x)
end GlobalTheory.PrinTwo


