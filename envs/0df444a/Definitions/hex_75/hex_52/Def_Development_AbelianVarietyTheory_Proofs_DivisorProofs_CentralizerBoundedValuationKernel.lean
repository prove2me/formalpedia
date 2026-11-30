-- Prove2me | Definitions.hex_75.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerBoundedValuationKernel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerBoundedValuationKernel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:42.591534+00:00
-- url     : https://prove2.me/theorems/75529c92-e7bd-4d88-8ce4-6abcc09d807e
-- title:
--   Centralizer Bounded Valuation Kernel
-- statement:
--   Definitions and structural lemmas for Centralizer Bounded Valuation Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerBoundedValuationKernel.lean

import Mathlib
import Definitions.hex_ea.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped Classical
namespace GlobalTheory.CentValHom
end GlobalTheory.CentValHom


