-- Prove2me | Definitions.hex_3d.hex_8b.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_RowsFinC
-- name    : Development_AbelianVarietyTheory_Statements_CuspFrameWeights_RowsFinC
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:13:52.773569+00:00
-- url     : https://prove2.me/theorems/3d8b30cf-6081-437e-be9c-242dc675f4e0
-- title:
--   Rows Fin C
-- statement:
--   Definitions and structural lemmas for Rows Fin C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspFrameWeights/RowsFinC.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace GlobalTheory.Deep
open Formalism.MainNotions.S GlobalTheory.Count
def RowsFinC : Prop :=
  ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ),
    CountHyp B Cg n₀ d p q b → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re)
end GlobalTheory.Deep


