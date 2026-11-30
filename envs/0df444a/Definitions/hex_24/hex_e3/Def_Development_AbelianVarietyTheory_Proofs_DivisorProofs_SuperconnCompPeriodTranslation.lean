-- Prove2me | Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:50:24.562971+00:00
-- url     : https://prove2.me/theorems/24e30edc-6b34-481d-b828-28764a84e7f5
-- title:
--   Superconn Comp Period Translation
-- statement:
--   Definitions and structural lemmas for Superconn Comp Period Translation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnCompPeriodTranslation.lean

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
def dTransl (τ : E → Matrix (Fin g) (Fin g) ℂ) (x : Fl g) (b : E) : Pt E g →L[ℂ] Pt E g :=
  (ContinuousLinearMap.fst ℂ E (Fin g → ℂ)).prod (ContinuousLinearMap.snd ℂ E (Fin g → ℂ) +
    (fderiv ℂ (fun b => per (τ b) x) b).comp (ContinuousLinearMap.fst ℂ E (Fin g → ℂ)))
section D
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]
end D
end GlobalTheory.TranslNatural


