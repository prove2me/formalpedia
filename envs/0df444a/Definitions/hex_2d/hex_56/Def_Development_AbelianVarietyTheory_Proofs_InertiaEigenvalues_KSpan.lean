-- Prove2me | Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KSpan
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:03:11.622682+00:00
-- url     : https://prove2.me/theorems/2d56863d-e1af-5d92-b649-08cf41c9115c
-- title:
--   KSpan
-- statement:
--   Definitions and structural lemmas for KSpan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KSpan.lean

import Mathlib
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep
namespace GlobalTheory.MSpanDecay
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
def kSpan : Submodule ℂ (GA E a → ℂ) :=
  Submodule.span ℂ {F | ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (_ : SFinite ν) (k : X → ℂ)
    (γ : X → GL (Fin a) (Cinf E)) (G : GA E a → ℂ), GlobalTheory.JSW.IsRapidInf ν k γ ∧ Good G ∧
      F = fun g => ∫ x, k x * G (g * infGL E a (γ x)) ∂ν}
end GlobalTheory.MSpanDecay


