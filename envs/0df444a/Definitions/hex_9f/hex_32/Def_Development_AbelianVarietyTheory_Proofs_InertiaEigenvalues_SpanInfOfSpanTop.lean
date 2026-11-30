-- Prove2me | Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanInfOfSpanTop
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanInfOfSpanTop
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:15:49.225689+00:00
-- url     : https://prove2.me/theorems/9f32c241-3131-5a50-9978-726835eec669
-- title:
--   Span Inf Of Span Top
-- statement:
--   Definitions and structural lemmas for Span Inf Of Span Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanInfOfSpanTop.lean

import Mathlib
import Definitions.hex_ea.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HeckeSplitOne
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
namespace GlobalTheory.IntRestBall
open GlobalTheory.TwAll
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} (T : NTh D.R D.host D.what₂ D.LL0 N X Y)
end GlobalTheory.IntRestBall


