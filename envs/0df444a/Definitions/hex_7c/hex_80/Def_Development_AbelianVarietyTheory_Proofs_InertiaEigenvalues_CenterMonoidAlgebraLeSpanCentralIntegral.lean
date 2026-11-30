-- Prove2me | Definitions.hex_7c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:39.434056+00:00
-- url     : https://prove2.me/theorems/7c800a51-1a2a-4e65-90b5-ada4e0330797
-- title:
--   Center Monoid Algebra Le Span Central Integral
-- statement:
--   Definitions and structural lemmas for Center Monoid Algebra Le Span Central Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CenterMonoidAlgebraLeSpanCentralIntegral.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.GroupAlg.ClassSum
open MonoidAlgebra
variable {G : Type} [Group G] [Fintype G]
noncomputable def classSum [DecidableEq (ConjClasses G)] (C : ConjClasses G) : MonoidAlgebra ℤ G :=
  ∑ h, single h (if ConjClasses.mk h = C then (1 : ℤ) else 0)
end GlobalTheory.GroupAlg.ClassSum


