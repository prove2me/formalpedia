-- Prove2me | Definitions.hex_46.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IterDifferentiableOn
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_IterDifferentiableOn
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:01:59.880693+00:00
-- url     : https://prove2.me/theorems/4699a5bc-4b2b-4ef2-8da7-185e81e64cde
-- title:
--   Iter Differentiable On
-- statement:
--   Definitions and structural lemmas for Iter Differentiable On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IterDifferentiableOn.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
namespace GlobalTheory.CompanionTheory.Ar.Flat.LocalLog
noncomputable def iter {B V : Type} (h : B × V → V) : ℕ → B × V → V
  | 0, p => p.2
  | k + 1, p => h (p.1, iter h k p)
section Norms
variable {B V : Type} [NormedAddCommGroup B] [NormedAddCommGroup V]
end Norms
end GlobalTheory.CompanionTheory.Ar.Flat.LocalLog


