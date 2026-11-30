-- Prove2me | Definitions.hex_d1.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SepCountNonneg
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SepCountNonneg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:35:24.102537+00:00
-- url     : https://prove2.me/theorems/d1044d47-2f26-53d8-8cc2-1e567d5603b0
-- title:
--   Sep Count Nonneg
-- statement:
--   Definitions and structural lemmas for Sep Count Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SepCountNonneg.lean

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst
open GlobalTheory.CompanionTheory.Ar.Cmp
def relab (N j : ℕ) (a : Fin N) : ℕ := if (a : ℕ) < N - j then j + a else a - (N - j)
def Sep {Ψ : Type} (N j : ℕ) (x : Ψ × Fin N) (c : LowEnt Ψ N) : Prop :=
  c.1 = x.1 ∧ min (relab N j c.2.1.1) (relab N j c.2.1.2) ≤ (x.2 : ℕ) ∧
    (x.2 : ℕ) < max (relab N j c.2.1.1) (relab N j c.2.1.2)
def sepCount {Ψ : Type} [Fintype Ψ] {e : ℕ} (N j : ℕ) (w : Fin e → Ψ × Fin N) : ℝ :=
  ∑ f : LowEnt Ψ N ≃ Fin e, ∏ c : LowEnt Ψ N, if Sep N j (w (f c)) c then (1 : ℝ) else 0
end GlobalTheory.CompanionTheory.Ar.Cmp.FlagCst


