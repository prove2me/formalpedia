-- Prove2me | Definitions.hex_e9.hex_09.Def_Development_WeilBound_CoreStatements_FlagImmersions_CoeffShift
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_CoeffShift
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:49:55.663443+00:00
-- url     : https://prove2.me/theorems/e9093a2f-1091-5421-a569-933aeb522ae6
-- title:
--   Coeff Shift
-- statement:
--   Definitions and structural lemmas for Coeff Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/CoeffShift.lean

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Top
namespace RootFieldNumerics.M5
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
def vv (u : Wt Ψ N) (x0 : Ψ × Fin N) (τ : Ψ) (b : Fin N) : Polynomial ℝ :=
  Polynomial.C (u τ b) + if (τ, b) = x0 then Polynomial.X else 0
end RootFieldNumerics.M5


