-- Prove2me | Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:36:49.243723+00:00
-- url     : https://prove2.me/theorems/32861885-722d-4579-9246-78a9f351036c
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace PI.EntAtD.W
open PI.EntAtD
namespace Br
variable {H : Type} {N0 N1 : ℕ}
abbrev zF (t : H) (a : Fin N0) (b : Fin N1) : ZV H N0 N1 := ((false, t), a, b)
abbrev zT (t : H) (a : Fin N0) (b : Fin N1) : ZV H N0 N1 := ((true, t), a, b)
abbrev up (κ : ZV H N0 N1 →₀ ℕ) (t : H) (a : Fin N0) (b : Fin N1) : ZV H N0 N1 →₀ ℕ :=
  κ + Finsupp.single (zF t a b) 1 + Finsupp.single (zT t a b) 1
variable [Fintype H]
def wv (c κ : ZV H N0 N1 →₀ ℕ) : ℕ :=
  binomF c κ * ∏ t : H, ∏ a : Fin N0, ∏ b : Fin N1, ((c - κ) ((true, t), a, b)).factorial
def wt (μ : XZ (Bool × H) N0 N1 →₀ ℕ) (m : XV H N0 →₀ ℕ) (κ : ZV H N0 N1 →₀ ℕ) (n : H → ℕ) : ℤ :=
  if xpart μ = m ∧ κ ≤ zpart μ ∧ Bal N0 N1 n (zpart μ - κ) then (wv (zpart μ) κ : ℤ) else 0
variable [DecidableEq H]
end Br
end PI.EntAtD.W


