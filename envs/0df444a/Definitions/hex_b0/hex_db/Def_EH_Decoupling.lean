-- Prove2me | Definitions.hex_b0.hex_db.Def_EH_Decoupling
-- name    : EH_Decoupling
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:25:50.946725+00:00
-- url     : https://prove2.me/theorems/b0db3297-575d-590a-9f57-dc0cd9ddd9e5
-- title:
--   The decoupling constant
-- statement:
--   For $P \ge 1$ defines
--   $$c(P) = 1 + \frac{2}{P}\sum_{t \in \mathbb{Z}/P,\ t \ne 0}\frac{1}{|1 - e(-t/P)|}$$
--   (`decoupleConst`), the cost of separating the variables $m, n$ in a condition $mn \le N$ by additive characters modulo $P$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset

namespace ElliottHalberstam

section additive

variable {P : ℕ} [NeZero P]

/-- The cost of decoupling: `1 + (2/P) ∑_{t ≠ 0} 1/|1 − e(−t/P)|`. -/
noncomputable def decoupleConst (P : ℕ) [NeZero P] : ℝ :=
  1 + 2 * ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P

end additive

end ElliottHalberstam


