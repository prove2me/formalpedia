-- Prove2me | Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:00:50.431022+00:00
-- url     : https://prove2.me/theorems/0594eacf-4d42-4005-9cbb-88454b963039
-- title:
--   Local Share Bounds
-- statement:
--   Definitions and structural lemmas for Local Share Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalShareBounds.lean

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable {D : D7}
def Wk (D : D7) (CL : ℝ) (k : Fin 2) : ℝ :=
  3 * (D.R.f : ℝ) / (D.host.g k : ℝ) +
  23 * (1 + CL * D.R.r / D.host.g k) * D.R.f * Real.log (D.host.g k) * (D.host.g k : ℝ) ^ (-(1 / 2 : ℝ)) +
  2 * (D.R.f : ℝ) * D.R.m * (1 + CL * D.R.r / D.host.g k) *
    (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) + (1 + Real.log D.R.r) / ((D.host.g k : ℝ) - 1)) +
  (D.R.r : ℝ) / 2 * (7 / 8 * (1 + CL * D.R.r / D.host.g k)) ^ D.R.f +
  ((1 + CL * D.R.r / D.host.g k) * (1 - 1 / (5 * Real.log D.R.r))) ^ D.R.f
def PropW (D : D7) : Prop :=
  ∀ (eV : VecAt D) (CL : ℝ), 0 ≤ CL → lawL D eV CL → TieAdmG D → 100 ≤ D.R.r →
    ∀ k : Fin 2, 2 ^ 12 ≤ D.host.g k →
      ∀ S : Finset (Tup D k), (∀ t ∈ S, ¬ goodAt D k t) → locShare D eV k S ≤ Wk D CL k
end Formalism.MainNotions.N.LocalShareBounds


