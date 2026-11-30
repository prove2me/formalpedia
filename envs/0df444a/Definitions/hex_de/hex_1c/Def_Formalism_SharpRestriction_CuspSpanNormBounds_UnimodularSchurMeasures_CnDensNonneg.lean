-- Prove2me | Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:25:02.669464+00:00
-- url     : https://prove2.me/theorems/de1c3ea6-2de0-401d-8fdb-ae08a638931a
-- title:
--   Cn Dens Nonneg
-- statement:
--   Definitions and structural lemmas for Cn Dens Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnDensNonneg.lean

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory Finset
open scoped ENNReal
abbrev cn_Root (a : ℕ) : Type :=
  ({p : Fin a × Fin a // p.1 < p.2} ⊕ {p : Fin a × Fin a // p.1 < p.2}) ⊕ (Fin a ⊕ Fin a)
def cn_la {a : ℕ} (t : Fin a → ℝ) : cn_Root a → ℝ
  | .inl (.inl p) => t p.1.1 / t p.1.2
  | .inl (.inr p) => t p.1.1 * t p.1.2
  | .inr (.inl x) => t x ^ 2
  | .inr (.inr x) => t x
def cn_dim {a : ℕ} (j : Fin a → ℕ) (n0 : ℕ) : cn_Root a → ℕ
  | .inl (.inl p) => 2 * j p.1.1 * j p.1.2
  | .inl (.inr p) => 2 * j p.1.1 * j p.1.2
  | .inr (.inl x) => j x ^ 2
  | .inr (.inr x) => 2 * j x * n0
def cn_Reg (a : ℕ) : Set (Fin a → ℝ) := {t | StrictMono t ∧ ∀ x, 0 < t x ∧ t x < 1 / 2}
def cn_dens {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) (t : Fin a → ℝ) : ℝ := ∏ r, cn_la t r ^ (cn_dim j n0 r * f)
def cn_cnt {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) (de : ℝ) (t : Fin a → ℝ) : ℝ :=
  ∏ r, (1 + 12 * de / cn_la t r) ^ (cn_dim j n0 r * f)
end Formalism.MainNotions.LeviCoordinates
end


