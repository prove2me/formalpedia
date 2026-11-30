-- Prove2me | Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:51:23.029063+00:00
-- url     : https://prove2.me/theorems/c0dea132-30d8-5370-be2a-05db36efc5ce
-- title:
--   Cn Measurable Psi
-- statement:
--   Definitions and structural lemmas for Cn Measurable Psi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def cn_hT (f n0 j : ℕ) : ℝ → ℝ :=
  (Set.Ioo (0 : ℝ) (1 / 2)).indicator fun s : ℝ => s ^ (2 * j * n0 * f) * (2 * (f : ℝ) * j / s)
def cn_hL (f j : ℕ) (ts : ℝ) : ℝ → ℝ := (Set.Ico ts (1 / 2)).indicator fun s : ℝ => 2 * (f : ℝ) * j / s
def cn_Psi {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) (de ts : ℝ) : (Fin a → ℝ) → ℝ≥0∞ := fun t =>
  ENNReal.ofReal (cn_cnt j n0 f de t) * ({t : Fin a → ℝ | ∀ x, ts ≤ t x}.indicator 1 t)
namespace CSize
variable {X : CData} (S : CSize X)
end CSize
end Formalism.MainNotions.LeviCoordinates
end


