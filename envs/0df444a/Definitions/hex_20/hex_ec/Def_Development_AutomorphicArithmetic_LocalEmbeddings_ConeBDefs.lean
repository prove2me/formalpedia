-- Prove2me | Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:48:10.076797+00:00
-- url     : https://prove2.me/theorems/20ecfe8e-eb0d-4e87-8de0-e83a6fc00811
-- title:
--   Cone BDefs
-- statement:
--   Definitions and structural lemmas for Cone BDefs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
open MeasureTheory
variable {ι : Type} [Fintype ι]
def ec (x : ι → ℂ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * (((∑ w, x w).re : ℝ) : ℂ))
def FT (f : (ι → ℂ) → ℂ) (y : ι → ℂ) : ℂ := ∫ s, f s * ec (s * y)
def wt (κ : ι → ℤ) (e : ℕ) (s : ι → ℂ) : ℂ := ∏ w, (s w / (‖s w‖ : ℂ)) ^ κ w * (‖s w‖ : ℂ) ^ (2 * e)
def nm (y : ι → ℂ) : ℝ := ∏ w, ‖y w‖ ^ 2
def dwt (κ : ι → ℤ) (e : ℕ) (y : ι → ℂ) : ℂ := (wt κ e y * (nm y : ℂ))⁻¹
def pr {n : ℕ} (v η : Fin n × ι → ℂ) : ι → ℂ := fun w => ∑ i, v (i, w) * η (i, w)
def sc {n : ℕ} (y : ι → ℂ) (η : Fin n × ι → ℂ) : Fin n × ι → ℂ := fun p => y p.2 * η p
end FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
end


