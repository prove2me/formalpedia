-- Prove2me | Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:07:25.842725+00:00
-- url     : https://prove2.me/theorems/e223ff1f-915b-5cd9-873c-6346a35ab101
-- title:
--   PDiag Fibre Fubini
-- statement:
--   Definitions and structural lemmas for PDiag Fibre Fubini, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean

import Mathlib
import Definitions.hex_b1.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
namespace DiagonalFibreFubini
def wordCoef (i : ℕ) : ℕ → Fin 2 → ℝ := fun n =>
  if n = 0 then ![1, -1] else if n = 1 then ![0, 1] else if n < 2 + 2 * i then ![1, 0] else ![0, 1]
def topCoef : ℕ → Fin 2 → ℝ := fun n => if n = 0 then ![1, 0] else ![0, 1]
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
def sndHom : (S2 → ℝ) →+* (S2 × S2 → ℝ) :=
  RingHom.pi fun p => Pi.evalRingHom (fun _ : S2 => ℝ) p.2
end DiagonalFibreFubini
end
end GroundTheory.Heights₂.Heights.Inter


