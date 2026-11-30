-- Prove2me | Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:28:11.241269+00:00
-- url     : https://prove2.me/theorems/8cab2bf5-5921-48c1-8db6-e52fdf9d7d50
-- title:
--   Is Lim Deg
-- statement:
--   Definitions and structural lemmas for Is Lim Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLimDeg.lean

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Filter Topology
noncomputable section
namespace GlobalTheory.FlagAr
open GlobalTheory.FlagPoly
variable {D : D7} (Y : ShimX D.what₂.Tau)
def setB (B : ℝ) : Finset ℕ :=
  ((Finset.range (⌊B⌋₊ + 1)).filter Nat.Prime) ∪
    (Nat.primeFactors (2 * (NumberField.discr D.host.E).natAbs) ∪ Y.lev)
def IsLimDeg (B : ℝ) (Φ : Pol D.what₂.Tau Y.N →ₗ[ℝ] ℝ) : Prop :=
  ∀ F, Tendsto (fun R : ℝ => Y.arDeg (setB Y B) R F) atTop (𝓝 (Φ F))
def atWt (Φ : Pol D.what₂.Tau Y.N →ₗ[ℝ] ℝ) (lam : D.what₂.Tau → Fin Y.N → ℝ) : ℝ :=
  Φ (linRoot lam ^ (dimFl D.what₂.Tau Y.N + 1))
end GlobalTheory.FlagAr


