-- Prove2me | Definitions.hex_33.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_ObjectsExtDelta
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_ObjectsExtDelta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:33:36.483293+00:00
-- url     : https://prove2.me/theorems/337f27dd-2dee-550f-b44d-820a606a84d5
-- title:
--   Objects Ext Delta
-- statement:
--   Definitions and structural lemmas for Objects Ext Delta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/ObjectsExtDelta.lean

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal ComplexConjugate
noncomputable section
def dbarPair {D : ℕ} (f : (Fin D → ℂ) → ℂ) (y ξ : Fin D → ℂ) : ℂ :=
  ∑ l, dbarC f y l * conj (ξ l)
def extPsi {D : ℕ} {X : EmbDatum D} (Z : ZeroDatum X) (j : ℕ) (δ : ℝ) (k : Fin X.A.n) (y : X.U) :
    ℝ :=
  X.wt (D + j) k y + D * Real.log (extEv Z k y + δ ^ 2)
def extPhi {D : ℕ} {X : EmbDatum D} (Z : ZeroDatum X) (ε : ℝ) (k : Fin X.A.n) (y : X.U) : ℝ :=
  curvPhi (extX ε (extEv Z k y))
def extTheta (ε t : ℝ) : ℝ :=
  curvK (extX ε t) * ε ^ 2 / (curvEta (extX ε t) * t) +
    1 / (extX ε t ^ 2 * curvEta (extX ε t)) + (curvK (extX ε t) / curvEta (extX ε t)) ^ 2
def extOmega {D : ℕ} {X : EmbDatum D} (Z : ZeroDatum X) (ε : ℝ) (k : Fin X.A.n)
    (y ξ : Fin D → ℂ) : ℝ :=
  ‖dbarPair (fun z => (extEv Z k ((X.A.chart k).symm z) : ℂ)) y ξ‖ ^ 2 /
    (extEv Z k ((X.A.chart k).symm y) + ε ^ 2) ^ 2
def extShell (ε t : ℝ) : ℝ :=
  (Set.Icc (ε ^ 2 / 2) (ε ^ 2)).indicator 1 t
def chartInner {D : ℕ} {U : Type} [TopologicalSpace U] (A : FinHolAtlas D U)
    (ψ : Fin A.n → U → ℝ) (F G : Fin A.n → U → ℂ) : ℂ :=
  ∑ k, ∫ y in piece A k, F k ((A.chart k).symm y) * conj (G k ((A.chart k).symm y)) *
    ((2 ^ D * Real.exp (-ψ k ((A.chart k).symm y)) : ℝ) : ℂ)
end
end GroundTheory.Heights₂.Heights.EffectiveHS


