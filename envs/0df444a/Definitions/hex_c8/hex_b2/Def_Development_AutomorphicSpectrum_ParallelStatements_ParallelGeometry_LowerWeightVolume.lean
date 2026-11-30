-- Prove2me | Definitions.hex_c8.hex_b2.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_LowerWeightVolume
-- name    : Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_LowerWeightVolume
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:58:52.154263+00:00
-- url     : https://prove2.me/theorems/c8b2cf41-2b42-5045-aefe-c0beaf8810b9
-- title:
--   Lower Weight Volume
-- statement:
--   Definitions and structural lemmas for Lower Weight Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/ParallelGeometry/LowerWeightVolume.lean

import Mathlib
import Definitions.hex_17.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ChartSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open GlobalTheory.CompanionTheory.Ar.Deg (vdeg rootPair)
open scoped ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.LowerWeightVolume
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def volConst (X : Data E r) (x0 : Frame X.Ψ r) (FF : Set (V (nd X))) : ℝ :=
  ((nd X).factorial : ℝ) * (Real.pi ^ nd X)⁻¹ * (muF X x0 FF).toReal
def vol (X : Data E r) (x0 : Frame X.Ψ r) (FF : Set (V (nd X))) (v : X.Ψ → Fin r → ℝ) : ℝ :=
  volConst X x0 FF * vdeg X v
def upperWt (X : Data E r) (Xa : ArchInM X) : X.Ψ → Fin r → ℝ := fun τ i => (Xa.L τ i : ℝ)
def lowerWt (X : Data E r) (Xa : ArchInM X) (a : ℕ) : X.Ψ → Fin r → ℝ :=
  fun τ i => (Xa.L τ i : ℝ) - (a : ℝ) / 2 * (Xa.de τ i : ℝ)
def DegreeBounds (E : Type) [Field E] [NumberField E] [IsCMField E] : Prop :=
  ∀ (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (a : ℕ),
    (∀ γ ∈ X.Γ, X.χ (kapW X) γ = 1) →
    1 ≤ a → 0 < Xa.rr →
    X.IsDominant Xa.L → X.IsDominant ((2 : ℕ) • Xa.L - a • Xa.de) →
    ∀ x0 : Frame X.Ψ r, IsOrth X x0 →
      (∃ FF : Set (V (nd X)), IsFundSet X x0 FF) ∧
      ∀ FF : Set (V (nd X)), IsFundSet X x0 FF →
        muF X x0 FF < ⊤ ∧
        vol X x0 FF (lowerWt X Xa a) ≤ (Fl.δ : ℝ) ∧
        (Fl.δ : ℝ) ≤ vol X x0 FF (upperWt X Xa)
end GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.LowerWeightVolume


