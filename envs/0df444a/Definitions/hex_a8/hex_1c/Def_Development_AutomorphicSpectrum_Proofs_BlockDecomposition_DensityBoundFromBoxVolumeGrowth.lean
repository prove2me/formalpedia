-- Prove2me | Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:53:32.179018+00:00
-- url     : https://prove2.me/theorems/a81cae36-7712-5474-9411-1a4b002b31f2
-- title:
--   Density Bound From Box Volume Growth
-- statement:
--   Definitions and structural lemmas for Density Bound From Box Volume Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
section Gen
variable {V H : Type} [MeasurableSpace V] [MeasurableSpace H]
  {μ : Measure V} {ν : Measure H} {q : V → H}
end Gen
section Grid
def grid (L : ℕ) : Finset ℂ :=
  open Classical in
  ((Finset.Icc (-(L : ℤ)) L) ×ˢ (Finset.Icc (-(L : ℤ)) L)).image
    (fun p : ℤ × ℤ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / L)
end Grid
section Shear
variable {K W : Type} [CommRing K] {n M : ℕ}
end Shear
section Cover
variable {K W : Type} [CommRing K] [Fintype W] [DecidableEq W] {n M : ℕ}
def sig (κ : K ≃+* (W → ℂ)) (w : W) (a : Fin n) (t : Fin n → ℂ) : Fin n → K :=
  fun b => if b = a then 0 else κ.symm (Pi.single w (t b))
def rad (R ε : ℝ) (a : Fin n) (w : W) : Fin n → W → ℝ :=
  fun b v => if b = a ∧ v = w then 2 * ε else R
end Cover
section Main
variable {K W : Type} [CommRing K] [Fintype W] {n M : ℕ} {H : Type} [MeasurableSpace H]
  [MeasurableSpace (Fin n → Fin M → K)]
end Main
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad


