-- Prove2me | Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:42:25.50248+00:00
-- url     : https://prove2.me/theorems/62997e10-7fa3-5ece-a29b-018ac90cebac
-- title:
--   Is Split K
-- statement:
--   Definitions and structural lemmas for Is Split K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSplitK.lean

import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf
section Gen
variable {V H : Type} [MeasurableSpace V] [MeasurableSpace H]
def DenLE (μ : Measure V) (ν : Measure H) (q : V → H) (S : Set V) (C : ℝ≥0∞) : Prop :=
  ∀ Y, MeasurableSet Y → μ (S ∩ q ⁻¹' Y) ≤ C * ν Y
end Gen
section Box
variable {K W : Type} [CommRing K] [Fintype W] {n M : ℕ}
def boxK (κ : K ≃+* (W → ℂ)) (r : Fin n → W → ℝ) : Set (Fin n → Fin M → K) :=
  {X | ∀ a i w, ‖κ (X a i) w‖ ≤ r a w}
def nearK (κ : K ≃+* (W → ℂ)) (w : W) (s : Fin n → ℂ) (ε : ℝ) : Set (Fin n → Fin M → K) :=
  {X | ∀ i, ‖∑ b, s b * κ (X b i) w‖ < ε}
def goodK (κ : K ≃+* (W → ℂ)) (R ε : ℝ) : Set (Fin n → Fin M → K) :=
  boxK κ (fun _ _ => R) \ ⋃ w : W, ⋃ a : Fin n, ⋃ s ∈ {s : Fin n → ℂ | s a = 1 ∧ ∀ b, ‖s b‖ ≤ 1}, nearK κ w s ε
def shearK (a : Fin n) (s : Fin n → K) (X : Fin n → Fin M → K) : Fin n → Fin M → K :=
  Function.update X a (fun i => X a i + ∑ b, s b * X b i)
def shearM (a : Fin n) (s : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  1 + Matrix.of fun b c => if c = a then s b else 0
end Box
section Split
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def IsSplitK (e : Ainf F ≃+* (NumberField.InfinitePlace F → ℝ)) (σ : E →ₐ[F] E)
    (κ : Ainf F ⊗[F] E ≃+* (NumberField.InfinitePlace F → ℂ)) : Prop :=
  IsHomeomorph κ ∧ (∀ x w, κ (sigR (Ainf F) σ x) w = (starRingEnd ℂ) (κ x w)) ∧
    ∀ a w, κ (algebraMap (Ainf F) (Ainf F ⊗[F] E) a) w = (e a w : ℂ)
end Split
end GlobalTheory.CompanionTheory.WhitFree.AvgInf


