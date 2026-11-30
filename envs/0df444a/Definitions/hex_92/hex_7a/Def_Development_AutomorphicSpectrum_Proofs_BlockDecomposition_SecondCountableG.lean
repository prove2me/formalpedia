-- Prove2me | Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:55:50.427413+00:00
-- url     : https://prove2.me/theorems/927a27ec-9270-565e-8629-8712606b508b
-- title:
--   Second Countable G
-- statement:
--   Definitions and structural lemmas for Second Countable G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableG.lean

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveK.Word
variable {n : ℕ}
section Defs
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]
def lift (D : (Mat n → L) → Mat n → L) (K : Mat n → Mat n → L) : Mat n → Mat n → L :=
  fun x y => D (fun x' => K x' y) x
structure Cl (K : Mat n → Mat n → L) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry K) (GLs n ×ˢ GLs n)
  supp : ∃ R, ∀ x ∈ GLs n, ∀ y ∈ GLs n, R + lg x < lg y → K x y = 0
def kK (k : Mat n → L) : Mat n → Mat n → L := fun x y => k (x⁻¹ * y)
def Iop {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace (G n)] (μ : Measure (G n))
    (K : Mat n → Mat n → (V →L[ℂ] V)) (φ : Mat n → V) : Mat n → V :=
  fun x => ∫ y : G n, K x y.val (φ y.val) ∂μ
end Defs
section ClB
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]
end ClB
section Lem
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]
end Lem
section Lem2
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
end Lem2
section Lem3
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
end Lem3
section Basic
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]
end Basic
section Pairs
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
def Pr (φ : Mat n → V) (DL : (Mat n → (V →L[ℂ] V)) → Mat n → (V →L[ℂ] V)) (DV : (Mat n → V) → Mat n → V) : Prop :=
  (∀ f f', Set.EqOn f f' (GLs n) → Set.EqOn (DV f) (DV f') (GLs n)) ∧
    ∀ K, Cl K → Cl (lift DL K) ∧ Set.EqOn (DV (Iop μ K φ)) (Iop μ (lift DL K) φ) (GLs n)
variable {μ} {φ : Mat n → V}
end Pairs
end GlobalTheory.CompanionTheory.WaveK.Word


