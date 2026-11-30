-- Prove2me | Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
-- name    : LeanNct_Auto_Reduction_WindowsAndPairs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:29:00.133801+00:00
-- url     : https://prove2.me/theorems/5bd1ba41-955e-5ea8-b4b8-7d21304018aa
-- title:
--   Windows And Pairs
-- statement:
--   Definitions and structural lemmas for Windows And Pairs, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
def cnWindow (c : ℝ) (N : ℕ) (φ : SchwartzMap ℝ ℝ) : Prop :=
  0 < c ∧
  (∀ ξ : ℝ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
    FourierTransform.fourier (fun x : ℝ => (φ x : ℂ)) ξ = r) ∧
  Function.support (FourierTransform.fourier (fun x : ℝ => (φ x : ℂ))) ⊆
    Set.Icc (-1 : ℝ) 1 ∧
  (∀ ξ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
    FourierTransform.fourier (fun x : ℝ => (φ x : ℂ)) ξ = 1) ∧
  ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ m : ℕ, m ≤ N →
    ‖iteratedDeriv m (FourierTransform.fourier (fun x : ℝ => (φ x : ℂ))) ξ‖ ≤ c
def cPair (c : ℝ) (N : ℕ) (φ₀ φ₁ : SchwartzMap ℝ ℝ) : Prop :=
  cnWindow c N φ₀ ∧ cnWindow c N φ₁ ∧
    ∀ ξ : ℝ,
      FourierTransform.fourier (fun x : ℝ => (φ₀ x : ℂ)) ξ ^ 2 +
        (1 - FourierTransform.fourier (fun x : ℝ => (φ₁ x : ℂ)) ξ) ^ 2 = 1
def N_uniPair : ℕ := 3
def C_uniPair : ℝ := 2 ^ 15
def uniPair (φ₀ φ₁ : SchwartzMap ℝ ℝ) : Prop :=
  cPair C_uniPair N_uniPair φ₀ φ₁
def window (φ : SchwartzMap ℝ ℝ) : Prop :=
  ∃ φ₀ φ₁ : SchwartzMap ℝ ℝ, uniPair φ₀ φ₁ ∧ (φ = φ₀ ∨ φ = φ₁)
def aux_uniPairKappa : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 128
    rOut := 1 / 64
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }
def aux_uniPairK : ℝ → ℝ := aux_uniPairKappa.normed volume
def aux_uniPairDensity : ℝ → ℝ := aux_standardBumpFiniteDensity 4
def aux_uniPairProfile : ℝ → ℝ :=
  aux_uniPairDensity ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK
def aux_uniPairPhase (x : ℝ) : ℝ :=
  (Real.pi / 2) * (1 - aux_uniPairProfile x)
def aux_uniPairAReal (x : ℝ) : ℝ := Real.cos (aux_uniPairPhase x)
def aux_uniPairBReal (x : ℝ) : ℝ := 1 - Real.sin (aux_uniPairPhase x)
def aux_uniPairA (x : ℝ) : ℂ := aux_uniPairAReal x
def aux_uniPairB (x : ℝ) : ℂ := aux_uniPairBReal x
def aux_uniPairPhaseOne (x : ℝ) : ℝ :=
  -(Real.pi / 2) * iteratedDeriv 1 aux_uniPairProfile x
def aux_uniPairPhaseTwo (x : ℝ) : ℝ :=
  -(Real.pi / 2) * iteratedDeriv 2 aux_uniPairProfile x
def aux_uniPairPhaseThree (x : ℝ) : ℝ :=
  -(Real.pi / 2) * iteratedDeriv 3 aux_uniPairProfile x
namespace aux_uniPairTrig
def u (H : ℝ → ℝ) : ℝ → ℝ := fun x => (Real.pi / 2) * (1 - H x)
def A (H : ℝ → ℝ) : ℝ → ℝ := Real.cos ∘ u H
def B (H : ℝ → ℝ) : ℝ → ℝ := fun x => 1 - Real.sin (u H x)
end aux_uniPairTrig
end
end Auto


