-- Prove2me | Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:54:32.065847+00:00
-- url     : https://prove2.me/theorems/55698280-968a-522c-b884-b42862037383
-- title:
--   Aa
-- statement:
--   Definitions and structural lemmas for Aa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/Aa.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
def UpperTheory.ConvolutionTheory.RankTwoDescent.Un.cov (t : ℝ) (u : IdeleGroup ℚ) (α : ℚˣ) : IdeleGroup ℚ :=
  IdeleGroup.diagonal ℚ α * (iy (Real.exp t) * iy (Real.exp t)) * u
def UpperTheory.ConvolutionTheory.RankTwoDescent.Un.Fb {E : Type} [Field E] [NumberField E] (φ : GL (Fin 2) (A E) → ℂ) (h : GL (Fin 2) (A E)) : ℂ :=
  ∫ b in fundamentalSet ℚ, φ (em E (gl (nU b)) * h) ∂(adeleMeasure ℚ)
def UpperTheory.ConvolutionTheory.RankTwoDescent.Un.aa (t : ℝ) (u z : IdeleGroup ℚ) : IdeleGroup ℚ := iy (Real.exp t) * u * z⁻¹
def UpperTheory.ConvolutionTheory.RankTwoDescent.Un.Tt {E : Type} [Field E] [NumberField E] (φ : GL (Fin 2) (A E) → ℂ) (Φ : (Fin 2 → A ℚ) → ℂ) (t : ℝ) (u : IdeleGroup ℚ)
    (p : IdeleGroup ℚ × G1 ℚ) : ℂ :=
  (((ab (Un.aa t u p.1))⁻¹ ^ 2 : ℝ) : ℂ) * Un.Fb φ (em E (gl (mD (Un.aa t u p.1)) * dM u * gl p.2)) *
    Φ fun j => (iy (Real.exp t) : A ℚ) * (gl (mD (Un.aa t u p.1)) * dM u * gl p.2).val 1 j
def UpperTheory.ConvolutionTheory.RankTwoDescent.Un.Hh {E : Type} [Field E] [NumberField E] (D : Dat ℚ E) (χ : HChar ℚ) (φ : GL (Fin 2) (A E) → ℂ) (Φ : (Fin 2 → A ℚ) → ℂ) (s : ℂ)
    (q : IdeleGroup ℚ × IdeleGroup ℚ × G1 ℚ) : ℂ :=
  Wo D φ (em E (aE q.1 * gl q.2.2)) * ((χ.1 q.1 : ℂˣ) : ℂ) * ((ab q.1 : ℝ) : ℂ) ^ (s - 1) *
    ((Φ fun j => ((q.2.1 : (A ℚ)ˣ) : A ℚ) * row q.2.2 j) * ((ab q.2.1 : ℝ) : ℂ) ^ (2 * s))
def UpperTheory.ConvolutionTheory.RankTwoDescent.Un.Uu {E : Type} [Field E] [NumberField E] (φ : GL (Fin 2) (A E) → ℂ) (Φ : (Fin 2 → A ℚ) → ℂ) (t : ℝ) (u : IdeleGroup ℚ)
    (g : G1 ℚ) : ℂ :=
  φ (em E (gl g * dM u)) * Φ fun j => (iy (Real.exp t) : A ℚ) * (gl g * dM u).val 1 j
end


