-- Prove2me | Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:46:58.120851+00:00
-- url     : https://prove2.me/theorems/ad08453c-6b48-47d2-97d2-a9a3816c94d3
-- title:
--   Absolute Log Mean Bounds
-- statement:
--   Definitions and structural lemmas for Absolute Log Mean Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/AbsoluteLogMeanBounds.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AbsoluteLogMeanBounds
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients Classical
def mean (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] (X : (M →ₐ[ℚ] ℂ) → ℝ) : ℝ :=
  (∑ ρ : M →ₐ[ℚ] ℂ, X ρ) / (Module.finrank ℚ M : ℝ)
def th0NormSq (Λ : AddSubgroup ℂ) (t : ℂ) : ℝ := normSq1 Λ (th0 Λ t)
def IsConjugateCurvePointLift (D : D7) (Λ : AddSubgroup ℂ) (M : IntermediateField ℚ ℂ) (t : (M →ₐ[ℚ] ℂ) → ℂ) : Prop :=
  ∀ ρ, IsTwoTorsionPointUnkilled D (lamConj M ρ Λ) (t ρ)
def meanLog (Λ : AddSubgroup ℂ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
    (t : (M →ₐ[ℚ] ℂ) → ℂ) : ℝ :=
  mean M fun ρ => Real.log (th0NormSq (lamConj M ρ Λ) (t ρ))
def meanLogPos (Λ : AddSubgroup ℂ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
    (t : (M →ₐ[ℚ] ℂ) → ℂ) : ℝ :=
  mean M fun ρ => max (Real.log (th0NormSq (lamConj M ρ Λ) (t ρ))) 0
def kronBound (D : D7) : ℝ :=
  (1 / 2) * (Real.log (Real.sqrt (D.host.d : ℝ)) - Real.eulerMascheroniConstant + logDerivativeAtOne D)
def HidaSetting (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ)
    (t : (M →ₐ[ℚ] ℂ) → ℂ) : Prop :=
  IsCurveIdeal D cc ∧ IsDiscriminantTwelfthRootOfIdealLattice D cc δ ∧ DataIn D (tor0 D cc δ) M ∧ IsConjugateCurvePointLift D (lamOf D cc δ) M t
def SignedMean : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
    (t : (M →ₐ[ℚ] ℂ) → ℂ), HidaSetting D cc δ M t →
    meanLog (lamOf D cc δ) M t ≤ kronBound D ∧
    ∀ L : ℝ, Real.log D.host.rdE + |logDerivativeAtOne D| ≤ 2 * L →
      kronBound D ≤ L ∧ meanLog (lamOf D cc δ) M t ≤ L
def AbsoluteMean : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
      (t : (M →ₐ[ℚ] ℂ) → ℂ), HidaSetting D cc δ M t →
      ∀ Lsc : ℝ, Real.log D.host.v + |logDerivativeAtOne D| ≤ Lsc →
        meanLog (lamOf D cc δ) M t ≤ C * Lsc ∧ meanLogPos (lamOf D cc δ) M t ≤ C * Lsc
def ThetaNullMean : Prop := SignedMean ∧ AbsoluteMean
def Guards : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ),
    IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → DataIn D (tor0 D cc δ) M →
    ∀ ρ : M →ₐ[ℚ] ℂ, (∃ t, IsTwoTorsionPointUnkilled D (lamConj M ρ (lamOf D cc δ)) t) ∧
      ∀ t, IsTwoTorsionPointUnkilled D (lamConj M ρ (lamOf D cc δ)) t →
        0 < th0NormSq (lamConj M ρ (lamOf D cc δ)) t ∧
        ∀ t', IsTwoTorsionPointUnkilled D (lamConj M ρ (lamOf D cc δ)) t' →
          th0 (lamConj M ρ (lamOf D cc δ)) t' = th0 (lamConj M ρ (lamOf D cc δ)) t
def PositivePart : Prop :=
  ∃ C : ℝ, ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ M] (t : (M →ₐ[ℚ] ℂ) → ℂ), HidaSetting D cc δ M t →
    (∀ ρ, -(1 / 4) * Real.log (D.host.d : ℝ) - C ≤
      Real.log (th0NormSq (lamConj M ρ (lamOf D cc δ)) (t ρ))) ∧
    meanLogPos (lamOf D cc δ) M t ≤ kronBound D + (1 / 4) * Real.log (D.host.d : ℝ) + C
end GlobalTheory.IndefiniteRowSideFullHecke.AbsoluteLogMeanBounds


