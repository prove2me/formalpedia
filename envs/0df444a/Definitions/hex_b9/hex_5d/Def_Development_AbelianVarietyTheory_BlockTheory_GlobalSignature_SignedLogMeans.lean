-- Prove2me | Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:13:11.915468+00:00
-- url     : https://prove2.me/theorems/b95da7e1-d939-4470-a506-cb94acea8388
-- title:
--   Signed Log Means
-- statement:
--   Definitions and structural lemmas for Signed Log Means, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SignedLogMeans.lean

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
namespace GlobalTheory.IndefiniteRowSideFullHecke.SignedLogMeans
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients
def conjNormSq (M : IntermediateField ℚ ℂ) (Λ : AddSubgroup ℂ) (ρ : M →ₐ[ℚ] ℂ) (t : ℂ) : ℝ :=
  normSq1 (lamConj M ρ Λ) (th0 (lamConj M ρ Λ) t)
def meanLog (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] (Λ : AddSubgroup ℂ)
    (t : (M →ₐ[ℚ] ℂ) → ℂ) : ℝ :=
  (∑ ρ : M →ₐ[ℚ] ℂ, Real.log (conjNormSq M Λ ρ (t ρ))) / (Module.finrank ℚ M : ℝ)
def meanPosLog (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] (Λ : AddSubgroup ℂ)
    (t : (M →ₐ[ℚ] ℂ) → ℂ) : ℝ :=
  (∑ ρ : M →ₐ[ℚ] ℂ, max 0 (Real.log (conjNormSq M Λ ρ (t ρ)))) / (Module.finrank ℚ M : ℝ)
def HidaSetting (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ)
    (t : (M →ₐ[ℚ] ℂ) → ℂ) : Prop :=
  IsCurveIdeal D cc ∧ IsDiscriminantTwelfthRootOfIdealLattice D cc δ ∧ DataIn D (tor0 D cc δ) M ∧
    ∀ ρ : M →ₐ[ℚ] ℂ, IsTwoTorsionPointUnkilled D (lamConj M ρ (lamOf D cc δ)) (t ρ)
def bound (D : D7) : ℝ :=
  (1 / 2) * (Real.log (Real.sqrt D.host.d) - Real.eulerMascheroniConstant + logDerivativeAtOne D)
def SignedMean (D : D7) : Prop :=
  ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
    (t : (M →ₐ[ℚ] ℂ) → ℂ), HidaSetting D cc δ M t → meanLog M (lamOf D cc δ) t ≤ bound D
def MeanLeL (D : D7) : Prop :=
  ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
    (t : (M →ₐ[ℚ] ℂ) → ℂ), HidaSetting D cc δ M t →
    ∀ L : ℝ, Real.log D.host.rdE + |logDerivativeAtOne D| ≤ 2 * L → meanLog M (lamOf D cc δ) t ≤ L
def MeanLeC (C : ℝ) (D : D7) : Prop :=
  ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
    (t : (M →ₐ[ℚ] ℂ) → ℂ), HidaSetting D cc δ M t →
    ∀ L : ℝ, Real.log D.host.v + |logDerivativeAtOne D| ≤ L → meanLog M (lamOf D cc δ) t ≤ C * L
def PosMean (C : ℝ) (D : D7) : Prop :=
  ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
    (t : (M →ₐ[ℚ] ℂ) → ℂ), HidaSetting D cc δ M t →
    meanPosLog M (lamOf D cc δ) t ≤ bound D + (1 / 4) * Real.log D.host.d + C
def PosMeanLeC (C : ℝ) (D : D7) : Prop :=
  ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
    (t : (M →ₐ[ℚ] ℂ) → ℂ), HidaSetting D cc δ M t →
    ∀ L : ℝ, Real.log D.host.v + |logDerivativeAtOne D| ≤ L → meanPosLog M (lamOf D cc δ) t ≤ C * L
def Theta0SignedMean : Prop :=
  (∀ D : D7, SignedMean D) ∧ (∀ D : D7, MeanLeL D) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, MeanLeC C D
def Theta0PosMean : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, PosMean C D) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, PosMeanLeC C D
def Theta0Mean : Prop := Theta0SignedMean ∧ Theta0PosMean
example (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] :
    Fintype.card (M →ₐ[ℚ] ℂ) = Module.finrank ℚ M ∧ 0 < Module.finrank ℚ M :=
  ⟨AlgHom.card ℚ M ℂ, Module.finrank_pos⟩
end GlobalTheory.IndefiniteRowSideFullHecke.SignedLogMeans


