-- Prove2me | Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDirectionThetaNonzero
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDirectionThetaNonzero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:26.326163+00:00
-- url     : https://prove2.me/theorems/65e278a8-79a4-5b53-a0c9-3408fcb204ea
-- title:
--   Real Direction Theta Nonzero
-- statement:
--   Definitions and structural lemmas for Real Direction Theta Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/RealDirectionThetaNonzero.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def l2Sq {S T : HSp D} (μ : Measure (WO S T)) (𝓕 : Set (WO S T)) (f : WO S T → ℂ) : ℝ≥0∞ :=
  ∫⁻ w in 𝓕, ‖f w‖ₑ ^ 2 ∂μ
def l2InnerPairing {S T : HSp D} (μ : Measure (WO S T)) (𝓕 : Set (WO S T)) (f f' : WO S T → ℂ) : ℂ :=
  ∫ w in 𝓕, f w * starRingEnd ℂ (f' w) ∂μ
def IsRealDir {S T : HSp D} (L : ℝ →+ WO S T) : Prop :=
  Continuous L ∧ ∀ t, (L t).map (finPart D) = 0
def dHeis (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (L : ℝ →+ WO S T) (f : WO S T → ℂ) : WO S T → ℂ :=
  fun x => deriv (fun t : ℝ => heisO ψ S T (L t) f x) 0
def dHeisWord (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (Ls : List (ℝ →+ WO S T)) (f : WO S T → ℂ) :
    WO S T → ℂ :=
  Ls.foldr (dHeis ψ S T) f
def HasLevel (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (U : AddSubgroup (WO S T)) (f : WO S T → ℂ) : Prop :=
  ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u f = f
def IsThetaCont (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) →
    ∃ (words : List (List (ℝ →+ WO S T))) (C : ℝ), (∀ Ls ∈ words, ∀ L ∈ Ls, IsRealDir L) ∧
      ∀ f, IsThetaFunO ψ S T f → HasLevel ψ S T U f →
        ∀ B : ℝ, 0 ≤ B → (∀ Ls ∈ words, ∀ w, ‖dHeisWord ψ S T Ls f w‖ ≤ B) → ‖ℓ f‖ ≤ C * B
def Schur (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) : Prop :=
  ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL T S) 𝓕 μ →
    ∀ A : Module.End ℂ (WO S T → ℂ),
      (∀ f, IsThetaFunO ψ S T f → IsThetaFunO ψ S T (A f)) →
      (∀ w f, IsThetaFunO ψ S T f → A (heisO ψ S T w f) = heisO ψ S T w (A f)) →
      (∃ C : ℝ≥0, ∀ f, IsThetaFunO ψ S T f → l2Sq μ 𝓕 (A f) ≤ (C : ℝ≥0∞) * l2Sq μ 𝓕 f) →
      ∃ c : ℂ, ∀ f, IsThetaFunO ψ S T f → A f = c • f
def ThetaUnique (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) : Prop :=
  ∀ ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ,
    (∀ γ f, IsThetaFunO ψ S T f → ℓ (heisO ψ S T (ratW T S γ) f) = ℓ f) →
    IsThetaCont ψ S T ℓ →
    ∃ c : ℂ, ∀ f, IsThetaFunO ψ S T f → ℓ f = c * f 0
def CovolOneExists (S T : HSp D) : Prop :=
  ∃ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕
def HeisenbergLemma (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) : Prop :=
  ∀ (μ μ' : Measure (WO S T)) (𝓕 𝓕' : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 → IsCovolOne (ratL T S) μ' 𝓕' →
    ∀ f f', IsThetaFunO ψ S T f → IsThetaFunO ψ S T f' →
      IntegrableOn (fun ξ => heisO ψ S T ξ f 0 * starRingEnd ℂ (heisO ψ S T ξ f' 0)) 𝓕 μ ∧
      IntegrableOn (fun w => f w * starRingEnd ℂ (f' w)) 𝓕' μ' ∧
      ∫ ξ in 𝓕, heisO ψ S T ξ f 0 * starRingEnd ℂ (heisO ψ S T ξ f' 0) ∂μ = l2InnerPairing μ' 𝓕' f f'
def ThetaNonzero (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) : Prop :=
  ∃ f, IsThetaFunO ψ S T f ∧ f ≠ 0
def ThetaFactsAt (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) : Prop :=
  Schur ψ S T ∧ ThetaUnique ψ S T ∧ (CovolOneExists S T ∧ HeisenbergLemma ψ S T) ∧ ThetaNonzero ψ S T
def ThetaFacts (D : D7) : Prop :=
  ∀ ψ : AddChar (AF D.host.F) ℂ, IsCharAF D.host.F ψ → ∀ S T : HSp D, ThetaFactsAt ψ S T
end GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
end


