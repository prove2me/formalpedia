-- Prove2me | Definitions.hex_61.hex_e0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_PoissonAbs
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_PoissonAbs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:15:22.664941+00:00
-- url     : https://prove2.me/theorems/61e0ea83-bb94-50a1-b906-baeed9f63e29
-- title:
--   Poisson Abs
-- statement:
--   Definitions and structural lemmas for Poisson Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/WeilSiegelTheta/PoissonAbs.lean

import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
variable {D : D7}
def fhat (ψ : AddChar (AF D.host.F) ℂ) {r : ℕ} (lam : Measure (hermA D r)) (f : hermA D r → ℂ) (β : ratHerm D r) : ℂ :=
  ∫ b, f b * ψ (-halfTr (Matrix.trace (HMul.hMul β.1.1 b.1 : Mx D r r))) ∂lam
def PoissonAbs : Prop :=
  ∀ (D : D7) (r : ℕ) (ψ : AddChar (AF D.host.F) ℂ), IsCharAF D.host.F ψ →
  ∀ (lam : Measure (hermA D r)) (𝓖 : Set (hermA D r)), IsCovolOneH lam 𝓖 →
  ∀ f : hermA D r → ℂ, Continuous f → Integrable f lam →
    (∀ K : Set (hermA D r), IsCompact K → ∃ g : ratHerm D r → ℝ, Summable g ∧ ∀ γ : ratHerm D r, ∀ x ∈ K, ‖f (x + γ.1)‖ ≤ g γ) →
    Summable (fun β : ratHerm D r => fhat ψ lam f β) →
    HasSum (fun β : ratHerm D r => fhat ψ lam f β) (∑' γ : ratHerm D r, f γ.1)
def JtCont : Prop :=
  ∀ (D : D7) (r : ℕ) (V : HSp D) ψ θ μ lam ν φ, Hyp D r V ψ θ μ lam ν φ → Continuous (Jt ψ V μ φ)
def JtInt : Prop :=
  ∀ (D : D7) (r : ℕ) (V : HSp D) ψ θ μ lam ν φ, Hyp D r V ψ θ μ lam ν φ → Integrable (Jt ψ V μ φ) lam
def JtPer : Prop :=
  ∀ (D : D7) (r : ℕ) (V : HSp D) ψ θ μ lam ν φ, Hyp D r V ψ θ μ lam ν φ →
  ∀ K : Set (hermA D r), IsCompact K → ∃ g : ratHerm D r → ℝ, Summable g ∧
    ∀ γ : ratHerm D r, ∀ x ∈ K, ‖Jt ψ V μ φ (x + γ.1)‖ ≤ g γ
def WSum : Prop :=
  ∀ (D : D7) (r : ℕ) (V : HSp D) ψ θ μ lam ν φ, Hyp D r V ψ θ μ lam ν φ →
    Summable (fun β : HermE D r => ‖W ψ V μ lam φ β‖)
end PositivityTheory.GramSchwartzFunctions.BC


