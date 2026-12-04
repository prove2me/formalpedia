-- Prove2me | Definitions.hex_01.hex_4d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_EisensteinGrowthForms_GrowForms
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_EisensteinGrowthForms_GrowForms
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:46:55.203516+00:00
-- url     : https://prove2.me/theorems/014d02c9-c042-55b9-b218-e1661bb8ac88
-- title:
--   Grow Forms
-- statement:
--   Definitions and structural lemmas for Grow Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/EisensteinGrowthForms/GrowForms.lean

import Definitions.hex_f9.hex_78.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_EisensteinGrowthForms_LocFinType
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SiegelEisensteinSeries
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable (σ) in

def growForms (Y : Spc F E n) : Set (modFun σ Y →ₗ[ℂ] ℂ) := {μ | IsGrowForm μ}
def EisHalf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (Y : Spc F E n) r s, B.IsGood σ → 1 ≤ n → (Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s) →
    ∀ χ : Chr F E, IsHecke F E χ → ∀ c : ℕ, ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ c →
    ∀ b K a, IsFrame2 σ Y b → IsStdK (σ := σ) (Y := Y) B b K → IsHgt K a → ∀ s₁ f, IsSec K χ s₁ f →
      ∃ (t : ℝ) (v : ℂ → modFun σ Y), (∀ s : ℂ, t < s.re → ∀ x, HasSum (eisTerm (flat a f s₁ s) x) ((v s).1 x)) ∧
        WHolo (growForms σ Y) v {s | t < s.re}
def EisSys : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (Y : Spc F E n) r s, B.IsGood σ → 1 ≤ n → (Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s) →
    ∀ χ : Chr F E, IsHecke F E χ → ∀ c : ℕ, ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ c →
    ∀ b K a, IsFrame2 σ Y b → IsStdK (σ := σ) (Y := Y) B b K → IsHgt K a → ∀ s₁ f, IsSec K χ s₁ f →
      ∃ (I : Type) (Ξ : LinSys (modFun σ Y) I) (t : ℝ) (v : ℂ → modFun σ Y), (∀ i, Differentiable ℂ (Ξ.c i)) ∧
        Ξ.LocFinType (growForms σ Y) Set.univ ∧ (∀ s : ℂ, t < s.re → Ξ.Sol s = {v s}) ∧
        ∀ s : ℂ, t < s.re → ∀ x, HasSum (eisTerm (flat a f s₁ s) x) ((v s).1 x)
end SiegelEisensteinSeries


