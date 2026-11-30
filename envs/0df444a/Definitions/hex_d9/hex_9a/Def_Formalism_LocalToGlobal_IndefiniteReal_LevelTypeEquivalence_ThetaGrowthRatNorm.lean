-- Prove2me | Definitions.hex_d9.hex_9a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaGrowthRatNorm
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaGrowthRatNorm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:28:27.581051+00:00
-- url     : https://prove2.me/theorems/d99a79d0-52c4-572f-be43-6ea0f633d068
-- title:
--   Theta Growth Rat Norm
-- statement:
--   Definitions and structural lemmas for Theta Growth Rat Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ThetaGrowthRatNorm.lean

import Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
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
  IsDedekindDomain NumberField
open scoped TensorProduct
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def ThetaGrowthNorm (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ θ : InfFam D, IsInfFam θ → Nonempty D.what₂.Tau → 0 < S.rank → 0 < T.rank →
      ∀ f, IsThetaFunO ψ S T f → ∀ K : Set (GA D S × GA D T), IsCompact K →
        ∃ (N : ℕ) (C : ℝ), ∀ k ∈ K, ∀ a ∈ GinfC S, ∀ b ∈ GinfC T,
          ‖thetaKO om (a * k.1) (b * k.2) f‖ ≤ C * (normInf θ S a * normInf θ T b) ^ N
def ThetaGrowthRatNorm (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ θ : InfFam D, IsInfFam θ → Nonempty D.what₂.Tau → 0 < S.rank →
      ∀ f, IsThetaFunO ψ S T f → ∀ (K : Set (GA D S)) (K' : Set (GA D T)), IsCompact K → IsCompact K' →
        ∃ (N : ℕ) (C : ℝ), ∀ k ∈ K, ∀ a ∈ GinfC S, ∀ γ ∈ GQ T, ∀ c ∈ K',
          ‖thetaKO om (a * k) (γ * c) f‖ ≤ C * normInf θ S a ^ N
def ThetaModGrowthL (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ θ : InfFam D, IsInfFam θ → Nonempty D.what₂.Tau → 0 < S.rank →
      ∀ f, IsThetaFunO ψ S T f → ∀ (h : GA D T) (x : GA D S), ∃ (C : ℝ) (N : ℕ), ∀ g ∈ GinfC S,
        ‖thetaKO om (x * g) h f‖ ≤ C * normInf θ S g ^ N
def ThetaModGrowthR (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ θ : InfFam D, IsInfFam θ → Nonempty D.what₂.Tau → 0 < T.rank →
      ∀ f, IsThetaFunO ψ S T f → ∀ (g : GA D S) (x : GA D T), ∃ (C : ℝ) (N : ℕ), ∀ h ∈ GinfC T,
        ‖thetaKO om g (x * h) f‖ ≤ C * normInf θ T h ^ N
def DefCocompact (T : HSp D) : Prop :=
  ∃ K' : Set (GA D T), IsCompact K' ∧ ∀ h : GA D T, ∃ γ ∈ GQ T, ∃ k ∈ K', h = γ * k
def DefCocompactAll (D : D7) : Prop :=
  ∀ T : HSp D, Formalism.UG.IsTotDef D.sp.cm.sig T.gram → DefCocompact T
def ThetaGrowthDef (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ θ : InfFam D, IsInfFam θ → Nonempty D.what₂.Tau → 0 < S.rank → DefCocompact T →
      ∀ f, IsThetaFunO ψ S T f → ∀ K : Set (GA D S), IsCompact K →
        ∃ (N : ℕ) (C : ℝ), ∀ k ∈ K, ∀ a ∈ GinfC S, ∀ h : GA D T,
          ‖thetaKO om (a * k) h f‖ ≤ C * normInf θ S a ^ N
end Formalism.IndefR.Eqv
end


