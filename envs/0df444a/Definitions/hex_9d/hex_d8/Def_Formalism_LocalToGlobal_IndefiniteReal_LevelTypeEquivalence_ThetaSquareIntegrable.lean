-- Prove2me | Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:37:00.03953+00:00
-- url     : https://prove2.me/theorems/9dd8824c-050d-5c69-84ea-6f55ec33a072
-- title:
--   Theta Square Integrable
-- statement:
--   Definitions and structural lemmas for Theta Square Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ThetaSquareIntegrable.lean

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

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
open scoped TensorProduct ContDiff
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def ipO {S T : HSp D} (μ : Measure (WO S T)) (𝓕 : Set (WO S T)) (f f' : WO S T → ℂ) : ℂ :=
  ∫ w in 𝓕, f w * starRingEnd ℂ (f' w) ∂μ
def ThetaSquareIntegrable (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D), (∀ x, ‖ψ x‖ = 1) →
    ∀ f, IsThetaFunO ψ S T f → ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), μ.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratL T S) 𝓕 μ → MemLp f 2 (μ.restrict 𝓕)
def IpUnit (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL T S) 𝓕 μ →
      ∀ p f f', IsThetaFunO ψ S T f → IsThetaFunO ψ S T f' → ipO μ 𝓕 (om p f) (om p f') = ipO μ 𝓕 f f'
def CoefBound (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL T S) 𝓕 μ →
      ∀ p f f', IsThetaFunO ψ S T f → IsThetaFunO ψ S T f' →
        ‖ipO μ 𝓕 (om p f) f'‖ ≤ Real.sqrt (nrm2 μ 𝓕 f) * Real.sqrt (nrm2 μ 𝓕 f')
def CoefCont (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    FirstCountableTopology (GA D S) → FirstCountableTopology (GA D T) →
    ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL T S) 𝓕 μ →
      ∀ f f', IsThetaFunO ψ S T f → IsThetaFunO ψ S T f' → Continuous fun p => ipO μ 𝓕 (om p f) f'
def IsRealFrame {S T : HSp D} {k : ℕ} (L : (Fin k → ℝ) →+ WO S T) : Prop :=
  Continuous L ∧ (∀ t, (L t).map (finPart D) = 0) ∧ ∀ w : WO S T, w.map (finPart D) = 0 → ∃ t, L t = w
def dH (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} {k n : ℕ} (L : (Fin k → ℝ) →+ WO S T) (l : Fin n → Fin k)
    (f : WO S T → ℂ) (w : WO S T) : ℂ :=
  iteratedFDeriv ℝ n (fun t : Fin k → ℝ => heisO ψ S T (L t) f w) 0 (fun i => Pi.single (l i) 1)
def sobO (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} {k : ℕ} (L : (Fin k → ℝ) →+ WO S T) (N : ℕ)
    (μ : Measure (WO S T)) (𝓕 : Set (WO S T)) (f : WO S T → ℂ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ l : Fin n → Fin k, Real.sqrt (∫ w in 𝓕, ‖dH ψ L l f w‖ ^ 2 ∂μ)
def ThetaSob (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D), IsStdChar D ψ (-1) →
    ∃ (k : ℕ) (L : (Fin k → ℝ) →+ WO S T) (N : ℕ), IsRealFrame L ∧
      ∀ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) →
        ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL T S) 𝓕 μ →
          ∃ C : ℝ, ∀ f, IsThetaFunO ψ S T f → (∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u f = f) →
            ∀ w, ‖f w‖ ≤ C * sobO ψ L N μ 𝓕 f
def IsHgtInf (θ : InfFam D) (V : HSp D) (hgt : GA D V → ℝ) : Prop :=
  ∀ a ∈ GinfC V, 1 ≤ hgt a ∧ ∀ τ i j, ‖θ τ (infPart D (mt V a i j))‖ ≤ hgt a ∧ ‖θ τ (infPart D (mt V a⁻¹ i j))‖ ≤ hgt a
def ThetaGrowth (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ θ : InfFam D, IsInfFam θ → ∀ (hS : GA D S → ℝ) (hT : GA D T → ℝ), IsHgtInf θ S hS → IsHgtInf θ T hT →
      ∀ f, IsThetaFunO ψ S T f → ∀ K : Set (GA D S × GA D T), IsCompact K →
        ∃ (N : ℕ) (C : ℝ), ∀ k ∈ K, ∀ a ∈ GinfC S, ∀ b ∈ GinfC T,
          ‖thetaKO om (a * k.1) (b * k.2) f‖ ≤ C * (hS a * hT b) ^ N
def ThetaGrowthRat (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ θ : InfFam D, IsInfFam θ → ∀ hS : GA D S → ℝ, IsHgtInf θ S hS →
      ∀ f, IsThetaFunO ψ S T f → ∀ (K : Set (GA D S)) (K' : Set (GA D T)), IsCompact K → IsCompact K' →
        ∃ (N : ℕ) (C : ℝ), ∀ k ∈ K, ∀ a ∈ GinfC S, ∀ γ ∈ GQ T, ∀ c ∈ K',
          ‖thetaKO om (a * k) (γ * c) f‖ ≤ C * hS a ^ N
end Formalism.IndefR.Eqv
end


