-- Prove2me | Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:08:27.816278+00:00
-- url     : https://prove2.me/theorems/5706738a-d8cf-5df8-bc86-46daaeff7e0d
-- title:
--   Square Norm Integral Nonneg
-- statement:
--   Definitions and structural lemmas for Square Norm Integral Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/SquareNormIntegralNonneg.lean

import Definitions.hex_18.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
import Definitions.hex_be.hex_16.Def_Formalism_PeriodIntegrals_HookBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
namespace Formalism.IndefR.Fock.Delta
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def factProd {D : D7} (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) : ℝ :=
  ∏ τ, ((∏ i ∈ Finset.range (p τ), ((ap τ i).factorial : ℝ)) * ∏ i ∈ Finset.range (q τ), ((am τ i).factorial : ℝ))
def FockDeltaLow (D : D7) : Prop :=
  ∀ (m n : ℕ) (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ),
    (∀ τ, p τ + q τ ≤ m) → (∀ τ, p τ ≤ n ∧ q τ ≤ n) → (∀ τ, Antitone (ap τ) ∧ Antitone (am τ)) →
    (∀ τ i, p τ ≤ i → ap τ i = 0) → (∀ τ i, q τ ≤ i → am τ i = 0) →
      factProd p q ap am ≤ (Formalism.REAL.fockF (delta (D := D) (m := m) (n := n) p q ap am) (delta p q ap am)).re
def NormDeltaLow (D : D7) : Prop :=
  LineAtExists D →
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) sS sT BS BT (pS pT : D.what₂.Tau → ℕ),
    PairSetup ψ θ S T sS sT BS BT pS pT →
    ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 →
      ∀ f : WO S T → ℂ, IsThetaFunO ψ S T f → (∀ τ, IsFockVacAt (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) f) →
        ∀ (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ),
          (∀ τ, p τ + q τ ≤ T.rank) → (∀ τ, p τ ≤ S.rank ∧ q τ ≤ S.rank) → (∀ τ, Antitone (ap τ) ∧ Antitone (am τ)) →
          (∀ τ i, p τ ≤ i → ap τ i = 0) → (∀ τ i, q τ ≤ i → am τ i = 0) →
            factProd p q ap am * nrm2 μ 𝓕 f ≤
              nrm2 μ 𝓕 (fockVec (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT (delta p q ap am) f)
end Formalism.IndefR.Fock.Delta
end


