-- Prove2me | Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ThetaRationalInvarianceHolds
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ThetaRationalInvarianceHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T04:38:19.665139+00:00
-- url     : https://prove2.me/theorems/7a43c1ec-d8b0-5d17-b730-47d0a2a3a198
-- title:
--   Theta Rational Invariance Holds
-- statement:
--   Definitions and structural lemmas for Theta Rational Invariance Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/ThetaRationalInvarianceHolds.lean

import Mathlib
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertPrimeOrderParitySignRadicalIntegralForm
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped BigOperators
namespace GlobalTheory.Published
def ThetaRationalInvariance : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ N N' : ℕ, Even (N * N') →
    ∀ e0 ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N'), ∀ W : WeilO D cc δ N N' e0,
      ∃ a a' : D.what₂.Tau → ℤ,
        (∀ τ, 2 * a τ = W.ep' * W.chV'.n τ - (N' : ℤ)) ∧ (∀ τ, 2 * a' τ = W.ep * W.chV.n τ + (N : ℤ)) ∧
        ∀ (γA : GA D N) (γA' : GA D N') (γ : Matrix (Fin N) (Fin N) D.host.E)
          (γ' : Matrix (Fin N') (Fin N') D.host.E),
          IsRat D (γA : GL (Fin N) (AE D)) γ → IsRat D (γA' : GL (Fin N') (AE D)) γ' →
          ∀ F ∈ TT D (tor0 D cc δ) N N',
            W.Om γA γA' F = fun z => (∏ τ, embT D τ γ.det ^ (-(a τ)) * embT D τ γ'.det ^ (-(a' τ))) *
              pull D (tor0 D cc δ) γ γ' F z
end GlobalTheory.Published


