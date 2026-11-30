-- Prove2me | Definitions.hex_ae.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CycleSplitCurveRestrSt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CycleSplitCurveRestrSt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:13.859855+00:00
-- url     : https://prove2.me/theorems/ae53f6e8-9250-5691-9b99-8399a2f34564
-- title:
--   Cycle Split Curve Restr St
-- statement:
--   Definitions and structural lemmas for Cycle Split Curve Restr St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CycleSplitCurveRestrSt.lean

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
def CycleSplit.Curve.Restr.Statement : Prop :=
  ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] (Ω : Type w) [Field Ω] [Algebra S Ω] (N : ℕ)
    (x : Fin (N + 1) → Ω) (pp : Ideal (Poly S N)), pp.IsPrime →
    (∀ p ∈ pp, ∀ d : ℕ, homogeneousComponent d p ∈ pp) → primeOf (S := S) x ≤ pp →
    ∀ (j : Fin (N + 1)) (hj : x j ≠ 0), (X j : Poly S N) ∉ pp →
    ∀ (K' : Type w) [Field K'] [Algebra S K'] (ψ : chartRing S x (singleChart hj) →ₐ[S] K'),
      RingHom.ker ψ = chartPrime pp hj →
      ∀ (hxy : ∀ i, ψ (ratio hj i) ≠ 0 → x i ≠ 0) (Q : LineBundle S x)
        (Q' : LineBundle S (fun i => ψ (ratio hj i))) (r : Ω → K'),
        RestrictData Q.toSubSystem hxy Q'.toSubSystem r →
        ∀ᶠ c : ℕ in atTop,
          restrLen pp (Q.toSubSystem.twist (twistSys S x (c : ℤ))) =
            restrLen pp (Q'.toSubSystem.twist (twistSys S (fun i => ψ (ratio hj i)) (c : ℤ)))
end
end GroundTheory.Heights₂.Heights.Kleiman


