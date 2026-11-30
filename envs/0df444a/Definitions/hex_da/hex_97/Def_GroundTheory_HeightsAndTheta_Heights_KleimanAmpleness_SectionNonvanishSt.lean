-- Prove2me | Definitions.hex_da.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionNonvanishSt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionNonvanishSt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-25T06:30:04.533079+00:00
-- url     : https://prove2.me/theorems/da976ce2-a179-5f3c-92a3-59f82d722be2
-- title:
--   Section Nonvanish St
-- statement:
--   Definitions and structural lemmas for Section Nonvanish St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SectionNonvanishSt.lean

import Mathlib
import Definitions.hex_ec.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperCutObj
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
open MvPolynomial
noncomputable section
universe u v w
def SectionNonvanish.Statement : Prop :=
  ∀ (k : Type u) [Field k] (Ω : Type w) [Field Ω] [Algebra k Ω] (N : ℕ) (x : Fin (N + 1) → Ω)
    (pp : Ideal (Poly k N)), pp.IsPrime → (∀ f ∈ pp, ∀ d : ℕ, homogeneousComponent d f ∈ pp) →
    primeOf (S := k) x ≤ pp → (∃ i, (X i : Poly k N) ∉ pp) →
    ∀ D : LineBundle k x, D.toSubSystem.Generated →
    ∃ s ∈ D.toSubSystem.secs, ∃ I, s ∉ (D.toSubSystem.twist (idealSys x pp)).sub I
end
end GroundTheory.Heights₂.Heights.Kleiman


