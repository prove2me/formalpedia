-- Prove2me | Definitions.hex_91.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwistSplit
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwistSplit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:53:17.428801+00:00
-- url     : https://prove2.me/theorems/9118570d-5c82-4155-957f-bfba315116b9
-- title:
--   PTwist Split
-- statement:
--   Definitions and structural lemmas for PTwist Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwistSplit.lean

import Mathlib
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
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
universe u w
section Retract
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ} (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
  {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)
end Retract
end
end GroundTheory.Heights₂.Heights.Kleiman


