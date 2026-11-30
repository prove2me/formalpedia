-- Prove2me | Definitions.hex_78.hex_2e.Def_Formalism_PeriodIntegrals_HCMult
-- name    : Formalism_PeriodIntegrals_HCMult
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T06:12:09.63361+00:00
-- url     : https://prove2.me/theorems/782ec425-79d2-4fbc-bcb4-8ecdda112ca8
-- title:
--   HCMult
-- statement:
--   Definitions and structural lemmas for HCMult, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/HCMult.lean

import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI
open PI.UpqRep
def HCMult : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) σ → IsIrredOn (UJset ε) σ →
    ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → IsKStableOn ε σ S →
      FiniteDimensional ℂ (eqImg (fun k : KG ε => σ (toMK k)) S)
end PI


