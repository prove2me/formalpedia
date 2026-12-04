-- Prove2me | Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:46:42.352426+00:00
-- url     : https://prove2.me/theorems/99a84cb9-bb98-5e39-aea3-230f3b7f26b8
-- title:
--   Int Weak
-- statement:
--   Definitions and structural lemmas for Int Weak, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_9a.hex_a6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField
def WAPlaces : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E], PI.UG.IsCMUnram E →
    ∀ (p : ℕ), p.Prime → ∀ (n : ℕ) (L : Submodule (𝓞 E) (PI.UG.Sp E n)),
      (∀ P : Ideal (𝓞 E), P.IsMaximal → (p : 𝓞 E) ∈ P →
        ∃ g ∈ PI.UG.isom (PI.UG.hStd E n),
          PI.UG.gmap g (PI.UG.loc (K := E) P (PI.UG.stdLat E n)) = PI.UG.loc (K := E) P L) →
      ∃ γ ∈ PI.UG.isom (PI.UG.hStd E n), ∀ P : Ideal (𝓞 E), P.IsMaximal → (p : 𝓞 E) ∈ P →
        PI.UG.gmap γ (PI.UG.loc (K := E) P (PI.UG.stdLat E n)) = PI.UG.loc (K := E) P L
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Gen
end Formalism.L2.KerInert


