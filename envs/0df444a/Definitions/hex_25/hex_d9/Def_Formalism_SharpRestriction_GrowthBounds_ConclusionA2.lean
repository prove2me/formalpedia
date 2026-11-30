-- Prove2me | Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
-- name    : Formalism_SharpRestriction_GrowthBounds_ConclusionA2
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:17:22.49783+00:00
-- url     : https://prove2.me/theorems/25d99ec2-95c3-58a9-a882-86d7cd953c63
-- title:
--   Conclusion A2
-- statement:
--   Definitions and structural lemmas for Conclusion A2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ConclusionA2.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.CovariantDegrees
open Formalism.MainNotions.G
def HyperplaneRank (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (N n : ℕ) [NeZero n] (LL : Letters (Fin N))
    (B : Fin N → ℕ),
    LinearIndependent O (fun x : {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} =>
      Psi O x.1.1.mu x.1.2) ∧
    Submodule.span O {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi O P.mu I} =
      Pol O n B
end Formalism.MainNotions.CovariantDegrees


