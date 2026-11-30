-- Prove2me | Definitions.hex_8f.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_CohScalarsVanish
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_CohScalarsVanish
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:07:30.472086+00:00
-- url     : https://prove2.me/theorems/8f52f41f-1440-5728-bf76-7566c18c6a5d
-- title:
--   Coh Scalars Vanish
-- statement:
--   Definitions and structural lemmas for Coh Scalars Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CohomologyScalarsVanish/CohScalarsVanish.lean

import Definitions.hex_5d.hex_01.Def_ReciprocityTheory_GaloisValuations_SeparatedDvrSecondCohomologyMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.CohomologyScalarsVanish
open ReciprocityTheory.Gal
def CohScalarsVanish : Prop :=
  ∀ (n : ℕ) (k : Type) [CommRing k] (G : Type) [Group G] [TopologicalSpace G]
    (M : Type) [AddCommGroup M] [Module k M] [Module (ZMod n) M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul k M] [ContinuousConstSMul (ZMod n) M]
    (rho : Representation k G M) (rho' : Representation (ZMod n) G M), (∀ g m, rho' g m = rho g m) →
    (H0 rho' = ⊥ ∧ Subsingleton (H1 rho') ∧ Subsingleton (H2 rho')) →
      H0 rho = ⊥ ∧ Subsingleton (H1 rho) ∧ Subsingleton (H2 rho)
end Formalism.MainNotions.N.CohomologyScalarsVanish


