-- Prove2me | Definitions.hex_25.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:08:45.635778+00:00
-- url     : https://prove2.me/theorems/25637104-7924-590c-80fd-6a430406d9cc
-- title:
--   Cloud Iso Def
-- statement:
--   Definitions and structural lemmas for Cloud Iso Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CloudIsoDef.lean

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
def CloudIsoP : Prop :=
  ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (w : O), Irreducible w → ∀ (n' m : ℕ) (mu ze : Fin n' → Fin (m + 1) → ℤ), (∀ s, Antitone (mu s)) →
    (∀ s, Antitone (ze s)) → ∀ M : Fin n' → Submodule O (Fin (m + 1) → K), (∀ s, IsLattice O (M s)) →
    ∀ z : Fin n' → MvPolynomial (Fin (m + 1) × Fin (m + 1)) K, (∀ s, z s ∈ H0 O m (ze s) (M s)) →
    (∀ s, ¬ ∃ z' ∈ H0 O m (ze s) (M s), z s = w • z') →
    ∀ F ∈ tensorLat K K (fun s => dualWeyl K (m + 1) (m + 1) (nuOf (mu s))),
      (∏ s, blockEmb K s (z s)) * F ∈ tensorLat O K (fun s => H0 O m (mu s + ze s) (M s)) →
      F ∈ tensorLat O K (fun s => H0 O m (mu s) (M s))
end Formalism.MainNotions.flipOneThree.Pf
end


