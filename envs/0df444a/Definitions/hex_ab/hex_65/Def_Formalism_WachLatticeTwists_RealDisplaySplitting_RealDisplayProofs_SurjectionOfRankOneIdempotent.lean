-- Prove2me | Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
-- name    : Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T18:24:59.898962+00:00
-- url     : https://prove2.me/theorems/ab65507d-dddf-5725-a9b2-597817b725d7
-- title:
--   Surjection Of Rank One Idempotent
-- statement:
--   Definitions and structural lemmas for Surjection Of Rank One Idempotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/SurjectionOfRankOneIdempotent.lean

import Definitions.hex_15.hex_fc.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_SurjectionRankOneIdempotent
import Definitions.hex_50.hex_81.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Normal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.ringDataObjects
section Inst
variable {R : Type} [Ring R] (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M]
  (n : Type) [Fintype n] [DecidableEq n] (ρ : R →+* Matrix n n O)
instance : SMulCommClass R O (LatM O M n ρ) :=
  ⟨fun a c m => LinearMap.map_smul (matEnd O M n (ρ a)) c m⟩
instance [IsDomain O] [IsDiscreteValuationRing O] :
    IsScalarTower O (FractionRing O) (LatM O (FractionRing O) n ρ) :=
  inferInstanceAs (IsScalarTower O (FractionRing O) (n → FractionRing O))
instance [IsDomain O] [IsDiscreteValuationRing O] :
    SMulCommClass R (FractionRing O) (LatM O (FractionRing O) n ρ) :=
  ⟨fun a x u => funext fun i => by
    show ∑ j, ρ a i j • (x * (u j : FractionRing O)) = x * ∑ j, ρ a i j • (u j : FractionRing O)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm⟩
end Inst
end Formalism.RepresentationBoundsCohomology.SF


