-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:15:06.724224+00:00
-- url     : https://prove2.me/submissions/b7244c8c-893c-4e76-b8d9-53594113e6fa

import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] (O : Type) [CommRing O] {X : Type} [AddCommGroup X]
    [Module O X] {Y : Type} [AddCommGroup Y] [Module ℤ_[ℓ] Y] (b : Y →+ X) (c : ℕ) (y : Y) :
    b (((ℓ : ℤ_[ℓ]) ^ c) • y) = ((ℓ : O) ^ c) • b y := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
end Formalism.RepresentationBoundsCohomology.JT
