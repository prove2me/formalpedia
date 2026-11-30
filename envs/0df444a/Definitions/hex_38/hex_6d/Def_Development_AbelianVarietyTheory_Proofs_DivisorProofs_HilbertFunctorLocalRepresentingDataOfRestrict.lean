-- Prove2me | Definitions.hex_38.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertFunctorLocalRepresentingDataOfRestrict
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertFunctorLocalRepresentingDataOfRestrict
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:07:16.401357+00:00
-- url     : https://prove2.me/theorems/386d0cc6-faf9-5cb8-9e9c-7a05bf7d36f2
-- title:
--   Hilbert Functor Local Representing Data Of Restrict
-- statement:
--   Definitions and structural lemmas for Hilbert Functor Local Representing Data Of Restrict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertFunctorLocalRepresentingDataOfRestrict.lean

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HilbGlue
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch
variable {S Z : Scheme.{0}} (z : Z ⟶ S) (W : S.Opens)
lemma isPullback_restrict {Y : Scheme.{0}} (b : Y ⟶ W.toScheme) :
    IsPullback (pullback.fst (z ∣_ W) b ≫ (z ⁻¹ᵁ W).ι) (pullback.snd (z ∣_ W) b) z (b ≫ W.ι) :=
  IsPullback.paste_horiz (IsPullback.of_hasPullback (z ∣_ W) b) (isPullback_morphismRestrict z W).flip
def restrictIso {Y : Scheme.{0}} (b : Y ⟶ W.toScheme) : pullback (z ∣_ W) b ≅ pullback z (b ≫ W.ι) :=
  (isPullback_restrict z W b).isoPullback
end GlobalTheory.HilbGlue


