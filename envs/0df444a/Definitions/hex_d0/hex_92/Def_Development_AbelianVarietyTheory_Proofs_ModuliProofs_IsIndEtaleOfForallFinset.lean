-- Prove2me | Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:23.617276+00:00
-- url     : https://prove2.me/theorems/d092c7a1-3111-5615-a4b9-de0783e5429c
-- title:
--   Is Ind Etale Of Forall Finset
-- statement:
--   Definitions and structural lemmas for Is Ind Etale Of Forall Finset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsIndEtaleOfForallFinset.lean

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
namespace GlobalTheory.IndEtaleUnion
variable (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
abbrev EtaleSub : Type := {T : Subalgebra A S // Algebra.Etale A T}
def diagram : EtaleSub A S ⥤ CommRingCat.{0} where
  obj T := CommRingCat.of T.1
  map {T U} h := CommRingCat.ofHom (Subalgebra.inclusion (show T.1 ≤ U.1 from leOfHom h)).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl
def fromBase : (Functor.const (EtaleSub A S)).obj (CommRingCat.of A) ⟶ diagram A S where
  app T := CommRingCat.ofHom (algebraMap A T.1)
  naturality _ _ _ := rfl
def toTop : diagram A S ⟶ (Functor.const (EtaleSub A S)).obj (CommRingCat.of S) where
  app T := CommRingCat.ofHom T.1.val.toRingHom
  naturality _ _ _ := rfl
variable {A S}
end GlobalTheory.IndEtaleUnion


