-- Prove2me | Definitions.hex_f7.hex_e5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiagPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafDiagPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:43:29.044977+00:00
-- url     : https://prove2.me/theorems/f7e58f07-b5c9-5065-8a44-6fbd22581c94
-- title:
--   Leaf Diag Pf
-- statement:
--   Definitions and structural lemmas for Leaf Diag Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiagPf.lean

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
namespace LateralTheory.CohomologicalPurity.Hz.DiagPf
variable {A : Type} [CommRing A] (I : Ideal A)
structure Obj where
  n : ℕ
  K : Ideal (MvPolynomial (Fin n) A)
  good : Good (algebraMap A (MvPolynomial (Fin n) A ⧸ K)) I
variable {I}
abbrev Obj.Q (X : Obj I) : Type := MvPolynomial (Fin X.n) A ⧸ X.K
abbrev Obj.s (X : Obj I) : A →+* X.Q := algebraMap A X.Q
instance : SmallCategory (Obj I) where
  Hom X Y := {f : X.Q →+* Y.Q // f.comp X.s = Y.s}
  id X := ⟨RingHom.id _, RingHom.id_comp _⟩
  comp f g := ⟨g.1.comp f.1, by rw [RingHom.comp_assoc, f.2, g.2]⟩
  id_comp f := Subtype.ext (RingHom.comp_id _)
  comp_id f := Subtype.ext (RingHom.id_comp _)
  assoc f g h := Subtype.ext (RingHom.comp_assoc _ _ _).symm
def DF : Obj I ⥤ CommRingCat.{0} where
  obj X := CommRingCat.of X.Q
  map f := CommRingCat.ofHom f.1
  map_id _ := rfl
  map_comp _ _ := rfl
end LateralTheory.CohomologicalPurity.Hz.DiagPf
namespace LateralTheory.CohomologicalPurity.Hz
end LateralTheory.CohomologicalPurity.Hz


