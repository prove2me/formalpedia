-- Prove2me | solution 1 for P2M_LateralTheory_E_EmptyVan__free_isZero_156439a4fc84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:36:20.480136+00:00
-- url     : https://prove2.me/submissions/d18dfdd6-c0e6-4f38-a977-700fee05f266

import Definitions.hex_8b.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_CoverPf
import Definitions.hex_4a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_EmptyVan2
import Theorems.hex_35.hex_7f.Thm_P2M_LateralTheory_E_EmptyVan__sec_subsingleton_856cdef7c4bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.EmptyVan₂
namespace LateralTheory.E.EmptyVan₂
theorem _root_.solution {R : Type} [CommRing R] (X : Scheme.{0}) [IsEmpty X] :
    IsZero ((free R).obj (yoneda.obj X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((sheafificationAdjunction Scheme.etaleTopology _).homEquiv _ _).injective
  ext U x
  rcases isEmpty_or_nonempty U.unop with hU | hU
  · have := sec_subsingleton (R := R) ((free R).obj (yoneda.obj X)) U.unop
    exact @Subsingleton.elim _ this _ _
  · have : IsEmpty ((yoneda.obj X).obj U) := ⟨fun (f : U.unop ⟶ X) => IsEmpty.false (f.base (Classical.arbitrary U.unop))⟩
    have hx : x = 0 := Subsingleton.elim (α := ULift.{1} ((yoneda.obj X).obj U) →₀ ULift.{1} R) x 0
    rw [hx, map_zero, map_zero]
end LateralTheory.E.EmptyVan₂
