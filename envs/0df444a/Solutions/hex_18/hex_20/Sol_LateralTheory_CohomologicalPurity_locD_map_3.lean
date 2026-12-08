-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.locD_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:10:04.140205+00:00
-- url     : https://prove2.me/submissions/2fa37db7-a7d3-4f24-bb9f-de02b4ea06e1

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
variable {A B : Type} [CommRing A] [CommRing B] (f : A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (φ : A →+* B) (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
  (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)
omit [CommRing B]
theorem solution {j k : J} (g : j ⟶ k) (c : Localization.Away ((s.app j).hom f)) :
    (locD f D s).map g c = awMap (D.map g).hom _ _ (ocb_s_nat f D s g) c := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold locD; try unfold map; try unfold awMap; first | rfl | ring | abel | norm_num | simp_all | grind)
