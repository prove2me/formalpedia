-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.all_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:08.428895+00:00
-- url     : https://prove2.me/submissions/df59f7c2-c8e1-4f9e-a2db-23b5d5112a96

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_6b.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugSurjPf
import Theorems.hex_ec.hex_52.Thm_LateralTheory_CohomologicalPurity_TubeCut_imSv_add
import Theorems.hex_02.hex_30.Thm_LateralTheory_CohomologicalPurity_TubeCut_imSv_smul
import Theorems.hex_16.hex_26.Thm_LateralTheory_CohomologicalPurity_TubeCut_imSv_zero
import Theorems.hex_b7.hex_55.Thm_LateralTheory_CohomologicalPurity_TubeCut_gen_mem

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution {J : Type} [Preorder J] (D : J ⥤ Scheme.{0}) (X : Scheme.{0}) (c : ∀ j, D.obj j ⟶ X)
    (hc : Coc (D ⋙ yoneda) fun j => yoneda.map (c j)) (R : Type) [CommRing R]
    (hcov : ∀ x : X, ∃ j, x ∈ Set.range (c j)) [∀ j, IsOpenImmersion (c j)] {T : Scheme.{0}}
    (x : (((chainsP R).obj (disc.obj (yoneda.obj X))).X 0).obj (op T)) :
    imSv ((chainsP R).map (aug _ hc)) 0 x ∈ Scheme.etaleTopology T := by
  let M := (((chainsP R).obj (disc.obj (yoneda.obj X))).X 0).obj (op T)
  let b : Module.Basis (ULift.{1} (T ⟶ X)) (ULift.{1} R) M := Finsupp.basisSingleOne
  have hx : x ∈ Submodule.span (ULift.{1} R) (Set.range b) := b.mem_span x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨g⟩, rfl⟩ := hy
    exact gen_mem D X c hc R hcov g
  | zero => rw [imSv_zero]; exact GrothendieckTopology.top_mem _ _
  | add y z _ _ hy hz =>
    exact GrothendieckTopology.superset_covering _ (imSv_add _ _ y z)
      (GrothendieckTopology.intersection_covering _ hy hz)
  | smul r y _ hy => exact GrothendieckTopology.superset_covering _ (imSv_smul _ _ y r) hy
end LateralTheory.CohomologicalPurity.TubeCut
