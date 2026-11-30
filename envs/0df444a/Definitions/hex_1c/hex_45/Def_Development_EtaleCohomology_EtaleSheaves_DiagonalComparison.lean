-- Prove2me | Definitions.hex_1c.hex_45.Def_Development_EtaleCohomology_EtaleSheaves_DiagonalComparison
-- name    : Development_EtaleCohomology_EtaleSheaves_DiagonalComparison
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:55.228377+00:00
-- url     : https://prove2.me/theorems/1c45326c-74c9-53fd-9add-66df5ff2e700
-- title:
--   Diagonal Comparison
-- statement:
--   Definitions and structural lemmas for Diagonal Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagonalComparison.lean

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
namespace LateralTheory.E.DiagonalComparison
def diag {Y X : Scheme.{0}} (f : Y ⟶ X) : sch.obj Y ⟶ cech f where
  app n := WidePullback.lift (yoneda.map f) (fun _ => 𝟙 _) (fun _ => Category.id_comp _)
  naturality := by
    intro a b g
    apply WidePullback.hom_ext
    · intro j
      dsimp [sch, cech]
      simp only [Category.id_comp, Category.assoc]
      erw [WidePullback.lift_π, WidePullback.lift_π, WidePullback.lift_π]
    · dsimp [sch, cech]
      simp only [Category.id_comp, Category.assoc]
      erw [WidePullback.lift_base, WidePullback.lift_base, WidePullback.lift_base]
theorem lift_iso {C : Type*} [Category C] {B A : C} (h : A ⟶ B)
    [HasWidePullback B (fun _ : Fin 1 => A) (fun _ => h)] :
    IsIso (WidePullback.lift h (fun _ : Fin 1 => 𝟙 A) (fun _ => Category.id_comp _) :
      A ⟶ widePullback B (fun _ : Fin 1 => A) (fun _ => h)) := by
  refine ⟨⟨WidePullback.π _ 0, ?_, ?_⟩⟩
  · rw [WidePullback.lift_π]
  apply WidePullback.hom_ext
  · intro j
    obtain rfl := Fin.fin_one_eq_zero j
    rw [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, WidePullback.lift_base, Category.id_comp, WidePullback.π_arrow]
instance isIso_cech_nerve_diagonal_app_degree_zero {Y X : Scheme.{0}} (f : Y ⟶ X) : IsIso ((diag f).app (op (SimplexCategory.mk 0))) :=
  lift_iso (C := PSh) (yoneda.map f)
instance isIso_etale_chains_map_cech_diagonal_degree_zero {R : Type} [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) :
    IsIso (((chains R).map (diag f)).f 0) := by
  change IsIso ((HomologicalComplex.extendMap ((chainsN R).map (diag f)) ComplexShape.embeddingDownNat).f 0)
  rw [HomologicalComplex.extendMap_f _ _ (i := 0) (by simp)]
  have : IsIso (((chainsN R).map (diag f)).f 0) := by
    change IsIso ((free R).map ((diag f).app (op (SimplexCategory.mk 0))))
    infer_instance
  infer_instance
end LateralTheory.E.DiagonalComparison


