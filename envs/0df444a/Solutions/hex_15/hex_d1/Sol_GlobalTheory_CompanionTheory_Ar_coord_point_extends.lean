-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.coord_point_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:29:32.990299+00:00
-- url     : https://prove2.me/submissions/c955b475-dad1-4219-97a5-57cf5577bd2d

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Theorems.hex_07.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_exists_goodChart
import Theorems.hex_30.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_exists_of_goodChart
import Theorems.hex_8a.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_inChart_of_goodChart
import Theorems.hex_71.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_eq_of_mem_affine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open CoordExtend
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (κ : Type) [Finite κ] (x : κ → Ω), CoordTie ℤ ξ x →
    ∀ (C : Type) [Field C] (V : ValuationSubring C) (zC : Spec (CommRingCat.of C) ⟶ X),
    genPt ξ ⤳ centre zC →
    ∃! z : Spec (CommRingCat.of V) ⟶ X, genPt ξ ⤳ centre z ∧
      Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z = zC := by
  intro X Ω _ ξ κ _ x hT C _ V zC h
  obtain ⟨c, hg⟩ := exists_goodChart hT V zC h
  obtain ⟨z, hz, hzC, hch⟩ := exists_of_goodChart hT V zC h hg
  refine ⟨z, ⟨hz, hzC⟩, ?_⟩
  rintro y ⟨hy, hyC⟩
  obtain ⟨U, hU, hmem⟩ := hT.affine c hg.1
  have hych : InChart ξ x c ⟨centre y, hy⟩ := by
    subst hyC
    exact inChart_of_goodChart hT V y hy h hg
  exact eq_of_mem_affine V y z hU ((hmem _).2 ⟨hy, hych⟩) ((hmem _).2 ⟨hz, hch⟩) (hyC.trans hzC.symm)
end GlobalTheory.CompanionTheory.Ar
