-- Prove2me | solution 1 for LateralTheory.E.DiscLvlPf.DiscLvl_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:57:03.405135+00:00
-- url     : https://prove2.me/submissions/bba11037-883c-43d7-972e-765fce41aaf7

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_d7.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_DiscLvlPf
import Theorems.hex_0d.hex_3a.Thm_LateralTheory_E_DiscLvlPf_sec_pr
import Theorems.hex_9e.hex_9c.Thm_LateralTheory_E_DiscLvlPf_pr_comm
import Theorems.hex_d3.hex_f1.Thm_LateralTheory_E_DiscLvlPf_sec_comm
import Theorems.hex_4a.hex_a0.Thm_LateralTheory_E_DiscLvlPf_cone_map_congr
import Theorems.hex_cd.hex_39.Thm_P2M_LateralTheory_E_DiscLvlPf_pull_comp__1ec887d58bce
import Theorems.hex_51.hex_29.Thm_P2M_LateralTheory_E_DiscLvlPf_pull_id__fb3f23e15f92

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.DiscLvlPf
namespace LateralTheory.E.DiscLvlPf
theorem _root_.solution : LateralTheory.E.CechFiltPf.DiscLvl := by
  intro R _ F P Q h m hs
  let φ₁ := (chains R).map (disc.map h)
  let φ₂ := (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map ((free R).map h)
  let Pm := mappingCone.map φ₁ φ₂ (pr R P) (pr R Q) (pr_comm R h)
  let Sm := mappingCone.map φ₂ φ₁ (sec R P) (sec R Q) (sec_comm R h)
  have hSP : Sm ≫ Pm = 𝟙 _ := by
    rw [← mappingCone.map_comp]
    rw [cone_map_congr R φ₂ φ₂ _ (by rw [Category.id_comp, Category.comp_id]) (sec_pr R P) (sec_pr R Q)]
    exact mappingCone.map_id φ₂
  have : Subsingleton (HK R (mappingCone φ₁) F m) := hs
  refine Function.Injective.subsingleton (f := HK.pull R Pm F m) ?_
  intro x y hxy
  have := congrArg (HK.pull R Sm F m) hxy
  rwa [← pull_comp', ← pull_comp', hSP, pull_id', pull_id'] at this
end LateralTheory.E.DiscLvlPf
