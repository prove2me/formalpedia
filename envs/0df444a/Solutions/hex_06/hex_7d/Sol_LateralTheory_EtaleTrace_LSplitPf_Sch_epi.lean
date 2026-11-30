-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LSplitPf.Sch.epi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:43:34.494215+00:00
-- url     : https://prove2.me/submissions/b63b5b47-28b6-48c5-92d1-9a6f631e715f

import Definitions.hex_a1.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LTwoEpiPf
import Definitions.hex_44.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LDblPf
import Definitions.hex_6c.hex_db.Def_Development_EtaleCohomology_EtaleTrace_LocalSplitting_Cover2
import Theorems.hex_ad.hex_81.Thm_LateralTheory_EtaleTrace_LSplitPf_Sch_psi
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LSplitPf LateralTheory.EtaleTrace.LSplitPf.Sch
namespace LateralTheory.EtaleTrace.LSplitPf.Sch
theorem _root_.solution (R : Type) [CommRing R] {X : Scheme.{0}} (O1 O2 : X.Opens) (hcov : O1 ⊔ O2 = ⊤) (n) :
    Epi (biprod.desc ((free R).map ((sch.map O1.ι).app n)) ((free R).map ((sch.map O2.ι).app n))) := by
  change Epi (biprod.desc ((free R).map (yoneda.map O1.ι)) ((free R).map (yoneda.map O2.ι)))
  apply Preadditive.epi_of_cancel_zero
  intro G φ hφ
  have h1 : (free R).map (yoneda.map O1.ι) ≫ φ = 0 := by simpa using biprod.inl ≫= hφ
  have h2 : (free R).map (yoneda.map O2.ι) ≫ φ = 0 := by simpa using biprod.inr ≫= hφ
  let J := Scheme.etaleTopology.{0}
  let φ' : sheafify J ((freeP R).obj (yoneda.obj X)) ⟶ G.obj := φ.hom
  have hv : ∀ {Y : Scheme.{0}} (f : Y ⟶ X), (free R).map (yoneda.map f) ≫ φ = 0 →
      (freeP R).map (yoneda.map f) ≫ (toSheafify J _ ≫ φ') = 0 := by
    intro Y f hf
    have this : sheafifyMap J ((freeP R).map (yoneda.map f)) ≫ φ' = 0 := by
      have := congrArg (fun ψ => ψ.hom) hf
      exact this
    rw [← Category.assoc, toSheafify_naturality, Category.assoc, this, comp_zero]
  have hψ := psi R O1 O2 hcov G _ (hv O1.ι h1) (hv O2.ι h2)
  apply Sheaf.hom_ext
  exact sheafify_hom_ext (J := J) φ' 0 G.property (by rw [hψ]; simp)
end LateralTheory.EtaleTrace.LSplitPf.Sch
