-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.thetaNu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:47:03.344407+00:00
-- url     : https://prove2.me/submissions/5b331f0b-9baf-475a-9606-ffc91e6ef660

import Definitions.hex_7b.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NuChainPf
import Definitions.hex_f8.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpansionNonnegRegular
import Definitions.hex_7b.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ThetaNuPf
import Theorems.hex_9b.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_cast_cancel
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_5d.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_secK_rel
import Theorems.hex_80.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expansion_nonneg_regular
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d1.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_secScal_cast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution : ThetaNuSt := by
  intro E _ _ _ H V _ _ _ _ _ t P _ ϖ hϖ Q hQ vK hvK tK m w _ θ θK htie
  haveI := t.semi.smooth
  haveI := t.semi.separated
  haveI := t.semi.quasiCompact
  let σ' : LB.Sec (LB.LinComb P.U.LG.L (K := Fin 1) (fun _ => 𝟙 t.G.left) (fun _ => ((1 : ℕ) : ℤ))) :=
    P.bundle.symm ▸ θ
  let s : P.U.SecK 1 := TG.secK P.U.toUnifPre σ'
  have hs := TG.secK_rel P.U.toUnifPre σ'
  obtain ⟨Ex, hEx, -⟩ := (P.U.expand 1 le_rfl).1 s
  have hnu := expansion_nonneg_regular V ϖ hϖ P.D Q hQ vK hvK P.A t.G P.U 1 rfl σ' s hs Ex hEx
  refine ⟨s, Ex, fun Z r zp hzp z J J' hJ hJ' => ?_, hEx, hnu⟩
  have hsc := secScal_cast (pullback.fst t.G.hom (Out.jK V)) 1 P.bundle s σ' hs
  have e1 := ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation.secScal_sval hsc (r ≫ iotaK m) z hJ
  rw [Category.assoc, iotaK, pullback.lift_fst, cast_cancel 1 P.bundle θ] at e1
  exact e1.symm.trans (htie Z r zp hzp z J J' hJ hJ')
end ReciprocityTheory.ChartRestriction.G.PullbackSections
