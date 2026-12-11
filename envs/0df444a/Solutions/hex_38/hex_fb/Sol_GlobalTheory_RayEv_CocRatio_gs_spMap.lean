-- Prove2me | solution 1 for GlobalTheory.RayEv.CocRatio.gs_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T21:01:25.254999+00:00
-- url     : https://prove2.me/submissions/f73dc9d6-5e23-45c6-aff7-9f4139fb5ce6

import Mathlib
import Definitions.hex_01.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrRatio
import Definitions.hex_5f.hex_04.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqPf
import Definitions.hex_07.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalFrameThetaRelation
import Theorems.hex_f4.hex_c2.Thm_GlobalTheory_RayEv_CocRatio_gam_injective
import Theorems.hex_21.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GaugeR_gam_pull
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fd.hex_53.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GaugeR_gam_to__114d125ac7f0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RayEv
open GlobalTheory GlobalTheory.RayEv GlobalTheory.RayEv.CocRatio
open Formalism.MainNotions.ModuliIntegralCharts.H1
namespace GlobalTheory.RayEv.CocRatio
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : Sp B) (a : A) :
    gs (spMap f) y ⊤ (toΓ A a) = gs (𝟙 (Sp B)) y ⊤ (toΓ B (f a)) := by
  have e : ((spMap f).app ⊤).hom (toΓ A a) = toΓ B (f a) := by
    apply gam_injective
    rw [GaugeR.gam_pull, GaugeR.gam_toΓ, GaugeR.gam_toΓ]
  have := gs_pull (𝟙 _) (spMap f) y ⊤ trivial (toΓ A a)
  rw [Category.id_comp, e] at this
  exact this.symm
end GlobalTheory.RayEv.CocRatio
