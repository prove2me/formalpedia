-- Prove2me | solution 1 for GlobalTheory.Reg.ChartInhab.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:28:46.411925+00:00
-- url     : https://prove2.me/submissions/5b313395-9428-40a0-9aff-6560231b79d0

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_32.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLie
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Theorems.hex_2e.hex_05.Thm_GlobalTheory_Reg_ChartInhab_toGx_fst
import Theorems.hex_a2.hex_9e.Thm_GlobalTheory_Reg_ChartInhab_toGx_snd
import Theorems.hex_6e.hex_35.Thm_GlobalTheory_FramedBaseChange_pulledGroup_hom_ext
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartInhab
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} (m : SABMap G Xo.univ.t x)
namespace GlobalTheory.Reg.ChartInhab
theorem _root_.solution : ∃ h : Gx x ⟶ G.G.left, h ≫ m.φ = (snd (Over.mk x) Xo.univ.t.G).left ∧
    h ≫ G.G.hom = (fst (Over.mk x) Xo.univ.t.G).left ∧ toGx m ≫ h = 𝟙 _ ∧ h ≫ toGx m = 𝟙 _ := by
  have cond : (snd (Over.mk x) Xo.univ.t.G).left ≫ Xo.univ.t.G.hom = (fst (Over.mk x) Xo.univ.t.G).left ≫ x :=
    (Over.w (snd (Over.mk x) Xo.univ.t.G)).trans (Over.w (fst (Over.mk x) Xo.univ.t.G)).symm
  have hφ := m.cart.1.lift_fst _ _ cond
  have hh := m.cart.1.lift_snd _ _ cond
  refine ⟨m.cart.1.lift _ _ cond, hφ, hh, m.cart.1.hom_ext ?_ ?_, FramedBaseChange.pulledGroup_hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, hφ, toGx_snd, Category.id_comp]
  · rw [Category.assoc, hh, toGx_fst, Category.id_comp]
  · rw [Category.assoc, toGx_snd, Category.id_comp]; exact hφ
  · rw [Category.assoc, toGx_fst, Category.id_comp]; exact hh
end GlobalTheory.Reg.ChartInhab
