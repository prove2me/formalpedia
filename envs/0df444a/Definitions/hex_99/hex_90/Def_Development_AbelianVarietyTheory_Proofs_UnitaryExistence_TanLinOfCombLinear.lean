-- Prove2me | Definitions.hex_99.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:54:27.693707+00:00
-- url     : https://prove2.me/theorems/9990f9d8-d8ed-5871-8d90-58891c5a9d9e
-- title:
--   Tan Lin Of Comb Linear
-- statement:
--   Definitions and structural lemmas for Tan Lin Of Comb Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TanLinOfCombLinear.lean

import Mathlib
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointFieldFromTestRing
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Theorems.hex_e4.hex_73.Thm_GlobalTheory_IntRebase_id_appLE_apply
import Theorems.hex_03.hex_d2.Thm_GlobalTheory_ReframeClauses_coord_integral
import Theorems.hex_62.hex_af.Thm_GlobalTheory_ReframeClauses_epi_dualMap
import Theorems.hex_6e.hex_94.Thm_GlobalTheory_ReframeClauses_first_integral
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_ReframeClauses_frBaseChg_iff
import Theorems.hex_1d.hex_4f.Thm_GlobalTheory_ReframeClauses_id_appLE_apply
import Theorems.hex_4b.hex_2b.Thm_GlobalTheory_ReframeClauses_intDiagUnit_of_intFrameGL
import Theorems.hex_86.hex_4b.Thm_GlobalTheory_ReframeClauses_intFrLieGL_of
import Theorems.hex_54.hex_3e.Thm_GlobalTheory_ReframeClauses_intLieGL_iff
import Theorems.hex_1d.hex_ae.Thm_GlobalTheory_ReframeClauses_intRebase_iff
import Theorems.hex_8f.hex_77.Thm_GlobalTheory_ReframeClauses_isCombAt_bc
import Theorems.hex_ae.hex_5e.Thm_GlobalTheory_ReframeClauses_isEigAt_of_isCombAt
import Theorems.hex_a5.hex_45.Thm_GlobalTheory_ReframeClauses_isPullback_dualMap
import Theorems.hex_5b.hex_2f.Thm_GlobalTheory_ReframeClauses_isTanAt_of_isCombAt
import Theorems.hex_0f.hex_c8.Thm_GlobalTheory_ReframeClauses_isUnit_of_genScal
import Theorems.hex_36.hex_27.Thm_GlobalTheory_ReframeClauses_reFrame_iff
import Theorems.hex_86.hex_cc.Thm_GlobalTheory_ReframeClauses_reFrame_iff_reframeIntegral
import Theorems.hex_6f.hex_b4.Thm_GlobalTheory_ReframeClauses_sClause_iff
import Theorems.hex_51.hex_7d.Thm_GlobalTheory_ReframeClauses_same_point_of_sClause
import Theorems.hex_ab.hex_80.Thm_GlobalTheory_ReframeClauses_tanLin_iff
import Theorems.hex_1a.hex_fb.Thm_GlobalTheory_ReframeClauses_valV_unit
import Theorems.hex_a9.hex_74.Thm_GlobalTheory_ReframeClauses_xoNumPt_iff
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ReframeCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
export GlobalTheory.ReframeClauses (isPullback_dualMap epi_dualMap isCombAt_bc isTanAt_of_isCombAt isEigAt_of_isCombAt id_appLE_apply
  same_point_of_sClause sClause_iff isUnit_of_genScal frBaseChg_iff reFrame_iff
  reFrame_iff_reframeIntegral xoNumPt_iff tanLin_iff LieRebase intRebase_iff IntFrLieGL intLieGL_iff
  valV_unit intDiagUnit_of_intFrameGL first_integral coord_integral intFrLieGL_of)
section Abstract
variable {R Γ : Type} [CommRing R] [Group Γ] (sm : R → Γ →* Γ) (hmm : ∀ a b v, sm a (sm b v) = sm (a * b) v)
  (h1 : ∀ v, sm 1 v = v) (hadd : ∀ v, sm 0 v = 1 → ∀ a b, sm (a + b) v = sm a v * sm b v)
end Abstract
section General
variable {V R : Type} [CommRing V] [CommRing R] [Algebra V R] {G : Over (Sp V)} [GrpObj G]
def epsHom (V : Type) {R : Type} [CommRing V] [CommRing R] [Algebra V R] (a : R) : epsOver V R ⟶ epsOver V R :=
  Over.homMk (spMap (epsMul a)) (by
    show spMap (epsMul a) ≫ spMap _ = spMap _
    rw [Formalism.L2.PjFree.spMap_comp', ← RingHom.comp_assoc, Formalism.L2.PjFree.epsMul_comp_alg])
def epsScal (G : Over (Sp V)) [GrpObj G] (a : R) : (epsOver V R ⟶ G) →* (epsOver V R ⟶ G) where
  toFun v := epsHom V a ≫ v
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _
end General
section Pull
variable {X S : Scheme.{0}} (x : S ⟶ X) (G : Over X) [GrpObj G]
attribute [local instance] Functor.grpObjObj
end Pull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
end GlobalTheory.ReframeCompare


