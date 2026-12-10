-- Prove2me | solution 2 for GlobalTheory.IntegralPull.exists_ext_all_models_uniformised
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T12:49:24.143877+00:00
-- url     : https://prove2.me/submissions/59d85614-7959-4802-8848-a81e72d76303

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_37.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GeneratesOfNonzeroOnSpecialFibre
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsExtensionAllModelsUniformized
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_bc.hex_05.Thm_GlobalTheory_IntegralPull_exists_index
import Theorems.hex_14.hex_cf.Thm_GlobalTheory_IntegralPull_exists_unif_of_split
import Theorems.hex_56.hex_65.Thm_GlobalTheory_IntegralPull_integral_baseChange
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6c.hex_94.Thm_GlobalTheory_UnifAfterExt_exists_split_baseChange
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_38.hex_57.Thm_GlobalTheory_framedPoint_baseChange_laws
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.IntegralPull
namespace GlobalTheory.IntegralPull
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), y.IsAlg → ∃ (T' : CDVR) (io' : c.F →+* T'.Fr) (y' : IntFr Xo c T' io') (e' : ℕ), y'.IsAlg ∧ 0 < e' ∧ (∀ I : IntData Xo c T' io' y'.1, ∃ P : PELUnif (maximalIdeal T'.V) I.G, P.TorsionIso) ∧ letI := io.toAlgebra; letI := io'.toAlgebra; ∃ φ : T.Fr →ₐ[c.F] T'.Fr, (∀ a : T.Fr, a ≠ 0 → vV T'.V (φ a) = (e' : ℤ) * vV T.V a) ∧ FrMap φ y.1 y'.1 := by
  intro E _ _ _ H Dw l Xo c T io y hy
  have hy' : T.FinRes := hy
  obtain ⟨y, hft, hint⟩ := y
  have hint0 := hint
  obtain ⟨G, t', m1, m2, -⟩ := hint
  have : Finite (ResidueField T.V) := hy'
  obtain ⟨W', _, _, _, _, _, hfin, hinj, hres, hS⟩ :=
    GlobalTheory.UnifAfterExt.exists_split_baseChange T.V G.G G.semi
  have : CharZero W' := charZero_of_injective_algebraMap hinj
  let T' : Formalism.L2.Pj.CDVR :=
    { V := W', cr := inferInstance, dom := inferInstance, dvr := inferInstance, cpl := inferInstance,
      ch0 := inferInstance }
  have hg : Function.Injective ((algebraMap T'.V T'.Fr).comp (algebraMap T.V W')) :=
    (IsFractionRing.injective T'.V T'.Fr).comp hinj
  let ψ : T.Fr →+* T'.Fr := IsFractionRing.lift hg
  have hψ : ∀ a, ψ (algebraMap T.V T.Fr a) = algebraMap T'.V T'.Fr (algebraMap T.V W' a) :=
    fun a => IsFractionRing.lift_algebraMap hg a
  letI := io.toAlgebra
  letI := (ψ.comp io).toAlgebra
  let φ : T.Fr →ₐ[c.F] T'.Fr := { ψ with commutes' := fun _ => rfl }
  obtain ⟨z, hz⟩ := GlobalTheory.FramedBaseChange.exists_frMap GlobalTheory.abelianSchemeLaws_all.1 E H Dw l Xo c T.Fr T'.Fr φ y
  have hzT : FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) z := by
    unfold FromTest at hft ⊢
    obtain ⟨p, φ0, y0, h0⟩ := hft
    exact ⟨p, φ.comp φ0, y0, ((GlobalTheory.framedPoint_baseChange_laws E H Dw l Xo c).2.1 _ _ _ φ0 φ y0 y z h0).1 hz⟩
  have hzI : Integral T' (ψ.comp io) z :=
    integral_baseChange T T' io (ψ.comp io) (algebraMap T.V W') hinj φ (fun a => hψ a) y z hz hint0
  have : Module.Finite T.V W' := hfin
  have : FaithfulSMul T.V W' := (faithfulSMul_iff_algebraMap_injective T.V W').mpr hinj
  have : IsLocalHom (algebraMap T.V W') := inferInstance
  obtain ⟨r, hr0, hr⟩ := exists_index (K' := T.Fr) (K'' := T'.Fr) (algebraMap T.V W') ψ hψ
  have hx : z.x = spMap ψ ≫ y.x := hz.1
  refine ⟨T', ψ.comp io, ⟨z, hzT, hzI⟩, r, hres, hr0, ?_, φ, fun a _ => hr a, hz⟩
  intro I'
  exact exists_unif_of_split T T' (algebraMap T.V W') ψ hψ m1 m2 hx I'.m1 I'.m2 hS
end GlobalTheory.IntegralPull
