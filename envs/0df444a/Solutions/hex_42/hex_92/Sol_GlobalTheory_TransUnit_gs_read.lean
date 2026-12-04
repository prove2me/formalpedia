-- Prove2me | solution 1 for GlobalTheory.TransUnit.gs_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:16:50.024322+00:00
-- url     : https://prove2.me/submissions/9565811c-bfef-4981-b88d-daf74d253559

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SurjectiveAppTopIntegralModelSquare
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPointsStatement
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SpecPowerSeriesHomExtOfJetsStatement
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantSectionEqLimitChartPointStatement
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSymmetricLiftOddOrderLocalRingStatement
import Definitions.hex_b5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativityStatement
import Definitions.hex_56.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermSymmetricTranslateFibreEqModelStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartialsStatement
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartialsStatement
import Definitions.hex_ac.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPoint
import Theorems.hex_49.hex_dc.Thm_GlobalTheory_JetSer_fnVal_eq_fnValHom
import Theorems.hex_9d.hex_a8.Thm_GlobalTheory_JetSer_fnVal_specMap
import Theorems.hex_a1.hex_4f.Thm_GlobalTheory_JetSer_top_le_preimage_comp
import Theorems.hex_bc.hex_b0.Thm_GlobalTheory_JetSer_valSer_germ_fnVal
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.TransUnit
variable {A : Type} [CommRing A]
variable {X Y : Scheme.{0}} {L : LB X} {j : L.ι} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
namespace GlobalTheory.TransUnit
theorem _root_.solution (r : Sp A ⟶ Y) (W : Y.Opens) (h : ⊤ ≤ r ⁻¹ᵁ W) (f : Γ(Y, W)) {A' : Type} [CommRing A'] (ψ : A →+* A')
    (z : Sp A') : gs (spMap ψ ≫ r) z W f = cstH z (ψ (JetSer.fnValHom r W h f)) := by
  rw [← JetSer.fnVal_eq_fnValHom, ← JetSer.fnVal_specMap ψ r W h]
  exact (JetSer.valSer_germ_fnVal _ _ (JetSer.top_le_preimage_comp _ r W h) z _).symm
end GlobalTheory.TransUnit
