-- Prove2me | solution 1 for GlobalTheory.ChainScalar.ip_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:58.326913+00:00
-- url     : https://prove2.me/submissions/181adeeb-0b73-45be-b33b-e043fdb87b72

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityInnerProductUnitTwistedRightTranslat
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionOnAdelicFunctionsEqZeroOfNoLift
import Theorems.hex_7c.hex_d6.Thm_GlobalTheory_ChainScalar_topGroup
import Theorems.hex_e9.hex_9c.Thm_GlobalTheory_ChainScalar_levelGroupAction_apply_of_exists_lift
import Theorems.hex_03.hex_ca.Thm_GlobalTheory_ChainScalar_levelGroupActionOnAdelicFunctions_eq_zero_of_no_lift
import Theorems.hex_4d.hex_5e.Thm_GlobalTheory_ChainScalar_e_gE
import Theorems.hex_44.hex_59.Thm_GlobalTheory_ChainScalar_gE_gE_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_40.hex_5e.Thm_GlobalTheory_ParahoricCompact_isCompact_flag_and_lift
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_31.Thm_GlobalTheory_TwistAdelicTop_locallyCompact_secondCountable_borel_countable
import Theorems.hex_e3.hex_3b.Thm_GlobalTheory_haar_map_mul_right_of_mem_compact_subgroup
import Theorems.hex_8f.hex_c8.Thm_GlobalTheory_isMultiplicityInner_of_unit_twist_shift
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_norm_levChi_flagL_eq_one
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainScalar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.ChainScalar
theorem _root_.solution (hM : R.IsModels) {x : R.HE.H} (hx : x ≠ 0) (g : G) {U U' W W' : MMap (R.MY 0)} (hU : U ∈ Mult0 R)
    (hU' : U' ∈ Mult0 R) (hW : ∀ v, W v = actG0 (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g) (U v))
    (hW' : ∀ v, W' v = actG0 (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g) (U' v)) {a : ℂ}
    (ha : IsMultIP (R.MY 0) R.ν0 R.fd0 U U' a) : IsMultIP (R.MY 0) R.ν0 R.fd0 W W' a := by
  obtain ⟨hlc, hsc, hbo, hcount⟩ := GlobalTheory.TwistAdelicTop.locallyCompact_secondCountable_borel_countable (Yc D 0)
  have htg := topGroup (Yc D 0)
  have hμ := hM.ν0.1.1
  have hk : ∃ κ, IsLevelLift (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g) κ := by
    by_contra hk
    refine hx (hM.HE.1 (MultilinearMap.ext fun v => ?_))
    rw [← gE_gE_inv g x, e_gE hM.gE, map_zero]
    exact levelGroupActionOnAdelicFunctions_eq_zero_of_no_lift hk _
  obtain ⟨hcpt, hlift⟩ := GlobalTheory.ParahoricCompact.isCompact_flag_and_lift (Yc D 0) (R.βY 0) (R.dat0 R.triv)
  have hκ := hlift _ _ hk.choose_spec
  exact GlobalTheory.isMultiplicityInner_of_unit_twist_shift R.θ (R.MY 0) _ _ R.ν0 R.fd0 hμ hM.ν0.2 hk.choose
    (levChi (Yc D 0) (R.βY 0) (flagL (R.dat0 R.triv)) hk.choose)⁻¹
    (by rw [norm_inv, GlobalTheory.norm_levChi_flagL_eq_one _ _ _ _ hκ, inv_one])
    (GlobalTheory.haar_map_mul_right_of_mem_compact_subgroup R.ν0 _ hcpt _ hκ) _ hU _ hU' _ _
    (fun v h => (congrFun (hW v) h).trans (levelGroupAction_apply_of_exists_lift hk _ _)) (fun v h => (congrFun (hW' v) h).trans (levelGroupAction_apply_of_exists_lift hk _ _)) _ ha
end GlobalTheory.ChainScalar
