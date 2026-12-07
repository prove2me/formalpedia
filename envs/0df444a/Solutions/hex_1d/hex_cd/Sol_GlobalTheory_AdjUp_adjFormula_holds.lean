-- Prove2me | solution 1 for GlobalTheory.AdjUp.adjFormula_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:39:34.406462+00:00
-- url     : https://prove2.me/submissions/72a4d7ac-e714-4aaf-99ae-2736d1c80024

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_33.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointFormulaOfKernel
import Definitions.hex_54.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeterssonIntegralFormulaStatement
import Definitions.hex_89.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerProductIntegralFormulaStatement
import Definitions.hex_fa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointPairingUnfoldingDownwardLiftStatement
import Definitions.hex_61.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpwardVectorLiftMemRangeCoefficientExtensionStatement
import Definitions.hex_ec.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardLiftAdjointEqUpwardThetaIntegral
import Theorems.hex_54.hex_d0.Thm_GlobalTheory_AdjUp_adjoint_formula_of_kernel
import Theorems.hex_50.hex_d9.Thm_GlobalTheory_AdjUp_upLift_zero
import Theorems.hex_36.hex_5d.Thm_GlobalTheory_AdjUp_val_zero
import Theorems.hex_21.hex_2e.Thm_GlobalTheory_T_adjoint_pairing_unfolding_downward_lift
import Theorems.hex_62.hex_6c.Thm_GlobalTheory_T_inner_product_integral_formula
import Theorems.hex_69.hex_69.Thm_GlobalTheory_T_petersson_integral_formula
import Theorems.hex_ba.hex_81.Thm_GlobalTheory_T_upwardVectorLift_mem_range_coefficientExtension
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.AdjUp
open GlobalTheory GlobalTheory.AdjUp
set_option maxHeartbeats 1000000
namespace GlobalTheory.AdjUp
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → ∀ i t, AdjFormula R i t := by
  intro hP D G _ _ Pl0 T A Ks _ _ _ R F hL hF i t th hth v hv n b
  refine (GlobalTheory.T.petersson_integral_formula hP D G Pl0 T A Ks R F hL i v hv).elim fun P hPx => ?_
  refine (GlobalTheory.T.inner_product_integral_formula D G Pl0 T A Ks R F hL i t).elim fun c hcx => ?_
  have hval : ∀ u, val R i v (th u) = R.thF i t u (fun ρ => v ρ) := fun u => by
    show (R.HW i (sg0 D A)).e (th u) (fun ρ => v ρ) = _
    rw [hth u]
  have hK0 : ∀ k h, upLift (R.ωP i t) (R.νW i) (R.fdW i) (jointVec R i t v (b k)) (val R i v 0) h = 0 := fun k h => by
    rw [val_zero]; exact upLift_zero _ _ _ _ h
  exact adjoint_formula_of_kernel th b ((R.νW i).restrict (R.fdW i)) ((R.νV i t).restrict (R.fdV i t)) (val R i v)
    (fun u => R.thF i t u (fun ρ => v ρ)) (R.extV i t)
    (fun k y h => upLift (R.ωP i t) (R.νW i) (R.fdW i) (jointVec R i t v (b k)) (val R i v y) h) P c hPx.1 hcx.1 hPx.2
    hval (val_zero R i v) hK0 hcx.2 (fun y u => GlobalTheory.T.adjoint_pairing_unfolding_downward_lift hP D G Pl0 T A Ks R F hL hF i t v n b y u)
    (fun y => GlobalTheory.T.upwardVectorLift_mem_range_coefficientExtension hP D G Pl0 T A Ks R F hL hF i t v n b y)
end GlobalTheory.AdjUp
