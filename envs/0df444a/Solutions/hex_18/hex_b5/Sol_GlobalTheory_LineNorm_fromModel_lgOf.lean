-- Prove2me | solution 1 for GlobalTheory.LineNorm.fromModel_lgOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:42:55.392221+00:00
-- url     : https://prove2.me/submissions/1ed48c3b-18f7-40e1-95a1-834e39a5d775

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_b9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAddStatement
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNegStatement
import Definitions.hex_4f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelZeroLogConstantStatement
import Definitions.hex_e9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMaxStatement
import Definitions.hex_b4.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjectiveStatement
import Definitions.hex_ba.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModelStatement
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_f6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameComposeRingHomBaseChangeStatement
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_LineNorm_Good_congr
import Theorems.hex_ea.hex_4c.Thm_GlobalTheory_LineNorm_good_sum
import Theorems.hex_27.hex_1f.Thm_GlobalTheory_LineNorm_Good_zsmul
import Theorems.hex_04.hex_28.Thm_GlobalTheory_LineNorm_Good_change
import Theorems.hex_ee.hex_86.Thm_GlobalTheory_LineNorm_good_sym
import Theorems.hex_be.hex_3a.Thm_GlobalTheory_LineNorm_lgOf_eq_lgCopy
import Theorems.hex_2b.hex_3c.Thm_GlobalTheory_LineNorm_lgCopy_eq
import Theorems.hex_85.hex_4e.Thm_GlobalTheory_LineNorm_sum_expo
import Theorems.hex_ec.hex_43.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_zsmul
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_37.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zsmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.LineNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (C : FlagCpt Z e)
namespace GlobalTheory.LineNorm
theorem _root_.solution (hB : HTBoundSt) [IsLocallyNoetherian Z.X] (hX : Z.X.IsSeparated) (M : GlobalTheory.TrueGeo.Model C.Y)
    (ρ' : M.X ⟶ Z.X) (hM : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.X) (hρ : M.j ≫ ρ' = C.π ≫ genι Z)
    (w : Sym E →₀ ℤ) (hw : ∀ a ∈ w.support, {q | a.1 q = true}.Finite) :
    FromModel C.Y (divOf C (expo Dw w)) (eqn (divOf C (expo Dw w))) (lgOf C w) := by
  have h₁ := good_sum w.support fun a ha => (good_sym C hB hX M ρ' hM hρ (hw a ha) a.2.2).zsmul (w a)
  have h₂ : Good C.Y (divOf C (expo Dw w)) (fun y => ∏ x : Letter Dw, dg C y x.1 x.2 ^ expo Dw w x) _ :=
    h₁.congr (sum_expo (fun x => C.gr x.1 x.2) w)
      (fun y => sum_expo (G := Additive C.Y.Fnˣ) (fun x => Additive.ofMul (dg C y x.1 x.2)) w) (fun _ _ _ => rfl)
  have h₃ := h₂.change (t' := eqn (divOf C (expo Dw w))) fun y => (CartierDiv.exists_isEqn _ y).choose_spec
  have e₀ : lgCopy C w = _ := funext fun v => funext fun ε => funext fun y => lgCopy_eq C w v ε y
  rw [lgOf_eq_lgCopy, e₀]
  exact h₃
end GlobalTheory.LineNorm
