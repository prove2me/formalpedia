-- Prove2me | Definitions.hex_fb.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBasePowerSeriesSpanX
-- name    : Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBasePowerSeriesSpanX
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:51:45.861977+00:00
-- url     : https://prove2.me/theorems/fb15aef7-8639-563b-827d-371893ecf9c0
-- title:
--   Admissible Base Power Series Span X
-- statement:
--   Definitions and structural lemmas for Admissible Base Power Series Span X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/AdmissibleBasePowerSeriesSpanX.lean

import Mathlib
import Definitions.hex_93.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PelSt
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecEqOfSecConst
import Definitions.hex_71.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AdmissibleBasePowerSeries
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_24.hex_91.Thm_GlobalTheory_PrimNorm_isSymmetric_of_hasGen
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9a.hex_9e.Thm_GlobalTheory_ToricData_psi_weight_zero_linear_combination
import Theorems.hex_0a.hex_dc.Thm_GlobalTheory_UnifZero_expBij
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.LN.PelModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R]
  (I : Ideal R)
def zeroTriple : SAB H (Sp R) :=
  { GlobalTheory.Models.Inhab.zeroTriple H (Sp R) with
    PP := (UnifZero.zeroPre R I).LG
    cub := (UnifZero.zeroPre R I).cubG
    sym := PrimNorm.isSymmetric_of_hasGen _ ⟨UU.unitGen _ _, UU.unitGen_isGen _ _⟩
    adj := (GlobalTheory.Models.Inhab.zeroTriple H (Sp R)).adj
    prim := (GlobalTheory.Models.Inhab.zeroTriple H (Sp R)).prim }
def zeroU [IsHausdorff I R] : Unif I (UnifZero.zeroData R I) (Inh.zeroPolAV (Sp (FractionRing R))) (zeroTriple H R I).G :=
  ⟨UnifZero.zeroPre R I, fun k _ => UnifZero.expBij k⟩
def zeroP [IsHausdorff I R] : PELUnif I (zeroTriple H R I) :=
  letI := H.starRing
  letI : Module (𝓞 E) (UnifZero.zeroData R I).toPre.X := inferInstanceAs (Module (𝓞 E) PUnit)
  { D := UnifZero.zeroData R I
    mod := inferInstanceAs (Module (𝓞 E) PUnit)
    oD := ToricData.toricOAct (fun _ => 1) (𝓞 E) (fun _ _ _ => rfl)
    A := Inh.zeroPolAV _
    oA := Inh.zeroOAct (𝓞 E) _
    U := zeroU H R I
    bundle := rfl
    lin := ⟨fun _ => toUnit_unique _ _,
      fun e _ => (UnifZero.isTerminalPullback (thick R I e)).hom_ext _ _,
      fun e _ => ⟨𝟙 _, fun χ => by
        obtain rfl : χ = 0 := rfl
        exact (UnifZero.res_pullU_eq_one _ _ (UnifZero.charUnit_zero _ _)).trans (UnifZero.charUnit_zero _ _).symm,
        (UnifZero.isTerminalPullback (thick R I e)).hom_ext _ _⟩⟩
    w0 := ToricData.psi_weight_zero_linear_combination _ (𝓞 E) _ _ (fun _ => by simp [ToricData.polar]) }
end GlobalTheory.LN.PelModel
end


