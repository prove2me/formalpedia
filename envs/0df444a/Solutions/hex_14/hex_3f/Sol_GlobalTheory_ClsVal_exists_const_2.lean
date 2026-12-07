-- Prove2me | solution 2 for GlobalTheory.ClsVal.exists_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:51:14.911286+00:00
-- url     : https://prove2.me/submissions/ed3cd09e-9e2f-4d3a-bc5b-82ac399ff56a

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSymplecticCoordinatesOfIsPeriod
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_fe.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComponentEqOfMatchedLatticesMarkings
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_e3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InjectiveOfKerCountable
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_1a.hex_6d.Thm_GlobalTheory_Dict_const_of_norm_factor
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_borDesc_and_wtField
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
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
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ClsVal
theorem _root_.solution {σ : c.F →+* ℂ} {r : ℕ} {U : Formalism.L2.PjFree.Unf Xo c σ r} (hU : Formalism.L2.PjFree.IsUnf U) (W : UW U) {f : Rul Xo c}
    (hf : f ∈ sec Xo c 0 0) (h1 : ∀ y : FrPt Xo c (CAt σ), ‖Formalism.L2.PjFree.toC (evR Xo c f y)‖ = 1) :
    ∃ C : U.Comp → ℂ, ∀ y : FrPt Xo c (CAt σ), ∃ k P, IsPeriod (W.F.Di (W.ik k)) (fun j => Formalism.L2.PjFree.relab c σ (W.e j).1) P ∧
      y.x = W.F.u (W.ik k) P ∧ Formalism.L2.PjFree.toC (evR Xo c f y) = C k := by
  obtain ⟨-, -, honto, -, hsec, -⟩ := hU
  have hC : ∀ k, ∃ C : ℂ, ∀ x : (U.X k).dom, Formalism.L2.PjFree.toC (evR Xo c f (U.un k x)) = C := fun k => by
    have hr : ∀ x : (U.X k).dom, Formalism.L2.PjFree.rdU U f k x = Formalism.L2.PjFree.toC (evR Xo c f (U.un k x)) := fun x => dif_pos x.2
    obtain ⟨C, -, hC⟩ := const_of_norm_factor (FourierCoefficientDomain.isOpen_dom (U.X k))
      (GlobalTheory.frames_isConnected E r (U.X k)).isPreconnected (J := Unit) (fun _ => Formalism.L2.PjFree.rdU U f k) (fun _ _ => 1) 1 one_pos
      (fun _ => (hsec 0 0 ⟨fun _ => antitone_const, Even.zero⟩ f hf k).1) (fun _ => differentiableOn_const _)
      fun x hx => ⟨_, (hr ⟨x, hx⟩).symm ▸ h1 (U.un k ⟨x, hx⟩), fun _ => (mul_one _).symm⟩
    exact ⟨C, fun x => by rw [← hr, hC () x x.2, mul_one]⟩
  choose C hC using hC
  refine ⟨C, fun y => ?_⟩
  obtain ⟨k, x, t, hb⟩ := honto y
  obtain ⟨P, -, hP, hx, -⟩ := W.pt k x
  refine ⟨k, P, hP, hb.1.trans hx, ?_⟩
  have hT : ∀ y : FrPt Xo c (CAt σ), FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) y :=
    fun y => by
      by_contra hn
      have h0 : evR Xo c f y = 0 := dif_neg hn
      have := h1 y
      rw [h0] at this
      exact zero_ne_one ((norm_zero (E := ℂ)).symm.trans this)
  letI : Algebra c.F ℂ := σ.toAlgebra
  have hw := (GlobalTheory.borDesc_and_wtField E H Dw l Xo c).2 0 0 f hf ℂ t (U.un k x) y (hT _) (hT _) hb
  have h0 : wchar (S := ℂ) (ex Dw 0 0) t = 1 := Finset.prod_eq_one fun i _ => by cases i <;> exact pow_zero _
  rw [h0, one_mul] at hw
  exact hw.trans (hC k x)
end GlobalTheory.ClsVal
