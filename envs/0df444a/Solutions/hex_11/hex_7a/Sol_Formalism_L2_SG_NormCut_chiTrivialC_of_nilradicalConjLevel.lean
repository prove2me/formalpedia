-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.chiTrivialC_of_nilradicalConjLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:02:56.758095+00:00
-- url     : https://prove2.me/submissions/d50929c1-53b9-4f63-8012-a46104c9d597

import Mathlib
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_76.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNHomPf
import Theorems.hex_7f.hex_67.Thm_Formalism_L2_SG_Pf_ChiNHomPf_chiN_mul
import Theorems.hex_b2.hex_e7.Thm_Formalism_L2_SG_Pf_ChiNHomPf_chiN_one
import Theorems.hex_0a.hex_8e.Thm_Formalism_L2_SG_Pf_ChiNHomPf_chiN_inv
import Theorems.hex_32.hex_ca.Thm_Formalism_L2_SG_Pf_ChiNHomPf_level_subgroup_norm_congruence
import Theorems.hex_49.hex_05.Thm_Formalism_L2_SG_NormCut_termK_car
import Theorems.hex_4c.hex_b4.Thm_Formalism_L2_SG_NormCut_adm_norm_of_carrier
import Theorems.hex_03.hex_c0.Thm_Formalism_L2_SG_Full_Full_frameTie
import Theorems.hex_a4.hex_5d.Thm_Formalism_L2_SG_NormCut_ncong_inv
import Theorems.hex_a5.hex_76.Thm_Formalism_L2_SG_NormCut_ncong_mul
import Theorems.hex_f6.hex_b0.Thm_Formalism_L2_SG_Pf_modGAt
import Theorems.hex_7f.hex_55.Thm_Formalism_L2_SG_Pf_nLamNfin_holds
import Theorems.hex_eb.hex_b4.Thm_Formalism_L2_SG_Pf_nLamNinf_holds
import Theorems.hex_99.hex_11.Thm_Formalism_L2_SG_Pf_psiProd_all
import Theorems.hex_9d.hex_23.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mul
import Theorems.hex_ab.hex_26.Thm_Formalism_L2_SG_TermOp_ratLink_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp.Vanish
namespace Formalism.L2.SG.NormCut
theorem _root_.solution (hK : NilradicalConjLevel) : ChiTrivialC := by
  intro D X Y u u' Λ Λ' hΛ hΛ' p s hs
  obtain ⟨x, m, hx, hxs, hm, hm'⟩ := hs
  have hbl : (Y.cs u).lamOf ((Y.cs u).base Λ) = Λ := (Y.cs u).base_lam Λ hΛ
  have hbl' : (Y.cs u').lamOf ((Y.cs u').base Λ') = Λ' := (Y.cs u').base_lam Λ' hΛ'
  have hy := ratLink_mul X (ratLink_mul X (ratLink_inv X p.2.1) hx) p.2.1
  obtain ⟨ha1, -, ha3⟩ := hK D X Y u ((Y.cs u).base Λ) x m (by rw [hbl]; exact hm) hx
  obtain ⟨hb1, -, hb3⟩ := hK D X Y u' ((Y.cs u').base Λ') _ _ (by rw [hbl']; exact hm') hy
  set A : X.B.I.Gf := ((Y.cs u).h ((Y.cs u).base Λ) : X.B.I.Gf) * X.xu u
  set B : X.B.I.Gf := ((Y.cs u').h ((Y.cs u').base Λ') : X.B.I.Gf) * X.xu u'
  set κ := kOf X u u' ((Y.cs u).h ((Y.cs u).base Λ) : X.B.I.Gf) ((Y.cs u').h ((Y.cs u').base Λ') : X.B.I.Gf) p.1.1
  have hκ : κ = A⁻¹ * p.1.1.2 * B := rfl
  have hab : A⁻¹ * x.2 * A = κ * (B⁻¹ * (p.1.1⁻¹ * x * p.1.1).2 * B) * κ⁻¹ := by
    rw [hκ, Prod.snd_mul, Prod.snd_mul, Prod.snd_inv]
    group
  have hκK := termK_car (Y.cs u) (Y.cs u') hΛ hΛ' p
  have hκN := adm_norm_of_carrier (Y.cs u) (Y.cs u') (Formalism.L2.SG.Full.Full.frameTie (X := X) u u') (Formalism.L2.SG.Pf.modGAt X) hΛ hΛ' p hκK
  have hbN := Formalism.L2.SG.Pf.ChiNHomPf.level_subgroup_norm_congruence X hb1
  have hχa : chiN X (A⁻¹ * x.2 * A) = X.psiFinU u x.2 := by
    have := (ha3 1 Y.hK.1).1
    rwa [mul_one, Formalism.L2.SG.Pf.ChiNHomPf.chiN_one, mul_one] at this
  have hχb : chiN X (B⁻¹ * (p.1.1⁻¹ * x * p.1.1).2 * B) = X.psiFinU u' (p.1.1⁻¹ * x * p.1.1).2 := by
    have := (hb3 1 Y.hK.1).1
    rwa [mul_one, Formalism.L2.SG.Pf.ChiNHomPf.chiN_one, mul_one] at this
  have hconj : chiN X (κ * (B⁻¹ * (p.1.1⁻¹ * x * p.1.1).2 * B) * κ⁻¹) =
      chiN X (B⁻¹ * (p.1.1⁻¹ * x * p.1.1).2 * B) := by
    have hκb := K_mul X.B.I hκK hbN.1
    rw [Formalism.L2.SG.Pf.ChiNHomPf.chiN_mul X hκb (ncong_mul X hκK hκN hbN.2) (ncong_inv X hκK hκN),
      Formalism.L2.SG.Pf.ChiNHomPf.chiN_mul X hκK hκN hbN.2, Formalism.L2.SG.Pf.ChiNHomPf.chiN_inv X hκK hκN]
    have hne : chiN X κ ≠ 0 := by
      intro h0
      have h1 := Formalism.L2.SG.Pf.ChiNHomPf.chiN_mul X hκK hκN (ncong_inv X hκK hκN)
      rw [mul_inv_cancel, Formalism.L2.SG.Pf.ChiNHomPf.chiN_one, h0, zero_mul] at h1
      exact one_ne_zero h1
    rw [mul_comm (chiN X κ), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hchi : X.psiFinU u x.2 = X.psiFinU u' (p.1.1⁻¹ * x * p.1.1).2 := by
    rw [← hχa, ← hχb, hab, hconj]
  have hP1 := Formalism.L2.SG.Pf.psiProd_all D X u x (ratLink_mem X hx) (Formalism.L2.SG.Pf.nLamNinf_holds D X u _ x m hx hm)
    (Formalism.L2.SG.Pf.nLamNfin_holds D X u _ x m hx hm)
  have hP2 := Formalism.L2.SG.Pf.psiProd_all D X u' _ (ratLink_mem X hy) (Formalism.L2.SG.Pf.nLamNinf_holds D X u' _ _ _ hy hm')
    (Formalism.L2.SG.Pf.nLamNfin_holds D X u' _ _ _ hy hm')
  rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv] at hP2
  rw [hxs]
  linear_combination X.psiInfU u' (p.1.1.1⁻¹ * x.1 * p.1.1.1) * hP1 - X.psiInfU u x.1 * hP2 -
    X.psiInfU u x.1 * X.psiInfU u' (p.1.1.1⁻¹ * x.1 * p.1.1.1) * hchi
end Formalism.L2.SG.NormCut
