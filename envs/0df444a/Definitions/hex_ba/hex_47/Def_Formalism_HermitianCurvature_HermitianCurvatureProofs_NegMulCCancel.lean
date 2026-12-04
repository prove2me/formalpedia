-- Prove2me | Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:38:36.733157+00:00
-- url     : https://prove2.me/theorems/ba479a78-24a5-51b0-86b3-1bc986084a58
-- title:
--   Neg Mul CCancel
-- statement:
--   Definitions and structural lemmas for Neg Mul CCancel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_11.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBM_rn_mul_neg
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_60.hex_fc.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_rn_mul
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_05.hex_be.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const_smul
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_3b.hex_cf.Thm_Formalism_FourierDecayAlt_P_radical_parametrisation
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] NFOne.sg_val
attribute [local simp] PI.QnWCellW.cN_val


set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section defs
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
abbrev XP (k p ρ : ℕ) : Type := (Mt k ρ × Mt k ρ) × U.RC k p ρ
def muXP (Bj : B.RealPlaceData k ρ Wp Wq) : Measure (XP k p ρ) := (Bj.μW.prod Bj.μN).prod (U.muRC k p ρ)
def GoodP (Bj : B.RealPlaceData k ρ Wp Wq) (x : XP k p ρ) : Prop :=
  (Matrix.of x.1.1 : B.Mat k ρ) ∈ UWset k ρ Bj.z ∧ (Matrix.of x.1.2 : B.Mat k ρ) ∈ Nset k ρ
open Classical in

def sP (Bj : B.RealPlaceData k ρ Wp Wq) (x : XP k p ρ) : B.Mat k (p + ρ) :=
  if GoodP Bj x then
    U.Rn k p ρ (-x.2) * U.embG k p ρ ((Matrix.of x.1.1 : B.Mat k ρ)⁻¹ * (Matrix.of x.1.2 : B.Mat k ρ)⁻¹)
  else 1
def cP (Bj : B.RealPlaceData k ρ Wp Wq) (x : XP k p ρ) : ℂ :=
  psi k ρ Bj.z cStd (Matrix.of x.1.2) * psi k (p + ρ) (liftVec k p ρ Bj.z) cStd (U.Rn k p ρ x.2)
def pbI (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n) (H : B.Mat k n → (Wq →L[ℂ] Wp))
    (g : B.Mat k n) (x : XP k p ρ) : Wq →L[ℂ] Wp :=
  cP Bj x • (Bj.π (Matrix.of x.1.1)).comp (PBG.Kr B0 H (D.castM e (sP Bj x) * g))
def pbF (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n) (H : B.Mat k n → (Wq →L[ℂ] Wp))
    (g : B.Mat k n) : Wq →L[ℂ] Wp :=
  ∫ x, pbI Bj B0 e H g x ∂(muXP Bj)
end defs
section right
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end right
section rc
variable {k p ρ : ℕ}
local instance bsS : BorelSpace ((G.UT p → ℂ) × (Fin p → ℝ)) := Prod.borelSpace
local instance bsRC : BorelSpace (U.RC k p ρ) := Prod.borelSpace
local instance bsRC2 : BorelSpace (U.RC k p ρ × U.RC k p ρ) := Prod.borelSpace
theorem cont_mulC_left {X : Type*} [TopologicalSpace X] {d : X → U.RC k p ρ} (hd : Continuous d) :
    Continuous (fun q : X × U.RC k p ρ => StabilizerDisintegration.HC.mulC (d q.1) q.2) := by
  unfold StabilizerDisintegration.HC.mulC StabilizerDisintegration.HC.kap StabilizerDisintegration.HC.skc
  have hc1 : Continuous (fun q : X × U.RC k p ρ => (Matrix.of (d q.1).1 : Matrix (Fin (2 * ρ + k + 1)) (Fin p) ℂ)) :=
    (hd.comp continuous_fst).fst
  have hc2 : Continuous (fun q : X × U.RC k p ρ => (Matrix.of q.2.1 : Matrix (Fin (2 * ρ + k + 1)) (Fin p) ℂ)) :=
    continuous_snd.fst
  have hM : Continuous (fun q : X × U.RC k p ρ => (1 / 2 : ℂ) • ((Matrix.of q.2.1)ᴴ * Hpk k ρ *
      Matrix.of (d q.1).1 - (Matrix.of (d q.1).1)ᴴ * Hpk k ρ * Matrix.of q.2.1)) := by
    have h1 := ((hc2.matrix_conjTranspose).matrix_mul (continuous_const (y := Hpk k ρ))).matrix_mul hc1
    have h2 := ((hc1.matrix_conjTranspose).matrix_mul (continuous_const (y := Hpk k ρ))).matrix_mul hc2
    exact (h1.sub h2).const_smul (1 / 2 : ℂ)
  refine Continuous.prodMk ((continuous_fst.comp (hd.comp continuous_fst)).add continuous_snd.fst) ?_
  refine ((continuous_snd.comp (hd.comp continuous_fst)).add continuous_snd.snd).add (Continuous.prodMk ?_ ?_)
  · exact continuous_pi fun q => (continuous_apply _).comp ((continuous_apply _).comp hM)
  · exact continuous_pi fun a => Complex.continuous_im.comp ((continuous_apply _).comp ((continuous_apply _).comp hM))
theorem rn_inj {x y : U.RC k p ρ} (h : U.Rn k p ρ x = U.Rn k p ρ y) : x = y :=
  (Formalism.FourierDecayAlt.P.radical_parametrisation k p ρ).1 h
theorem mulC_neg_cancel (d x : U.RC k p ρ) : StabilizerDisintegration.HC.mulC d (StabilizerDisintegration.HC.mulC (-d) x) = x := by
  apply rn_inj
  rw [← StabilizerDisintegration.HC.rn_mul, ← StabilizerDisintegration.HC.rn_mul, ← Matrix.mul_assoc, PBM.rn_mul_neg, Matrix.one_mul]
theorem neg_mulC_cancel (d x : U.RC k p ρ) : StabilizerDisintegration.HC.mulC (-d) (StabilizerDisintegration.HC.mulC d x) = x := by
  have := mulC_neg_cancel (-d) x
  rwa [neg_neg] at this
end rc
section left
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def yA (q : Mt k ρ × Mt k ρ) : B.Mat k ρ :=
  (Hpk k ρ * (Matrix.of q.1 : B.Mat k ρ)ᴴ * Hpk k ρ) * (Hpk k ρ * (Matrix.of q.2 : B.Mat k ρ)ᴴ * Hpk k ρ)
def dOf (d0 : U.RC k p ρ) (q : Mt k ρ × Mt k ρ) : U.RC k p ρ := LeftFubiniLemmas.rcAct (yA q) d0
theorem cont_dOf (d0 : U.RC k p ρ) : Continuous (dOf (k := k) d0) := by
  unfold dOf LeftFubiniLemmas.rcAct yA
  refine Continuous.prodMk ?_ continuous_const
  refine continuous_pi fun v => continuous_pi fun a => ?_
  have hq1 : Continuous (fun q : Mt k ρ × Mt k ρ => (Matrix.of q.1 : B.Mat k ρ)) := continuous_fst
  have hq2 : Continuous (fun q : Mt k ρ × Mt k ρ => (Matrix.of q.2 : B.Mat k ρ)) := continuous_snd
  have h : Continuous (fun q : Mt k ρ × Mt k ρ => ((Hpk k ρ * (Matrix.of q.1 : B.Mat k ρ)ᴴ * Hpk k ρ) *
      (Hpk k ρ * (Matrix.of q.2 : B.Mat k ρ)ᴴ * Hpk k ρ)) * Matrix.of d0.1) :=
    (((continuous_const.matrix_mul hq1.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
      ((continuous_const.matrix_mul hq2.matrix_conjTranspose).matrix_mul continuous_const)).matrix_mul continuous_const
  exact (h.matrix_elem v a)
def shearE (d0 : U.RC k p ρ) : XP k p ρ ≃ᵐ XP k p ρ where
  toFun x := (x.1, StabilizerDisintegration.HC.mulC (-(dOf d0 x.1)) x.2)
  invFun x := (x.1, StabilizerDisintegration.HC.mulC (dOf d0 x.1) x.2)
  left_inv x := by simp only [mulC_neg_cancel]
  right_inv x := by simp only [neg_mulC_cancel]
  measurable_toFun := by
    have := bsRC (k := k) (p := p) (ρ := ρ)
    exact measurable_fst.prodMk (cont_mulC_left (cont_dOf d0).neg |>.measurable)
  measurable_invFun := by
    have := bsRC (k := k) (p := p) (ρ := ρ)
    exact measurable_fst.prodMk (cont_mulC_left (cont_dOf d0) |>.measurable)
variable {Bj : B.RealPlaceData k ρ Wp Wq}
end left
end Formalism.FourierDecayAlt.P.PBQ


