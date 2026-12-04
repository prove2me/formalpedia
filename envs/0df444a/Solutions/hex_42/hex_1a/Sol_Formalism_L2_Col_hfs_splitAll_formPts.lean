-- Prove2me | solution 1 for Formalism.L2.Col.hfs_splitAll_formPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:17:55.042752+00:00
-- url     : https://prove2.me/submissions/aee21ad9-06ac-43a5-98d7-417a7898e49c

import Mathlib
import Definitions.hex_f3.hex_89.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSCoef
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_9f.hex_0e.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HeckeFieldSplit
import Theorems.hex_43.hex_70.Thm_Formalism_L2_Col_hfs_nb
import Theorems.hex_9a.hex_ba.Thm_Formalism_L2_Col_hfs_nbI
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_47.hex_58.Thm_Formalism_L2_Col_CoefFrame_nonempty
import Theorems.hex_1f.hex_36.Thm_Formalism_L2_Col_GSDBC_lift_apply
import Theorems.hex_be.hex_b8.Thm_Formalism_L2_Col_GSDBC_splitOver
import Theorems.hex_b0.hex_d2.Thm_Formalism_L2_Col_heckeD_op_apply
import Theorems.hex_f4.hex_bb.Thm_Formalism_L2_Col_heckeI_op_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


section
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
section FormBC
variable {X : Fields} {L : Type} [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L) {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
private theorem lifts_heckeD_of_nb_map {S : GSD X.K} {S' : GSD L} (b : GSDBC ι S S') (c : DecoPts S X.E n ST SG)
    (c' : DecoPts S' X.E n ST SG) (P : Ideal (𝓞 X.E)) (i : ℕ)
    (hnb : ∀ d', (c'.nb P i d').map b.eD.toEmbedding = c.nb P i (b.eD d')) :
    b.Lifts (heckeD c' P i).op (heckeD c P i).op := by
  intro φ
  apply Subtype.ext
  funext d'
  simp only [heckeD_op_apply, GSDBC.lift_apply, map_sum]
  rw [← hnb d', Finset.sum_map]
  rfl
private theorem lifts_heckeI_of_nbI_map {S : GSD X.K} {S' : GSD L} (b : GSDBC ι S S') (c : DecoPts S X.E n ST SG)
    (c' : DecoPts S' X.E n ST SG) (P : Ideal (𝓞 X.E)) (s : List ℕ)
    (hnb : ∀ d', (c'.nbI P s d').map b.eD.toEmbedding = c.nbI P s (b.eD d')) :
    b.Lifts (heckeI c' P s).op (heckeI c P s).op := by
  intro φ
  apply Subtype.ext
  funext d'
  simp only [heckeI_op_apply, GSDBC.lift_apply, map_sum]
  rw [← hnb d', Finset.sum_map]
  rfl
end FormBC
section Rows
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  {L : Type} [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L)
end Rows
section Fam
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
end Fam
end Formalism.L2.Col
end
end

set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {X : Fields} {L : Type} [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L) {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
    (S0 : Set (HeightOneSpectrum (𝓞 X.E))) [FiniteDimensional X.K (formGSD C Λ).EqFun] (hc : HeckeCommAll (formPts C Λ) S0)
    {p : X.K[X]} (hp : HeckePolyFor (heckeFamAll (formPts C Λ) S0) p) (hsp : (p.map ι).Splits)
    (rho' : UF X.E n →* Module.End L (VV L C.lam)) (pair' : VV L C.lam →ₗ⋆[L] VV L C.lam →ₗ[L] L)
    (Nab' Del' : DecoSet X.E n ST SG → Submodule (𝓞 L) (VV L C.lam))
    (hrho : ∀ γ v, rho' γ (hfsJ ι C.lam v) = hfsJ ι C.lam (C.rho γ v)) :
    SplitOver (heckeFamAll (formPts (X := X.coefExt L ι) ⟨C.lam, rho', pair', Nab', Del'⟩ (Λ.coefMap ι)) S0) := by
  obtain ⟨F⟩ : Nonempty (CoefFrame ι) := CoefFrame.nonempty (ι := ι)
  refine (hfsFormBC ι F C rho' pair' Nab' Del' hrho Λ).splitOver F (heckeFamAll (formPts C Λ) S0) _ ?_ hc hp hsp
  intro x
  cases x with
  | inl x => exact lifts_heckeD_of_nb_map ι _ _ _ x.1.1.asIdeal x.2 (fun d' => hfs_nb ι C _ Λ _ x.1.1.asIdeal x.2 d')
  | inr x => exact lifts_heckeI_of_nbI_map ι _ _ _ x.1.1.asIdeal x.2 (fun d' => hfs_nbI ι C _ Λ _ x.1.1.asIdeal x.2 d')
end Formalism.L2.Col
