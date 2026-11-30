-- Prove2me | Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:51.518764+00:00
-- url     : https://prove2.me/theorems/813339e3-952c-5e7a-91b0-e987137487d2
-- title:
--   Osc Act Monomial Of Unique
-- statement:
--   Definitions and structural lemmas for Osc Act Monomial Of Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/OscActMonomialOfUnique.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_83.hex_9a.Thm_Formalism_BasicNotions_TH_X_mul_pderiv_monomial
import Theorems.hex_1f.hex_bd.Thm_Formalism_BasicNotions_TH_lineEquiv_isLeft
import Theorems.hex_11.hex_d6.Thm_Formalism_BasicNotions_TH_omAct_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2e.hex_c8.Thm_GlobalTheory_FockAlg_isFockIsometry_of_fockData
import Theorems.hex_8b.hex_12.Thm_GlobalTheory_FockSeq_continuous_of_dense
import Theorems.hex_f2.hex_e7.Thm_GlobalTheory_FockSeq_dense_range_emb
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_05.hex_e8.Thm_GlobalTheory_FockSeq_diag_emb_monomial
import Theorems.hex_9a.hex_5a.Thm_GlobalTheory_FockSeq_emb_injective
import Theorems.hex_d5.hex_2b.Thm_GlobalTheory_FockSeq_isFockIsometry_embedding
import Theorems.hex_7c.hex_af.Thm_GlobalTheory_FockSeq_norm_diag
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FockSeq.diag_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory
open Formalism.BasicNotions.TH MvPolynomial GlobalTheory.FockAlg
open scoped Matrix
namespace Oscillator
variable {P Q : ℕ}
abbrev OscPol (P Q : ℕ) : Type := MvPolynomial (Ix P Q) ℂ
def sgn : Ix P Q → ℤ
  | .inl _ => 1
  | .inr _ => -1
def low (l : Ix P Q) : Module.End ℂ (OscPol P Q) :=
  if l.isLeft then (pderiv l).toLinearMap else LinearMap.mulLeft ℂ (X l)
def rai (l : Ix P Q) : Module.End ℂ (OscPol P Q) :=
  if l.isLeft then LinearMap.mulLeft ℂ (X l) else -(pderiv l).toLinearMap
def unitOp (l l' : Ix P Q) : Module.End ℂ (OscPol P Q) :=
  rai l * low l' + if l = l' then (1 / 2 : ℂ) • 1 else 0
def oscAct (P Q : ℕ) : Mat P Q →ₗ[ℂ] Module.End ℂ (OscPol P Q) :=
  ∑ l, ∑ l', (Matrix.entryLinearMap ℂ ℂ l l').smulRight (unitOp l l')
theorem oscAct_apply (Z : Mat P Q) : oscAct P Q Z = ∑ l, ∑ l', Z l l' • unitOp l l' := by
  simp [oscAct, LinearMap.sum_apply]
theorem oscAct_single (a b : Ix P Q) (c : ℂ) : oscAct P Q (Matrix.single a b c) = c • unitOp a b := by
  simp [oscAct_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, ite_smul]
theorem oscAct_Eab (a b : Ix P Q) : oscAct P Q (Eab a b) = unitOp a b := by
  rw [Eab, oscAct_single, one_smul]
theorem unitOp_inl_inl (i j : Fin P) (f : OscPol P Q) :
    unitOp (.inl i) (.inl j) f = X (.inl i) * pderiv (.inl j) f + if i = j then (1 / 2 : ℂ) • f else 0 := by
  by_cases h : i = j <;> simp [unitOp, rai, low, h]
theorem unitOp_inl_inr (i : Fin P) (j : Fin Q) (f : OscPol P Q) :
    unitOp (.inl i) (.inr j) f = X (.inl i) * (X (.inr j) * f) := by
  simp [unitOp, rai, low]
theorem unitOp_inr_inr (i j : Fin Q) (f : OscPol P Q) :
    unitOp (.inr i) (.inr j) f = -(X (.inr j) * pderiv (.inr i) f) - if i = j then (1 / 2 : ℂ) • f else 0 := by
  by_cases h : i = j
  · subst h
    simp only [unitOp, rai, low, Sum.isLeft_inr, Bool.false_eq_true, if_false, if_true]
    change -(pderiv (.inr i) ((X (.inr i) : OscPol P Q) * f)) + (1 / 2 : ℂ) • f = _
    rw [Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
    module
  · simp [unitOp, rai, low, h, Ne.symm h]
theorem unitOp_diag (l : Ix P Q) (α : Ix P Q →₀ ℕ) :
    unitOp l l (monomial α 1) = ((sgn l : ℂ) * (((α l : ℕ) : ℂ) + 1 / 2)) • monomial α 1 := by
  rcases l with i | i
  · rw [unitOp_inl_inl, Formalism.BasicNotions.TH.X_mul_pderiv_monomial]; simp [sgn, add_smul]
  · rw [unitOp_inr_inr, Formalism.BasicNotions.TH.X_mul_pderiv_monomial]; simp [sgn, add_smul, sub_eq_add_neg, add_comm]
section Adjoint
variable {σ H : Type} [DecidableEq σ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
end Adjoint
section AdjointAct
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : OscPol P Q →ₗ[ℂ] H}
end AdjointAct
section Lines
variable {p q r s : ℕ}
def renum (p q r s : ℕ) : Pol p q r s ≃ₐ[ℂ] OscPol (p * r + q * s) (p * s + q * r) :=
  renameEquiv ℂ (lineEquiv p q r s)
theorem renum_lowB (l : Ln p q r s) (f : Pol p q r s) :
    renum p q r s (lowB l f) = low (lineEquiv p q r s l) (renum p q r s f) := by
  simp only [lowB, low, lineEquiv_isLeft, renum]
  split_ifs <;> simp [pderiv_rename (lineEquiv p q r s).injective]
theorem renum_raiB (l : Ln p q r s) (f : Pol p q r s) :
    renum p q r s (raiB l f) = rai (lineEquiv p q r s l) (renum p q r s f) := by
  simp only [raiB, rai, lineEquiv_isLeft, renum]
  split_ifs <;> simp [pderiv_rename (lineEquiv p q r s).injective]
theorem renum_omE (l l' : Ln p q r s) (f : Pol p q r s) :
    renum p q r s (omE l l' f) = unitOp (lineEquiv p q r s l) (lineEquiv p q r s l') (renum p q r s f) := by
  by_cases h : l = l' <;> simp [omE, unitOp, renum_lowB, renum_raiB, h]
theorem renum_omAct (Z : Mat (p * r + q * s) (p * s + q * r)) (f : Pol p q r s) :
    renum p q r s (omAct p q r s (Matrix.reindex (lineEquiv p q r s).symm (lineEquiv p q r s).symm Z) f) =
      oscAct _ _ Z (renum p q r s f) := by
  simp only [omAct_apply, oscAct_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, renum_omE,
    Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
  rw [← (lineEquiv p q r s).sum_comp]
  exact Finset.sum_congr rfl fun l _ => (lineEquiv p q r s).sum_comp
    fun b => Z (lineEquiv p q r s l) b • unitOp (lineEquiv p q r s l) b (renum p q r s f)
end Lines
theorem isFockIsometry_comp_renameEquiv {σ τ H : Type} [DecidableEq σ] [DecidableEq τ] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : MvPolynomial τ ℂ →ₗ[ℂ] H} (h : IsFockIP ι) (e : σ ≃ τ) :
    IsFockIP (ι ∘ₗ (renameEquiv ℂ e).toLinearMap) := fun α β => by
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, renameEquiv_apply, rename_monomial, h _ _,
    (Finsupp.mapDomain_injective e.injective).eq_iff]
  rw [Finsupp.prod_mapDomain_index_inj e.injective]
end Oscillator
open Oscillator
structure Osc (P Q : ℕ) (T0 : GrpData P Q) where

  H : Type
  [nacg : NormedAddCommGroup H]
  [ips : InnerProductSpace ℂ H]
  [cs : CompleteSpace H]

  Om : T0.G →* (H →L[ℂ] H)
  isom : ∀ g x, ‖Om g x‖ = ‖x‖
  cont : ∀ x, Continuous fun g => Om g x

  ι : OscPol P Q →ₗ[ℂ] H
  ι_inj : Function.Injective ι
  dense : Dense (Set.range ι)

  fockIP : ∀ α β, inner ℂ (ι (monomial α 1)) (ι (monomial β 1)) =
    if α = β then α.prod (fun _ k => (k.factorial : ℂ)) else 0

  der : ∀ Z ∈ upq P Q, ∀ f,
    HasDerivAt (fun t : ℝ => Om (T0.expt (t • Z)) (ι f)) (ι (oscAct P Q Z f)) 0
attribute [instance] Osc.nacg Osc.ips Osc.cs
namespace Osc
variable {P Q : ℕ} {T0 : GrpData P Q}
def toURep (O : Osc P Q T0) : URep T0 where
  H := O.H
  π := O.Om
  isom := O.isom
  cont := O.cont
theorem isFockIP (O : Osc P Q T0) : IsFockIP O.ι := fun α β => by convert O.fockIP α β
section Pair
variable {p q r s : ℕ} {T : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q} {T2 : GrpData r s}
def ofFockData (F : FockData T T1 T2) : Osc _ _ T where
  H := F.H
  Om := F.Om
  isom := F.isom
  cont := F.cont
  ι := F.ι ∘ₗ (renum p q r s).symm.toLinearMap
  ι_inj := F.ι_inj.comp (renum p q r s).symm.injective
  dense := by
    exact F.dense.mono ((renum p q r s).symm.surjective.range_comp F.ι).ge
  fockIP α β := by
    convert isFockIsometry_comp_renameEquiv (isFockIsometry_of_fockData F) (lineEquiv p q r s).symm α β <;> rfl
  der Z hZ f := by
    obtain ⟨g, rfl⟩ := (renum p q r s).surjective f
    simpa [← renum_omAct] using F.der Z hZ g
def toFockData (O : Osc _ _ T) (emb : T1.G × T2.G →* T.G)
    (emb_cov : ∀ g h, ((T.cov (emb (g, h)) : GL _ ℂ) : Mat (p * r + q * s) (p * s + q * r)) =
      Matrix.reindex (lineEquiv p q r s) (lineEquiv p q r s)
        (Matrix.kroneckerMap (· * ·) ((T1.cov g : GL _ ℂ) : Mat p q) ((T2.cov h : GL _ ℂ) : Mat r s)))
    (emb_sq : ∀ g h, T.sq (emb (g, h)) = T1.sq g ^ (r + s) * T2.sq h ^ (p + q)) : FockData T T1 T2 where
  H := O.H
  Om := O.Om
  isom := O.isom
  cont := O.cont
  ι := O.ι ∘ₗ (renum p q r s).toLinearMap
  ι_inj := O.ι_inj.comp (renum p q r s).injective
  dense := by
    exact O.dense.mono ((renum p q r s).surjective.range_comp O.ι).ge
  fockIP α β := by
    convert isFockIsometry_comp_renameEquiv O.isFockIP (lineEquiv p q r s) α β <;> rfl
  der Z hZ f := by
    simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, renum_omAct] using O.der Z hZ _
  emb := emb
  emb_cov := emb_cov
  emb_sq := emb_sq
end Pair
section RankOne
variable [Unique (Ix P Q)]
def expo (α : Ix P Q →₀ ℕ) : ℤ := sgn (default : Ix P Q) * (2 * α default + 1)
theorem oscAct_monomial_of_unique (Z : Mat P Q) (α : Ix P Q →₀ ℕ) (c : ℂ) :
    oscAct P Q Z (monomial α c) = ((expo α : ℂ) * (Z.trace / 2)) • monomial α c := by
  have e : (monomial α c : OscPol P Q) = c • monomial α 1 := by simp [smul_monomial]
  rw [e, map_smul, smul_comm, oscAct_apply, Fintype.sum_unique, Fintype.sum_unique, LinearMap.smul_apply,
    unitOp_diag, smul_smul (Z _ _), Matrix.trace, Fintype.sum_unique, expo]
  congr 2
  simp; ring
theorem norm_sq_zpow (g : T0.G) (α : Ix P Q →₀ ℕ) : ‖((T0.sq g : ℂˣ) : ℂ) ^ expo α‖ = 1 := by
  rw [norm_zpow, RealPar.Cover.norm_sq, one_zpow]
def rankOneRep (T0 : GrpData P Q) : T0.G →* (FockSeq.L2 (Ix P Q) →L[ℂ] FockSeq.L2 (Ix P Q)) where
  toFun g := FockSeq.diag (fun α => ((T0.sq g : ℂˣ) : ℂ) ^ expo α) (norm_sq_zpow g)
  map_one' := by ext x α; simp
  map_mul' g h := by ext x α; simp [mul_zpow, mul_assoc]
theorem rankOneRep_monomial (g : T0.G) (α : Ix P Q →₀ ℕ) (c : ℂ) :
    rankOneRep T0 g (FockSeq.emb _ (monomial α c)) =
      ((T0.sq g : ℂˣ) : ℂ) ^ expo α • FockSeq.emb _ (monomial α c) :=
  FockSeq.diag_emb_monomial _ (norm_sq_zpow g) α c
def rankOne (T0 : GrpData P Q) : Osc P Q T0 where
  H := FockSeq.L2 (Ix P Q)
  Om := rankOneRep T0
  isom g := FockSeq.norm_diag _ (norm_sq_zpow g)
  cont := by
    refine FockSeq.continuous_of_dense _ (fun g => FockSeq.norm_diag _ (norm_sq_zpow g)) FockSeq.dense_range_emb ?_
    rintro _ ⟨f, rfl⟩
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => simpa only [map_add] using hf.fun_add hg
    | monomial α c =>
      simp only [rankOneRep_monomial]
      exact (RealPar.Cover.continuous_sq.zpow₀ _ fun g => .inl (T0.sq g).ne_zero).smul continuous_const
  ι := FockSeq.emb _
  ι_inj := FockSeq.emb_injective
  dense := FockSeq.dense_range_emb
  fockIP α β := by convert FockSeq.isFockIsometry_embedding α β
  der Z hZ f := by
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg =>
      simp only [map_add]
      exact @HasDerivAt.fun_add ℝ _ _ _ NormedSpace.complexToReal _ _ _ _ _ hf hg
    | monomial α c =>
      simp only [rankOneRep_monomial, oscAct_monomial_of_unique, map_smul]
      have h1 := RealPar.Cover.hasDerivAt_sq (T := T0) hZ
      have h2 := (hasDerivAt_zpow (expo α) ((T0.sq (T0.expt ((0 : ℝ) • Z)) : ℂˣ) : ℂ)
        (.inl (Units.ne_zero _))).scomp (0 : ℝ) h1
      refine (h2.smul_const _).congr_deriv ?_
      simp [T0.expt_zero, mul_comm]
end RankOne
instance uniqueIxOneZero : Unique (Ix 1 0) := ⟨⟨.inl 0⟩, by rintro (i | i); exacts [congrArg _ (Subsingleton.elim _ _), i.elim0]⟩
instance uniqueIxZeroOne : Unique (Ix 0 1) := ⟨⟨.inr 0⟩, by rintro (i | i); exacts [i.elim0, congrArg _ (Subsingleton.elim _ _)]⟩
def circlePos : Osc 1 0 (DetSqrtCover.grpOf 1 0 MeasureTheory.Measure.haar) := rankOne _
def circleNeg : Osc 0 1 (DetSqrtCover.grpOf 0 1 MeasureTheory.Measure.haar) := rankOne _
example (T0 : GrpData 1 0) (g : T0.G) (k : ℕ) :
    (rankOne T0).Om g ((rankOne T0).ι (monomial (Finsupp.single (.inl 0) k) 1)) =
      ((T0.sq g : ℂˣ) : ℂ) ^ (2 * k + 1 : ℤ) • (rankOne T0).ι (monomial (Finsupp.single (.inl 0) k) 1) := by
  have h : expo (Finsupp.single (Sum.inl 0 : Ix 1 0) k) = 2 * k + 1 := by
    change (1 : ℤ) * (2 * (Finsupp.single (Sum.inl 0 : Ix 1 0) k (.inl 0) : ℕ) + 1) = _
    simp
  exact h ▸ rankOneRep_monomial g (Finsupp.single (.inl 0) k) 1
example : oscAct 0 1 (Eab (.inr 0) (.inr 0)) 1 = (-(1 / 2) : ℂ) • 1 := by
  rw [oscAct_Eab, unitOp_inr_inr]; simp
example : oscAct 1 1 (Eab (.inl 0) (.inr 0)) 1 = X (.inl 0) * X (.inr 0) := by
  rw [oscAct_Eab, unitOp_inl_inr, mul_one]
end Osc
end GlobalTheory
open Formalism.BasicNotions Formalism.BasicNotions.TH
namespace GlobalTheory.Mem.Osc
def oscillatorLowering {P Q : ℕ} (l : Ix P Q) : Module.End ℂ (MvPolynomial (Ix P Q) ℂ) :=
  if l.isLeft then (MvPolynomial.pderiv l).toLinearMap else LinearMap.mulLeft ℂ (MvPolynomial.X l)
def oscillatorRaising {P Q : ℕ} (l : Ix P Q) : Module.End ℂ (MvPolynomial (Ix P Q) ℂ) :=
  if l.isLeft then LinearMap.mulLeft ℂ (MvPolynomial.X l) else -(MvPolynomial.pderiv l).toLinearMap
def oscillatorMatrixUnit {P Q : ℕ} (l l' : Ix P Q) : Module.End ℂ (MvPolynomial (Ix P Q) ℂ) :=
  oscillatorRaising l * oscillatorLowering l' + if l = l' then (1 / 2 : ℂ) • 1 else 0
def omAct0 (P Q : ℕ) : Mat P Q →ₗ[ℂ] Module.End ℂ (MvPolynomial (Ix P Q) ℂ) :=
  ∑ l, ∑ l', (Matrix.entryLinearMap ℂ ℂ l l').smulRight (oscillatorMatrixUnit l l')
structure Fock (σ : Type) [DecidableEq σ] where
  H : Type
  [nacg : NormedAddCommGroup H]
  [ips : InnerProductSpace ℂ H]
  [cs : CompleteSpace H]
  ι : MvPolynomial σ ℂ →ₗ[ℂ] H
  ι_inj : Function.Injective ι
  dense : Dense (Set.range ι)
  fockIP : ∀ α β, inner ℂ (ι (MvPolynomial.monomial α 1)) (ι (MvPolynomial.monomial β 1)) =
    if α = β then α.prod (fun _ k => (k.factorial : ℂ)) else 0
attribute [instance] Fock.nacg Fock.ips Fock.cs
structure IsOsc {P Q : ℕ} (T0 : GrpData P Q) (F : Fock (Ix P Q)) (Om : T0.G →* (F.H →L[ℂ] F.H)) : Prop where
  isom : ∀ g x, ‖Om g x‖ = ‖x‖
  cont : ∀ x, Continuous fun g => Om g x
  der : ∀ Z ∈ upq P Q, ∀ f, HasDerivAt (fun t : ℝ => Om (T0.expt (t • Z)) (F.ι f)) (F.ι (omAct0 P Q Z f)) 0
def HasCoeff {σ : Type} [DecidableEq σ] (F : Fock σ) (v : F.H) (c : MvPowerSeries σ ℂ) : Prop :=
  ∀ α, inner ℂ (F.ι (MvPolynomial.monomial α 1)) v = α.prod (fun _ k => (k.factorial : ℂ)) * MvPowerSeries.coeff α c
def expPS {σ : Type} (q : MvPolynomial σ ℂ) : MvPowerSeries σ ℂ :=
  fun α => ∑ n ∈ Finset.range (α.degree + 1), MvPolynomial.coeff α (q ^ n) / (n.factorial : ℂ)
def gaussPoly {P Q : ℕ} (A : Matrix (Fin P) (Fin Q) ℂ) (x : Ix P Q → ℂ) : MvPolynomial (Ix P Q) ℂ :=
  ∑ i, ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) +
    ∑ l, MvPolynomial.C (x l) * MvPolynomial.X l
section Bridge
open MvPolynomial GlobalTheory.Oscillator
variable {P Q : ℕ} {T0 : GrpData P Q}
theorem matrixUnitOperator_eq (l l' : Ix P Q) : oscillatorMatrixUnit l l' = unitOp l l' := rfl
def seqFock (σ : Type) [DecidableEq σ] : Fock σ where
  H := FockSeq.L2 σ
  ι := FockSeq.emb σ
  ι_inj := FockSeq.emb_injective
  dense := FockSeq.dense_range_emb
  fockIP α β := by convert FockSeq.isFockIsometry_embedding α β
instance instInhabitedFock (σ : Type) [DecidableEq σ] : Inhabited (Fock σ) := ⟨seqFock σ⟩
def fockOf (O : GlobalTheory.Osc P Q T0) : Fock (Ix P Q) where
  H := O.H
  ι := O.ι
  ι_inj := O.ι_inj
  dense := O.dense
  fockIP := O.fockIP
theorem isOsc_fockOf (O : GlobalTheory.Osc P Q T0) : IsOsc T0 (fockOf O) O.Om :=
  ⟨O.isom, O.cont, O.der⟩
def IsOsc.toOsc {F : Fock (Ix P Q)} {Om : T0.G →* (F.H →L[ℂ] F.H)} (h : IsOsc T0 F Om) : GlobalTheory.Osc P Q T0 where
  H := F.H
  Om := Om
  isom := h.isom
  cont := h.cont
  ι := F.ι
  ι_inj := F.ι_inj
  dense := F.dense
  fockIP := F.fockIP
  der := h.der
example : oscillatorMatrixUnit (P := 1) (Q := 1) (.inl 0) (.inr 0) 1 = X (.inl 0) * X (.inr 0) := by
  rw [matrixUnitOperator_eq, unitOp_inl_inr, mul_one]
example : oscillatorMatrixUnit (P := 1) (Q := 1) (.inr 0) (.inr 0) 1 = (-(1 / 2) : ℂ) • 1 := by
  rw [matrixUnitOperator_eq, unitOp_inr_inr]; simp
end Bridge
end GlobalTheory.Mem.Osc
end


