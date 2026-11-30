-- Prove2me | Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
-- name    : Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:32:18.740515+00:00
-- url     : https://prove2.me/theorems/174ca1e2-9414-4eb6-9362-23b412df32c0
-- title:
--   Weight Degree Sizes
-- statement:
--   Definitions and structural lemmas for Weight Degree Sizes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightDegreeSizes.lean

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_02.hex_6c.Thm_Formalism_HC_Frame_tau1_mem_Psi
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace Formalism.MainNotions.WeightDegreeSizes
section PartG
open Formalism.BasicNotions Formalism.BasicNotions.DV
def IsTopAt (D : D7) (τ : D.what₂.Tau) (t : D.host.TT) : Prop :=
  (D.eTau τ : D.R.GG) = D.R.tau1 t
def NotTop (D : D7) (τ : D.what₂.Tau) : Prop := (D.eTau τ : D.R.GG) ∉ D.host.topPlaces
def TrueWeightDegreeBound (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ u τ, (∀ t, IsTopAt D τ t →
      |((D.fm u).deg τ : ℝ) - (L.aT t : ℝ)| ≤ C * (L.sc.b' + L.Sc + (D.R.m : ℝ) * L.etaSz + (D.R.N D.R.m : ℝ))) ∧
    (NotTop D τ → |((D.fm u).deg τ : ℝ)| ≤ C * (L.Sc + (D.R.m : ℝ) * L.etaSz + (D.R.N D.R.m : ℝ)))
open Classical in

def D1 (D : D7) (L : SizeData₂ D) (τ : D.what₂.Tau) : ℝ :=
  L.Sc + (D.R.m : ℝ) * L.etaSz + if NotTop D τ then 0 else L.sc.b'
def OrthonormalFrameNormBound (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ u τ, (D.fm u).beOn τ ^ 2 ≤
    Real.exp (C * ((D.R.N D.R.m : ℝ) * D1 D L τ + (D.R.N D.R.m : ℝ) ^ 2) * L.La)
def LogLevelPrimeBound (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ C * (D.R.m : ℝ) * L.sc.L
def OrthoNormProductBound (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ u, Formalism.MainNotions.product_first_zeroth_parts.ptB D u ≤ Real.exp (SZbP D L C u)
theorem OrthoNormProductBound.log {D : D7} {L : SizeData₂ D} {C : ℝ} (h : OrthoNormProductBound D L C) (u : D.what₂.Word)
    (h0 : 0 < Formalism.MainNotions.product_first_zeroth_parts.ptB D u) : Real.log (Formalism.MainNotions.product_first_zeroth_parts.ptB D u) ≤ SZbP D L C u :=
  (Real.log_le_iff_le_exp h0).2 (h u)
def OrthoNormBoundUniform : Prop :=
  ∀ C1 C2 C3 : ℝ, ∃ C : ℝ, ∀ (D : D7) (L : SizeData₂ D), L.sc.L ≤ L.La →
    TrueWeightDegreeBound D L C1 → OrthonormalFrameNormBound D L C2 → LogLevelPrimeBound D L C3 → OrthoNormProductBound D L C
section Proof
open Formalism.FrobeniusOrbits
theorem tau1_mem_Psi (φ : Formalism.HC.Frame) (t : φ.A) : φ.tau1 t ∈ φ.Psi := φ.tau1_mem_Psi t
def tauOfTop (D : D7) (t : D.host.TT) : D.what₂.Tau := D.eTau.symm ⟨D.R.tau1 t, tau1_mem_Psi _ _⟩
end Proof
def familyOrthoNormBound {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, OrthoNormProductBound (Fm.D x i) (Fm.L x i) C
def AdmSZPF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  (∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, TrueWeightDegreeBound (Fm.D x i) (Fm.L x i) C) ∧
  (∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, OrthonormalFrameNormBound (Fm.D x i) (Fm.L x i) C) ∧
  (∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LogLevelPrimeBound (Fm.D x i) (Fm.L x i) C)
def FamilyOrthoNormBound {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop := AdmSZPF Fm → familyOrthoNormBound Fm
end PartG
section PartA
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators
variable {D : D7}
def ConclusionZ (D : D7) (L : SizeData₂ D) : Prop := L.ZeroAbove
def Ovr (D : D7) (p : ℕ) (S : Finset D.what₂.places.Pl) : Prop := ∀ w, w ∈ S ↔ D.what₂.places.resChar w = p
def sumA (L : SizeData₂ D) : ℝ := ∑ t : D.host.TT, (L.aT t : ℝ)
open Classical in

def C2atG (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ (i : Fin 2) u, ∀ j ∈ SizeData₂.lifts D,
    |(∑ w ∈ L.supp.filter (fun w => D.what₂.places.resChar w = D.host.g i), SizeData₂.sz w (L.E u j w)) -
      sumA L * Real.log (D.host.g i : ℝ)| ≤ C * L.B0
def C2off (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ u, ∀ j ∈ SizeData₂.lifts D,
    ∑ w ∈ L.supp.filter (fun w => D.what₂.places.resChar w ∉ L.gTypes), |SizeData₂.sz w (L.E u j w)| ≤ C * L.B0
def IsotypicRank (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop := LocalQuadraticParts.adm11 D L C
def NormDecompositionCond (D : D7) (X : ErrX D) : Prop :=
  ∀ (i : Fin 2) u, ∀ j ∈ SizeData₂.lifts D, ∀ S : Finset D.what₂.places.Pl, Ovr D (D.host.g i) S →
    ∑ w ∈ S, SizeData₂.sz w (vNN X i u j w) = (∑ τ : D.what₂.Tau, nuAbs D u j τ) * Real.log (D.host.g i : ℝ)
def LevelPrimeNotTypePrime (D : D7) : Prop := ∀ u (i : Fin 2), D.host.g i ≠ (D.mem u).A.T
def errG (L : SizeData₂ D) (C : ℝ) (j : ℕ) : ℝ :=
  2 * (∑ τ : D.what₂.Tau, wj D j τ) +
    C * ((D.R.f : ℝ) * ((D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * D.R.t * L.etaSz + (D.R.k : ℝ) * Nm D) +
      (D.host.TT.card : ℝ) * L.sc.b' / L.sc.x)
def DegreeCountBound (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ u, ∀ j ∈ SizeData₂.lifts D,
    |(∑ τ : D.what₂.Tau, nuAbs D u j τ) - (fockDeg D j : ℝ) - sumA L| ≤ errG L C j
def TypePrimeSizeBound (D : D7) (L : SizeData₂ D) (c : ErrC) (Cd C : ℝ) : Prop :=
  ∀ (i : Fin 2) u, ∀ j ∈ SizeData₂.lifts D,
    (errG L Cd j + 2 * (padicValNat (D.host.g i) (D.mem u).C.DGam : ℝ) +
      2 * (c.g * (D.R.f : ℝ) * (Nm D ^ 2 + (D.R.m : ℝ) ^ 2 * L.etaSz))) *
        Real.log (D.host.g i : ℝ) ≤ C * L.B0
open Classical in

def EatCI (L : SizeData₂ D) (K : Consts) (c : ErrC) (j p : ℕ) : ℝ :=
  if IsResidueClassZero D p ∧ hP D p = 0 then EatC L c j p else EatI L K c j p
def LevelPrimeBudget (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop := ∀ u, Formalism.MainNotions.product_first_zeroth_parts.WeightBudgetBound D u L C
def StabiliserLogBound (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop := ∀ u, 2 * Real.log ((D.mem u).C.DGam : ℝ) ≤ C * L.B0
def DiscriminantOffsetBound (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, 2 * Real.log (D.host.d : ℝ) * |EatD D j| ≤ C * L.B0
def InertPrimeLossBound (D : D7) (L : SizeData₂ D) (K : Consts) (c : ErrC) (C : ℝ) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ (IsResidueClassZero D p ∨ IsSg D p) ∧ (p : ℝ) ≤ L.sc.X'' D.R.n) →
    ∑ p ∈ P, 2 * Real.log (p : ℝ) * |EatCI L K c j p| ≤ C * L.B0
open Classical in

def hOff (L : SizeData₂ D) (K : Consts) (c : ErrC) (u : D.what₂.Word) (j p : ℕ) : ℝ :=
  (padicValNat p (D.mem u).C.DGam : ℝ) + (if D.host.cls p = PrimeClass.ramD then |EatD D j| else 0) +
    (if (IsResidueClassZero D p ∨ IsSg D p) ∧ (p : ℝ) ≤ L.sc.X'' D.R.n then |EatCI L K c j p| else 0)
def SecondComplementInputs (D : D7) (L : SizeData₂ D) (X : ErrX D) (K : Consts) (c : ErrC) (Cdeg Cg CT CG Cd CI : ℝ) : Prop :=
  LevelPrimeNotTypePrime D ∧ NormDecompositionCond D X ∧ DegreeCountBound D L Cdeg ∧ TypePrimeSizeBound D L c Cdeg Cg ∧ LevelPrimeBudget D L CT ∧ StabiliserLogBound D L CG ∧
    DiscriminantOffsetBound D L Cd ∧ InertPrimeLossBound D L K c CI
def FamilySecondComplementInputs {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∃ Cdeg Cg CT CG Cd CI x0 : ℝ, 0 ≤ Cg ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x,
    SecondComplementInputs (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX Fm.GK Fm.cX.err Cdeg Cg CT CG Cd CI
def familySecondComplement {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, IsotypicRank (Fm.D x i) (Fm.L x i) C
end PartA
section PartB
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
def PairAtT (D : D7) (Dx : DivX D) (T : TwForms D) : Prop :=
  DGamDef D → (∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w = (D.mem u).A.T →
    ∀ z ∈ locW D.what₂.places w ((D.fm u).lat D.R.m).L,
    ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier, F ∈ D.what₂.V0 D.what₂.mu0 →
      ∃ y : D.what₂.LL, D.what₂.embLL y = (D.mem u).P.Ptil ((D.fm u).emb D.R.m z) ((D.eMt u).symm F) ∧
        (y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ))) ∧
  ∀ u μ, μ ≠ D.what₂.mu0 → ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w = (D.mem u).A.T →
    D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ z ∈ locW D.what₂.places w ((T.fm u μ).lat D.R.m).L,
    ∀ F ∈ (D.what₂.Mtilde μ).carrier, F ∈ D.what₂.V0 μ →
      ∃ y : D.what₂.LL, D.what₂.embLL y = (D.PTw u μ).Ptil ((T.fm u μ).emb D.R.m z) ((D.eMtTw u μ).symm F) ∧
        (y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ))
def PairingAtEveryPlace (D : D7) (Dx : DivX D) (T : TwForms D) : Prop := PairInt D Dx T ∧ PairAtT D Dx T
def MemberChainIntegral (D : D7) : Prop := ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u
def TwistedChainIntegral (D : D7) (T : TwForms D) : Prop :=
  ∀ u μ, μ ≠ D.what₂.mu0 → ∃ h : (T.fm u μ).PRat, (T.fm u μ).PtilIntegral h
def PeriodClassSumWeyl (D : D7) : Prop :=
  DGamDef D → ∀ u, ∀ x ∈ (D.fm u).ptLat.L, ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier, F ∈ D.what₂.V0 D.what₂.mu0 →
    ∃ y : D.what₂.LL, D.what₂.embLL y = (D.mem u).P.period ((D.fm u).ptEmb x) ((D.eMt u).symm F) ∧
      ∀ w : D.what₂.places.Pl, y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ)
def TwistedPeriodIntegral (D : D7) (Dx : DivX D) (T : TwForms D) : Prop :=
  DGamDef D → ∀ u μ, μ ≠ D.what₂.mu0 → ∀ x ∈ (T.fm u μ).ptLat.L, ∀ F ∈ (D.what₂.Mtilde μ).carrier, F ∈ D.what₂.V0 μ →
    ∃ y : D.what₂.LL, D.what₂.embLL y = (D.PTw u μ).period ((T.fm u μ).ptEmb x) ((D.eMtTw u μ).symm F) ∧
      ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w ∉ Dx.Qp μ →
        y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ)
def PairingFromIntegrality (D : D7) (Dx : DivX D) (T : TwForms D) : Prop :=
  MemberChainIntegral D → TwistedChainIntegral D T → PeriodClassSumWeyl D → TwistedPeriodIntegral D Dx T → PairingAtEveryPlace D Dx T
def ValuationAtLevelPrime (D : D7) (Dx : DivX D) (T : TwForms D) : Prop :=
  ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w = (D.mem u).A.T →
    ∀ μ, D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Nlam D u w,
      ColGe T u μ w x (-((D.R.m : ℝ) * EatT D u w))
def LevelPrimeCoprimeStabiliser (D : D7) : Prop := ∀ u, ¬ (D.mem u).A.T ∣ (D.mem u).C.DGam
def LevelPrimeSizes (D : D7) (L : SizeData₂ D) : Prop := ∀ u, Formalism.MainNotions.product_first_zeroth_parts.ETDef D u L
def ServedHasModel {D : D7} {L : SizeData₂ D} (X : Inst D L) (K : Consts) : Prop :=
  ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅ → GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)
def GainLe {D : D7} {L : SizeData₂ D} (X : Inst D L) (K : Consts) : Prop :=
  ∀ (w : D.what₂.places.Pl), ∀ j ∈ SizeData₂.lifts D, L.gainD j w ≤ gainS X K (D.what₂.places.resChar w) j
def NuInM (D : D7) (L : SizeData₂ D) : Prop :=
  ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T → LocLe (D.plEq w) 0 (L.NuLat u) (MramL D u)
def ValuationAtDiscriminant (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D)
    (ce : ErrC) (sp : ℝ) : Prop := WeilJacquetShalikaLaw.LossAtDiscriminant D L K Dx T lev Xe ce sp
def UniformRadiusLetters (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D)
    (ce : ErrC) (sp : ℝ) : Prop := WeilJacquetShalikaLaw.MediumInertPrimeLengthBound D L K Dx T lev Xe ce sp
def L2BoundAlt (D : D7) (L : SizeData₂ D) : Prop := Formalism.MainNotions.LocalQuadraticParts.adm2 D L
def FourthComplement (D : D7) (L : SizeData₂ D) : Prop := Formalism.MainNotions.LocalQuadraticParts.adm12 D L
variable {D : D7} {L : SizeData₂ D}
def PerColSmul (D : D7) : Prop :=
  ∀ u (μ : D.what₂.Tup) (c : ℂ) (φ : D.what₂.Mu u) (F : D.what₂.Amb μ), D.what₂.perCol u μ (c • φ) F = c * D.what₂.perCol u μ φ F
def SgAtG (D : D7) (L : SizeData₂ D) (Xe : ErrX D) (C1 : ℝ) : Prop :=
  ∀ (i : Fin 2) (w : D.what₂.places.Pl), D.what₂.places.resChar w = D.host.g i → ∀ u : D.what₂.Word,
    D.what₂.places.resChar w ≠ (D.mem u).A.T →
      (∑ j ∈ SizeData₂.lifts D, (L.F j w - L.E u j w)) ≤ -(∑ j ∈ Formalism.MainNotions.LiftErrorLocal.lifts D, vNN Xe i u j w) - C1 * Formalism.MainNotions.LiftErrorLocal.errC D L
section Fam
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def familyL2Bound : Prop := ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, L2BoundAlt (Fm.D x i) (Fm.L x i)
def familyFourthComplement : Prop := ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, FourthComplement (Fm.D x i) (Fm.L x i)
def familyPairing : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), PairingAtEveryPlace (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw
def familyPairingInputs : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    MemberChainIntegral (Fm.D x i) ∧ TwistedChainIntegral (Fm.D x i) (Fm.ex x hx i).tw ∧ PeriodClassSumWeyl (Fm.D x i) ∧
      TwistedPeriodIntegral (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw
def FamilyLevelPrimeInputs : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    ValuationAtLevelPrime (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw ∧ LevelPrimeSizes (Fm.D x i) (Fm.L x i) ∧ LevelPrimeCoprimeStabiliser (Fm.D x i) ∧
      ServedHasModel (Fm.Gx x i) Fm.GK
def FamilyPeriodFormCond (C1 C2 : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
    Formalism.MainNotions.LiftErrorLocal.PropositionCLatticeBound (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1 C2
def familySizeBoundAtTypePrime (C1 : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, SgAtG (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1
end Fam
end PartB
section PartC
open Formalism.BasicNotions NumberField
section Arch
variable {D : D7} {T : ThetaX D}
structure LocC (X : ZetaProductPairs.Loc D T) where

  Vc : D.what₂.Word → Type
  [acVc : ∀ u, AddCommGroup (Vc u)]
  [moVc : ∀ u, Module ℂ (Vc u)]

  VD : D.what₂.Word → Type
  [acVD : ∀ u, AddCommGroup (VD u)]
  [moVD : ∀ u, Module ℂ (VD u)]

  ell : ∀ u, Vc u →ₗ[ℂ] VD u →ₗ[ℂ] ℂ

  vOf : ∀ u, X.ArchDat u → Vc u

  TOf : ∀ u, X.ArchDat u → VD u

  ellT_eq : ∀ u da, X.ellT u da = ell u (vOf u da) (TOf u da)

  v_free : ∀ u (v : Vc u) (da : X.ArchDat u), ∃ da', vOf u da' = v ∧ TOf u da' = TOf u da
attribute [instance] LocC.acVc LocC.moVc LocC.acVD LocC.moVD
def Chain (T : ThetaX D) (P : TH.TPar D) (μ : ℕ → T.Chr) (π : Submodule ℂ (T.AF (T.Xs P.t 0)))
    (φ : T.AF (T.Xs P.t 0)) (F : ∀ j : ℕ, T.cusp (T.Ys P.t j))
    (Φ : ∀ j : ℕ, T.Sch (T.Ys P.t (j + 1)) (T.Ys P.t j)) : Prop :=
  CayleySignature.IsMu T P μ ∧ CayleySignature.IsAutRep T _ π ∧ π ≤ T.typeX P 0 ∧ φ ∈ π ∧
  CayleySignature.IsDv T P D.R.m (F D.R.m : T.AF (T.Ys P.t D.R.m)) ∧
  (∀ j : ℕ, j < D.R.m → Φ j ∈ T.fact _ _ ∧ Φ j ∈ T.kfin _ _ ∧
    ((F j : T.cusp (T.Ys P.t j)) : T.AF (T.Ys P.t j)) = CayleySignature.vth T P.t μ j (Φ j) (F (j + 1)) ∧
    CayleySignature.IsDv T P j (F j : T.AF (T.Ys P.t j)))
def ParametersPolynomiallyBounded (T : ThetaX D) : Prop := ∀ u, CayleySignature.Hyp3 T (T.parOf u)
def NonzeroBesselPeriodChain (D : D7) (T : ThetaX D) : Prop := CayleySignature.PointsLemma D T
def UnfoldingAnyLevel (X : ZetaProductPairs.Loc D T) : Prop :=
  ∀ u μ π φ F Φ (pos : T.Pos (T.Xs (T.parOf u).t 0) (T.Ys (T.parOf u).t 0) (T.iXYs (T.parOf u).t 0)),
    Chain T (T.parOf u) μ π φ F Φ → CayleySignature.bB T (T.parOf u).t 0 pos 0 φ (F 0) ≠ 0 →
    ∃ Xp Yp : ℂ, Xp ≠ 0 ∧ ∀ da, X.ellT u da * Xp = X.Au u da * Yp
def LinearFormNonzero {X : ZetaProductPairs.Loc D T} (Y : LocC X) : Prop := ∀ u, Y.ell u ≠ 0
def ThetaOntoKFinite {X : ZetaProductPairs.Loc D T} (Y : LocC X) : Prop := ∀ u, Submodule.span ℂ (Set.range (Y.TOf u)) = ⊤
def ArchimedeanNonvanishing (X : ZetaProductPairs.Loc D T) : Prop := Formalism.MainNotions.InnerProductFormulaField.ArchimedeanFactorNonvanishing D T X
def AdmArch {X : ZetaProductPairs.Loc D T} (Y : LocC X) : Prop :=
  NonzeroBesselPeriodChain D T ∧ ParametersPolynomiallyBounded T ∧ UnfoldingAnyLevel X ∧ LinearFormNonzero Y ∧ ThetaOntoKFinite Y
def ArchimedeanFromInputs {X : ZetaProductPairs.Loc D T} (Y : LocC X) : Prop := AdmArch Y → ArchimedeanNonvanishing X
end Arch
section Rat
variable (D : D7)
def RationalMapValues : Prop :=
  ∀ u (φ : (D.div.Nu u).V) (x : D.div.RR.V), ∃ y : D.what₂.LL, D.what₂.embLL y = D.what₂.Bu u (D.jN u φ) (D.jEE x)
def BkDef : Prop :=
  ∀ u (φ : (D.div.Nu u).V) (x : D.div.RR.V) (y : D.what₂.LL),
    D.what₂.embLL y = D.what₂.Bu u (D.jN u φ) (D.jEE x) → D.div.Bk u φ x = y
def RationalFormOfMap : Prop := D.BuRational
def PeriodRationalReference : Prop :=
  ∀ (u : D.what₂.Word), ∀ y ∈ (D.fm u).ramL, ∀ φ : D.what₂.Mu u,
    ((D.eMu u φ : (D.mem u).A.Mram) : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) = (D.fm u).emb 0 y →
    ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier, ∃ x : D.what₂.LL, D.what₂.embLL x = D.what₂.perCol u D.what₂.mu0 φ F
def ExistsIntegralPlace (Z : DivX D) : Prop := ∀ u, ∃ w, ZetaProductPairs.IntPlace Z u D.what₂.mu0 w
def EEFormDef : Prop := Set.range D.jEE ⊆ AbsolutelyIrreducibleSpan.llSpan D.what₂.embLL (D.what₂.RRset D.what₂.mu0)
def AdmBuRat : Prop := PeriodRationalReference D ∧ EEFormDef D ∧ Rows.BuDef D.what₂
def RationalMapFromInputs : Prop := AdmBuRat D → RationalMapValues D
def RationalMapDefined : Prop := AdmBuRat D → BkDef D → RationalFormOfMap D
end Rat
section C5
variable {D : D7} {T : ThetaX D}
def ScalarUnitaryRows (D : D7) : Prop := LocalQuadraticParts.adm13 D
def FifthComplementInputs (Z : DivX D) (X : ZetaProductPairs.Loc D T) : Prop :=
  ZetaProductPairs.MultiplicityOneWithZeta X ∧ ZetaProductPairs.ExchangeOfPositions X ∧ InnerProductFormulaField.PointsLemma D Z ∧ Rows.BuDefQ D.what₂ ∧ ZetaProductPairs.ZeDef X ∧ ArchimedeanNonvanishing X
def FifthComplementFromInputs (Z : DivX D) (X : ZetaProductPairs.Loc D T) : Prop := FifthComplementInputs Z X → ScalarUnitaryRows D
end C5
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ZetaProductPairs.Loc (Fm.D x i) (Fm.ex x hx i).th)
def familyArchimedeanNonvanishing : Prop := ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ArchimedeanNonvanishing (XF x hx i)
def AdmArchF (YF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LocC (XF x hx i)) : Prop :=
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), AdmArch (YF x hx i)
def familyFifthComplement : Prop := ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LocalQuadraticParts.adm13 (Fm.D x i)
def familyRationalMap : Prop := ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, (Fm.D x i).BuRational
end Family
end PartC
section PartE
open Formalism.BasicNotions NumberField IsDedekindDomain
structure LocE (D : D7) where

  mY : D.what₂.FT → ℕ

  mW : ℕ → D.what₂.FT → ℕ

  smallLevelDimension : D.what₂.FT → ℕ
section Lat
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
end Lat
def Lmu (D : D7) (μ : D.what₂.Tup) : Submodule (𝓞 D.what₂.LL) D.div.RR.V :=
  Submodule.span (𝓞 D.what₂.LL) {y | D.jEE y ∈ D.what₂.RRset μ}
def IsFullL (D : D7) (A : Submodule (𝓞 D.what₂.LL) D.div.RR.V) : Prop :=
  A.FG ∧ Submodule.span D.what₂.LL (A : Set D.div.RR.V) = ⊤
def InRR (D : D7) (μ : D.what₂.Tup) : Prop := LocalQuadraticParts.UsedT D μ
def TwFin (D : D7) : Prop := {w | D.what₂.muAt w ≠ D.what₂.mu0}.Finite
def TuplesInRowRangeAll (D : D7) : Prop := ∀ μ, InRR D μ → D.what₂.RRset μ ⊆ Set.range D.jEE
def IotaSurjective (D : D7) : Prop :=
  ∀ μ, InRR D μ → Function.Surjective ((D.what₂.iota μ).domRestrict (D.what₂.Qsp μ))
def FullRowLattices (D : D7) : Prop := ∀ μ, InRR D μ → IsFullL D (Lmu D μ)
def FullLatticesFromInputs (D : D7) : Prop := TuplesInRowRangeAll D → IotaSurjective D → Rows.AIntegral D.what₂ → FullRowLattices D
def RowLatticeFull (D : D7) : Prop := D.RRFull
def RowRankFromLattices (D : D7) : Prop := DV.RRDef D → TwFin D → FullRowLattices D → RowLatticeFull D
section Form
variable {K : Type} [Field K] {σ : K →+* ℂ} {V : Type} [AddCommGroup V] [Module K V]
  {E : Type} [AddCommGroup E] [Module ℂ E] {ι : Type} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι K V) (j : V →ₛₗ[σ] E)
end Form
section Side
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
def LmuS (μ : D.what₂.Tup) : Submodule (𝓞 D.what₂.LL) S.RR.V :=
  Submodule.span (𝓞 D.what₂.LL) {y | S.jEE y ∈ S.RRset μ}
def TuplesInRowRange : Prop := ∀ μ, InRR D μ → S.RRset μ ⊆ Set.range S.jEE
def LevelIotaSurjective : Prop := ∀ μ, InRR D μ → Function.Surjective (S.iotaQ μ)
def FullRowLatticeSide : Prop :=
  ∀ μ, InRR D μ → (LmuS S μ).FG ∧ Submodule.span D.what₂.LL (LmuS S μ : Set S.RR.V) = ⊤
def FullLatticesFromInputsSide : Prop := TuplesInRowRange S → LevelIotaSurjective S → S.AIntegral → FullRowLatticeSide S
end Side
def SmallLevelRowLatticeFull {D : D7} (P : BaseLevelRowSide D) : Prop := P.BaseRowLatticeFull
def RowLatticeRankPos (D : D7) : Prop := 0 < D.div.RR.rank
def SmallLevelExtremalVectors (D : D7) (X : LocE D) : Prop := ∀ π, D.what₂.nRows0 π = X.mY π * X.smallLevelDimension π
def HolomorphicLowestVectors (D : D7) (X : LocE D) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ π, Module.finrank ℂ (D.what₂.isot j π) = X.mW j π * X.smallLevelDimension π
def MultiplicityTransfer (D : D7) (X : LocE D) : Prop := ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ π, X.mW j π = X.mY π
def IsotypicRankTransfer (D : D7) : Prop := Rows.IsotRank D.what₂
def IsotypicInternalDecomp (D : D7) : Prop := Rows.IsotInternal D.what₂
def MjRankSmallLevel (D : D7) (Z : DivX D) : Prop := DV.MjRank D Z
def TypeOccursSmallLevel (D : D7) : Prop := ∀ σ : Fin D.what₂.Drows, 0 < D.what₂.nRows0 (D.what₂.ft σ)
def ThetaEquivariantIdempotent (D : D7) : Prop :=
  ∀ μ, ∀ j ∈ SizeData₂.lifts D, D.what₂.thetaP μ j ∘ₗ D.what₂.eMt μ j = D.what₂.thetaP μ j
def ThetaInIdempotentImage (D : D7) : Prop :=
  ∀ μ, ∀ j ∈ SizeData₂.lifts D, LinearMap.range (D.what₂.thetaT μ j) ≤ LinearMap.range (D.what₂.eMt μ j)
def CentralElementPreserves (D : D7) : Prop :=
  ∀ μ (z : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd))),
    (∀ g, (z : MonoidAlgebra ℂ (G0g D.nd)).coeff g ∈ Set.range D.what₂.phiO) →
    ∀ x ∈ (D.what₂.Mtilde μ).carrier, D.ntypes.cenAmb μ z x ∈ (D.what₂.Mtilde μ).carrier
def CentralIdempotentIntegralAlt (D : D7) : Prop :=
  D.ntypes.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) ∧
  ∀ g, ((D.what₂.restRowsFiniteGroupCard : ℂ) • D.ntypes.e0).coeff g ∈ Set.range D.what₂.phiO
def IdempotentIntegral (D : D7) : Prop := Rows.AIntegral D.what₂
section SideAI
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
def CentralElementPreservesSide : Prop :=
  ∀ μ (z : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd))),
    (∀ g, (z : MonoidAlgebra ℂ (G0g D.nd)).coeff g ∈ Set.range D.what₂.phiO) →
    ∀ x ∈ (S.Mtilde μ).carrier, S.cen μ z x ∈ (S.Mtilde μ).carrier
end SideAI
def SmallIdempotentIntegral {D : D7} (P : BaseLevelRowSide D) : Prop := P.s.AIntegral
section Fam
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def EvE (P : ∀ x, Fm.Ix x → Prop) : Prop := ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, P x i
def familyFullLattices : Prop := EvE Fm fun x i => FullRowLattices (Fm.D x i)
def familyRowLatticeFull : Prop := EvE Fm fun x i => (Fm.D x i).RRFull
def familyRowRankPos : Prop := EvE Fm fun x i => 0 < (Fm.D x i).div.RR.rank
def familyTransfer : Prop := EvE Fm fun x i => Rows.IsotRank (Fm.D x i).what₂ ∧ Rows.IsotInternal (Fm.D x i).what₂
def familyThetaInImage : Prop := EvE Fm fun x i => ThetaInIdempotentImage (Fm.D x i)
def familyIdempotentIntegral : Prop := EvE Fm fun x i => Rows.AIntegral (Fm.D x i).what₂
def familyMjRank : Prop := EvE Fm fun x i => DV.MjRank (Fm.D x i) (Fm.X x i)
def familyTypeOccurs : Prop := EvE Fm fun x i => TypeOccursSmallLevel (Fm.D x i)
def familySmallLevelIntegral : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, (Fm.ex x hx i).p0.s.AIntegral
def FamilyRowRankFromLattices : Prop := familyFullLattices Fm → familyRowLatticeFull Fm
def familySmallFullLattices : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, FullRowLatticeSide (Fm.ex x hx i).p0.s
def familySmallRowLatticeFull : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, (Fm.ex x hx i).p0.BaseRowLatticeFull
end Fam
end PartE
section PartEJ
open Formalism.BasicNotions NumberField IsDedekindDomain
end PartEJ
section PartF
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
def onCore (L : SizeData₂ D) : ℝ :=
  L.sc.L * Real.log (D.R.k : ℝ) * (D.R.m : ℝ) * PDVN.wMax D + (D.R.f : ℝ) * (D.R.m : ℝ) * L.sc.b * Real.log L.sc.x
def JB (L : SizeData₂ D) (CJ A : ℝ) : ℝ :=
  CJ * (D.host.T2.card : ℝ) * (D.R.m : ℝ) * L.sc.b * L.sc.x ^ (2 * L.sc.eps) + A * (D.R.m : ℝ) * L.sc.b
def admJ (L : SizeData₂ D) (X : LocalQuadraticParts.Loc D) (CJ A : ℝ) : Prop :=
  (∀ j w, 0 ≤ X.Jx j w) ∧ ∀ j ∈ SizeData₂.lifts D, ∀ T : Finset D.what₂.places.Pl,
    ∑ w ∈ T, SizeData₂.lwP w * ur D w (X.Jx j w) ≤ JB D L CJ A
def JTie (X : LocalQuadraticParts.Loc D) (J : ℕ → ℕ → ℕ) : Prop := ∀ j w, X.Jx j w = (J j (D.what₂.places.resChar w) : ℝ)
def JSum (L : SizeData₂ D) (J : ℕ → ℕ → ℕ) (CJ A : ℝ) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ n : ℕ, ∑ l ∈ JumpSetsAlt.primesUpTo n, (J j l : ℝ) * Real.log l ≤ JB D L CJ A
def FibreLe : Prop := ∀ (p : ℕ), p.Prime → ∀ S : Finset D.what₂.places.Pl,
  (∀ w ∈ S, D.what₂.places.resChar w = p) → ∑ w ∈ S, SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) ≤ Real.log p
def OntoSizeBound (L : SizeData₂ D) (C Cabs : ℝ) : Prop :=
  onCore D L ≤ C * L.sc.x ^ (Cabs * L.sc.eps) * (L.B0 + L.Nc)
def ExponentSumSize (L : SizeData₂ D) (CJ A C Cabs : ℝ) : Prop :=
  JB D L CJ A ≤ C * L.sc.x ^ (Cabs * L.sc.eps) * (L.B0 + L.Nc)
def admW (L : SizeData₂ D) : Prop := PDVN.wMax D ≤ 2 * (D.R.f : ℝ) * L.sc.b
def OntoBoundFromExponents (L : SizeData₂ D) (X : LocalQuadraticParts.Loc D) (C1 CJ A C C' Cabs : ℝ) : Prop :=
  0 ≤ C1 → PDVN.ONTwJ D L C1 → admJ D L X CJ A → OntoSizeBound D L C Cabs → ExponentSumSize D L CJ A C' Cabs →
    LocalQuadraticParts.ArchimedeanSignatureMatching D L X (C1 * C + C') Cabs
end PartF
section PartF2
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
section Fam
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def familyOntoSize (Cabs : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, OntoSizeBound (Fm.D x i) (Fm.L x i) C Cabs
def familyExponentSumSize (CJ A Cabs : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, ExponentSumSize (Fm.D x i) (Fm.L x i) CJ A C Cabs
end Fam
structure LocF (D : D7) where
  h : ℕ → ℕ
  lam : ℕ → D.what₂.Tau → DomWeight D.R.nV
  sh : ℕ → D.what₂.Tau → JumpSetsAlt.ShapeData
def LiftParameterConditions (L : SizeData₂ D) (Y : LocF D) (A0 : ℝ) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, JumpSetsAlt.S2 D L A0 (Y.h j) L.etaSz L.Sc (LevelStarExponents.h0 L) (LevelStarExponents.lStar L) (Y.lam j) (Y.sh j)
variable {D} in

def InclOk (L : SizeData₂ D) (Z : JumpSetsAlt.Prov D) (Y : LocF D) (j : ℕ) (J : ℕ → ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (c : Z.Lev l) (mt : Ideal (Z.Hk l c)) [mt.IsMaximal],
    JumpSetsAlt.CorIdeal L Z l (Y.h j) c mt (Y.sh j) → JumpSetsAlt.Incl Z l c (Y.lam j) mt (J l)
section IV
open NumberField IsDedekindDomain
def MtO (μ : D.what₂.Tup) (j : ℕ) : Submodule (𝓞 D.what₂.LL) (D.what₂.MtL μ j) :=
  Submodule.span (𝓞 D.what₂.LL) {x | D.what₂.jMt μ j x ∈ (D.what₂.MtLat μ j).carrier}
def MtZ (μ : D.what₂.Tup) (j : ℕ) : Submodule (𝓞 D.what₂.LL) (D.what₂.MtL μ j) :=
  MtO D μ j ⊓ (Idx.TjV D μ j).restrictScalars (𝓞 D.what₂.LL)
def MtDualZ (μ : D.what₂.Tup) (j : ℕ) : Submodule (𝓞 D.what₂.LL) (D.what₂.MtL μ j) where
  carrier := {x | x ∈ Idx.TjV D μ j ∧ ∀ a ∈ MtO D μ j, ∃ c : 𝓞 D.what₂.LL,
    inner ℂ (D.what₂.jMt μ j a) (D.what₂.jMt μ j x) = D.what₂.embLL (c : D.what₂.LL)}
  add_mem' := by
    rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩
    refine ⟨(Idx.TjV D μ j).add_mem hx hy, fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := h1 a ha
    obtain ⟨d, hd⟩ := h2 a ha
    exact ⟨c + d, by rw [map_add, inner_add_right, hc, hd]; simp⟩
  zero_mem' := ⟨(Idx.TjV D μ j).zero_mem, fun a _ => ⟨0, by simp⟩⟩
  smul_mem' := by
    rintro s x ⟨hx, h1⟩
    refine ⟨by rw [Idx.smul_def]; exact (Idx.TjV D μ j).smul_mem _ hx, fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := h1 a ha
    exact ⟨s * c, by rw [Idx.smul_def, LinearMap.map_smulₛₗ, inner_smul_right, hc]; simp⟩
def ixW (w : D.what₂.places.Pl) {μ : D.what₂.Tup} {j : ℕ} (A B : Submodule (𝓞 D.what₂.LL) (D.what₂.MtL μ j)) : ℤ :=
  Formalism.HermitianLatticesTheory.lidx (D.plEq w).asIdeal A B
def IdxAdd : Prop :=
  ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (w : HeightOneSpectrum (𝓞 K)) (A B C : Submodule (𝓞 K) V), A.FG → B.FG → C.FG →
    Submodule.span K (A : Set V) = Submodule.span K (B : Set V) →
    Submodule.span K (B : Set V) = Submodule.span K (C : Set V) →
    Formalism.HermitianLatticesTheory.lidx w.asIdeal A C = Formalism.HermitianLatticesTheory.lidx w.asIdeal A B + Formalism.HermitianLatticesTheory.lidx w.asIdeal B C
def IdxExp : Prop :=
  ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (w : HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) (n : 𝓞 K) (d : ℕ), A.FG → B.FG →
    Submodule.span K (A : Set V) = Submodule.span K (B : Set V) →
    Module.finrank K (Submodule.span K (A : Set V)) = d → n ≠ 0 →
    (∀ x ∈ A, ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • n • x ∈ B) →
    Formalism.HermitianLatticesTheory.lidx w.asIdeal A B ≤ (d : ℤ) * vAdd w (n : K)
def IndexEqualsLatticeIndex : Prop :=
  ∀ μ j w, 1 ≤ j → j ≤ D.R.m → D.what₂.jw μ j w = Idx.jwIdx D μ j w
def EtaLengthDef : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 →
    ur D w (D.what₂.etaJ j w : ℝ) = (ixW D w (Idx.TjL D (D.what₂.muAt w) j) (MtZ D (D.what₂.muAt w) j) : ℝ)
def ProjectionDualCond : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 →
    Idx.TjDual D (D.what₂.muAt w) j = MtDualZ D (D.what₂.muAt w) j
def LatticesOfCommonSpace : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 →
    (Idx.TjL D (D.what₂.muAt w) j).FG ∧ (MtZ D (D.what₂.muAt w) j).FG ∧ (MtDualZ D (D.what₂.muAt w) j).FG ∧
    Submodule.span D.what₂.LL (MtZ D (D.what₂.muAt w) j : Set (D.what₂.MtL (D.what₂.muAt w) j)) = Idx.TjV D (D.what₂.muAt w) j ∧
    Submodule.span D.what₂.LL (MtDualZ D (D.what₂.muAt w) j : Set (D.what₂.MtL (D.what₂.muAt w) j)) = Idx.TjV D (D.what₂.muAt w) j ∧
    Module.finrank D.what₂.LL (Idx.TjV D (D.what₂.muAt w) j) = D.what₂.D0
variable {D}
structure TieIV (Z : JumpSetsAlt.Prov D) (Y : LocF D) where

  lev : ∀ (_j : ℕ) (w : D.what₂.places.Pl), Z.Lev (D.what₂.places.resChar w)

  emb : ∀ w : D.what₂.places.Pl, 𝓞 D.what₂.LL →+* Z.O (D.what₂.places.resChar w)
  emb_w : ∀ w (s : 𝓞 D.what₂.LL), s ∈ (D.plEq w).asIdeal ↔ emb w s ∈ IsLocalRing.maximalIdeal (Z.O (D.what₂.places.resChar w))

  Z0 : ∀ j w, Submodule (Z.Hk (D.what₂.places.resChar w) (lev j w)) (JumpSetsAlt.Frm Z (D.what₂.places.resChar w) (lev j w) (Y.lam j))
  saturated_base : ∀ j w, JumpSetsAlt.Saturated Z (D.what₂.places.resChar w) (lev j w) (Y.lam j) (Z0 j w)

  phi : ∀ j w, MtO D (D.what₂.muAt w) j →+ JumpSetsAlt.Frm Z (D.what₂.places.resChar w) (lev j w) (Y.lam j)
  phi_smul : ∀ j w (s : 𝓞 D.what₂.LL) (x : MtO D (D.what₂.muAt w) j), phi j w (s • x) = emb w s • phi j w x

  phi_nabla : ∀ j w x, phi j w x ∈ JumpSetsAlt.MNsub Z (D.what₂.places.resChar w) (lev j w) (Y.lam j)
  phi_Z : ∀ j w (x : MtO D (D.what₂.muAt w) j),
    (x : D.what₂.MtL (D.what₂.muAt w) j) ∈ Idx.TjV D (D.what₂.muAt w) j ↔ phi j w x ∈ Z0 j w
def HeckeStableBlockSupport (L : SizeData₂ D) {Z : JumpSetsAlt.Prov D} {Y : LocF D} (T : TieIV Z Y) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 →
    ∀ (mt : Ideal (Z.Hk (D.what₂.places.resChar w) (T.lev j w))) [mt.IsMaximal],
      (∃ z ∈ T.Z0 j w, (LocalizedModule.mk z 1 : LocalizedModule mt.primeCompl _) ≠ 0) →
        @JumpSetsAlt.CorIdeal D L Z (D.what₂.places.resChar w) ⟨D.what₂.places.resChar_prime w⟩ (Y.h j) (T.lev j w) mt (Y.sh j)
def dualExp (D : D7) (w : D.what₂.places.Pl) : ℕ :=
  padicValNat (D.what₂.places.resChar w) (D.mem D.u₀).C.DGam +
    (if ∃ i, D.what₂.places.resChar w = D.host.g i then 2 * D.R.f * D.R.N D.R.m ^ 2 else 0)
def DualityUpToStabilisers {Z : JumpSetsAlt.Prov D} {Y : LocF D} (T : TieIV Z Y) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → ∀ x : MtO D (D.what₂.muAt w) j,
    (x : D.what₂.MtL (D.what₂.muAt w) j) ∈ Idx.TjV D (D.what₂.muAt w) j →
    T.phi j w x ∈ JumpSetsAlt.MDsub Z (D.what₂.places.resChar w) (T.lev j w) (Y.lam j) →
    ∃ s : 𝓞 D.what₂.LL, s ∉ (D.plEq w).asIdeal ∧
      s • ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) ^ dualExp D w • (x : D.what₂.MtL (D.what₂.muAt w) j) ∈
        MtDualZ D (D.what₂.muAt w) j
def IndexOk (L : SizeData₂ D) (Z : JumpSetsAlt.Prov D) (Y : LocF D) (j : ℕ) (J : ℕ → ℕ) : Prop :=
  JumpSetsAlt.CorIndex L Z (Y.h j) (Y.lam j) (Y.sh j) J
def AdmIV (L : SizeData₂ D) {Z : JumpSetsAlt.Prov D} {Y : LocF D} (T : TieIV Z Y) : Prop :=
  IdxAdd ∧ IdxExp ∧ IndexEqualsLatticeIndex D ∧ EtaLengthDef D ∧ ProjectionDualCond D ∧ LatticesOfCommonSpace D ∧ HeckeStableBlockSupport L T ∧ DualityUpToStabilisers T
def ExponentIndexAnyExponents (L : SizeData₂ D) (Z : JumpSetsAlt.Prov D) (Y : LocF D) : Prop :=
  ∀ J : ℕ → ℕ → ℕ, (∀ j ∈ SizeData₂.lifts D, IndexOk L Z Y j (J j)) →
    LocalQuadraticParts.TwistedIndexValuationBound D ⟨fun j w => (J j (D.what₂.places.resChar w) : ℝ)⟩
end IV
def ExponentBoundIV (X : LocalQuadraticParts.Loc D) : Prop := LocalQuadraticParts.TwistedIndexValuationBound D X
def ExponentAnyForm (L : SizeData₂ D) (Z : JumpSetsAlt.Prov D) (Y : LocF D) : Prop := ExponentIndexAnyExponents L Z Y
def ExponentChoiceBounds (L : SizeData₂ D) (CJ A : ℝ) : Prop := ∃ X : LocalQuadraticParts.Loc D, admJ D L X CJ A ∧ ExponentBoundIV D X
def ExponentBoundAnyExponents (L : SizeData₂ D) (Z : JumpSetsAlt.Prov D) (Y : LocF D) (A0 CJ A : ℝ) : Prop :=
  JumpSetsAlt.PointsLemma D L Z A0 CJ A → LiftParameterConditions D L Y A0 → ExponentAnyForm D L Z Y → ExponentChoiceBounds D L CJ A
def ExponentBoundFromCorollary (L : SizeData₂ D) (Z : JumpSetsAlt.Prov D) (Y : LocF D) (T : TieIV Z Y) (A0 CJ A : ℝ) : Prop :=
  JumpSetsAlt.PointsLemma D L Z A0 CJ A → LiftParameterConditions D L Y A0 → AdmIV L T → ExponentChoiceBounds D L CJ A
section FamJ
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end FamJ
end PartF2
end Formalism.MainNotions.WeightDegreeSizes
end


