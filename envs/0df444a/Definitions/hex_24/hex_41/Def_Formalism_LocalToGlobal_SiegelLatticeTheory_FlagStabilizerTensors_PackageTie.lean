-- Prove2me | Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:49:09.76781+00:00
-- url     : https://prove2.me/theorems/244153db-68a5-4007-991c-db04bb469a98
-- title:
--   Package Tie
-- statement:
--   Definitions and structural lemmas for Package Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/PackageTie.lean

import Mathlib
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open scoped Classical
namespace Formalism.L2.SG.PackageTie
open Formalism.MainNotions.S Formalism.MainNotions.S.Draft Formalism.BasicNotions
section HS
variable {Wq Wp : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
abbrev HS (Wq Wp : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] : Type :=
  PiLp 2 (fun _ : Fin (Module.finrank ℂ Wq) => Wp)
def hsEmb : (Wq →L[ℂ] Wp) →ₗ[ℂ] HS Wq Wp where
  toFun A := WithLp.toLp 2 (fun i => A (stdOrthonormalBasis ℂ Wq i))
  map_add' A B := by ext i; simp
  map_smul' c A := by ext i; simp
end HS
section Comparison₂
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {Word Tau : Type} [Fintype Tau] {hc : Word → Tau → HCParam R}
  (s : SData R F E sig Word Tau hc) (u u' : Word)
  {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
def degFam : Set (s.Term u u') := {t | s.Gterm t = 0 ∧ ¬ s.isId t}
def Kpp : s.Cu u' →L[ℂ] s.Cu u := KOf s u u' (degFam s u u')
def TieAt (X : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁) (e : τ ≃ s.Term u u')
    (J : (s.Cu u' →L[ℂ] s.Cu u) →ₗ[ℂ] H) : Prop :=
  (∀ A, ‖J A‖ ^ 2 = hsNormSq A) ∧
  (∀ t, X.op t = J (s.aTerm u u' (e t))) ∧
  (∀ t, X.isId t ↔ s.isId (e t)) ∧
  (∀ t, X.G t = 0 ↔ s.Gterm (e t) = 0) ∧
  (∀ t, X.gener t ↔ s.generic (e t))
def PairTie (X : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁) (e : τ ≃ s.Term u u') : Prop :=
  (∀ p : s.Pair u u', X.rowOf (e.symm (s.pfst p)) = X.rowOf (e.symm (s.psnd p)) ∧
    X.s0 (e.symm (s.pfst p)) (e.symm (s.psnd p)) = s.s0 p ∧
    (X.scal (e.symm (s.pfst p)) (e.symm (s.psnd p)) ↔ s.scalarPair p)) ∧
  (∀ t t', X.rowOf t = X.rowOf t' → ∃ p : s.Pair u u', s.pfst p = e t ∧ s.psnd p = e t')
def GenIffBB : Prop := ∀ t : s.Term u u', s.generic t ↔ ∀ p, ¬ s.BBne t p
def VecTie (X : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁) (e : τ ≃ s.Term u u') : Prop :=
  ∀ p : s.Pair u u',
    (inner ℂ (X.vec (e.symm (s.pfst p))) (X.vec (e.symm (s.psnd p)))).re = (s.pval p).re ∧
    ‖inner ℂ (X.vec (e.symm (s.pfst p))) (X.vec (e.symm (s.psnd p)))‖ = ‖s.pval p‖
structure RowIn (τ : Type) : Type 1 where
  Rw : Type
  I : Type
  [fI : Fintype I]
  H₁ : Type
  [n₁ : NormedAddCommGroup H₁]
  [i₁ : InnerProductSpace ℂ H₁]
  [c₁ : CompleteSpace H₁]
  vec : τ → H₁
  rowOf : τ → Rw
  io : Rw → I
  GG : I → I → ℂ
  Gam1 : ℝ
  s0 : τ → τ → ℕ
  scal : τ → τ → Prop
attribute [instance] RowIn.fI RowIn.n₁ RowIn.i₁ RowIn.c₁
def ofSData (Ri : RowIn (s.Term u u')) :
    Formalism.FourierDecayAlt.PB.Terms (s.Term u u') Ri.Rw Ri.I (HS (s.Cu u') (s.Cu u)) Ri.H₁ where
  op t := hsEmb (s.aTerm u u' t)
  vec := Ri.vec
  rowOf := Ri.rowOf
  io := Ri.io
  isId := s.isId
  G t := if s.Gterm t = 0 then 0 else 1
  gener := s.generic
  GG := Ri.GG
  Gam1 := Ri.Gam1
  s0 := Ri.s0
  scal := Ri.scal
end Comparison₂
section Kernel
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {Word Tau : Type} [Fintype Tau] {hc : Word → Tau → HCParam R}
  {s : SData R F E sig Word Tau hc} {u u' : Word}
  {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {X : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁} {e : τ ≃ s.Term u u'} {J : (s.Cu u' →L[ℂ] s.Cu u) →ₗ[ℂ] H}
end Kernel
section Link
variable (D : D7) (L : SizeData₂ D)
def SizeTie (u u' : D.what₂.Word) {ι : Type} [Fintype ι] (G : Formalism.FourierDecayAlt.Sz.Glob ι) (de : ℕ → ℝ) (T : ℕ)
    (bb du du' : ℝ) : Prop :=
  bb = L.sc.b ∧ du = (D.duS u : ℝ) ∧ du' = (D.duS u' : ℝ) ∧ (G.size de T du).Dstar = D.what₂.Dstar
def TermRelationsExist : Prop :=
  0 ≤ L.sc.b →
  ∀ (Ri : ∀ u u' : D.what₂.Word, RowIn (D.s.Term u u')),
  (∀ u u', u ≠ u' → KExpansion D.s u u' ∧ KAbsConv D.s u u' ∧
    (∀ t : D.s.Term u u', D.s.isId t → D.s.Gterm t = 0) ∧ Kpp D.s u u' = 0 ∧
    ∃ (ι : Type) (_ : Fintype ι) (G : Formalism.FourierDecayAlt.Sz.Glob ι) (de : ℕ → ℝ) (T : ℕ) (du du' : ℝ),
      SizeTie D L u u' G de T L.sc.b du du' ∧
      PairTie D.s u u' (ofSData D.s u u' (Ri u u')) (Equiv.refl _) ∧
      VecTie D.s u u' (ofSData D.s u u' (Ri u u')) (Equiv.refl _) ∧
      ‖(ofSData D.s u u' (Ri u u')).K0‖ ^ 2 ≤ (1 + (L.sc.b ^ 6)⁻¹) * (du * du' / (G.size de T du).Dstar)) →
  ∀ u u', u ≠ u' →
    L.hsSq u u' ≤ (1 + L.sc.b ^ (-(6 : ℝ))) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar
end Link
end Formalism.L2.SG.PackageTie


