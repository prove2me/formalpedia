-- Prove2me | Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T19:08:09.374223+00:00
-- url     : https://prove2.me/theorems/bdc983cc-fedf-4406-948b-c16690021aef
-- title:
--   Theta Weight Height Constants
-- statement:
--   Definitions and structural lemmas for Theta Weight Height Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ThetaWeightHeightConstants.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants
open Formalism.BasicNotions NumberField
def Lift (R : Ranks) : Type := {j : ℕ // 1 ≤ j ∧ j ≤ R.m}
def pSig {R : Ranks} (j : Lift R) : ℕ := (R.sigW j.1).1
def qSig {R : Ranks} (j : Lift R) : ℕ := (R.sigW j.1).2
theorem pSig_pos {R : Ranks} (j : Lift R) : 0 < pSig j := by
  have := R.m_add_three_le_k; have := j.2.1
  simp only [pSig, Ranks.sigW]; omega
def IsTotIsotropic {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
    (U : Submodule E S.V) : Prop := ∀ x ∈ U, ∀ y ∈ U, S.hD x y = 0
def isotropicDims {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) : Set ℕ :=
  {n | ∃ U : Submodule E S.V, IsTotIsotropic S U ∧ Module.finrank E U = n}
def wittIndexOf {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) : ℕ :=
  sSup (isotropicDims S)
def wittIndex (D : D7) (j : Lift D.R) : ℕ :=
  letI := D.host.cmStar; wittIndexOf (D.sp.W j.1)
def rho {R : Ranks} (j : Lift R) : ℕ := R.m - j.1
def WittIndexEq : Prop := ∀ (D : D7) (j : Lift D.R), wittIndex D j = rho j
def dPrime {R : Ranks} (j : Lift R) : ℕ := 2 * R.f * rho j
def dimBase {R : Ranks} (j : Lift R) : ℕ := R.f * pSig j * qSig j
def dimFlag {R : Ranks} (j : Lift R) : ℕ :=
  dimBase j + R.f * (pSig j * (pSig j - 1) / 2 + qSig j * (qSig j - 1) / 2)
def DimFlagEq : Prop := ∀ (R : Ranks) (j : Lift R), dimFlag j = R.f * R.r.choose 2
def RR (D : D7) : ℝ := D.host.rdE ^ 7
def PP {D : D7} (L : SizeData₂ D) (C e : ℝ) : ℝ := C * ((D.R.f : ℝ) * (D.R.r : ℝ) * L.sc.L) ^ e
def lrd (D : D7) : ℝ := Real.log D.host.rdE
def lc (D : D7) : ℝ := Real.log (Ideal.absNorm D.host.ccK : ℝ)
def logG (D : D7) : ℝ := Real.log ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ)
def PU (D : D7) (n : ℕ) : ℝ :=
  (D.R.f : ℝ) * n * (2 * lrd D + 2 * Real.log ((D.R.f : ℝ) * n) + 3)
def primePairSetFirst (D : D7) : ℝ := 2 * PU D D.R.r + Real.log (2 * (D.R.m : ℝ)) + lc D
def PPcnt (D : D7) : ℝ := logG D + 2 * lrd D + primePairSetFirst D + 1
def FirstNormConstantMax (D : D7) : ℝ := 2 * (D.R.f : ℝ) * (D.R.m : ℝ) ^ 2
def Pdeg {D : D7} (L : SizeData₂ D) : ℝ := (1 + |L.logOm|) / 2
def heightConstantExplicitFormula {D : D7} (L : SizeData₂ D) : ℝ :=
  3 * lrd D + 4 * Real.pi * (FirstNormConstantMax D * (PPcnt D + Real.log (4 * FirstNormConstantMax D)) + 4) + primePairSetFirst D +
    2 * Real.log (2 * (D.R.f : ℝ) * (D.R.r : ℝ)) + 1 + Pdeg L
def heightConstantMaxForm {D : D7} (L : SizeData₂ D) (C₄ : ℝ) : ℝ := max (heightConstantExplicitFormula L) (Pdeg L + C₄ * zBase L)
def heightConstantAffineSum {D : D7} (L : SizeData₂ D) (C₄ : ℝ) : ℝ := heightConstantExplicitFormula L + (Pdeg L + C₄ * zBase L)
def PolynomialFractionProfile (D : D7) (x : ℝ) : ℝ := 3 * x + 3 * lrd D + 3
def degreeThreePolynomialMajorant {D : D7} (L : SizeData₂ D) (C : ℝ) (e : ℕ) : ℝ :=
  C * ((D.R.f : ℝ) * (D.R.r : ℝ) + Real.log L.sc.b + logdE D + |L.logOm|) ^ e
def SizeRows {D : D7} (L : SizeData₂ D) : Prop :=
  D.R.m ^ 2 ≤ D.R.r ∧ (∀ i, Real.log (D.host.g i : ℝ) ≤ 9 * L.sc.L + 1) ∧ lc D ≤ L.sc.L
def HeightConstantLePolynomial : Prop := ∀ C₄ : ℝ, 0 ≤ C₄ → ∃ C : ℝ, 0 < C ∧ ∀ (D : D7) (L : SizeData₂ D), SizeRows L →
  heightConstantMaxForm L C₄ ≤ heightConstantAffineSum L C₄ ∧ heightConstantAffineSum L C₄ ≤ degreeThreePolynomialMajorant L C 3
def HeightConstantDegreeThree : Prop := ∀ C₄ c : ℝ, 0 ≤ C₄ → ∃ C : ℝ, 0 < C ∧ ∀ (D : D7) (L : SizeData₂ D),
  SizeRows L → lrd D ≤ L.sc.L → Real.log (D.R.f : ℝ) ≤ L.sc.L → Real.log (D.R.r : ℝ) ≤ L.sc.L →
  |L.logOm| ≤ c * zBase L → heightConstantAffineSum L C₄ ≤ PP L C 3
@[ext] structure ThetaWeight (D : D7) (j : Lift D.R) where
  plus : D.what₂.Tau → Fin (pSig j) → ℤ
  minus : D.what₂.Tau → Fin (qSig j) → ℤ
  plus_anti : ∀ τ, Antitone (plus τ)
  minus_anti : ∀ τ, Antitone (minus τ)
  n : ℕ
namespace ThetaWeight
variable {D : D7} {j : Lift D.R}
def add (G G' : ThetaWeight D j) : ThetaWeight D j where
  plus := G.plus + G'.plus
  minus := G.minus + G'.minus
  plus_anti τ := (G.plus_anti τ).add (G'.plus_anti τ)
  minus_anti τ := (G.minus_anti τ).add (G'.minus_anti τ)
  n := G.n + G'.n
def nsmul (N : ℕ) (G : ThetaWeight D j) : ThetaWeight D j where
  plus τ i := N * G.plus τ i
  minus τ i := N * G.minus τ i
  plus_anti τ _ _ h := mul_le_mul_of_nonneg_left (G.plus_anti τ h) (by positivity)
  minus_anti τ _ _ h := mul_le_mul_of_nonneg_left (G.minus_anti τ h) (by positivity)
  n := N * G.n
def DF (G : ThetaWeight D j) : ℤ := ∑ τ, ((∑ i, G.plus τ i) + ∑ i, G.minus τ i)
def size (G : ThetaWeight D j) : ℤ :=
  G.DF + ((D.R.f * max (rho j) 1 * D.R.r * G.n : ℕ) : ℤ) + 1
def plusLast (G : ThetaWeight D j) (τ : D.what₂.Tau) : ℤ :=
  G.plus τ ⟨pSig j - 1, Nat.sub_lt (pSig_pos j) one_pos⟩
def Dominant (G : ThetaWeight D j) : Prop := ∀ τ, (∀ i, 0 ≤ G.plus τ i) ∧ ∀ i, 0 ≤ G.minus τ i
def PlusLastPos (G : ThetaWeight D j) : Prop := ∀ τ, 1 ≤ G.plusLast τ
def PlusLastPosAtOne (G : ThetaWeight D j) : Prop := ∃ τ, 1 ≤ G.plusLast τ
end ThetaWeight
def EvenThetaWeight (D : D7) (j : Lift D.R) : Type := {G : ThetaWeight D j // Even G.n}
def DomEvenThetaWeight (D : D7) (j : Lift D.R) : Type :=
  {G : ThetaWeight D j // G.Dominant ∧ Even G.n}
def SizeLower : Prop := ∀ (D : D7) (j : Lift D.R) (G : ThetaWeight D j),
  G.DF + ((D.R.f * D.R.r * G.n : ℕ) : ℤ) ≤ G.size ∧ G.DF + ((D.R.f * rho j * G.n : ℕ) : ℤ) ≤ G.size
def staircase (D : D7) (j : Lift D.R) : ThetaWeight D j where
  plus _ i := (pSig j : ℤ) - i.1
  minus _ i := (qSig j : ℤ) - i.1
  plus_anti _ a b h := by have : a.1 ≤ b.1 := h; simp only; omega
  minus_anti _ a b h := by have : a.1 ≤ b.1 := h; simp only; omega
  n := 2
example (D : D7) (j : Lift D.R) :
    (staircase D j).Dominant ∧ (staircase D j).PlusLastPos ∧ Even (staircase D j).n := by
  refine ⟨fun τ => ⟨fun i => ?_, fun i => ?_⟩, fun τ => ?_, by simp [staircase]⟩
  · have := i.2; simp only [staircase]; omega
  · have := i.2; simp only [staircase]; omega
  · have := pSig_pos j; simp only [ThetaWeight.plusLast, staircase]; omega
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants
end


