-- Prove2me | Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:02:04.174666+00:00
-- url     : https://prove2.me/theorems/86b0e9aa-7070-4841-af66-0284f0738d88
-- title:
--   Top Density NGe Sixteen
-- statement:
--   Definitions and structural lemmas for Top Density NGe Sixteen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TopDensityNGeSixteen.lean

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Theorems.hex_73.hex_0e.Thm_Deduction_CharacterBalance_ld
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_fe.hex_02.Thm_P2M_UpperTheory_Comparison__toE_bij_c11c42203b6c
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
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker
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
namespace Formalism.MainNotions.LinkB
open Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits
def ThickSetChoice (R : Ranks) (Lw : ℕ) (C : ℝ) (T₂ : Finset ℕ) : Prop :=
  (∀ s ∈ T₂, 4 * Lw * s < R.n0) ∧ NoRel T₂ Lw ∧
  (R.n0 : ℝ) * Real.exp (-(C * Real.sqrt (Real.log (R.n0 : ℝ) * Real.log Lw))) / Lw ≤ T₂.card
section BernoulliSumsFrobeniusOrbits
variable {D : D7} {L : SizeData₂ D}
def topsPosT (D : D7) (T : Finset (G.HH D)) (h t0 : G.HH D) : Finset (Fin (addOrderOf h)) :=
  Finset.univ.filter (fun i => t0 + (i : ℕ) • h ∈ T)
def GoodT (L : SizeData₂ D) (T : Finset (G.HH D)) (h t0 : G.HH D) : Prop :=
  G.IsGoodOrbit (addOrderOf h) (topsPosT D T h t0) (G.L2 D L.sc) (G.KG L.sc) (G.rG L.sc) L.sc.delta1
    (G.hG L.sc) L.sc.x
def BadT (X : G.Inst D L) (h t : G.HH D) (T : Finset (G.HH D)) : Prop := ¬ GoodT L T h (X.bs h t)
open Classical in

def ServedOrbitsSecondMoment (X : G.Inst D L) (Cb : ℝ) : Prop :=
  ∀ h : G.HH D, L.sc.x ^ (L.sc.eps / 4) ≤ (addOrderOf h : ℝ) → ∀ t : G.HH D,
    (∑ T : Finset (G.HH D), if t ∈ T ∧ BadT X h t T then UnusedSlot33.bern L.sc.delta1 T else 0) ≤
      (Cb * L.sc.x ^ (-2 : ℝ)) * L.sc.delta1
open Classical in

def TTChoice (X : G.Inst D L) (Cb : ℝ) (T : Finset (G.HH D)) : Prop :=
  L.sc.delta1 * D.R.n / 2 ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ 2 * L.sc.delta1 * D.R.n ∧
  ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p * ((T.filter (fun t => BadT X (G.hP D p) t T)).card : ℝ) ≤
    4 * (Cb * L.sc.x ^ (-2 : ℝ)) * L.sc.delta1 * D.R.n * ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p
end BernoulliSumsFrobeniusOrbits
section Proviso
variable {D : D7}
def RankM (D : D7) : Prop :=
  ∀ u : D.what₂.Word, (D.duS u : ℝ) = StandardLattice.duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f
def RankHyp (D : D7) : Prop :=
  StandardLattice.GBig D ∧ (∀ i, StandardLattice.SplitsF D (D.host.g i)) ∧
    ∀ u : D.what₂.Word, StandardLattice.SplitsF D (D.mem u).A.T ∧ StandardLattice.Mu0Tie D u
def DataBF {eps : ℝ} (Fm : FamP eps) (CB : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ (Δ : ℕ) (w : ℕ → (Fm.D x i).what₂.Tau → ℝ),
    StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc CB Δ w
def RankHypF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, RankHyp (Fm.D x i)
end Proviso
def ChosenExists (CH : ℝ) : Prop :=
  ∃ Fm : DFamP, ∀ ε (h0 : 0 < ε) (h1 : ε < 1 / 52), ChosenEx (Fm ε h0 h1) CH
def ChoicesMade {eps : ℝ} (Fm : FamP eps) (CH C0 Cb : ℝ) : Prop :=
  (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
    ThickSetChoice (Fm.D x i).R (Fm.D x i).host.Lw (Fm.D x i).host.CT2 (Fm.D x i).host.T2 ∧
    TTChoice (Fm.Gx x i) Cb (Fm.D x i).host.TT) ∧
  ShortIntervalPrimes.FamilyPrimesAsPropTwoFive Fm ∧ ChosenCode Fm C0 CH
end Formalism.MainNotions.LinkB
end
noncomputable section
namespace Formalism.MainNotions.LnkBr
open DirichletCharacter Filter
end Formalism.MainNotions.LnkBr
end
noncomputable section
namespace Formalism.MainNotions.LnkBr
open Formalism.MainNotions.ZetaZeroFreeRegion
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
open scoped Pointwise ComplexConjugate
open Classical
instance factQ (D : D7) : Fact D.host.q.Prime := ⟨D.host.hyp.1⟩
instance factD (D : D7) : Fact D.host.d.Prime := ⟨D.host.hyp.2.1⟩
abbrev MM (D : D7) : Type := D5.E0 × D.R.A
def AD (D : D7) : characterSumData.ArithData D.R.A := Formalism.MainNotions.arithOf D.host.toHostRaw
def tE (D : D7) : D.R.GG ≃ MM D :=
  Equiv.ofBijective (fun g => (UpperTheory.Comparison₂.toE D.R.toFrame g).toAdd)
    (Multiplicative.toAdd.bijective.comp (UpperTheory.Comparison₂.toE_bij D.R.toFrame).1)
variable (D : D7)
theorem tE_mul (g g' : D.R.GG) : tE D (g * g') = tE D g + tE D g' :=
  congrArg Multiplicative.toAdd (map_mul (UpperTheory.Comparison₂.toE D.R.toFrame) g g')
theorem tE_one : tE D 1 = 0 := congrArg Multiplicative.toAdd (map_one (UpperTheory.Comparison₂.toE D.R.toFrame))
theorem tE_symm_add (x y : MM D) : (tE D).symm (x + y) = (tE D).symm x * (tE D).symm y := by
  apply (tE D).injective; simp [tE_mul]
theorem tE_symm_zero : (tE D).symm 0 = 1 := by
  apply (tE D).injective; simp [tE_one]
def aOf (ψ : Chr D) : AddChar (MM D) ℂ where
  toFun x := ((ψ ((tE D).symm x) : ℂˣ) : ℂ)
  map_zero_eq_one' := by simp [tE_symm_zero]
  map_add_eq_mul' x y := by simp [tE_symm_add]
def cOf (φ : AddChar (MM D) ℂ) : Chr D :=
  MonoidHom.toHomUnits
    { toFun := fun g => φ (tE D g)
      map_one' := by simp [tE_one]
      map_mul' := fun g g' => by simp [tE_mul, AddChar.map_add_eq_mul] }
theorem cOf_apply (φ : AddChar (MM D) ℂ) (g : D.R.GG) : ((cOf D φ g : ℂˣ) : ℂ) = φ (tE D g) := rfl
theorem aOf_apply (ψ : Chr D) (x : MM D) : aOf D ψ x = ((ψ ((tE D).symm x) : ℂˣ) : ℂ) := rfl
def chE : AddChar (MM D) ℂ ≃ Chr D where
  toFun := cOf D
  invFun := aOf D
  left_inv φ := by ext x; simp [aOf_apply, cOf_apply]
  right_inv ψ := by ext g; simp [aOf_apply, cOf_apply]
instance neZeroN : NeZero D.host.condN :=
  ⟨D.host.condN_pos.ne'⟩
def chi0 (ψ : Chr D) : DirichletCharacter ℂ D.host.condN :=
  LHost.dirChar (Formalism.MainNotions.recOf D.host.toHostRaw) (aOf D ψ)
def chiP (ψ : Chr D) : Σ N : ℕ+, DirichletCharacter ℂ N :=
  ⟨⟨(chi0 D ψ).conductor, Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero _)⟩,
    (chi0 D ψ).primitiveCharacter⟩
def ell (φ : AddChar (MM D) ℂ) : ℂ := Lp D (cOf D φ)
end Formalism.MainNotions.LnkBr
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
section Chars
open DirichletCharacter
end Chars
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters.MatrixLatticeEstimates NumberField Matrix Module
def FrameReal_at (D : D7) (sg de eB : ℝ) : Prop :=
  ∃ (κ₁ : Type) (_ : Fintype κ₁) (_ : DecidableEq κ₁) (v : InfinitePlace D.what₂.LL)
    (Y : ∀ u, Matrix (D.div.Nu u).ι (D.div.Nu u).ι ℂ) (Y' : Matrix D.div.RR.ι D.div.RR.ι ℂ)
    (Ball : ∀ u, Matrix (D.div.RR.ι ⊕ κ₁) (D.div.Nu u).ι ℂ) (γ : D.what₂.Word → ℝ)
    (ιf : D.what₂.Word → Type) (_ : ∀ u, Fintype (ιf u)) (_ : ∀ u, DecidableEq (ιf u))
    (Bf : ∀ u, Matrix (D.div.RR.ι ⊕ κ₁) (ιf u) ℂ) (Vr : ∀ u, Matrix (ιf u) (D.div.Nu u).ι ℂ) (η0 η1 e0 : ℝ),
    LatGeom D.div.RR.dualB D.div.RR.dualX D.div.RR.dualL (fun u => (D.div.Nu u).b) (fun u => (D.div.Nu u).X)
      (fun u => (D.div.Nu u).L) D.div.Bk D.div.h v Y Y' Ball D.what₂.delp ∧
    (∀ u, 0 < γ u) ∧ (∀ u, Ball u = Bf u * Vr u) ∧ (∀ u, (Vr u)ᴴ * Vr u = 1) ∧
    (∀ u, Fintype.card (ιf u) = D.duS u) ∧
    -1 ≤ η0 ∧ η0 ≤ sg / 2 ∧ η1 ≤ sg / 2 ∧ 0 ≤ e0 ∧ Real.sqrt e0 ≤ sg / 2 ∧ 2 * e0 ≤ eB ∧
    ∑ u, ((Fintype.card (ιf u) : ℝ) - (Fintype.card (D.div.Nu u).ι : ℝ)) ≤ de * RsG ιf ∧
    InputSG Bf γ D.what₂.Dstar η0 η1 e0
def FrameRealF {eps : ℝ} (Fm : FamP eps) (CH : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∃ de eB : ℝ, 0 ≤ de ∧ de ≤ 1 / 4 ∧ 0 ≤ eB ∧ eB ≤ 1 / 4 ∧
    (3 * Real.sqrt de + 4 * Real.sqrt eB) * x ^ CH ≤ 1 ∧ ∀ i : Fm.Ix x, FrameReal_at (Fm.D x i) (x ^ (-CH)) de eB
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters.MatrixLatticeEstimates NumberField Matrix Module
def MatReal_at (D : D7) (sg de eB : ℝ) : Prop :=
  ∃ (κ₁ : Type) (_ : Fintype κ₁) (_ : DecidableEq κ₁) (v : InfinitePlace D.what₂.LL)
    (Y : ∀ u, Matrix (D.div.Nu u).ι (D.div.Nu u).ι ℂ) (Y' : Matrix D.div.RR.ι D.div.RR.ι ℂ)
    (Ball : ∀ u, Matrix (D.div.RR.ι ⊕ κ₁) (D.div.Nu u).ι ℂ) (γ : D.what₂.Word → ℝ)
    (ιf : D.what₂.Word → Type) (_ : ∀ u, Fintype (ιf u)) (_ : ∀ u, DecidableEq (ιf u))
    (Bf : ∀ u, Matrix (D.div.RR.ι ⊕ κ₁) (ιf u) ℂ) (Vr : ∀ u, Matrix (ιf u) (D.div.Nu u).ι ℂ) (η0 η1 e0 : ℝ),
    (∀ u, IsUnit (Y u).det) ∧ IsUnit Y'.det ∧
    (1 - D.what₂.delp) * (Fintype.card (D.div.RR.ι ⊕ κ₁) : ℝ) ≤ (Fintype.card D.div.RR.ι : ℝ) ∧
    (∀ u (k : D.div.RR.ι) (j : (D.div.Nu u).ι), Ball u (Sum.inl k) j =
      (Y'⁻¹ * (LinearMap.toMatrix (D.div.Nu u).b D.div.RR.dualB (D.div.Bk u)).map v.embedding * Y u) k j) ∧
    (∀ u, 0 < γ u) ∧ (∀ u, Ball u = Bf u * Vr u) ∧ (∀ u, (Vr u)ᴴ * Vr u = 1) ∧
    (∀ u, Fintype.card (ιf u) = D.duS u) ∧
    -1 ≤ η0 ∧ η0 ≤ sg / 2 ∧ η1 ≤ sg / 2 ∧ 0 ≤ e0 ∧ Real.sqrt e0 ≤ sg / 2 ∧ 2 * e0 ≤ eB ∧
    ∑ u, ((Fintype.card (ιf u) : ℝ) - (Fintype.card (D.div.Nu u).ι : ℝ)) ≤ de * RsG ιf ∧
    InputSG Bf γ D.what₂.Dstar η0 η1 e0
def MatRealF {eps : ℝ} (Fm : FamP eps) (CH : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∃ de eB : ℝ, 0 ≤ de ∧ de ≤ 1 / 4 ∧ 0 ≤ eB ∧ eB ≤ 1 / 4 ∧
    (3 * Real.sqrt de + 4 * Real.sqrt eB) * x ^ CH ≤ 1 ∧ ∀ i : Fm.Ix x, MatReal_at (Fm.D x i) (x ^ (-CH)) de eB
def MatS_at (D : D7) (η0 η1 e0 de : ℝ) : Prop :=
  ∃ (κ₁ : Type) (_ : Fintype κ₁) (_ : DecidableEq κ₁) (v : InfinitePlace D.what₂.LL)
    (Y : ∀ u, Matrix (D.div.Nu u).ι (D.div.Nu u).ι ℂ) (Y' : Matrix D.div.RR.ι D.div.RR.ι ℂ)
    (Ball : ∀ u, Matrix (D.div.RR.ι ⊕ κ₁) (D.div.Nu u).ι ℂ) (γ : D.what₂.Word → ℝ)
    (ιf : D.what₂.Word → Type) (_ : ∀ u, Fintype (ιf u)) (_ : ∀ u, DecidableEq (ιf u))
    (Bf : ∀ u, Matrix (D.div.RR.ι ⊕ κ₁) (ιf u) ℂ) (Vr : ∀ u, Matrix (ιf u) (D.div.Nu u).ι ℂ),
    (∀ u, IsUnit (Y u).det) ∧ IsUnit Y'.det ∧
    (1 - D.what₂.delp) * (Fintype.card (D.div.RR.ι ⊕ κ₁) : ℝ) ≤ (Fintype.card D.div.RR.ι : ℝ) ∧
    (∀ u (k : D.div.RR.ι) (j : (D.div.Nu u).ι), Ball u (Sum.inl k) j =
      (Y'⁻¹ * (LinearMap.toMatrix (D.div.Nu u).b D.div.RR.dualB (D.div.Bk u)).map v.embedding * Y u) k j) ∧
    (∀ u, 0 < γ u) ∧ (∀ u, Ball u = Bf u * Vr u) ∧ (∀ u, (Vr u)ᴴ * Vr u = 1) ∧
    (∀ u, Fintype.card (ιf u) = D.duS u) ∧
    ∑ u, ((Fintype.card (ιf u) : ℝ) - (Fintype.card (D.div.Nu u).ι : ℝ)) ≤ de * RsG ιf ∧
    InputSG Bf γ D.what₂.Dstar η0 η1 e0
def MatSF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ η0 η1 e0 de : ℝ,
    -1 ≤ η0 ∧ η0 ≤ Real.exp (-(x ^ (eps / 8))) ∧ η1 ≤ Real.exp (-(x ^ (eps / 8))) ∧
    0 ≤ e0 ∧ Real.sqrt e0 ≤ Real.exp (-(x ^ (eps / 8))) ∧ 0 ≤ de ∧ Real.sqrt de ≤ Real.exp (-(x ^ (eps / 8))) ∧
    MatS_at (Fm.D x i) η0 η1 e0 de
def MatK_at (D : D7) (η0 e0 : ℝ) : Prop :=
  ∃ (v : InfinitePlace D.what₂.LL)
    (Y : ∀ u, Matrix (D.div.Nu u).ι (D.div.Nu u).ι ℂ) (Y' : Matrix D.div.RR.ι D.div.RR.ι ℂ)
    (Ball : ∀ u, Matrix (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) (D.div.Nu u).ι ℂ) (γ : D.what₂.Word → ℝ)
    (Bf : ∀ u, Matrix (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) (Fin (D.duS u)) ℂ)
    (Vr : ∀ u, Matrix (Fin (D.duS u)) (D.div.Nu u).ι ℂ),
    (∀ u, IsUnit (Y u).det) ∧ IsUnit Y'.det ∧
    (∀ u (k : D.div.RR.ι) (j : (D.div.Nu u).ι), Ball u (Sum.inl k) j =
      (Y'⁻¹ * (LinearMap.toMatrix (D.div.Nu u).b D.div.RR.dualB (D.div.Bk u)).map v.embedding * Y u) k j) ∧
    (∀ u, 0 < γ u) ∧ (∀ u, Ball u = Bf u * Vr u) ∧ (∀ u, (Vr u)ᴴ * Vr u = 1) ∧
    (∀ u u', u ≠ u' → Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare.hsSq (KpG Bf γ u u') ≤
      (1 + η0) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar) ∧
    (∀ u, Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare.hsSq (KdG Bf γ u - 1) ≤ e0 * (D.duS u : ℝ))
def MatKF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ η0 e0 : ℝ, -1 ≤ η0 ∧ η0 ≤ Real.exp (-(x ^ (eps / 8))) ∧
    0 ≤ e0 ∧ Real.sqrt e0 ≤ Real.exp (-(x ^ (eps / 8))) ∧ MatK_at (Fm.D x i) η0 e0
def RamShareF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ de : ℝ, 0 ≤ de ∧ Real.sqrt de ≤ Real.exp (-(x ^ (eps / 8))) ∧
    ∀ u, ((Fm.D x i).duS u : ℝ) - (((Fm.D x i).mem u).A.du : ℝ) ≤ de * ((Fm.D x i).duS u : ℝ)
def RamRank_at (D : D7) : Prop :=
  ∀ u, ((D.mem u).A.du : ℝ) = (D.duS u : ℝ) * (1 - 1 / (((D.mem u).A.T : ℝ) - 1)) ^ D.R.f
def RamRankF {eps : ℝ} (Fm : FamP eps) : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, RamRank_at (Fm.D x i)
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.LFunctionChainParameters.MatrixLatticeEstimates Matrix NumberField
open Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare (hsSq)
theorem finrank_Cu (D : D7) (u : D.what₂.Word) : Module.finrank ℂ (D.s.Cu u) = D.duS u := by
  unfold D7.duS
  exact LinearEquiv.finrank_eq (D.s_Cu u)
def eC (D : D7) (u : D.what₂.Word) : OrthonormalBasis (Fin (D.duS u)) ℂ (D.s.Cu u) :=
  (stdOrthonormalBasis ℂ (D.s.Cu u)).reindex (finCongr (finrank_Cu D u))
abbrev RowIx (D : D7) : Type := D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)
def PMat (D : D7) (f : OrthonormalBasis (RowIx D) ℂ D.s.HH) (u : D.what₂.Word) :
    Matrix (RowIx D) (Fin (D.duS u)) ℂ :=
  fun a j => inner ℂ (f a) (D.s.Pu u (eC D u j))
def opMat (D : D7) {u u' : D.what₂.Word} (A : D.s.Cu u' →L[ℂ] D.s.Cu u) : Matrix (Fin (D.duS u)) (Fin (D.duS u')) ℂ :=
  fun i j => inner ℂ (eC D u i) (A (eC D u' j))
structure IsIdOrConj (ε : ℂ →+* ℂ) : Prop where
  norm : ∀ z, ‖ε z‖ = ‖z‖
  star : ∀ z, ε (star z) = star (ε z)
  real : ∀ r : ℝ, ε (r : ℂ) = r
def BlockReal_at (D : D7) : Prop :=
  ∃ (ε : ℂ →+* ℂ) (_ : IsIdOrConj ε) (f : OrthonormalBasis (RowIx D) ℂ D.s.HH) (v : InfinitePlace D.what₂.LL)
    (Y : ∀ u, Matrix (D.div.Nu u).ι (D.div.Nu u).ι ℂ) (Y' : Matrix D.div.RR.ι D.div.RR.ι ℂ)
    (Vr : ∀ u, Matrix (Fin (D.duS u)) (D.div.Nu u).ι ℂ),
    (∀ u, IsUnit (Y u).det) ∧ IsUnit Y'.det ∧ (∀ u, (Vr u)ᴴ * Vr u = 1) ∧
    ∀ u (k : D.div.RR.ι) (j : (D.div.Nu u).ι), ((PMat D f u).map ε * Vr u) (Sum.inl k) j =
      (Y'⁻¹ * (LinearMap.toMatrix (D.div.Nu u).b D.div.RR.dualB (D.div.Bk u)).map v.embedding * Y u) k j
def UnfoldingConstantsPos (D : D7) : Prop := ∀ u, 0 < S.c0 D.s u
def iotaC (D : D7) (u : D.what₂.Word) : D.what₂.Mu u →ₗ[ℂ] D.s.Cu u :=
  (D.s_Cu u).symm.toLinearMap ∘ₗ
    (Submodule.inclusion (inf_le_left : (D.mem u).A.Mram ≤ (D.mem u).A.Mu0)) ∘ₗ (D.eMu u).toLinearMap
theorem card_RRι (D : D7) : Fintype.card D.div.RR.ι = D.what₂.Drows := by
  rw [← Module.finrank_eq_card_basis D.div.RR.b, D.RRV_finrank]
def oE (D : D7) : OrthonormalBasis D.div.RR.ι ℂ D.what₂.EE :=
  D.what₂.onb.reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_RRι]))
theorem finrank_Mu (D : D7) (u : D.what₂.Word) : Module.finrank ℂ (D.what₂.Mu u) = Fintype.card (D.div.Nu u).ι :=
  Module.finrank_eq_card_basis (Module.Basis.mk (D.jN_basis u).1 (le_of_eq (D.jN_basis u).2.symm))
def oM (D : D7) (u : D.what₂.Word) : OrthonormalBasis (D.div.Nu u).ι ℂ (D.what₂.Mu u) :=
  (stdOrthonormalBasis ℂ (D.what₂.Mu u)).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, finrank_Mu]))
open Module in

def bN (D : D7) (u : D.what₂.Word) : Basis (D.div.Nu u).ι ℂ (D.what₂.Mu u) :=
  Basis.mk (D.jN_basis u).1 (le_of_eq (D.jN_basis u).2.symm)
open Module in

def bE (D : D7) : Basis D.div.RR.ι ℂ D.what₂.EE := Basis.mk D.jEE_basis.1 (le_of_eq D.jEE_basis.2.symm)
def Vr0 (D : D7) (U : ∀ u, D.what₂.Mu u ≃ₗᵢ[ℂ] D.what₂.Mu u) (u : D.what₂.Word) :
    Matrix (Fin (D.duS u)) (D.div.Nu u).ι ℂ :=
  fun i j => inner ℂ (eC D u i) (iotaC D u (U u (oM D u j)))
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
def lE (w : D.what₂.places.Pl) : ℝ := SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ)
open Classical in

def suppT (u : D.what₂.Word) : Finset D.what₂.places.Pl :=
  L.supp.filter (fun w => D.what₂.places.resChar w = (D.mem u).A.T)
open Classical in

def Places_at (C : ℝ) : Prop :=
  ∀ u, ∃ (sg' : D.what₂.places.Pl → ℝ) (de muMu muMaxMu PT Rd LT RX : ℝ),
    UnitWeightPartition.HypLow L.supp (suppT L u) (SizeData₂.lifts D) lE L.gainD L.F (L.E u) L.tau L.io (fun w => (L.lenMN u w : ℝ)) sg'
      (D.duS u : ℝ) ((D.div.Nu u).rank : ℝ) de muMu (D.div.Nu u).mu PT Rd ∧
    UnitWeightPartition.HypLow2 L.supp lE L.tau L.io (D.R.f : ℝ) ((D.mem u).A.T : ℝ) de L.sc.b ((D.fm u).lat 0).mu muMu (IOsum L)
      PT LT Rd RX ∧
    UnitWeightPartition.HypHigh L.supp (SizeData₂.lifts D) lE L.gainD L.F (L.E u) L.tau sg' ((D.fm u).lat 0).muMax muMaxMu
      (D.div.Nu u).muMax ∧
    LT ≤ C * D.host.TT.card * D.R.m * (L.sc.a / D.R.k + L.sc.b') * Real.log ((D.mem u).A.T : ℝ) ∧
    RX ≤ C * L.sc.X'' D.R.n
def PlacesF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C x0 : ℝ, 4 ≤ C ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, 0 ≤ IOsum (Fm.L x i) ∧ Places_at (Fm.L x i) C
end Formalism.MainNotions.Lnk
end
section FullLattices
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions
section General
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
end General
def NuCommens (D : D7) (L : SizeData₂ D) : Prop :=
  ∀ u, (L.NuLat u).FG ∧ ∃ c : 𝓞 D.what₂.LL, c ≠ 0 ∧ ∀ y ∈ DV.MramL D u, c • y ∈ L.NuLat u
def MramSpan (D : D7) : Prop :=
  ∀ u, Submodule.span D.what₂.LL (DV.MramL D u : Set (D.div.Nu u).V) = ⊤
def NuCommensF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, NuCommens (Fm.D x i) (Fm.L x i)
end Formalism.MainNotions.Lnk
end
end FullLattices
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {eps : ℝ}
def Carries (Fm : FamP eps) {x : ℝ} (i : Fm.Ix x) (av bv : ℕ → ℤ) : Prop :=
  ∀ t : (Fm.D x i).host.TT, (Fm.L x i).aT t = av (t : (Fm.D x i).R.A).val ∧
    (Fm.L x i).bT t = bv (t : (Fm.D x i).R.A).val
def AdmWt (Fm : FamP eps) {x : ℝ} (i0 : Fm.Ix x) (av bv : ℕ → ℤ) : Prop :=
  ∀ t ∈ Fm.TTn x, aWin (Fm.L x i0) (av t) ∧ (Fm.L x i0).sc.b' ≤ (bv t : ℝ) ∧ (bv t : ℝ) ≤ Fm.bTop x
def AskIs {D : D7} (L : SizeData₂ D) (A : ℝ) : Prop :=
  ∀ (e : Formalism.HC.Frame) (m : ℕ) (AD : ArithData e.A) (N : ℕ) (TT : Finset e.A) (a : e.A → ℝ)
    (w : Fin m → E0 × e.A → ℝ), Reads L e m TT a w → HEq AD (arithOf D.host.toHostRaw) →
    (∀ j t ρ, t ∈ TT → InPhi ρ → a t / w j ρ ≤ N) →
    (∑ t ∈ TT, ∑ j : Fin m, Formalism.LFunctionChainParameters.characterSumData.ASK AD N (a t) t (w j)) = A
def EstimatesAtScale (Fm : FamP eps) (x Cord e K : ℝ) : Prop :=
  ∃ (P : Par) (ι κ τ U Ω : Type) (_ : Fintype Ω) (π : Ω → ℝ) (Ps s sB : Finset ℕ) (J : Finset κ) (TT : Finset τ)
    (BAD : ℕ → τ → Prop) (Sig : ℕ → Ω → ℝ) (io : U → ℕ → Ω → ℝ) (D : U → Ω → LD ι κ τ)
    (i0 : Fm.Ix x) (av bv : Ω → ℕ → ℤ),
    P.x = x ∧ P.ε = eps ∧ P.Cord = Cord ∧ Windows P e K ∧
    WindowSettingHypotheses P π Ps s sB J TT BAD Sig io D ∧
    (∀ o, AdmWt Fm i0 (av o) (bv o)) ∧
    ∀ o (i : Fm.Ix x), Carries Fm i (av o) (bv o) →
      J.card = (Fm.D x i).R.m ∧ TT.card = (Fm.D x i).host.TT.card ∧
      ∃ υ : U, (D υ o).Ga J = (Fm.L x i).Ga ∧ (∑ p ∈ s, Real.log p * io υ p o) = IOsum (Fm.L x i) ∧
        AskIs (Fm.L x i) ((D υ o).ASK P.d Ps J TT)
def SmallOrderPrimes (Fm : FamP eps) : Prop :=
  ∀ Cord : ℝ, 0 ≤ Cord → ∃ e K x0 : ℝ, ∀ x ≥ x0, x ∈ Fm.Win → EstimatesAtScale Fm x Cord e K
section Points
variable (Fm : FamP eps) (x : ℝ) (i0 : Fm.Ix x)
def winAz : Finset ℤ :=
  Finset.Icc ⌈(Fm.L x i0).sc.a⌉ ⌊(Fm.L x i0).sc.a + (Fm.L x i0).sc.a /
    (((Fm.D x i0).R.k : ℝ) * (Fm.L x i0).sc.x ^ (Scale.A / 2))⌋
def winBz : Finset ℤ := Finset.Icc ⌈(Fm.L x i0).sc.b'⌉ ⌊Fm.bTop x⌋
abbrev Wt : Type := (t : ↥(Fm.TTn x)) → ↥(winAz Fm x i0) × ↥(winBz Fm x i0)
variable {Fm x i0}
def avOf (o : Wt Fm x i0) (n : ℕ) : ℤ := if h : n ∈ Fm.TTn x then ((o ⟨n, h⟩).1 : ℤ) else 0
def bvOf (o : Wt Fm x i0) (n : ℕ) : ℤ := if h : n ∈ Fm.TTn x then ((o ⟨n, h⟩).2 : ℤ) else 0
open Classical in

def StatementsAtPoints (Fm : FamP eps) (x : ℝ) (i0 : Fm.Ix x) (P : Par) {ι κ τ : Type} (Ps s sB : Finset ℕ) (J : Finset κ)
    (TT : Finset τ) (BAD : ℕ → τ → Prop) (Sig : ℕ → Wt Fm x i0 → ℝ) (ioP : Fm.Ix x → ℕ → ℝ)
    (ld : Fm.Ix x → LD ι κ τ) : Prop :=
  TT.Nonempty ∧ (∀ p ∈ Ps, p.Prime ∧ p ≠ 2) ∧
  (∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ P.Y) ∧ (∀ p ∈ s, ∀ o, 0 ≤ Sig p o) ∧
  (∀ p ∈ s, (∑ o, Sig p o) / (Fintype.card (Wt Fm x i0) : ℝ) ≤ P.s₀) ∧
  (∀ p ∈ sB, p.Prime ∧ (p : ℝ) ≤ P.Xp) ∧
  (∑ p ∈ sB, 4 * (J.card : ℝ) * P.a * (Real.log p / p) * ((TT.filter fun t => BAD p t).card : ℝ) ≤
    32 * P.β * (J.card : ℝ) * P.a * TT.card * ∑ p ∈ sB, Real.log p / p) ∧
  ∀ (o : Wt Fm x i0) (i : Fm.Ix x), Carries Fm i (avOf o) (bvOf o) →
    (∀ p ∈ s, ioP i p ≤ 2 * Sig p o * (2 * ((J.card : ℝ) * TT.card * P.a) / p)) ∧
    ParametersHyp P Ps J TT (ld i) ∧ FirstHyp P Ps (ld i).cl ∧
    (∀ p ∈ Ps, (ld i).cl p = PClass.second → p ∈ s ∧ P.θ < Sig p o) ∧
    (∀ p ∈ Ps, (ld i).cl p = PClass.served → ∀ t ∈ TT \ (ld i).TTp p, p ∈ sB ∧ BAD p t) ∧
    J.card = (Fm.D x i).R.m ∧ TT.card = (Fm.D x i).host.TT.card ∧
    (ld i).Ga J = (Fm.L x i).Ga ∧ (∑ p ∈ s, Real.log p * ioP i p) = IOsum (Fm.L x i) ∧
    AskIs (Fm.L x i) ((ld i).ASK P.d Ps J TT)
end Points
def StatementsAtPointsLargeScales (Fm : FamP eps) : Prop :=
  ∀ Cord : ℝ, 0 ≤ Cord → ∃ e K x0 : ℝ, ∀ x ≥ x0, x ∈ Fm.Win → ∃ (i0 : Fm.Ix x) (P : Par) (ι κ τ : Type) (Ps s sB : Finset ℕ)
    (J : Finset κ) (TT : Finset τ) (BAD : ℕ → τ → Prop) (Sig : ℕ → Wt Fm x i0 → ℝ) (ioP : Fm.Ix x → ℕ → ℝ)
    (ld : Fm.Ix x → LD ι κ τ),
    (P.x = x ∧ P.ε = eps ∧ P.Cord = Cord ∧ Windows P e K) ∧ StatementsAtPoints Fm x i0 P Ps s sB J TT BAD Sig ioP ld
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions
open Formalism.MainNotions.Lnk
end Formalism.MainNotions
end


