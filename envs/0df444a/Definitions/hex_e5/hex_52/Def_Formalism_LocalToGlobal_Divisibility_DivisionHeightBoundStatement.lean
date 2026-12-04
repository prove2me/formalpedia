-- Prove2me | Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
-- name    : Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:45:05.98062+00:00
-- url     : https://prove2.me/theorems/e552d39b-4ba6-516e-a059-34bd377ddaa7
-- title:
--   Division Height Bound Statement
-- statement:
--   Definitions and structural lemmas for Division Height Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean

import Mathlib
import Definitions.hex_bc.hex_82.Def_Formalism_LocalToGlobal_Divisibility_Inputs
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_b3.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteForms_QuadraticExampleRankThreePackage
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_72.hex_d7.Def_Formalism_DivisorInequality_BaseLevelBoundsWithCovolume
import Definitions.hex_9c.hex_95.Def_Formalism_DivisorInequality_DivisorInequalityProofs_EvenDegreeWeightBounds
import Definitions.hex_92.hex_13.Def_Formalism_BranchSandwichDivisors_ChainDenominatorCoupled
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_af.hex_8b.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_PerEmbeddingCoupledBound
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_45.hex_f4.Thm_Formalism_DimensionVariation_cbHyp_matrix
import Theorems.hex_19.hex_69.Thm_Formalism_DivisionValues_OperatorNormFrames_opNormAt_nonneg
import Theorems.hex_76.hex_82.Thm_Formalism_DivisionValues_ReductionFirst_vw_int_nonneg
import Theorems.hex_03.hex_f9.Thm_Formalism_DivisionValues_ReductionFirst_vw_mul
import Theorems.hex_01.hex_90.Thm_Formalism_DivisionValues_ReductionFirst_vw_one
import Theorems.hex_e4.hex_ac.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_int_nonneg
import Theorems.hex_69.hex_b3.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_mul
import Theorems.hex_9e.hex_9e.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_one
import Theorems.hex_5f.hex_a2.Thm_Formalism_DivisionValues_lwSumPrime
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8b.hex_72.Thm_Formalism_L2_Col_GSD_triv_ok
import Theorems.hex_2b.hex_58.Thm_Formalism_L2_Col_Sizes_a_pos
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_9d.hex_19.Thm_Formalism_L2_Indef_matLat_one
import Theorems.hex_72.hex_8b.Thm_Formalism_L2_Indef_vw_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.LatticeIndexTer (ph)
section Numbers
variable {J Pl : Type} [Fintype J] [Fintype Pl] [DecidableEq Pl] (R : RecNums J Pl)
namespace RecNums
def NcF : ℝ := R.x ^ R.eps * R.Nc / (Real.log R.x) ^ 2
end RecNums
end Numbers
section KerChainDefs
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def famIpAt (F : Formalism.L2.Col.GFam K) (h : F.Ok) (v : InfinitePlace K) (φ ψ : F.Forms) : ℂ :=
  ∑ b, (F.mem b).ipAt (h b) v (φ b : (F.mem b).D → F.V) (ψ b : (F.mem b).D → F.V)
structure KerChain (K : Type) [Field K] [NumberField K] [StarRing K] where

  n : ℕ

  F : ℕ → Formalism.L2.Col.GFam K

  hF : ∀ j, (F j).Ok

  kk : Formalism.L2.Col.KerFam F

  S : Formalism.L2.Col.GSD K

  hS : S.Ok

  S₁ : Formalism.L2.Col.GSD K

  hS₁ : S₁.Ok

  Y : Formalism.L2.Col.Cpl S

  cp : ∀ b : (F n).β, Formalism.L2.Col.CplKer ((F n).mem b) S S₁ Y
namespace KerChain
variable (Q : KerChain K)
def col : (Q.F 0).Forms →ₗ[K] Q.S₁.EqFun := Formalism.L2.Col.colCpl Q.kk Q.hF Q.n Q.cp Q.hS
def step (j : ℕ) : (Q.F j).Forms →ₗ[K] (Q.F (j + 1)).Forms := Q.kk.step Q.hF j
def cpl : (Q.F Q.n).Forms →ₗ[K] Q.S₁.EqFun :=
  (∑ b : (Q.F Q.n).β, (((Q.cp b).comp Q.hS Q.S.outSec).opOf (Q.hF Q.n b) ((Q.F Q.n).mem b).outSec) ∘ₗ (LinearMap.proj b))
end KerChain
end KerChainDefs
section OfCol
open Formalism.BasicNotions Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {Sg : Set ℕ}
  (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu))
  (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
def KerChain.ofCol {P : LevFam X.E X.K R.r Pr.vGs} {u : Pr.Word} {m2 : ℕ} {b : L.β (m2 + 1)}
    {hY : YbHyp (R := R) sel mu cst L u m2 b} (A : ChKer W Ch sel mu cst L P u m2 b hY)
    (hF : ∀ j, (chF W sel mu L u j).Ok) (hE : (evGSD W Ch sel mu P u).Ok) : KerChain X.K where
  n := m2
  F := chF W sel mu L u
  hF := hF
  kk := A.kk
  S := midGSD W sel mu L u m2 b
  hS := hF (m2 + 1) b
  S₁ := evGSD W Ch sel mu P u
  hS₁ := hE
  Y := ybCpl W sel mu cst L u m2 b hY
  cp := A.cp
end OfCol
section Comparison₂
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K}
structure ChainTie {Df : DefSide Bs} {Dc : DefCols Df} {u : Dc.Mem} (ch : ColChain Dc u) (Q : KerChain K) where

  hmm : ch.mm = Q.n + 1

  coF : ∀ i (h : i ≤ Q.n), (Fin (ch.c ⟨i, by omega⟩) → K) →ₗ[K] (Q.F i).Forms

  coL : (Fin (ch.c ⟨Q.n + 1, by omega⟩) → K) →ₗ[K] Q.S₁.EqFun

  metF : ∀ i (h : i ≤ Q.n) (v : InfinitePlace K) (x : Fin (ch.c ⟨i, by omega⟩) → K),
    ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (ch.c ⟨i, by omega⟩))) (ch.X ⟨i, by omega⟩) v x ^ 2 : ℝ) : ℂ) =
      famIpAt (Q.F i) (Q.hF i) v (coF i h x) (coF i h x)

  metL : ∀ (v : InfinitePlace K) (x : Fin (ch.c ⟨Q.n + 1, by omega⟩) → K),
    ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (ch.c ⟨Q.n + 1, by omega⟩))) (ch.X ⟨Q.n + 1, by omega⟩) v x ^ 2 : ℝ) : ℂ) =
      Q.S₁.ipAt Q.hS₁ v (coL x) (coL x)

  kerF : ∀ j (h : j < Q.n) (x : Fin (ch.c ⟨j, by omega⟩) → K),
    coF (j + 1) h ((ch.Kj ⟨j, by omega⟩).mulVec x) = Q.step j (coF j h.le x)

  kerC : ∀ x : Fin (ch.c ⟨Q.n, by omega⟩) → K, coL ((ch.Kj ⟨Q.n, by omega⟩).mulVec x) = Q.cpl (coF Q.n le_rfl x)
variable {Df : DefSide Bs} {Dc : DefCols Df} {u : Dc.Mem} {ch : ColChain Dc u} {Q : KerChain K}
def ChainTie.First (T : ChainTie ch Q) (f : (Fin (ch.c 0) → K) →ₗ[K] (Q.F 0).Forms) : Prop :=
  ∀ x, T.coF 0 (Nat.zero_le _) x = f x
theorem ChainTie.last_eq (T : ChainTie ch Q) :
    (Fin.last ch.mm : Fin (ch.mm + 1)) = ⟨Q.n + 1, by have := T.hmm; omega⟩ := Fin.ext (by rw [Fin.val_last]; exact T.hmm)
def ChainTie.Last (T : ChainTie ch Q) (g : Q.S₁.EqFun →ₗ[K] Module.Dual K (Fin (Df.nV Bs.μ0) → K)) : Prop :=
  ∀ (y : Fin (ch.c ⟨Q.n + 1, by have := T.hmm; omega⟩) → K) (F : Fin (Df.nV Bs.μ0) → K),
    ch.PtL (fun l => y (Fin.cast (congrArg ch.c T.last_eq) l)) F = g (T.coL y) F
end Comparison₂
section ColFace
open Formalism.BasicNotions Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} (W : Wts X Pr.Word Rk) (Ch : Chars X Pr Rk.m) (hX : X.Ok)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {Sg : Set ℕ}
  (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr Rk (QE sel (mu : Chr X.F X.E X.K)))
abbrev ramDim (u : Pr.Word) : ℕ := (colGSD W Ch u 0).subD (colOk W Ch hX u 0) (MramV W Ch u)
abbrev ramBas (u : Pr.Word) : Basis (Fin (ramDim W Ch hX u)) X.K (MramV W Ch u) :=
  (colGSD W Ch u 0).subB (colOk W Ch hX u 0) (MramV W Ch u)
def colOfCoord (u : Pr.Word) : (Fin (ramDim W Ch hX u) → X.K) →ₗ[X.K] MfV W Ch u :=
  (MramV W Ch u).subtype ∘ₗ (ramBas W Ch hX u).equivFun.symm.toLinearMap
def colsIn {m2 : ℕ} {G : ChGlob X Rk.m} (hL : L.Ok Ch sel mu cst G m2) (u : Pr.Word) :
    (Fin (ramDim W Ch hX u) → X.K) →ₗ[X.K] (chF W sel mu L u 0).Forms :=
  startC hL u ∘ₗ colOfCoord W Ch hX u
variable {W Ch sel mu cst L}
def colPerL {P : LevFam X.E X.K Rk.r Pr.vGs} (hP : (mtildeGSD W Ch sel mu P).Ok) (Xg : Finset (G0 X.E Pr.vGs Rk.r → X.K))
    (u : Pr.Word) {n : ℕ} (ev : (Fin n → X.K) →ₗ[X.K] V0X W Ch sel mu Xg P) :
    (evGSD W Ch sel mu P u).EqFun →ₗ[X.K] Module.Dual X.K (Fin n → X.K) :=
  (PtilFF W Ch sel mu P hP u).compl₁₂ (evGSD W Ch sel mu P u).EqFun.subtype
    ((mtildeKGSD W Ch sel mu).EqFun.subtype ∘ₗ (V0X W Ch sel mu Xg P).subtype ∘ₗ ev)
def colPer {P : LevFam X.E X.K Rk.r Pr.vGs} (hP : (mtildeGSD W Ch sel mu P).Ok) (Xg : Finset (G0 X.E Pr.vGs Rk.r → X.K))
    {u : Pr.Word} {m2 : ℕ} {b : L.β (m2 + 1)} {hY : YbHyp (R := Rk) sel mu cst L u m2 b} (A : ChKer W Ch sel mu cst L P u m2 b hY)
    (hF : ∀ j, (chF W sel mu L u j).Ok) {G : ChGlob X Rk.m} (hL : L.Ok Ch sel mu cst G m2) {n : ℕ}
    (ev : (Fin n → X.K) →ₗ[X.K] V0X W Ch sel mu Xg P) :
    (Fin (ramDim W Ch hX u) → X.K) →ₗ[X.K] Module.Dual X.K (Fin n → X.K) :=
  ((BtOf W Ch sel mu P hP Xg u (colC A hF hL)).compl₂ ev) ∘ₗ (ramBas W Ch hX u).equivFun.symm.toLinearMap
end ColFace
section ColFaceAll
open Formalism.BasicNotions Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} {W : Wts X Pr.Word Rk} {Ch : Chars X Pr Rk.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ}
def colFace (hX : X.Ok) {Bs : DefBase X.K} (Df : DefSide Bs) {P : LevFam X.E X.K Rk.r Pr.vGs} (Xg : Finset (G0 X.E Pr.vGs Rk.r → X.K))
    {m2 : ℕ} {G : ChGlob X Rk.m} (mu : Bs.Tup → Tup X.F X.E X.K Sg) (cst : ∀ t, LocCst X (rowSG Pr sel (mu t)))
    (L : ∀ t, ChIdx X Pr Rk (QE sel (mu t : Chr X.F X.E X.K))) (hL : ∀ t, (L t).Ok Ch sel (mu t) (cst t) G m2)
    (hP : ∀ t, (mtildeGSD W Ch sel (mu t) P).Ok) (Mem : Type) (wd : Mem → Pr.Word) (b : ∀ t, Mem → (L t).β (m2 + 1))
    (hY : ∀ t x, YbHyp (R := Rk) sel (mu t) (cst t) (L t) (wd x) m2 (b t x))
    (A : ∀ t x, ChKer W Ch sel (mu t) (cst t) (L t) P (wd x) m2 (b t x) (hY t x)) (hF : ∀ t x j, (chF W sel (mu t) (L t) (wd x) j).Ok)
    (ev : ∀ t, (Fin (Df.nV t) → X.K) →ₗ[X.K] V0X W Ch sel (mu t) Xg P) : DefCols Df where
  Mem := Mem
  a x := ramDim W Ch hX (wd x)
  Xc x := (MramH W Ch hX (wd x)).X
  Pt x t := colPer hX (hP t) Xg (A t x) (hF t x) (hL t) (ev t)
section Face
variable {hX : X.Ok} {Bs : DefBase X.K} {Df : DefSide Bs} {P : LevFam X.E X.K Rk.r Pr.vGs}
  {Xg : Finset (G0 X.E Pr.vGs Rk.r → X.K)} {m2 : ℕ} {G : ChGlob X Rk.m} {mu : Bs.Tup → Tup X.F X.E X.K Sg}
  {cst : ∀ t, LocCst X (rowSG Pr sel (mu t))} {L : ∀ t, ChIdx X Pr Rk (QE sel (mu t : Chr X.F X.E X.K))}
  {hL : ∀ t, (L t).Ok Ch sel (mu t) (cst t) G m2} {hP : ∀ t, (mtildeGSD W Ch sel (mu t) P).Ok}
  {Mem : Type} {wd : Mem → Pr.Word} {b : ∀ t, Mem → (L t).β (m2 + 1)}
  {hY : ∀ t x, YbHyp (R := Rk) sel (mu t) (cst t) (L t) (wd x) m2 (b t x)}
  {A : ∀ t x, ChKer W Ch sel (mu t) (cst t) (L t) P (wd x) m2 (b t x) (hY t x)}
  {hF : ∀ t x j, (chF W sel (mu t) (L t) (wd x) j).Ok} {ev : ∀ t, (Fin (Df.nV t) → X.K) →ₗ[X.K] V0X W Ch sel (mu t) Xg P}
variable (hE : ∀ x, (evGSD W Ch sel (mu Bs.μ0) P (wd x)).Ok) {x : Mem}
  {ch : ColChain (colFace hX Df Xg mu cst L hL hP Mem wd b hY A hF ev) x}
abbrev memQ : KerChain X.K :=
  KerChain.ofCol W Ch sel (mu Bs.μ0) (cst Bs.μ0) (L Bs.μ0) (A Bs.μ0 x) (hF Bs.μ0 x) (hE x)
def FirstCols (T : ChainTie ch (memQ (A := A) (hF := hF) hE (x := x))) : Prop :=
  T.First ((colsIn W Ch hX sel (mu Bs.μ0) (cst Bs.μ0) (L Bs.μ0) (hL Bs.μ0) (wd x)).comp
    (LinearMap.funLeft X.K X.K (Fin.cast ch.c0.symm)))
def LastPer (T : ChainTie ch (memQ (A := A) (hF := hF) hE (x := x))) : Prop :=
  T.Last (colPerL (hP Bs.μ0) Xg (wd x) (ev Bs.μ0))
end Face
end ColFaceAll
section Generic
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {Bs : DefBase K} {Df0 Df1 : DefSide Bs} {Dc : DefCols Df1} {Sp : SPer Dc} {N : IndefNum Bs}
def DivClauses {Pl : Type} [Fintype Pl] [DecidableEq Pl] (P : IndefCore Df0 Df1 Dc Sp N) (R : RecNums Bs.J Pl)
    (u : Dc.Mem) (Nu : Submodule (𝓞 K) (Fin (Dc.a u) → K)) (sg : HeightOneSpectrum (𝓞 K) → ℝ) : Prop :=
  (∀ φ ∈ shiftLat Nu sg, P.cols.col.B u φ ∈ Formalism.HN.dualLat P.cols.RR) ∧
  (∃ cu : InfinitePlace K → ℝ, (∀ v, 0 < cu v ∧
      Formalism.HN.opNormAt (Pi.basisFun K (Fin (Dc.a u))) (Dc.Xc u) (Pi.basisFun K (Fin P.cols.D)).dualBasis
        (Formalism.HN.dualFrame P.cols.XE) v (P.cols.col.B u) ^ 2 ≤ cu v) ∧
    (1 / (Formalism.HN.nPl K : ℝ)) * ∑ v, Real.log (cu v) = R.hu - meanLog P.cols.κ) ∧
  P.cols.muCC - meanLog P.cols.κ + R.hu - 2 * FoOf P ≤ R.rhs ∧
  Formalism.HN.muDef (Pi.basisFun K (Fin (Dc.a u))) (Dc.Xc u) (shiftLat Nu sg) =
    Formalism.HN.muDef (Pi.basisFun K (Fin (Dc.a u))) (Dc.Xc u) Nu +
      2 * ∑ᶠ w : HeightOneSpectrum (𝓞 K), lw w * (shiftZ sg w : ℝ)
end Generic
section Concrete
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
def faceOf (A : FamIn K G Pl0 T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
    (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
    (Zsc : DefSub A.fam.amb → IndefScale A.fam.base) : DefSub A.fam.amb → DefFace A.fam.base :=
  fun Zs => ⟨A.side P0 ψ0 Zs, A.side P1 ψ1 Zs, Dc Zs, Sp Zs, Zsc Zs⟩
end Concrete
section ConcreteCol
open Formalism.BasicNotions Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} {W : Wts X Pr.Word Rk} {Ch : Chars X Pr Rk.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ}
  {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
abbrev kerRec {Bs : DefBase X.K} {P : LevFam X.E X.K Rk.r Pr.vGs} {m2 : ℕ} (mu : Bs.Tup → Tup X.F X.E X.K Sg)
    (cst : ∀ t, LocCst X (rowSG Pr sel (mu t))) (L : ∀ t, ChIdx X Pr Rk (QE sel (mu t : Chr X.F X.E X.K))) {Mem : Type}
    (wd : Mem → Pr.Word) (b : ∀ t, Mem → (L t).β (m2 + 1)) (hY : ∀ t x, YbHyp (R := Rk) sel (mu t) (cst t) (L t) (wd x) m2 (b t x))
    (Am : Formalism.L2.Ker.Amb X) (hK : ∀ t x, Formalism.L2.Ker.KerEquivC W Ch sel (mu t) (cst t) (L t) Am (wd x) m2 (b t x) (hY t x) P) :
    ∀ t x, ChKer W Ch sel (mu t) (cst t) (L t) P (wd x) m2 (b t x) (hY t x) :=
  fun t x => Formalism.L2.Ker.chKerC W Ch sel (mu t) (cst t) (L t) Am (wd x) m2 (b t x) (hY t x) P (hK t x)
end ConcreteCol
end Formalism.L2.DIV
namespace Formalism.L2.DIV.Inst
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Examples₂ Formalism.L2.DIV
open Formalism.LatticeIndexTer (ph)
theorem e8 : (41 : ℝ) ≤ Real.exp 8 := by
  have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have h8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
  have h4' : (9 : ℝ) ≤ Real.exp 4 := by rw [h4]; nlinarith
  rw [h8]
  nlinarith
theorem l8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
theorem l8' : Real.log 8 ≤ 7 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
  linarith
theorem La8 : Real.log (8 * Real.exp 8 * 1) = Real.log 8 + 8 := by
  rw [mul_one, Real.log_mul (by norm_num) (Real.exp_pos 8).ne', Real.log_exp]
theorem neg_three_le_phi_three : -3 ≤ ph 3 := by
  show -3 ≤ 3 * Real.log 3 - 3
  have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  linarith
theorem ph32 : ph 3 - ph 2 ≤ 36 := by
  show (3 * Real.log 3 - 3) - (2 * Real.log 2 - 2) ≤ 36
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  linarith
def recNumsExample (J : Type) [Fintype J] [Unique J] (ce : ℝ) (hce : 36 ≤ ce) : RecNums J (Fin 1) where
  TT := Finset.univ
  logT := 1
  aT := fun _ => 2
  r := 1
  ν := fun _ _ _ => 3
  logH := fun _ _ => ph 3 - ph 2
  x := 8
  eps := 1
  L := 8
  b := Real.exp 8
  a := 8 * Real.exp 8
  rd := 1
  La := Real.log (8 * Real.exp 8 * 1)
  B0 := 1 * 1 * Real.exp 8 * (8 : ℝ) ^ (1 : ℝ)
  Nc := 1
  m := 1
  f := 1
  k := 1
  Nn := 2
  S := 0
  tt := 0
  η := 0
  w'' := 0
  b' := 1
  lam0 := 1
  C0 := 36
  ce := ce
  Ch := 36
  nV := 1
  Lp := 1
  logOm := 1 / 2
  pq := fun _ => 1
  w := fun _ _ => 1
  eE := fun _ _ => 0
  δ := fun _ _ => 0
  weight_height_sum_le := fun _ ρ => by fin_cases ρ; simp
  weight_sum_eq := fun _ ρ => by fin_cases ρ; simp; norm_num
  p1 := by norm_num
  p2 := one_pos
  p3 := (Real.rpow_one 8).symm
  p4 := rfl
  p5 := rfl
  p6 := le_refl _
  p7 := by simp
  p8 := by linarith [l8']
  p9 := rfl
  p10 := rfl
  p11 := zero_le_one
  p12 := by simp
  p13 := by simp
  p14 := le_refl _
  p15 := le_refl _
  p16 := le_refl _
  p17 := by norm_num
  p18 := le_refl _
  p19 := le_refl _
  p20 := le_refl _
  p21 := fun _ _ => ⟨zero_le_one, by linarith [e8]⟩
  p22 := fun _ => by simp
  p23 := by rw [La8, abs_of_pos (by norm_num)]; linarith [l8]
  p24 := by linarith [e8]
  p25 := by linarith [e8]
  p26 := by linarith [e8]
  p27 := by linarith [e8]
  p28 := by linarith [e8]
  p29 := by norm_num
  p30 := by norm_num
  p31 := by linarith [e8]
  p32 := by linarith [e8]
  p33 := by linarith [e8]
  p34 := zero_le_one
  p35 := zero_le_one
  p36 := zero_le_one
  p37 := by norm_num
  p38 := zero_le_one
  c1 := by norm_num
  c2 := hce
  c3 := by norm_num
  c4 := le_refl _
  c5 := by rw [La8]; linarith [l8]
  sE := fun _ _ => by rw [La8]; linarith [l8]
  sδ := fun _ ρ => by fin_cases ρ; simp; norm_num
def exampleHeightNumbers (J : Type) [Fintype J] [Unique J] (ce : ℝ) (hce : 36 ≤ ce) (Emb : Type) [Fintype Emb] [Nonempty Emb] :
    HtNums (recNumsExample J ce hce) Emb where
  hPn := 0
  g0 := fun _ => 0
  MainNotions := fun _ _ => 2
  logOmτ := fun _ _ => 1 / 2
  logth0 := fun _ => 0
  logh := fun _ => 0
  logh' := fun _ => 0
  vv := 0
  logg := 1
  C2 := 1
  Cth := 0
  C4 := 0
  c5 := 1
  c6 := 1
  CT := 1
  C8 := 1
  Ce := 1
  ev := 2
  bT := fun _ => 0
  nτ := fun _ => 3 / 2
  lam1 := fun _ => 3 / 2
  D0 := fun _ => 0
  D1 := fun _ => 0
  logc := fun _ => 0
  logxi := fun _ => 0
  Cev := 1
  i1 := fun _ => by
    have hn : (Fintype.card Emb : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    show (∑ _s : Emb, (1 / 2 : ℝ)) / (Fintype.card Emb : ℝ) = 1 / 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  i2 := fun _ _ => by
    show (2 : ℝ) ≤ 1 * 1 * 1 ^ 2 * 2 ^ 2 * (1 + 1) + 1 * 1 * 2 ^ 2 * 1
    norm_num
  i3 := by simp
  i4 := fun _ => by simp
  i5 := fun _ => by simp
  i6 := fun _ => ⟨le_refl _, by show (0 : ℝ) ≤ 2 ^ 2; norm_num⟩
  i7 := fun _ => by
    show Real.log (8 + 32 * ((Fintype.card (Fin 1) : ℝ) * 0) * 0) ≤ 1 * Real.log (8 * Real.exp 8 * 1)
    rw [La8]; simp
  i8 := fun _ _ => by
    show Real.log (2 * (∑ _i : Fin 1, (3 : ℝ)) + 2) ≤ 1 * Real.log (8 * Real.exp 8 * 1)
    rw [La8]
    have : (2 * (∑ _i : Fin 1, (3 : ℝ)) + 2) = 8 := by simp; norm_num
    rw [this]; linarith
  i9 := by show (1 : ℝ) ≤ 1 * 8; norm_num
  i10 := by norm_num
  t1 := by
    show (0 : ℝ) ≤ -(∑ _τ : Fin 1, (3 / 2 : ℝ) * 1) + (∑ _τ : Fin 1, (2 * (0 : ℝ) + 0)) + 2
    simp; norm_num
  t2 := fun _ => by simp
  t3 := fun _ => by
    show (0 : ℝ) ≤ 2 * (2 - 1) / 2 * Real.log (2 * (8 * Real.exp 8))
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (8 * Real.exp 8) by linarith [e8])
    linarith
  t4 := fun _ => by norm_num
  t5 := fun _ _ => by show (3 / 2 : ℝ) = 2 - (2 - 1) / 2; norm_num
  t6 := fun τ h => absurd (Finset.mem_univ τ) h
  t7 := fun _ => by simp [recNumsExample]
  t8 := fun _ => by simp [recNumsExample]
  t9 := fun _ _ => by show (0 : ℝ) ≤ 2 * 1; norm_num
  t10 := by
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) ≤ 1; norm_num
    · show (1 : ℝ) ≤ 1 * 1 * 8; norm_num
    · norm_num
  t11 := by
    refine ⟨?_, by norm_num⟩
    show (2 : ℝ) ≤ 1 * 1 * 2 ^ 2 * Real.log (8 * Real.exp 8 * 1)
    rw [La8]; linarith [l8]
  k1 := by show 2 * (16 + 1 + 1) ≤ (36 : ℝ); norm_num
  k2 := by show (0 : ℝ) + 1 + 2 * 1 + 1 + 2 * 0 + 2 * 1 * 1 ≤ 36; norm_num
  k3 := by show 2 * ((1 : ℝ) + 0) * (1 + 1) ≤ 36; norm_num
theorem exampleHeightNumbers_size_nonneg (J : Type) [Fintype J] [Unique J] (ce : ℝ) (hce : 36 ≤ ce) (Emb : Type) [Fintype Emb] [Nonempty Emb]
    (j : J) (s : Emb) : 0 ≤ (exampleHeightNumbers J ce hce Emb).sz j s := by
  have : (exampleHeightNumbers J ce hce Emb).sz j s = ph 3 + 7 / 2 := by
    show (∑ _τ : Fin 1, ((∑ _i : Fin 1, ph 3) - (∑ _i : Fin 1, (3 : ℝ)) * (1 / 2))) + (Fintype.card (Fin 1) : ℝ) * 0 * 0 +
      ((Fintype.card (Fin 1) : ℝ) * 0 * Real.log (8 + 32 * ((Fintype.card (Fin 1) : ℝ) * 0) * 0) + 2 * 2 +
        (∑ _τ : Fin 1, (1 + 2 * (0 : ℝ) * Real.log (2 * (∑ _i : Fin 1, (3 : ℝ)) + 2))) + ((0 : ℝ) + 0)) = ph 3 + 7 / 2
    simp; ring
  rw [this]; linarith [neg_three_le_phi_three]
theorem recNumsExample_hX_nonpos (J : Type) [Fintype J] [Unique J] (ce : ℝ) (h : 36 ≤ ce) (j : J) : (recNumsExample J ce h).hX j ≤ 0 := by
  show (∑ _ρ : Fin 1, (ph 3 - ph 2)) - 36 * 1 * 1 ^ 2 * 1 ≤ 0
  rw [Fin.sum_univ_one]
  linarith [ph32]
theorem le_recNumsExample_errB (J : Type) [Fintype J] [Unique J] (t : ℝ) :
    t ≤ (recNumsExample J (36 + |t|) (by linarith [abs_nonneg t])).errB := by
  show t ≤ (36 + |t|) * 1 * ((8 : ℝ) ^ (1 : ℝ) * (1 * 1 * Real.exp 8 * (8 : ℝ) ^ (1 : ℝ) + 1))
  rw [Real.rpow_one]
  have he := Real.exp_pos 8
  have ha := abs_nonneg t
  have hle := le_abs_self t
  have h1 : (1 : ℝ) ≤ 8 * (1 * 1 * Real.exp 8 * 8 + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 36 + |t|)]
theorem sl_coord {K : Type} [Field K] [NumberField K] [StarRing K] (x : Fin 1 → K) (hx : x ∈ sl K 1) :
    ∃ r : 𝓞 K, x 0 = (r : K) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 K)).1 hx
  refine ⟨c 0, ?_⟩
  rw [← hc]
  simp [sb, Algebra.smul_def]
theorem toDual_one {K : Type} [Field K] (x y : Fin 1 → K) : (Pi.basisFun K (Fin 1)).toDual x y = x 0 * y 0 := by
  have hy : y = y 0 • (Pi.basisFun K (Fin 1)) 0 := by
    ext i
    fin_cases i
    simp
  conv_lhs => rw [hy]
  rw [map_smul, Basis.toDual_apply_left, Pi.basisFun_repr, smul_eq_mul, mul_comm]
theorem chain_one : chainMat (R := K3) (m := 1) (c := fun _ => 1) (fun _ => (1 : Matrix (Fin 1) (Fin 1) K3)) (Fin.last 1) = 1 := by
  show (1 : Matrix (Fin 1) (Fin 1) K3) * 1 = 1
  exact mul_one _
theorem norm_toDual (v : InfinitePlace K3) :
    Formalism.HN.opNormAt (Pi.basisFun K3 (Fin 1)) (fr K3 1) (Pi.basisFun K3 (Fin 1)).dualBasis
      (Formalism.HN.dualFrame (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))) v (Pi.basisFun K3 (Fin 1)).toDual ^ 2 ≤ Real.exp 0 := by
  have hM : (Formalism.HN.dualFrame (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) v)⁻¹ *
      (LinearMap.toMatrix (Pi.basisFun K3 (Fin 1)) (Pi.basisFun K3 (Fin 1)).dualBasis
        (Pi.basisFun K3 (Fin 1)).toDual).map v.embedding * fr K3 1 v = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Formalism.HN.dualFrame, fr, LinearMap.toMatrix_apply, toDual_one]
  have h1 : Formalism.HN.opNormAt (Pi.basisFun K3 (Fin 1)) (fr K3 1) (Pi.basisFun K3 (Fin 1)).dualBasis
      (Formalism.HN.dualFrame (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))) v (Pi.basisFun K3 (Fin 1)).toDual ≤ 1 := by
    rw [Formalism.HN.opNormAt, hM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp
  have h0 := OperatorNormFrames.opNormAt_nonneg (Pi.basisFun K3 (Fin 1)) (fr K3 1) (Pi.basisFun K3 (Fin 1)).dualBasis
      (Formalism.HN.dualFrame (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))) v (Pi.basisFun K3 (Fin 1)).toDual
  rw [Real.exp_zero]
  nlinarith
def chOne (v0 : InfinitePlace K3) : ColChain (one.dc K3 v0) () where
  mm := 1
  lf := fun _ => 0
  c := fun _ => 1
  c0 := rfl
  X := fun _ => fr K3 1
  X_unit := fun _ v => by simp [fr]
  X_zero := fun _ _ _ => rfl
  Kj := fun _ => (1 : Matrix (Fin 1) (Fin 1) K3)
  PtL := (Pi.basisFun K3 (Fin 1)).toDual
  fact := fun φ F => by
    show (Pi.basisFun K3 (Fin 1)).toDual φ F = (Pi.basisFun K3 (Fin 1)).toDual
      ((chainMat (R := K3) (m := 1) (c := fun _ => 1) (fun _ => (1 : Matrix (Fin 1) (Fin 1) K3)) (Fin.last 1)).mulVec φ) F
    rw [chain_one, Matrix.one_mulVec]
def chTwo (v0 : InfinitePlace K3) : ColChain (two.dc K3 v0 3) () where
  mm := 1
  lf := fun _ => 0
  c := fun _ => 1
  c0 := rfl
  X := fun _ => fr K3 1
  X_unit := fun _ v => by simp [fr]
  X_zero := fun _ _ _ => rfl
  Kj := fun _ => (1 : Matrix (Fin 1) (Fin 1) K3)
  PtL := (Pi.basisFun K3 (Fin 1)).toDual
  fact := fun φ F => by
    show (Pi.basisFun K3 (Fin 1)).toDual φ F = (Pi.basisFun K3 (Fin 1)).toDual
      ((chainMat (R := K3) (m := 1) (c := fun _ => 1) (fun _ => (1 : Matrix (Fin 1) (Fin 1) K3)) (Fin.last 1)).mulVec φ) F
    rw [chain_one, Matrix.one_mulVec]
def cbStd {m : ℕ} (Kj : ∀ _ : Fin m, Matrix (Fin 1) (Fin 1) K3) (ht : ∀ j (v : InfinitePlace K3), ‖v.embedding (Kj j 0 0)‖ ^ 2 ≤ 1) :
    CBData (c := fun _ => 1) (fun _ => fr K3 1) Kj where
  AA := fun _ => Fin 1
  Cl := fun _ _ => Unit
  W := fun _ _ => ℂ
  γ := fun _ _ => 1
  Φ := fun _ _ x p => x p.1
  ε := fun _ _ _ _ => 1
  T := fun j v p q => (v.embedding (Kj j q.1 p.1)) • ContinuousLinearMap.id ℂ ℂ
  hcl := fun _ => 1
  tmax := fun _ _ => 1
  hyp := Formalism.DimensionVariation.cbHyp_matrix K3 m (fun _ => 1) Kj (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun j v q p => by rw [Subsingleton.elim q 0, Subsingleton.elim p 0]; exact ht j v)
theorem cbStd_sq {m : ℕ} (Kj : ∀ _ : Fin m, Matrix (Fin 1) (Fin 1) K3) (ht : ∀ j (v : InfinitePlace K3), ‖v.embedding (Kj j 0 0)‖ ^ 2 ≤ 1)
    (j : Fin m) (v : InfinitePlace K3) : (cbStd Kj ht).sq j v = 1 := by
  have hc : ∀ inst : Fintype (Fin 1), @Fintype.card (Fin 1) inst = 1 := fun inst => by convert Fintype.card_fin 1
  show Formalism.DimensionVariation.cbSq (@Fintype.card (Fin 1) _) (@Fintype.card (Fin 1) _) 1 1 1 = 1
  rw [hc]
  norm_num [Formalism.DimensionVariation.cbSq]
theorem one_entry (v : InfinitePlace K3) : ‖v.embedding ((1 : Matrix (Fin 1) (Fin 1) K3) 0 0)‖ ^ 2 ≤ 1 := by
  simp
def tOne : ℝ := lcv (fr K3 1) (sl K3 1) / ((1 : ℕ) : ℝ)
def recOne : RecNums Unit (Fin 1) := recNumsExample Unit (36 + |tOne|) (by linarith [abs_nonneg tOne])
def exampleDivisionInputs (v0 : InfinitePlace K3) : DivInputs (coreOne v0) recOne () (sl K3 1) (fun _ => 0) where
  Nu_lat := sl_lattice K3 1
  sg_fin := by
    have h : shiftZ (K := K3) (fun _ => (0 : ℝ)) = 0 := by funext w; simp [shiftZ]
    rw [h, Function.support_zero]; exact Set.finite_empty
  val2 := fun w φ hφ F hF => by
    right
    obtain ⟨r, hr⟩ := sl_coord φ hφ
    obtain ⟨s, hs⟩ := sl_coord F hF
    show ((0 : ℝ)) ≤ (vw w ((Pi.basisFun K3 (Fin 1)).toDual φ F) : ℝ)
    rw [toDual_one, hr, hs, ← map_mul]
    exact_mod_cast ValuationRepresentative.vw_int_nonneg w (r * s)
  Xc_unit := fun v => by simp [fr]
  a_pos := one_pos
  X0 := fun _ => 1
  base_matrix_det_unit := fun v => ⟨by simp, by simp [Matrix.map_one]⟩
  ch := chOne v0
  hn := exampleHeightNumbers Unit _ _ _
  nP := fun v => norm_toDual v
  cb := cbStd (m := 1) (fun _ => 1) (fun _ v => one_entry v)
  nKcb := fun _ v => by
    have h : ∀ t : ℝ, t = 1 → Real.log t = 0 := fun t ht => by rw [ht, Real.log_one]
    refine (h _ ?_).trans_le (Finset.sum_nonneg fun _ _ => exampleHeightNumbers_size_nonneg _ _ _ _ _ _)
    exact cbStd_sq _ _ _ _
  eig6 := by
    show ∑ j : Unit, recOne.hX j ≤ ∑ _j : Unit, (0 : ℝ)
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact recNumsExample_hX_nonpos _ _ _ _
  eb := fun _ _ => sb K3 1
  heb := fun _ w => by
    show IsLocBasis (matLat (1 : Matrix (Fin 1) (Fin 1) K3) (sl K3 1)) w (sb K3 1)
    rw [Examples₂.matLat_one]; exact locB K3 1 w
  Sy := ∅
  Sy_tw := fun _ h => h
  G0 := fun y _ => by
    show vw y (gramR (quotGram (1 : Matrix (Fin 1) (Fin 1) K3) 1) (sb K3 1)) = 0
    simp [quotGram, gramR_one, ValuationRepresentative.vw_one]
  LG := 0
  E3 := 0
  E2 := fun _ => 0
  gy := fun _ => 0
  ηy := fun _ _ => 0
  bi := fun y h => absurd h (Finset.notMem_empty y)
  bLG := by simp
  biv := fun y h => absurd h (Finset.notMem_empty y)
  borderedMinorImage := fun _ => by simp
  twisted_third_sum_le := by simp
  El3 := tOne
  L3main := by
    show ∑ _j : Unit, tOne ≤ (∑ _j : Unit, ∑ _ρ : Fin 1, (1 : ℝ) * 1 * (1 / 2)) + tOne
    simp
  errB := by
    show tOne + 0 + (∑ _j : Unit, ((0 : ℝ) + 0)) + 0 ≤ recOne.errB
    simp only [Finset.univ_unique, Finset.sum_singleton, add_zero]
    exact le_recNumsExample_errB Unit tOne
  Q := 1 + |boundB (coreOne v0) 0 0 (fun _ => 0) + (one.num K3 v0).hh + 28 * (one.num K3 v0).la|
  de0 := by show (0 : ℝ) ≤ 0; exact le_refl _
  deQ := by show 3 * (0 : ℝ) * _ ≤ 1; simp
  Q1 := by linarith [abs_nonneg (boundB (coreOne v0) 0 0 (fun _ => 0) + (one.num K3 v0).hh + 28 * (one.num K3 v0).la)]
  Qb := by linarith [le_abs_self (boundB (coreOne v0) 0 0 (fun _ => 0) + (one.num K3 v0).hh + 28 * (one.num K3 v0).la)]
  la_le := by show (0 : ℝ) ≤ 1; norm_num
  constant_ge_twenty_eight := by show (28 : ℝ) ≤ 36; norm_num
def tTwo (w : HeightOneSpectrum (𝓞 K3)) : ℝ :=
  lcv (scaleFrame (fun _ => (5 : ℝ)) (fr K3 1)) (sl K3 1) / ((1 : ℕ) : ℝ) + ∑ y ∈ pairSet w, lw y * (2 / ellw y ^ 2)
def recTwo (w : HeightOneSpectrum (𝓞 K3)) : RecNums Unit (Fin 1) :=
  recNumsExample Unit (36 + |tTwo w|) (by linarith [abs_nonneg (tTwo w)])
theorem two_val (w : HeightOneSpectrum (𝓞 K3)) (t : Bool) (φ F : Fin 1 → K3) (hφ : φ ∈ sl K3 1) (hF : F ∈ sl K3 1) :
    0 ≤ vw w ((cond t ((3 : K3) • (Pi.basisFun K3 (Fin 1)).toDual) (Pi.basisFun K3 (Fin 1)).toDual) φ F) := by
  obtain ⟨r, hr⟩ := sl_coord φ hφ
  obtain ⟨s, hs⟩ := sl_coord F hF
  cases t
  · simp only [cond_false]
    rw [toDual_one, hr, hs, ← map_mul]
    exact ValuationRepresentative.vw_int_nonneg w (r * s)
  · simp only [cond_true, LinearMap.smul_apply, toDual_one, hr, hs, smul_eq_mul]
    have : (3 : K3) * ((r : K3) * (s : K3)) = ((r * s + r * s + r * s : 𝓞 K3) : K3) := by push_cast; ring
    rw [this]
    exact ValuationRepresentative.vw_int_nonneg w (r * s + r * s + r * s)
open scoped Classical in

def inpTwoOf (v0 : InfinitePlace K3) (w : HeightOneSpectrum (𝓞 K3)) (sg : HeightOneSpectrum (𝓞 K3) → ℝ)
    (hfin : (Function.support (shiftZ sg)).Finite)
    (hval : ∀ y, ∀ φ ∈ sl K3 1, ∀ F ∈ sl K3 1,
      (cond (decide (y ∈ pairSet w)) ((3 : K3) • (Pi.basisFun K3 (Fin 1)).toDual) (Pi.basisFun K3 (Fin 1)).toDual) φ F = 0 ∨
      sg y ≤ (vw y ((cond (decide (y ∈ pairSet w)) ((3 : K3) • (Pi.basisFun K3 (Fin 1)).toDual)
        (Pi.basisFun K3 (Fin 1)).toDual) φ F) : ℝ)) :
    DivInputs (coreTwo v0 w) (recTwo w) () (sl K3 1) sg where
  Nu_lat := sl_lattice K3 1
  sg_fin := hfin
  val2 := hval
  Xc_unit := fun v => by simp [fr]
  a_pos := one_pos
  X0 := fun _ => 1
  base_matrix_det_unit := fun v => ⟨by simp, by simp [Matrix.map_one]⟩
  ch := chTwo v0
  hn := exampleHeightNumbers Unit _ _ _
  nP := fun v => norm_toDual v
  cb := cbStd (m := 1) (fun _ => 1) (fun _ v => one_entry v)
  nKcb := fun _ v => by
    have h : ∀ t : ℝ, t = 1 → Real.log t = 0 := fun t ht => by rw [ht, Real.log_one]
    refine (h _ ?_).trans_le (Finset.sum_nonneg fun _ _ => exampleHeightNumbers_size_nonneg _ _ _ _ _ _)
    exact cbStd_sq _ _ _ _
  eig6 := by
    show ∑ j : Unit, (recTwo w).hX j ≤
      ∑ _j : Unit, Finset.univ.inf' Finset.univ_nonempty fun v : InfinitePlace K3 => Real.log ((fun _ => (5 : ℝ)) v)
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact (recNumsExample_hX_nonpos _ _ _ _).trans (Finset.le_inf' _ _ fun v _ => Real.log_nonneg (by norm_num))
  eb := fun _ _ => sb K3 1
  heb := fun _ y => by
    show IsLocBasis (matLat (1 : Matrix (Fin 1) (Fin 1) K3) (sl K3 1)) y (sb K3 1)
    rw [Examples₂.matLat_one]; exact locB K3 1 y
  Sy := pairSet w
  Sy_tw := fun _ h => h
  G0 := fun y _ => by
    show vw y (gramR (quotGram (1 : Matrix (Fin 1) (Fin 1) K3) 1) (sb K3 1)) = 0
    simp [quotGram, gramR_one, ValuationRepresentative.vw_one]
  LG := 0
  E3 := ∑ y ∈ pairSet w, lw y * (2 / ellw y ^ 2)
  E2 := fun _ => 0
  gy := fun _ => 0
  ηy := fun _ _ => 0
  bi := fun y _ => by
    show (vw y (gramR (quotGram (1 : Matrix (Fin 1) (Fin 1) K3) 1) (sb K3 1)) : ℝ) ≤ ((1 : ℕ) : ℝ) * 0
    simp [quotGram, gramR_one, ValuationRepresentative.vw_one]
  bLG := by simp
  biv := fun y _ _ => by
    show (jw (1 : Matrix (Fin 1) (Fin 1) K3) y (sl K3 1) : ℝ) ≤ ((ramw y : ℝ) * 0) * ((1 : ℕ) : ℝ) + 0
    rw [jw_std]; simp
  borderedMinorImage := fun _ => by simp
  twisted_third_sum_le := le_refl _
  El3 := lcv (scaleFrame (fun _ => (5 : ℝ)) (fr K3 1)) (sl K3 1) / ((1 : ℕ) : ℝ)
  L3main := by
    show ∑ _j : Unit, lcv (scaleFrame (fun _ => (5 : ℝ)) (fr K3 1)) (sl K3 1) / ((1 : ℕ) : ℝ) ≤
      (∑ _j : Unit, ∑ _ρ : Fin 1, (1 : ℝ) * 1 * (1 / 2)) + lcv (scaleFrame (fun _ => (5 : ℝ)) (fr K3 1)) (sl K3 1) / ((1 : ℕ) : ℝ)
    simp
  errB := by
    show lcv (scaleFrame (fun _ => (5 : ℝ)) (fr K3 1)) (sl K3 1) / ((1 : ℕ) : ℝ) + 0 + (∑ _j : Unit, ((0 : ℝ) + 0)) +
      ∑ y ∈ pairSet w, lw y * (2 / ellw y ^ 2) ≤ (recTwo w).errB
    simp only [Finset.univ_unique, Finset.sum_singleton, add_zero]
    exact le_recNumsExample_errB Unit (tTwo w)
  Q := 1 + |boundB (coreTwo v0 w) 0 (∑ y ∈ pairSet w, lw y * (2 / ellw y ^ 2)) (fun _ => 0) +
    (two.num K3 v0 (pairSet w) 3 (fun _ => 2) (fun _ => 5)).hh + 28 * (two.num K3 v0 (pairSet w) 3 (fun _ => 2) (fun _ => 5)).la|
  de0 := by show (0 : ℝ) ≤ 0; exact le_refl _
  deQ := by show 3 * (0 : ℝ) * _ ≤ 1; simp
  Q1 := by linarith [abs_nonneg (boundB (coreTwo v0 w) 0 (∑ y ∈ pairSet w, lw y * (2 / ellw y ^ 2)) (fun _ => 0) +
    (two.num K3 v0 (pairSet w) 3 (fun _ => 2) (fun _ => 5)).hh + 28 * (two.num K3 v0 (pairSet w) 3 (fun _ => 2) (fun _ => 5)).la)]
  Qb := by linarith [le_abs_self (boundB (coreTwo v0 w) 0 (∑ y ∈ pairSet w, lw y * (2 / ellw y ^ 2)) (fun _ => 0) +
    (two.num K3 v0 (pairSet w) 3 (fun _ => 2) (fun _ => 5)).hh + 28 * (two.num K3 v0 (pairSet w) 3 (fun _ => 2) (fun _ => 5)).la)]
  la_le := by show (0 : ℝ) ≤ 1; norm_num
  constant_ge_twenty_eight := by show (28 : ℝ) ≤ 36; norm_num
open scoped Classical in

def inpTwo (v0 : InfinitePlace K3) (w : HeightOneSpectrum (𝓞 K3)) :
    DivInputs (coreTwo v0 w) (recTwo w) () (sl K3 1) (fun _ => 0) :=
  inpTwoOf v0 w (fun _ => 0)
    (by
      have h : shiftZ (K := K3) (fun _ => (0 : ℝ)) = 0 := by funext w; simp [shiftZ]
      rw [h, Function.support_zero]; exact Set.finite_empty)
    (fun y φ hφ F hF => by
      right
      have h := two_val y (decide (y ∈ pairSet w)) φ F hφ hF
      exact_mod_cast h)
open scoped Classical in

def sgf (w : HeightOneSpectrum (𝓞 K3)) (y : HeightOneSpectrum (𝓞 K3)) : ℝ :=
  if y ∈ pairSet w then 1 else 0
theorem vw3 (y : HeightOneSpectrum (𝓞 K3)) (h : ((3 : ℕ) : 𝓞 K3) ∈ y.asIdeal) : 1 ≤ vw y ((3 : ℕ) : K3) := by
  have := ((Formalism.DivisionValues.lwSumPrime K3 3 Nat.prime_three).2.2.1 y).1 h
  omega
open scoped Classical in

def inpShift (v0 : InfinitePlace K3) (w : HeightOneSpectrum (𝓞 K3))
    (h3 : ∀ y ∈ pairSet w, ((3 : ℕ) : 𝓞 K3) ∈ y.asIdeal) :
    DivInputs (coreTwo v0 w) (recTwo w) () (sl K3 1) (sgf w) :=
  inpTwoOf v0 w (sgf w)
    (by
      apply (pairSet w).finite_toSet.subset
      intro y hy
      by_contra hn
      apply hy
      simp [shiftZ, sgf, show y ∉ pairSet w from hn])
    (fun y φ hφ F hF => by
      obtain ⟨r, hr⟩ := sl_coord φ hφ
      obtain ⟨s, hs⟩ := sl_coord F hF
      by_cases hy : y ∈ pairSet w
      · simp only [hy, decide_true, cond_true, LinearMap.smul_apply, smul_eq_mul, sgf, if_true]
        rw [toDual_one, hr, hs]
        by_cases h0 : ((r : K3) * (s : K3)) = 0
        · left; rw [h0, mul_zero]
        · right
          have h3' : (3 : K3) ≠ 0 := by norm_num
          rw [ValuationRepresentative.vw_mul y 3 _ h3' h0]
          have ha : 1 ≤ vw y (3 : K3) := by
            have := vw3 y (h3 y hy); simpa using this
          have hb : 0 ≤ vw y ((r : K3) * (s : K3)) := by
            rw [← map_mul]; exact ValuationRepresentative.vw_int_nonneg y (r * s)
          exact_mod_cast (by omega : (1 : ℤ) ≤ vw y 3 + vw y ((r : K3) * (s : K3)))
      · right
        have h := two_val y (decide (y ∈ pairSet w)) φ F hφ hF
        rw [show sgf w y = 0 by simp [sgf, hy]]
        exact_mod_cast h)
def kk : Fin 2 → K3 := ![2, 2⁻¹]
theorem chain_two : chainMat (R := K3) (m := 2) (c := fun _ => 1) (fun j => kk j • (1 : Matrix (Fin 1) (Fin 1) K3)) (Fin.last 2) = 1 := by
  show (kk 1 • (1 : Matrix (Fin 1) (Fin 1) K3)) * ((kk 0 • (1 : Matrix (Fin 1) (Fin 1) K3)) * 1) = 1
  have h : kk 1 * kk 0 = 1 := by
    show (2 : K3)⁻¹ * 2 = 1
    exact inv_mul_cancel₀ two_ne_zero
  rw [mul_one, Matrix.smul_mul, one_mul, smul_smul, h, one_smul]
def chThree (v0 : InfinitePlace K3) : ColChain (three.dc K3 v0) () where
  mm := 2
  lf := fun l => l
  c := fun _ => 1
  c0 := rfl
  X := fun _ => fr K3 1
  X_unit := fun _ v => by simp [fr]
  X_zero := fun _ _ _ => rfl
  Kj := fun j => kk j • (1 : Matrix (Fin 1) (Fin 1) K3)
  PtL := (Pi.basisFun K3 (Fin 1)).toDual
  fact := fun φ F => by
    show (Pi.basisFun K3 (Fin 1)).toDual φ F = (Pi.basisFun K3 (Fin 1)).toDual
      ((chainMat (R := K3) (m := 2) (c := fun _ => 1) (fun j => kk j • (1 : Matrix (Fin 1) (Fin 1) K3)) (Fin.last 2)).mulVec φ) F
    rw [chain_two, Matrix.one_mulVec]
abbrev pt : Formalism.L2.Col.GSD K3 := Formalism.L2.Col.GSD.triv K3 Unit Unit
theorem pt_ok : pt.Ok := Formalism.L2.Col.GSD.triv_ok K3 Unit Unit inferInstance (fun _ => inferInstance)
instance cl_unique (S : Formalism.L2.Col.GSD K3) [Unique S.D] : Unique S.Cl where
  default := S.cls default
  uniq a := Quotient.inductionOn a fun x => by rw [Subsingleton.elim x default]; rfl
theorem wt_one (S : Formalism.L2.Col.GSD K3) [Subsingleton S.G] (h : S.Ok) (s : S.Sec) (c : S.Cl) : (S.toCSDOf h s).wt c = 1 := by
  show @Fintype.card _ ((S.toCSDOf h s).finGam c) = 1
  exact (@Fintype.card_eq_one_iff _ ((S.toCSDOf h s).finGam c)).2 ⟨1, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
abbrev ptY : Formalism.L2.Col.Cpl pt where
  Yb := Unit
  ys _ := Set.univ
  fin _ := Set.finite_univ
  equiv _ _ _ := Iff.rfl
def sK (a : K3) : Formalism.L2.Col.ClsKer pt pt := ⟨fun _ _ => a • LinearMap.id, fun _ _ _ _ => LinearMap.ext fun _ => rfl⟩
def cK (a b : K3) : Formalism.L2.Col.CplKer pt pt pt ptY :=
  ⟨fun _ _ _ => a • LinearMap.id, fun _ _ _ => b • LinearMap.id, fun _ _ _ _ _ => LinearMap.ext fun _ => rfl,
    fun _ _ _ _ _ => LinearMap.ext fun _ => rfl⟩
abbrev ptQ (n : ℕ) (a : ℕ → K3) (b1 b2 : K3) : KerChain K3 where
  n := n
  F := fun _ => pt.toFam
  hF := fun _ _ => pt_ok
  kk := fun j _ _ => sK (a j)
  S := pt
  hS := pt_ok
  S₁ := pt
  hS₁ := pt_ok
  Y := ptY
  cp := fun _ => cK b1 b2
def ptIn : (Fin 1 → K3) →ₗ[K3] pt.EqFun :=
  LinearMap.codRestrict pt.EqFun (LinearMap.pi fun _ => LinearMap.proj 0) (fun _ _ _ => rfl)
def ptInF : (Fin 1 → K3) →ₗ[K3] pt.toFam.Forms := LinearMap.pi fun _ => ptIn
theorem ptInF_apply (x : Fin 1 → K3) (b : Unit) : ptInF x b = ptIn x := rfl
theorem sK_opOf (a : K3) (h : pt.Ok) (s : pt.Sec) (x : Fin 1 → K3) : (sK a).opOf h s (ptIn x) = ptIn (a • x) := by
  apply Subtype.ext
  funext d
  show (Formalism.L2.Col.ClsKer.appOf (sK a) h s (ptIn x : Unit → K3) d) = (ptIn (a • x) : Unit → K3) d
  simp only [Formalism.L2.Col.ClsKer.appOf, Finset.univ_unique, Finset.sum_singleton, wt_one, Nat.cast_one, inv_one, one_smul]
  rfl
theorem cK_opOf (a b : K3) (h : pt.Ok) (s : pt.Sec) (x : Fin 1 → K3) :
    ((cK a b).comp pt_ok pt.outSec).opOf h s (ptIn x) = ptIn ((b * a) • x) := by
  apply Subtype.ext
  funext d
  show (Formalism.L2.Col.ClsKer.appOf ((cK a b).comp pt_ok pt.outSec) h s (ptIn x : Unit → K3) d) = (ptIn ((b * a) • x) : Unit → K3) d
  simp only [Formalism.L2.Col.ClsKer.appOf, Formalism.L2.Col.CplKer.comp, Finset.univ_unique, Finset.sum_singleton, wt_one, Nat.cast_one,
    inv_one, one_smul]
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem () (by simp) (fun y _ hy => absurd (Subsingleton.elim y ()) hy)]
  simp only [cK, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  show b • a • x 0 = ((b * a) • x) 0
  rw [Pi.smul_apply, mul_smul]
theorem pt_step (n : ℕ) (a : ℕ → K3) (b1 b2 : K3) (j : ℕ) (x : Fin 1 → K3) :
    (ptQ n a b1 b2).step j (ptInF x) = ptInF (a j • x) := by
  funext b
  simp only [KerChain.step, Formalism.L2.Col.KerFam.step, Formalism.L2.Col.GFam.Mat.opOf, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Finset.univ_unique, Finset.sum_singleton, ptInF_apply]
  exact sK_opOf (a j) pt_ok pt.outSec x
theorem pt_cpl (n : ℕ) (a : ℕ → K3) (b1 b2 : K3) (x : Fin 1 → K3) :
    (ptQ n a b1 b2).cpl (ptInF x) = ptIn ((b2 * b1) • x) := by
  simp only [KerChain.cpl, LinearMap.comp_apply, LinearMap.proj_apply, Finset.univ_unique,
    Finset.sum_singleton, ptInF_apply]
  exact cK_opOf b1 b2 pt_ok pt.outSec x
theorem pt_ipAt (h : pt.Ok) (v : InfinitePlace K3) (x : Fin 1 → K3) :
    pt.ipAt h v (ptIn x : Unit → K3) (ptIn x : Unit → K3) = ((‖v.embedding (x 0)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Formalism.L2.Col.GSD.ipAt, Formalism.L2.Col.GSD.pairAt, Finset.univ_unique, Finset.sum_singleton]
  simp [wt_one, Formalism.L2.Col.GSD.gramV, Formalism.L2.DIV.CSD.pairOne, Complex.conj_mul']
  rfl
theorem fr_normAt (v : InfinitePlace K3) (x : Fin 1 → K3) :
    ((Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K3 (Fin 1)) (fr K3 1) v x ^ 2 : ℝ) : ℂ) = ((‖v.embedding (x 0)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Formalism.HermitianLatticesTheory.normAt, Formalism.HermitianLatticesTheory.cnorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Formalism.HermitianLatticesTheory.fcoord, Formalism.HermitianLatticesTheory.vecAt, fr]
theorem pt_famIpAt (v : InfinitePlace K3) (x : Fin 1 → K3) :
    famIpAt pt.toFam (fun _ => pt_ok) v (ptInF x) (ptInF x) = ((‖v.embedding (x 0)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [famIpAt, Finset.univ_unique, Finset.sum_singleton, ptInF_apply]
  exact pt_ipAt pt_ok v x
def tieOne (v0 : InfinitePlace K3) : ChainTie (chOne v0) (ptQ 0 (fun _ => 1) 1 1) where
  hmm := rfl
  coF := fun _ _ => ptInF
  coL := ptIn
  metF := fun _ _ v x => (fr_normAt v x).trans (pt_famIpAt v x).symm
  metL := fun v x => (fr_normAt v x).trans (pt_ipAt pt_ok v x).symm
  kerF := fun j h _ => absurd h (Nat.not_lt_zero j)
  kerC := fun x => by
    have h1 := pt_cpl 0 (fun _ => 1) 1 1 x
    have h2 : ∀ y : Fin 1 → K3, (1 : Matrix (Fin 1) (Fin 1) K3).mulVec y = ((1 : K3) * 1) • y := fun y => by
      rw [Matrix.one_mulVec, mul_one, one_smul]
    exact (congrArg ptIn (h2 x)).trans h1.symm
def tieThree (v0 : InfinitePlace K3) : ChainTie (chThree v0) (ptQ 1 (fun _ => 2) 2⁻¹ 1) where
  hmm := rfl
  coF := fun _ _ => ptInF
  coL := ptIn
  metF := fun _ _ v x => (fr_normAt v x).trans (pt_famIpAt v x).symm
  metL := fun v x => (fr_normAt v x).trans (pt_ipAt pt_ok v x).symm
  kerF := fun j h x => by
    have hn : (ptQ 1 (fun _ => (2 : K3)) 2⁻¹ 1).n = 1 := rfl
    have hj : j = 0 := by omega
    subst hj
    have h1 := pt_step 1 (fun _ => 2) 2⁻¹ 1 0 x
    have h2 : ∀ y : Fin 1 → K3, (kk ⟨0, by omega⟩ • (1 : Matrix (Fin 1) (Fin 1) K3)).mulVec y = (2 : K3) • y := fun y => by
      rw [smul_one_mulVec]; rfl
    exact (congrArg ptInF (h2 x)).trans h1.symm
  kerC := fun x => by
    have h1 := pt_cpl 1 (fun _ => 2) 2⁻¹ 1 x
    have h2 : ∀ y : Fin 1 → K3, (kk ⟨1, by omega⟩ • (1 : Matrix (Fin 1) (Fin 1) K3)).mulVec y = ((1 : K3) * 2⁻¹) • y :=
      fun y => by rw [smul_one_mulVec, one_mul]; rfl
    exact (congrArg ptIn (h2 x)).trans h1.symm
end Formalism.L2.DIV.Inst


