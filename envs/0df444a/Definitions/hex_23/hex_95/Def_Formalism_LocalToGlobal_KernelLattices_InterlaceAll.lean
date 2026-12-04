-- Prove2me | Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
-- name    : Formalism_LocalToGlobal_KernelLattices_InterlaceAll
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:03:17.834658+00:00
-- url     : https://prove2.me/theorems/2395834d-6125-53a9-92ac-21489d2dd3b3
-- title:
--   Interlace All
-- statement:
--   Definitions and structural lemmas for Interlace All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/InterlaceAll.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_b7.Thm_Formalism_L2_DIV_baseChangeSpace_holds
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
section Io
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
def upperParabolic : Pol K ι n →ₐ[K] Pol K ι N := rename (upVar hN)
def zExp (b : ι → Fin n → ℕ) : ι × Fin N × Fin N →₀ ℕ :=
  ∑ τ, ∑ s, Finsupp.single (τ, iL hN, iC hN s) (b τ s)
def bFac (b : ι → Fin n → ℕ) : ℕ := ∏ τ, ∏ s, (b τ s).factorial
def raise (b : ι → Fin n → ℕ) : Pol K ι n →ₗ[K] Pol K ι N :=
  LinearMap.mulLeft K (monomial (zExp hN b) (1 : K)) ∘ₗ (upperParabolic hN).toLinearMap
variable (lam : ι → DomWeight N) (sg : ι → DomWeight n)
def ioConst (K : Type) [Field K] (lam : ι → DomWeight N) (sg : ι → DomWeight n) : K :=
  ∏ τ, ((cBr hN (lam τ) (sg τ) : ℤ) : K) * fockB (xiBr K hN (lam τ) (sg τ)) (xiBr K hN (lam τ) (sg τ)) /
    (fockB (extremal K n (sg τ)) (extremal K n (sg τ)) * ((∏ s, (bExp hN lam sg τ s).factorial : ℕ) : K))
def ioStd : VV K sg →ₗ[K] VV K lam :=
  ioConst hN K lam sg • (projVV lam ∘ₗ raise hN (bExp hN lam sg) ∘ₗ (VV K sg).subtype)
def ioAt (t : ι → K) : VV K sg →ₗ[K] VV K lam := (∏ τ, t τ ^ (-nBr (lam τ) (sg τ))) • ioStd hN lam sg
def hTen (K : Type) [Field K] {n : ℕ} (sg : ι → DomWeight n) : Pol K ι n := ten fun τ => extremal K n (sg τ)
def xiTen (K : Type) [Field K] (lam : ι → DomWeight N) (sg : ι → DomWeight n) : Pol K ι N :=
  ten fun τ => xiBr K hN (lam τ) (sg τ)
def SameShiftAll : Prop := ∀ τ, SameShift (lam τ) (sg τ)
def InterlaceAll : Prop := ∀ τ, Interlace hN (lam τ) (sg τ)
def BrTranspose (K : Type) [Field K] : Prop :=
  ∀ (f : VV K lam) (g : VV K sg), pairBK sg (brStd hN lam sg f) g = pairBK lam f (ioStd hN lam sg g)
def IoHw (K : Type) [Field K] [CharZero K] : Prop :=
  InterlaceAll hN lam sg → SameShiftAll lam sg → ∀ h : hTen K sg ∈ VV K sg, (ioStd hN lam sg ⟨hTen K sg, h⟩ : Pol K ι N) = ((∏ τ, (cBr hN (lam τ) (sg τ) : ℤ) : ℤ) : K) • xiTen hN K lam sg
def IoEquiv (K : Type) [Field K] [CharZero K] : Prop :=
  SameShiftAll lam sg → ∀ (g : ι → GL (Fin n) K) (x : VV K sg) (hx : actP sg g x.1 ∈ VV K sg),
    (ioStd hN lam sg ⟨actP sg g x.1, hx⟩ : Pol K ι N) =
      actP lam (fun τ => Formalism.MainNotions.PrimeDegreeVariant.embGL K n N hN.symm (g τ)) (ioStd hN lam sg x : Pol K ι N)
def CoefXi (K : Type) [Field K] : Prop :=
  coefLast hN (bExp hN lam sg) (xiTen hN K lam sg) = hTen K sg
end Io
section Fn
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
  (lam : ι → DomWeight N) (sg : ι → DomWeight n)
def lowerFn (Pt : Type) (t : ι → K) : (Pt → VV K lam) →ₗ[K] (Pt → VV K sg) :=
  (brAt hN lam sg t).compLeft Pt
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
def lowerK (u : Pr.Word) : (RowPt Pr R sel mu → VV X.K (W.lamTrue u R.m)) →ₗ[X.K] (RowPt Pr R sel mu → VV X.K W.sgTrue) :=
  (brC W u).compLeft _
def periodK (P : LevFam X.E X.K R.r Pr.vGs) (h : (mtildeGSD W Ch sel mu P).Ok) :
    (RowPt Pr R sel mu → VV X.K W.sgTrue) →ₗ[X.K] (RowPt Pr R sel mu → VV X.K W.sgTrue) →ₗ[X.K] X.K :=
  (mtildeGSD W Ch sel mu P).csOf h (mtildeGSD W Ch sel mu P).outSec fun d' =>
    (pairBK (K := X.K) W.sgTrue).compl₁₂ (LinearMap.proj d') (LinearMap.proj d')
end Fn
section BC
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}
def bcVV (lam : ι → DomWeight n) : VV K lam →+ VV K' lam where
  toFun x := ⟨MvPolynomial.map j x.1, ((Formalism.L2.DIV.baseChangeSpace_holds K K' j ι n lam).1 x.1).1 x.2⟩
  map_zero' := by ext1; simp
  map_add' x y := by ext1; simp
def BrAtMap {N : ℕ} (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n) : Prop :=
  ∀ (t : ι → K) (x : VV K lam), brAt hN lam sg (fun τ => j (t τ)) (bcVV j lam x) = bcVV j sg (brAt hN lam sg t x)
end BC
section One
variable (K : Type) [Field K] {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n)
def toUnit (N : ℕ) : MvPolynomial (Fin N × Fin N) K ≃ₐ[K] Pol K Unit N :=
  renameEquiv K (Equiv.punitProd (Fin N × Fin N)).symm
def brOne : MvPolynomial (Fin N × Fin N) K →ₗ[K] MvPolynomial (Fin n × Fin n) K :=
  (toUnit K n).symm.toLinearMap ∘ₗ (VV K (fun _ : Unit => sg)).subtype ∘ₗ brStdP hN (fun _ : Unit => lam) (fun _ : Unit => sg) ∘ₗ
    (toUnit K N).toLinearMap
def beOnVal : ℝ := |((cBr hN lam sg : ℤ) : ℝ)| * Real.sqrt (kapBr ℝ hN lam sg)
end One
section Record
open Formalism.MainNotions.product_first_zeroth_parts
def BrOneIsBr (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) : Prop :=
  ∀ τ, Formalism.MainNotions.PrimeDegreeVariant.Interlace (Nm_succ D.R) (lamTr D u τ) (sgTr D u τ) →
    Formalism.MainNotions.PrimeDegreeVariant.IsBr (Nm_succ D.R) (lamTr D u τ) (sgTr D u τ) (brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ))
def BeOnTie (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) : Prop :=
  ∀ τ, (D.fm u).beOn τ = opNorm D u τ (brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ))
def BeOnEq (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) : Prop :=
  ∀ τ, Formalism.MainNotions.PrimeDegreeVariant.Interlace (Nm_succ D.R) (lamTr D u τ) (sgTr D u τ) →
    opNorm D u τ (brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ)) =
    beOnVal (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ)
def LowerTie (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) : Prop :=
  ∃ P : Pend D u, ∀ τ, P.br τ = brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ)
def brTen (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ →ₗ[ℂ]
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m - 1) × Fin (D.R.N D.R.m - 1)) ℂ :=
  blk fun τ => brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ)
def LowerTieAt (D : Formalism.BasicNotions.D7) (u : D.what₂.Word)
    (coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
      MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ))
    (gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ) : Prop :=
  (∀ φ ∈ (D.fm u).Fi D.R.m, Pt D u φ ∈ (D.fm u).ptC) ∧
  ∃ P : Pend D u, P.coM = coM ∧ P.gP = gP ∧ ∀ τ, P.br τ = brOne ℂ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ)
def FullAt (D : Formalism.BasicNotions.D7) (u : D.what₂.Word)
    (coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
      MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ))
    (w : D.what₂.places.Pl) (c : (D.fm u).clsP) : Prop :=
  ∀ p ∈ CSpan ((D.fm u).lam D.R.m), ∃ φ ∈ (D.fm u).Fi D.R.m, coM w c (φ ((D.fm u).til c)) = p
def SeenAt (D : Formalism.BasicNotions.D7) (u : D.what₂.Word)
    (coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
      MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ))
    (w : D.what₂.places.Pl) (c : (D.fm u).clsP) : Prop :=
  ∃ φ ∈ (D.fm u).Fi D.R.m, brTen D u (coM w c (φ ((D.fm u).til c))) ≠ 0
def negOp (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) :
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ →ₗ[ℂ]
      MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ :=
  blk fun τ => sqAct ℂ _ (lamTr D u τ) (Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ _ _ (Nm_succ D.R) (-1))
def sgnSg (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) : ℂ := ∏ τ, (-1 : ℂ) ^ Formalism.MainNotions.PrimeDegreeVariant.wsum (sgTr D u τ)
def ValEps (D : Formalism.BasicNotions.D7) (u : D.what₂.Word)
    (coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
      MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ))
    (w : D.what₂.places.Pl) (c : (D.fm u).clsP) (ε : ℂ) : Prop :=
  ∀ φ ∈ (D.fm u).Fi D.R.m, negOp D u (coM w c (φ ((D.fm u).til c))) = ε • coM w c (φ ((D.fm u).til c))
def FullAtEps (D : Formalism.BasicNotions.D7) (u : D.what₂.Word)
    (coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
      MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ))
    (w : D.what₂.places.Pl) (c : (D.fm u).clsP) (ε : ℂ) : Prop :=
  ∀ p ∈ CSpan ((D.fm u).lam D.R.m), negOp D u p = ε • p → ∃ φ ∈ (D.fm u).Fi D.R.m, coM w c (φ ((D.fm u).til c)) = p
def ParityAt (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) (ε : ℂ) : Prop := ε = sgnSg D u
def lowerNormAt (D : Formalism.BasicNotions.D7) (u : D.what₂.Word)
    (coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
      MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ))
    (gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ)
    (w : D.what₂.places.Pl) (φ : Fn D u D.R.m) : ℝ :=
  ∑ c, ((Nat.card ((D.fm u).stabilizer₂ c) : ℝ))⁻¹ *
    (nfAll (D.fm u).sg (blk (fun τ => sqAct ℂ _ (sgTr D u τ) (gP w c τ)) (brTen D u (coM w c (φ ((D.fm u).til c)))))
      (blk (fun τ => sqAct ℂ _ (sgTr D u τ) (gP w c τ)) (brTen D u (coM w c (φ ((D.fm u).til c)))))).re
structure LowerShape {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} (P : PeriodMap R C)
    (Pt : Type) {N n : ℕ} (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n) (t : ι → ℂˣ) where
  iz : P.Wz ≃ₗ[ℂ] (Pt → VV ℂ lam)
  ir : P.Wrow ≃ₗ[ℂ] (Pt → VV ℂ sg)
  comm : ∀ x, ir (P.lowerMap x) = lowerFn hN lam sg Pt (fun τ => (t τ : ℂ)) (iz x)
end Record
section Chi
variable {G : Type} [CommGroup G]
def chiScalar (mt chi : G →* ℂˣ) (N N' : ℕ) (x x' : G) : ℂˣ :=
  ((mt⁻¹ * chi ^ (-((N' / 2 : ℕ) : ℤ))) x * (mt * chi ^ (((N / 2 : ℕ) : ℤ))) x') *
    (chi x ^ (((N' / 2 : ℕ) : ℤ)) * chi x' ^ (-((N / 2 : ℕ) : ℤ)))
end Chi
end Formalism.L2.Ker


