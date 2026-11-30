-- Prove2me | Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
-- name    : Formalism_SharpRestriction_Divisibility_BoundaryLocalData
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:09:16.9547+00:00
-- url     : https://prove2.me/theorems/096e6fcd-7a12-49c4-a5cb-9d7b7819ad91
-- title:
--   Boundary Local Data
-- statement:
--   Definitions and structural lemmas for Boundary Local Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/BoundaryLocalData.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_0c.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_phi_conj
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
namespace Formalism.MainNotions.BoundaryLocalData
open Formalism.BasicNotions NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
def vU (p : ℕ) {C : Type} [NormedField C] (u : Cˣ) : ℝ := -Real.logb p ‖(u : C)‖
theorem sqrtMinusD_sq (D : Formalism.BasicNotions.D7) : D.host.sqrtMinusD ^ 2 = -(D.host.d : D.host.E) := by
  exact D.host.sqd_sq
theorem half_one_add_sqrt_neg_isIntegral (D : Formalism.BasicNotions.D7) :
    IsIntegral ℤ ((1 + D.host.sqrtMinusD) / 2 : D.host.E) := by
  obtain ⟨-, -, -, hd, -⟩ := D.host.hyp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, D.host.d = 16 * k + 7 := ⟨D.host.d / 16, by omega⟩
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C ((4 * k + 2 : ℕ) : ℤ), ?_, ?_⟩
  · monicity!
  · have h := sqrtMinusD_sq D
    rw [hk] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    push_cast at h
    simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    have : ((1 + D.host.sqrtMinusD) / 2 : D.host.E) ^ 2 =
        (1 + 2 * D.host.sqrtMinusD + D.host.sqrtMinusD ^ 2) / 4 := by ring
    rw [this, h]
    ring
def w0 (D : Formalism.BasicNotions.D7) : 𝓞 D.host.E := ⟨(1 + D.host.sqrtMinusD) / 2, half_one_add_sqrt_neg_isIntegral D⟩
structure LocB (D : Formalism.BasicNotions.D7) {r j p : ℕ} (L : ModuliIntegralCharts.Loc D r j p) where

  chX : ∀ {Z : L.Mdl}, L.Pt Z → Type
  [xAdd : ∀ {Z : L.Mdl} (y : L.Pt Z), AddCommGroup (chX y)]
  [xMod : ∀ {Z : L.Mdl} (y : L.Pt Z), Module (𝓞 D.host.E) (chX y)]

  phi : ∀ {Z : L.Mdl} (y : L.Pt Z), L.Ylat y ≃+ chX y

  phi_conj : ∀ {Z : L.Mdl} (y : L.Pt Z) (c c' : 𝓞 D.host.E),
    (c' : D.host.E) = D.host.conj (c : D.host.E) → ∀ a : L.Ylat y, phi y (c' • a) = c • phi y a

  tau : ∀ {Z : L.Mdl} (y : L.Pt Z), L.Ylat y → chX y → ((L.fld y).C)ˣ
  tau_add_left : ∀ {Z : L.Mdl} (y : L.Pt Z) a a' χ, tau y (a + a') χ = tau y a χ * tau y a' χ
  tau_add_right : ∀ {Z : L.Mdl} (y : L.Pt Z) a χ χ', tau y a (χ + χ') = tau y a χ * tau y a χ'
  tau_symm : ∀ {Z : L.Mdl} (y : L.Pt Z) a b, tau y a (phi y b) = tau y b (phi y a)
  tau_smul : ∀ {Z : L.Mdl} (y : L.Pt Z) (c : 𝓞 D.host.E) a χ, tau y (c • a) χ = tau y a (c • χ)

  be_tau : ∀ {Z : L.Mdl} (y : L.Pt Z) a b, L.be y a b = vU p (tau y a (phi y b))

  multiplicationLatticeFirst : ∀ {Z : L.Mdl} (y : L.Pt Z), L.Ylat y → L.Ylat y → chX y
  multiplicationLatticeSecond : ∀ {Z : L.Mdl} (y : L.Pt Z), L.Ylat y → L.Ylat y → chX y
  mulC : ∀ {Z : L.Mdl} (y : L.Pt Z), L.Ylat y → L.Ylat y → ((L.fld y).C)ˣ

  psiV_def : ∀ {Z : L.Mdl} (y : L.Pt Z) a, L.psiV y a = vU p (mulC y a (w0 D • a))

  StrictHenselianAcyclic : L.Unim → Type
  squareRootLineBundle : L.Unim → Type
  res2 : ∀ {La}, StrictHenselianAcyclic La → squareRootLineBundle La

  PoiQ : ∀ La, squareRootLineBundle La

  biext : ∀ {La}, StrictHenselianAcyclic La → Prop

  dg : ∀ {La}, StrictHenselianAcyclic La → L.LBG La
  dgq : ∀ {La}, squareRootLineBundle La → L.LBGq La
  dg_res : ∀ {La} (P : StrictHenselianAcyclic La), L.resQ (dg P) = dgq (res2 P)

  PPq_def : ∀ La, L.PPq La = dgq (PoiQ La)

  BPt : Type

  Rl : BPt → Type
  [iRr : ∀ z, CommRing (Rl z)]
  [iRd : ∀ z, IsDomain (Rl z)]
  [iRl : ∀ z, IsLocalRing (Rl z)]
  [iRn : ∀ z, IsNoetherianRing (Rl z)]
  [iRi : ∀ z, IsIntegrallyClosed (Rl z)]
  [iRc : ∀ z, IsAdicComplete (IsLocalRing.maximalIdeal (Rl z)) (Rl z)]

  Yb : BPt → Type
  [iYa : ∀ z, AddCommGroup (Yb z)]
  [iYm : ∀ z, Module (𝓞 D.host.E) (Yb z)]
  Xb : BPt → Type
  [iXa : ∀ z, AddCommGroup (Xb z)]
  [iXm : ∀ z, Module (𝓞 D.host.E) (Xb z)]
  phib : ∀ z, Yb z ≃+ Xb z
  phib_conj : ∀ z (c c' : 𝓞 D.host.E), (c' : D.host.E) = D.host.conj (c : D.host.E) →
    ∀ a : Yb z, phib z (c' • a) = c • phib z a
  taub : ∀ z, Yb z → Xb z → (FractionRing (Rl z))ˣ
  taub_add_left : ∀ z a a' χ, taub z (a + a') χ = taub z a χ * taub z a' χ
  taub_add_right : ∀ z a χ χ', taub z a (χ + χ') = taub z a χ * taub z a χ'
  taub_symm : ∀ z a b, taub z a (phib z b) = taub z b (phib z a)
  taub_smul : ∀ z (c : 𝓞 D.host.E) a χ, taub z (c • a) χ = taub z a (c • χ)

  taub_pos : ∀ z a, ((taub z a (phib z a) : (FractionRing (Rl z))ˣ) : FractionRing (Rl z)) ∈
    (algebraMap (Rl z) (FractionRing (Rl z))).range

  Sg : BPt → Type
  [iSg : ∀ z, AddCommGroup (Sg z)]
  [iSk : ∀ z, Module (FractionRing (Rl z)) (Sg z)]
  [iSm : ∀ z, Module (Rl z) (Sg z)]
  [iSt : ∀ z, IsScalarTower (Rl z) (FractionRing (Rl z)) (Sg z)]

  Sreg : ∀ z, Submodule (Rl z) (Sg z)

  fc : ∀ z, Sg z →ₗ[FractionRing (Rl z)] (Xb z → FractionRing (Rl z))

  trU : ∀ z, Yb z → Xb z → (Rl z)ˣ

  oX : L.Sh L.Xm
  oX_inv : L.IsInv oX

  secOf : ∀ {F : L.Sh L.Xm}, L.GIso oX F → L.Sec F

  nrm_secOf : ∀ {F : L.Sh L.Xm} (φ : L.GIso oX F) y, L.nrm F (secOf φ) y = (p : ℝ) ^ (-(L.vrat φ y))

  keySh_inv : L.IsInv L.piPP → ∀ c, L.IsInv (L.keySh c)

  dimB : L.Pt L.Xm → ℕ
  dimB_add : ∀ y, dimB y + L.dP y = D.R.f * r

  FB : ∀ (y : L.Pt L.Xm) (nW n : ℕ), (Fin nW → chX y) → Type
  [fbAdd : ∀ y nW n χ, AddCommGroup (FB y nW n χ)]
  [fbMod : ∀ y nW n χ, Module (L.fld y).C (FB y nW n χ)]

  nB : ∀ {y nW n χ}, FB y nW n χ → ℝ

  sgc : ∀ y nW n χ, L.Sn y (L.latStd nW) n →ₗ[(L.fld y).C] FB y nW n χ

  trB : ∀ y nW n (a : Fin nW → L.Ylat y) χ,
    FB y nW n χ ≃ₗ[(L.fld y).C] FB y nW n (χ + n • fun i => phi y (a i))
  trB_norm : ∀ y nW n a χ σ, nB (trB y nW n a χ σ) = nB σ

  alp : ℕ → 𝓞 D.host.E
  alp_spec : ∀ n, ModuliIntegralCharts.NHyp D p n →
    (alp n : D.host.E) * D.host.conj (alp n : D.host.E) = (n : D.host.E) ∧
    ((∃ mm : ℕ, n = mm ^ 2 ∧ alp n = (mm : 𝓞 D.host.E)) ∨ (alp n : D.host.E) ∈ D.host.K)

  th1 : ∀ y nW, L.Sn y (L.latStd nW) 1
  pbAl : ∀ y nW n, L.Sn y (L.latStd nW) 1 →ₗ[(L.fld y).C] L.Sn y (L.latStd nW) n
  vth_def : ∀ y nW n, ModuliIntegralCharts.NHyp D p n → L.vth y (L.latStd nW) n = pbAl y nW n (th1 y nW)

  jX : ∀ y nW n DF χ, FB y nW n χ →ₗ[(L.fld y).C] L.Jet y (L.latStd nW) n DF

  intJet_free : ∀ y nW n DF, ∃ (N : ℕ) (b : Module.Basis (Fin N) (L.fld y).C (L.Jet y (L.latStd nW) n DF)),
    ∀ v, v ∈ L.intJet y (L.latStd nW) n DF ↔ ∀ i, ‖b.repr v i‖ ≤ 1

  jX_int : ∀ y nW n DF χ (σ : FB y nW n χ), nB σ ≤ 1 → jX y nW n DF χ σ ∈ L.intJet y (L.latStd nW) n DF

  jet_fourier : ∀ y nW n DF (s : L.Sn y (L.latStd nW) n) (t : (L.fld y).C), t ≠ 0 →
    ∃ F₀ : Finset (Fin nW → chX y), ∀ F : Finset (Fin nW → chX y), F₀ ⊆ F →
      ∃ v ∈ L.intJet y (L.latStd nW) n DF,
        L.jet y (L.latStd nW) n DF s - ∑ χ ∈ F, jX y nW n DF χ (sgc y nW n χ s) = t • v
attribute [instance] LocB.xAdd LocB.xMod LocB.iRr LocB.iRd LocB.iRl LocB.iRn LocB.iRi LocB.iYa LocB.iYm
  LocB.iXa LocB.iXm LocB.iSg LocB.iSk LocB.iSm LocB.iSt LocB.fbAdd LocB.fbMod
structure Prov (D : Formalism.BasicNotions.D7) (X : ModuliIntegralCharts.Prov D) where
  loc : ∀ w p, p.Prime → LocB D (X.loc w p)
namespace LocB
variable {D : Formalism.BasicNotions.D7} {r j p : ℕ} {L : ModuliIntegralCharts.Loc D r j p} (B : LocB D L)
def shiftA {Z : L.Mdl} (y : L.Pt Z) (a : L.Ylat y) : B.chX y :=
  B.multiplicationLatticeFirst y a (w0 D • a) + w0 D • B.multiplicationLatticeSecond y a (w0 D • a)
def psiA {Z : L.Mdl} (y : L.Pt Z) (a : L.Ylat y) : ((L.fld y).C)ˣ := B.mulC y a (w0 D • a)
def psib (z : B.BPt) (a : B.Yb z) : (FractionRing (B.Rl z))ˣ := B.taub z a (B.phib z (w0 D • a))
def IntR (z : B.BPt) (x : FractionRing (B.Rl z)) : Prop :=
  x ∈ (algebraMap (B.Rl z) (FractionRing (B.Rl z))).range
variable {y : L.Pt L.Xm} {nW : ℕ}
abbrev phiN (a : Fin nW → L.Ylat y) : Fin nW → B.chX y := fun i => B.phi y (a i)
def psiN (a : Fin nW → L.Ylat y) : ((L.fld y).C)ˣ := ∏ i, B.psiA y (a i)
def tauN (a : Fin nW → L.Ylat y) (χ : Fin nW → B.chX y) : ((L.fld y).C)ˣ := ∏ i, B.tau y (a i) (χ i)
def beN (χ : Fin nW → B.chX y) : ℝ :=
  ∑ i, L.be y ((B.phi y).symm (χ i)) ((B.phi y).symm (χ i))
def beMix (a : Fin nW → L.Ylat y) (χ : Fin nW → B.chX y) : ℝ :=
  ∑ i, L.be y (a i) ((B.phi y).symm (χ i))
variable (y nW)
def nfc (n : ℕ) (s : L.Sn y (L.latStd nW) n) (χ : Fin nW → B.chX y) : ℝ := B.nB (B.sgc y nW n χ s)
def NN (n : ℕ) : Set (L.Sn y (L.latStd nW) n) :=
  {s | ∀ χ, B.nfc y nW n s χ ≤ (p : ℝ) ^ (-(B.beN χ / (2 * (n : ℝ))))}
def QP (n : ℕ) (σ : ∀ χ, B.FB y nW n χ) : Prop :=
  ∀ (a : Fin nW → L.Ylat y) χ, σ (χ + n • B.phiN a) =
    (((B.psiN a) ^ n * B.tauN a χ : ((L.fld y).C)ˣ) : (L.fld y).C) • B.trB y nW n a χ (σ χ)
def IsRep (n : ℕ) (Rep : Set (Fin nW → B.chX y)) : Prop :=
  ∀ χ, ∃! χ₀, χ₀ ∈ Rep ∧ ∃ a : Fin nW → L.Ylat y, χ = χ₀ + n • B.phiN a
def SpanModP (b : Fin (L.dP y) → B.chX y) : Prop :=
  ∀ χ : B.chX y, ∃ (c : Fin (L.dP y) → ℤ) (χ' : B.chX y), χ = ∑ k, c k • b k + p • χ'
def SS (DF : ℕ) (b : Fin (L.dP y) → B.chX y) : Set (Fin nW → B.chX y) :=
  {χ | ∃ m : Fin nW → Fin (L.dP y) → ℕ, ∑ i, ∑ k, m i k ≤ DF ∧ ∀ i, χ i = ∑ k, m i k • b k}
def Mul : Prop :=
  ∀ {Z : L.Mdl} (y : L.Pt Z) (a b : L.Ylat y),
    B.multiplicationLatticeFirst y a b = B.phi y b ∧ B.multiplicationLatticeSecond y a b = B.phi y a ∧ B.mulC y a b = B.tau y a (B.phi y b)
def FER : Prop :=
  ∀ z (s : B.Sg z) (a : B.Yb z) (χ : B.Xb z),
    B.fc z s (χ + B.phib z a) =
      algebraMap (B.Rl z) (FractionRing (B.Rl z)) (B.trU z a χ : B.Rl z) *
        (B.psib z a : FractionRing (B.Rl z)) * (B.taub z a χ : FractionRing (B.Rl z)) * B.fc z s χ
def RegR : Prop :=
  ∀ z, (∀ s ∈ B.Sreg z, ∀ χ, B.IntR z (B.fc z s χ)) ∧
    (∀ s : B.Sg z, ∃ a : B.Rl z, a ≠ 0 ∧ a • s ∈ B.Sreg z) ∧
    (∀ s ∈ B.Sreg z, ∀ a : B.Rl z, a ≠ 0 →
      (∀ χ, ∃ c : B.Rl z, B.fc z s χ = algebraMap (B.Rl z) (FractionRing (B.Rl z)) (a * c)) →
      ∃ s' ∈ B.Sreg z, s = a • s') ∧
    Function.Injective (B.fc z) ∧
    Module.finrank (FractionRing (B.Rl z)) (B.Sg z) = 1
def LocFree : Prop :=
  ∀ z, (∀ s, s ∈ B.Sreg z ↔ ∀ χ, B.IntR z (B.fc z s χ)) ∧
    Module.Free (B.Rl z) (B.Sreg z) ∧ Module.finrank (B.Rl z) (B.Sreg z) = 1
def Desc : Prop :=
  (∀ z, Module.Free (B.Rl z) (B.Sreg z) ∧ Module.finrank (B.Rl z) (B.Sreg z) = 1) → L.IsInv L.piPP
def Fou : Prop :=
  ∀ y nW n, 0 < n → (∀ s, B.QP y nW n fun χ => B.sgc y nW n χ s) ∧
    ∀ Rep, B.IsRep y nW n Rep → ∀ σ : ∀ χ, B.FB y nW n χ, ∃! s, ∀ χ ∈ Rep, B.sgc y nW n χ s = σ χ
def FreeB : Prop :=
  ∀ y nW n, 0 < n → ∀ χ, ∃ b : Module.Basis (Fin (n ^ (B.dimB y * nW))) (L.fld y).C (B.FB y nW n χ),
    ∀ a : Fin (n ^ (B.dimB y * nW)) → (L.fld y).C, B.nB (∑ i, a i • b i) = ⨆ i, ‖a i‖
def ActF : Prop :=
  ∀ y nW n, ModuliIntegralCharts.NHyp D p n → ∀ g : L.Th y (L.latStd nW) n,
    ∃ (a : Fin nW → L.Ylat y) (K : ℝ), 0 < K ∧ ∀ s χ,
      B.nfc y nW n (L.act y _ n g s) (χ + B.phiN a) =
        K * (p : ℝ) ^ (-(B.beMix a χ / (n : ℝ))) * B.nfc y nW n s χ
def Perf (L : ModuliIntegralCharts.Loc D r j p) : Prop :=
  ∀ y La n, 0 < n → ∀ g : L.Th y La n, (∀ h, g * h = h * g) → ∃ a, L.scal y La n a = g
def VthF : Prop :=
  ∀ y nW, B.nfc y nW 1 (B.th1 y nW) 0 = 1 ∧
    ∀ n, ModuliIntegralCharts.NHyp D p n → ∀ s,
      (∀ χ, B.nfc y nW n (B.pbAl y nW n s) (B.alp n • χ) = B.nfc y nW 1 s χ) ∧
      ∀ χ : Fin nW → B.chX y, (¬ ∃ χ' : Fin nW → B.chX y, χ = B.alp n • χ') → B.nfc y nW n (B.pbAl y nW n s) χ = 0
def JetB : Prop :=
  ∀ y nW n DF, 3 * DF + 2 ≤ n → ∀ b, B.SpanModP y b →
    ∀ v ∈ L.intJet y (L.latStd nW) n DF, v ∈ ModuliIntegralCharts.Ospan (C := (L.fld y).C)
      {u | ∃ χ ∈ B.SS y nW DF b, ∃ σ : B.FB y nW n χ, B.nB σ ≤ 1 ∧ u = B.jX y nW n DF χ σ}
end LocB
variable (D : Formalism.BasicNotions.D7) (X : ModuliIntegralCharts.Prov D)
def adm1 : Prop := ModuliIntegralCharts.Conclusion4 D X
def adm2 : Prop := ModuliIntegralCharts.adm2 D X
def adm3 (Y : Prov D X) : Prop := ∀ w p hp, (Y.loc w p hp).Mul
def ArchimedeanSignatureMatching (Y : Prov D X) : Prop := ∀ w p hp, (Y.loc w p hp).FER ∧ (Y.loc w p hp).RegR
def adm5 (Y : Prov D X) : Prop := ∀ w p hp, (Y.loc w p hp).Desc
def adm6 : Prop :=
  ∀ w p, p.Prime → ∀ (c : ℕ) (kf : X.KF (D.R.f * X.rk w) c) (y : (X.loc w p).Pt (X.loc w p).Xm),
    (X.loc w p).good y → (X.loc w p).nrm ((X.loc w p).keySh c) (X.pbKF w p kf) y = 1
def adm7 (Y : Prov D X) : Prop :=
  ∀ w p hp (c : ℕ) (kf : X.KF (D.R.f * X.rk w) c), (∃ N : ℝ, ∀ z, X.kfNorm kf z = N) →
    ∃ φ : (X.loc w p).GIso (Y.loc w p hp).oX ((X.loc w p).keySh c),
      (Y.loc w p hp).secOf φ = X.pbKF w p kf
def adm8 (Y : Prov D X) : Prop := ∀ w p hp, (Y.loc w p hp).Fou
def adm9 (Y : Prov D X) : Prop := ∀ w p hp, (Y.loc w p hp).FreeB
def adm10 (Y : Prov D X) : Prop := ∀ w p hp, (Y.loc w p hp).ActF ∧ LocB.Perf (X.loc w p)
def adm11 (Y : Prov D X) : Prop := ∀ w p hp, (Y.loc w p hp).VthF
def adm12 (Y : Prov D X) : Prop := ∀ w p hp, (Y.loc w p hp).JetB
def adm13 : Prop := ModuliIntegralCharts.Conclusion2 D X
def adm14 : Prop := ModuliIntegralCharts.PointsLemma D X
def adm15 : Prop := ModuliIntegralCharts.Conclusion5 D X
def adm16 : Prop := ModuliIntegralCharts.adm1 D X
def admitted (Y : Prov D X) : Prop :=
  adm1 D X ∧ adm2 D X ∧ adm3 D X Y ∧ ArchimedeanSignatureMatching D X Y ∧ adm5 D X Y ∧ adm6 D X ∧ adm7 D X Y ∧ adm8 D X Y ∧
    adm9 D X Y ∧ adm10 D X Y ∧ adm11 D X Y ∧ adm12 D X Y ∧ adm13 D X ∧ adm14 D X ∧ adm15 D X ∧ adm16 D X
def PoincareBundleExtensionCond (Y : Prov D X) : Prop :=
  ∀ w p hp La, ∃ P : (Y.loc w p hp).StrictHenselianAcyclic La,
    (Y.loc w p hp).res2 P = (Y.loc w p hp).PoiQ La ∧ (Y.loc w p hp).biext P ∧
    (X.loc w p).symmG ((Y.loc w p hp).dg P) ∧ (X.loc w p).rigG ((Y.loc w p hp).dg P) ∧
    ∀ y, ∃ M : (X.loc w p).LBB y La, (X.loc w p).principal M ∧
      (X.loc w p).resGt ((Y.loc w p hp).dg P) y = (X.loc w p).prPull M
def ZeroGainValuation (Y : Prov D X) : Prop :=
  ∀ w p hp (Z : (X.loc w p).Mdl) (y : (X.loc w p).Pt Z) (a : (X.loc w p).Ylat y),
    (Y.loc w p hp).shiftA y a = (Y.loc w p hp).phi y a ∧
    (Y.loc w p hp).psiA y a = (Y.loc w p hp).tau y a ((Y.loc w p hp).phi y (w0 D • a)) ∧
    (X.loc w p).psiV y a = (X.loc w p).be y a a / 2
def Conclusion1 (Y : Prov D X) : Prop := PoincareBundleExtensionCond D X Y ∧ ZeroGainValuation D X Y
def Conclusion2 (Y : Prov D X) : Prop :=
  ∀ w p hp, (X.loc w p).IsInv (X.loc w p).piPP ∧ (Y.loc w p hp).LocFree
def PointsLemma (ka : ℝ) : Prop := ModuliIntegralCharts.Conclusion8 D X ka ∧ ModuliIntegralCharts.KeyFormulaLineBundle D X ka
def Conclusion4 (Y : Prov D X) : Prop :=
  ∀ w p hp (y : (X.loc w p).Pt (X.loc w p).Xm) (n : ℕ), ModuliIntegralCharts.NHyp D p n →
    (∀ La (x : (X.loc w p).At y La n), ∃! g : (X.loc w p).Th y La n,
        (X.loc w p).ovr y La n g = Multiplicative.ofAdd x ∧ (X.loc w p).dl y La n g = g⁻¹ ∧ g ^ n = 1) ∧
    ∀ nW : ℕ,
      (∃ b : Fin (n ^ (D.R.f * X.rk w * nW)) → (X.loc w p).Sn y ((X.loc w p).latStd nW) n,
        (∀ i, b i ∈ (Y.loc w p hp).NN y nW n) ∧
        ∀ s ∈ (Y.loc w p hp).NN y nW n,
          ∃! a : Fin (n ^ (D.R.f * X.rk w * nW)) → ((X.loc w p).fld y).C,
            (∀ i, ‖a i‖ ≤ 1) ∧ s = ∑ i, a i • b i) ∧
      ∀ sg, (X.loc w p).SymLift y ((X.loc w p).latStd nW) n sg →
        (∀ x, (X.loc w p).act y _ n (sg x) ((X.loc w p).vth y _ n) ∈ (Y.loc w p hp).NN y nW n) ∧
        ∀ s ∈ (Y.loc w p hp).NN y nW n,
          ∃ a : (X.loc w p).At y ((X.loc w p).latStd nW) n → ((X.loc w p).fld y).C,
            (∀ x, ‖a x‖ ≤ 1) ∧ s = ∑ x, a x • (X.loc w p).act y _ n (sg x) ((X.loc w p).vth y _ n)
def Conclusion5 : Prop := ModuliIntegralCharts.LinkConditions D X
def IntegralChartJetBound : Prop := ModuliIntegralCharts.jet_form_downstream' D X
def Conclusion6 : Prop := ModuliIntegralCharts.RunConditions D X
def Stmt (Y : Prov D X) (ka : ℝ) : Prop :=
  admitted D X Y → Conclusion1 D X Y ∧ Conclusion2 D X Y ∧ PointsLemma D X ka ∧ Conclusion4 D X Y ∧ Conclusion5 D X ∧ Conclusion6 D X
def BoundsOfCoreAdmissibleData (Y : Prov D X) (ka : ℝ) : Prop :=
  admitted D X Y → ZeroGainValuation D X Y ∧ Conclusion2 D X Y ∧ ModuliIntegralCharts.KeyFormulaLineBundle D X ka ∧ Conclusion4 D X Y ∧ Conclusion5 D X
abbrev ObjClass : Type 1 := ∀ {D : Formalism.BasicNotions.D7} {X : ModuliIntegralCharts.Prov D}, Prov D X → Prop
def UniformExportStatement (𝒪 : ObjClass) (ka : ℝ) : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (X : ModuliIntegralCharts.Prov D) (Y : Prov D X), 𝒪 Y → Stmt D X Y ka
def Comparison₂ (D : Formalism.BasicNotions.D7) (X : ModuliIntegralCharts.Prov D) (Y : Prov D X) (ka : ℝ) : Prop :=
  PoincareBundleExtensionCond D X Y ∧ ModuliIntegralCharts.Conclusion8 D X ka ∧ Conclusion6 D X
def TieClass (ka : ℝ) : ObjClass := fun {D} {X} Y => Comparison₂ D X Y ka
def UniformKeyFormulaOfAdmissible (ka : ℝ) : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (X : ModuliIntegralCharts.Prov D) (Y : Prov D X), BoundsOfCoreAdmissibleData D X Y ka
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
abbrev BaseObjectsAlongFamily : Type 1 := ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ModuliIntegralCharts.Prov (Fm.D x i)
abbrev ProvF (XF : BaseObjectsAlongFamily Fm) : Type 1 := ∀ x hx (i : Fm.Ix x), Prov (Fm.D x i) (XF x hx i)
variable (XF : BaseObjectsAlongFamily Fm) (YF : ProvF Fm XF)
def AdmFx : Prop := ∀ x hx (i : Fm.Ix x), admitted (Fm.D x i) (XF x hx i) (YF x hx i)
def familyPoincareExtensionAndPointBounds (ka : ℝ) : Prop :=
  ∀ x hx (i : Fm.Ix x),
    Conclusion1 (Fm.D x i) (XF x hx i) (YF x hx i) ∧ Conclusion2 (Fm.D x i) (XF x hx i) (YF x hx i) ∧
    PointsLemma (Fm.D x i) (XF x hx i) ka ∧ Conclusion4 (Fm.D x i) (XF x hx i) (YF x hx i) ∧
    Conclusion5 (Fm.D x i) (XF x hx i) ∧ Conclusion6 (Fm.D x i) (XF x hx i)
def FamilyPacketImplication (ka : ℝ) : Prop := AdmFx Fm XF YF → familyPoincareExtensionAndPointBounds Fm XF YF ka
def InClass (𝒪 : ObjClass) : Prop := ∀ x hx (i : Fm.Ix x), 𝒪 (YF x hx i)
def familyValuationAndKeyFormula (ka : ℝ) : Prop :=
  ∀ x hx (i : Fm.Ix x),
    ZeroGainValuation (Fm.D x i) (XF x hx i) (YF x hx i) ∧ Conclusion2 (Fm.D x i) (XF x hx i) (YF x hx i) ∧
    ModuliIntegralCharts.KeyFormulaLineBundle (Fm.D x i) (XF x hx i) ka ∧ Conclusion4 (Fm.D x i) (XF x hx i) (YF x hx i) ∧ Conclusion5 (Fm.D x i) (XF x hx i)
def FamilyKeyFormulaOfAdmissible (ka : ℝ) : Prop := AdmFx Fm XF YF → familyValuationAndKeyFormula Fm XF YF ka
end Family
def ClosedAbsoluteShare (𝒞 : Formalism.MainNotions.FamClass) (𝒪 : ObjClass) (ka : ℝ) : Prop :=
  Formalism.MainNotions.Closed 𝒞 (fun Fm _ =>
    ∀ (XF : BaseObjectsAlongFamily Fm) (YF : ProvF Fm XF), InClass Fm XF YF 𝒪 → FamilyPacketImplication Fm XF YF ka)
def ShareAbsoluteConstant (𝒞 : Formalism.MainNotions.FamClass) (𝒪 : ObjClass) : Prop := ∃ ka : ℝ, ClosedAbsoluteShare 𝒞 𝒪 ka
def ClosedFamilyKeyFormula (𝒞 : Formalism.MainNotions.FamClass) (ka : ℝ) : Prop :=
  Formalism.MainNotions.Closed 𝒞 (fun Fm _ => ∀ (XF : BaseObjectsAlongFamily Fm) (YF : ProvF Fm XF), FamilyKeyFormulaOfAdmissible Fm XF YF ka)
def PacketAlongFamilyInClass (𝒪 : ObjClass) (ka : ℝ) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∀ (XF : BaseObjectsAlongFamily Fm) (YF : ProvF Fm XF), InClass Fm XF YF 𝒪 → FamilyPacketImplication Fm XF YF ka
end Formalism.MainNotions.BoundaryLocalData


