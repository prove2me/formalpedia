-- Prove2me | Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:24.452382+00:00
-- url     : https://prove2.me/theorems/17949c9d-01cd-5b0c-a537-45b92681a731
-- title:
--   Auxiliary Prime Mem Avoided Primes
-- statement:
--   Definitions and structural lemmas for Auxiliary Prime Mem Avoided Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/AuxiliaryPrimeMemAvoidedPrimes.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TameGeneratorWindow
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
noncomputable section
namespace GlobalTheory.EX.DC
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
def MinkDiv : Prop := ∀ n : ℕ, MinkMult n (minkM n)
def DGamDvdF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u,
    ((Fm.D x i).mem u).C.DGam ∣ minkM (2 * (Fm.D x i).R.f * (Fm.D x i).R.N (Fm.D x i).R.m)
def CodeUpF {eps : ℝ} (Fm : FamP eps) (C0 CH : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
    (Fintype.card (Fm.D x i).what₂.Word : ℝ) ≤ C0 * GamL (Fm.L x i) ^ 2 * x ^ CH + 1
def tameList {g m : ℕ} (χ : Fin m → (ZMod g)ˣ) : Option (Fin m × Bool) → (ZMod g)ˣ
  | none => 1
  | some (j, true) => χ j
  | some (j, false) => (χ j)⁻¹
def TameDistinct (r g : ℕ) [Fact g.Prime] {m : ℕ} (χ : Fin m → (ZMod g)ˣ) : Prop :=
  Function.Injective (tameList χ) ∧
  (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ Formalism.CyclotomicNorms.BB r g →
    Function.Injective (fun o => Formalism.CyclotomicNorms.primeToPart ℓ
      (algebraMap (ZMod g) (Formalism.CyclotomicNorms.Fbar g) ((tameList χ o : (ZMod g)ˣ) : ZMod g)))) ∧
  ∀ j, IsSquare (χ j)
def TameDistinctF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) (k : Fin 2) (v : (Fm.D x i).nd.PlG k),
    haveI : Fact ((Fm.D x i).host.g k).Prime := ⟨(Fm.D x i).host.g_prime k⟩
    TameDistinct (Fm.D x i).R.r ((Fm.D x i).host.g k) ((Fm.D x i).nd.chiT k v)
def DesignChoices (𝒞 : FamClass) (C0 : ℝ) (cT : ℝ → ℝ → ℝ) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ ε0 → ∀ K : TransportedAlt, ∃ (Fm : FamP eps) (CH C5 Cb : ℝ),
    𝒞 Fm ∧ 0 ≤ CH ∧ Fm.Large K CH ∧ 0 < C5 ∧ 0 < Cb ∧ ThickSetEventually Fm ∧ ChosenTT Fm ∧ ChosenBad Fm Cb ∧ ChosenQD Fm C5 ∧
      ChosenCode Fm C0 CH ∧ BoxesF Fm ∧ QDRowsF Fm ∧ DGamDvdF Fm ∧ cT eps Fm.CYL ≤ Fm.CTu ∧
      TameDistinctF Fm ∧ Fm.CF = CH ∧ CodeUpF Fm C0 CH ∧ Fm.CYL ≤ 9
abbrev WithTw (𝒞 : FamClass) : FamClass := fun Fm => 𝒞 Fm ∧ TwGood Fm
def PageFix {eps : ℝ} (Fm : FamP eps) : Prop :=
  Fm.Cp = 1 ∧ Fm.eP = 12 ∧ Fm.cTO = 28 * Fm.eP + 41 ∧ Fm.Ct = Fm.cTO + 24 ∧ Fm.CetaF = 6 ∧ Fm.Cc = 2 ∧ Fm.cw = 9 / 10 ∧ Fm.CYL = 9 ∧
  ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x),
    (Fm.D x i).host.ccK = ⊤ ∧
    (∀ τ τ', ((Fm.D x i).hc τ).v = ((Fm.D x i).hc τ').v) ∧
    (∀ j : Fin 2, (((Fm.D x i).host.g j : ℕ) : ℝ) ≤ Real.exp (9 * (Fm.L x i).sc.L)) ∧
    ((Fm.D x i).host.pde : ℝ) < (Fm.L x i).sc.X' ∧ ((Fm.D x i).host.pde' : ℝ) < (Fm.L x i).sc.X' ∧
    (Fm.L x i).j0 = ⌈Real.logb 5 (((Fm.D x i).R.n : ℝ) * (Fm.D x i).R.N (Fm.D x i).R.m / (Fm.D x i).R.m)⌉₊ ∧
    (Fm.D x i).host.Lw = 10 * ⌈(Fm.Ct + 4) * Real.log x⌉₊ + 2 * ⌈30 / eps⌉₊ + 22 ∧
    (Fm.parT x hx i).TO = ⌈x ^ Fm.cTO⌉₊
def PageWin {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x),
    (x ^ (2 + 8 * eps) ≤ ((Fm.D x i).R.n : ℝ) ∧ ((Fm.D x i).R.n : ℝ) ≤ 2 * x ^ (2 + 8 * eps)) ∧
    (Real.sqrt (x * (Fm.L x i).sc.delta1) ≤ ((Fm.D x i).R.m : ℝ) ∧
      ((Fm.D x i).R.m : ℝ) ≤ 2 * Real.sqrt (x * (Fm.L x i).sc.delta1)) ∧
    (x ^ (9 / 2 + 10 * eps) ≤ ((Fm.D x i).R.k : ℝ) ∧ ((Fm.D x i).R.k : ℝ) ≤ 2 * x ^ (9 / 2 + 10 * eps))
def rPrH {R : Ranks} (H : Host R) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ¬ p ∣ H.QS * H.q * H.d * (H.pde - 1) * (H.pde' - 1) * Ideal.absNorm H.ccK}
def q0H {R : Ranks} (H : Host R) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p % (rPrH H * (H.QS * H.q * H.d)) = 1 ∧ ¬ p ∣ Ideal.absNorm H.ccK}
def GlobalTwistingFacts {D : D7} (L : SizeData₂ D) : Prop :=
  q0Av D ∈ D.host.levelPrimes ∧ (q0Av D).Prime ∧ q0Av D % (rPrAv D * LevelStarExponents.condE D) = 1 ∧
    Real.log (q0Av D) ≤ L.sc.L ∧ (q0Av D : ℝ) < L.sc.X' ∧ (q0Av D : ℝ) ≤ GlobalTheory.IndefiniteRowSideFullHecke.TameGeneratorWindow.lJ L ∧
    q0Av D ≠ D.host.pde ∧ q0Av D ≠ D.host.pde' ∧ (∀ j, q0Av D ≠ D.host.g j) ∧ ∀ u, q0Av D ≠ (D.mem u).A.T
def globalTwisting_fact {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), GlobalTwistingFacts (Fm.L x i)
def WallAll {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), AuxBlock8.admW (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK
def Duty {eps : ℝ} (Fm : FamP eps) : Prop := PageFix Fm ∧ PageWin Fm ∧ globalTwisting_fact Fm ∧ TameDistinctF Fm ∧ WallAll Fm
def TamePt : PtProp := fun D _ _ _ _ _ _ _ _ => ∀ (k : Fin 2) (v : D.nd.PlG k),
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  TameDistinct D.R.r (D.host.g k) (D.nd.chiT k v)
def MinkPt : PtProp := fun D _ _ _ _ _ _ _ _ => DGamChoice_at D
def WallPt : PtProp := fun D L _ Gx _ K _ _ _ => AuxBlock8.admW D L Gx K
def twistingGlobalPointProp : PtProp := fun _ L _ _ _ _ _ _ _ => GlobalTwistingFacts L
def withObj (Q : PtProp) : PtProp := (Q.and twistingGlobalPointProp).and (TamePt.and (MinkPt.and TwPt))
def cls (Q : PtProp) : FamClass := fun Fm =>
  classOf ((withDuty (withObj Q)).and WallPt) Fm ∧ PageFix Fm ∧ PageWin Fm
def HostExQW (la : ℝ) (P : HostReq) : Prop := HostExW la fun C5 s R H q0 => q0 = q0H H ∧ P C5 s R H q0
def HostExQ : Prop := HostExP fun _ _ _ H q0 => q0 = q0H H
def ObjC (Q : PtProp) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 C5 c6 Cb : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ x0 : ℝ,
      ∀ (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ) (a b : R.A → ℤ) (M : ℕ)
        (c : Fin M → Fin (R.k - 2) → Bool) (u0 : ℕ), s.eps = eps → x0 ≤ s.x → RankVal s R → H.CT2 = C.CT2 →
        HostGood s C8 C5 c6 Cb H q0 → q0 = q0H H → WinOK s C.GK H a b →
        M = ⌈3 * Real.exp (C.CGam * (R.m : ℝ) ^ 5 * R.f * s.L) ^ 2 * s.x ^ C.P.CF⌉₊ → Function.Injective c → u0 < R.n →
        ∃ p : Pt C, p.L.sc = s ∧ Val C cD ch p.L ∧ HostArith p.D.host ∧ p.From H a b c u0 ∧ CanonInst p.ta.Gx ∧ p.Has Q
def HostWW (la : ℝ) (P : HostReq) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → ∃ (CT2 C8 C5 c6 Cb : ℝ) (K0 : TransportedAlt),
    1 ≤ C8 ∧ 0 < C5 ∧ 0 < c6 ∧ 0 < Cb ∧
    ∀ C : FC, Std C → C.CT2 = CT2 → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ x0 : ℝ,
      ∃ S : Scales la, ∀ s : Scale, s.eps = eps → x0 ≤ s.x → S.Mem s →
        ∃ (R : Ranks) (H : Host R) (q0 : ℕ) (a b : R.A → ℤ),
          RankVal s R ∧ H.CT2 = CT2 ∧ HostGood s C8 C5 c6 Cb H q0 ∧ q0 = q0H H ∧
          (∀ t, t ∉ H.TT → a t = 0 ∧ b t = 0) ∧ WinOK s C.GK H a b ∧ WOK s cD ch C.GK H a b ∧ P C5 s R H q0
def HostW : Prop := ∃ la : ℝ, 1 < la ∧ HostWW la fun _ _ _ _ _ => True
def KitCW (la : ℝ) (Q : PtProp) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → ∃ (CT2 C8 : ℝ) (K0 : TransportedAlt), 1 ≤ C8 ∧
    ∀ C : FC, Std C → C.CT2 = CT2 → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2,
      ∃ C5 Cb x0 : ℝ, 0 < C5 ∧ 0 < Cb ∧ ∃ S : Scales la, ∀ s : Scale, s.eps = eps → x0 ≤ s.x → S.Mem s →
        ∃ k : Kit C cD ch s, ∀ i, (k.pt i).Has Q ∧ ThickSetLowerBound (k.pt i).L ∧ ChBad_at (k.pt i).ta.Gx Cb ∧
          ChQD_at (k.pt i).D (k.pt i).L.sc.x (k.pt i).L.sc.eps C5
def KitC (Q : PtProp) : Prop := ∃ la : ℝ, 1 < la ∧ KitCW la Q
def WClosed : Prop :=
  Closed (fun _ => True) fun Fm _ => ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, AuxBlock8.WeightVectorExists (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK
def setTu {eps : ℝ} (Fm : FamP eps) (t : ℝ) : FamP eps := { Fm with CTu := t }
def thrTu (K : TransportedAlt) (t : ℝ) : TransportedAlt := ⟨K.pre, K.t, fun l => K.mid (l.set 13 t), fun l => K.last (l.set 13 t)⟩
theorem classOf_of_cls (Q : PtProp) {eps : ℝ} (Fm : FamP eps) (h : cls Q Fm) : classOf Q Fm :=
  fun x hx i => (h.1 x hx i).1.1.1.1
section Primes
variable {R : Ranks} (H : Host R)
end Primes
theorem not_tameDistinct_of_eq_inv {r g m : ℕ} [Fact g.Prime] (χ : Fin m → (ZMod g)ˣ) (j : Fin m) (h : χ j = (χ j)⁻¹) :
    ¬ TameDistinct r g χ := fun hd => by
  have := hd.1 (a₁ := some (j, true)) (a₂ := some (j, false)) h
  simp at this
theorem primeToPart_of_cube {M : Type} [Monoid M] (l : ℕ) (hl : l.Prime) (h3 : l ≠ 3) (x : M) (hx : x ^ 3 = 1) :
    Formalism.CyclotomicNorms.primeToPart l x = x := by
  have hd : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx
  have hf : (orderOf x).factorization l = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact h3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).1 (h.trans hd))
  unfold Formalism.CyclotomicNorms.primeToPart
  rw [hf]
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
  · rw [orderOf_eq_one_iff.1 h]; simp
  · have e : ∀ n, n = 3 → (((l ^ 0 : ℕ) : ZMod (n / l ^ 0))⁻¹).val = 1 := by
      rintro n rfl
      have e2 : ∀ m, m = 3 → (((1 : ℕ) : ZMod m)⁻¹).val = 1 := by
        rintro m rfl
        decide +kernel
      rw [show ((l ^ 0 : ℕ) : ZMod (3 / l ^ 0)) = ((1 : ℕ) : ZMod (3 / l ^ 0)) by rw [pow_zero l]]
      exact e2 _ (by simp)
    rw [e _ h]; simp
local instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
example : TameDistinct 1 7 (fun _ : Fin 1 => (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ)) := by
  have hinj : Function.Injective (tameList (fun _ : Fin 1 => (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ))) := by decide
  refine ⟨hinj, fun l hl hB => ?_, fun _ => ⟨⟨3, 5, by decide, by decide⟩, Units.ext (by show (2 : ZMod 7) = 3 * 3; decide)⟩⟩
  have h3 : l ≠ 3 := by
    rintro rfl
    apply hB
    right
    refine ⟨1, le_rfl, le_rfl, Nat.prime_three, ?_⟩
    have : padicValNat 3 (7 ^ 1 - 1) = 1 := by
      have : (7 ^ 1 - 1 : ℕ) = 3 * 2 := by norm_num
      rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rw [this]; norm_num
  have hc : ∀ o, tameList (fun _ : Fin 1 => (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ)) o ^ 3 = 1 := by decide
  intro a b hab
  simp only at hab
  rw [primeToPart_of_cube l hl h3, primeToPart_of_cube l hl h3] at hab
  · exact hinj (Units.ext ((algebraMap (ZMod 7) (Formalism.CyclotomicNorms.Fbar 7)).injective hab))
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, hc]; simp
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, hc]; simp
example {r g : ℕ} [Fact g.Prime] : ¬ TameDistinct r g (fun _ : Fin 1 => 1) :=
  not_tameDistinct_of_eq_inv _ 0 inv_one.symm
example : minkM 1 = 2 ∧ minkM 2 = 24 ∧ minkM 4 = 5760 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
example {eps : ℝ} (Fm : FamP eps) : ¬ cls (fun _ _ _ _ _ _ _ _ _ => False) Fm := fun h =>
  let ⟨x, _, hx, _, ⟨i⟩⟩ := Fm.exists_pt 0
  classOf_of_cls _ Fm h x hx i
example (C0 : ℝ) (cT : ℝ → ℝ → ℝ) : ¬ DesignChoices (fun _ => False) C0 cT := by
  rintro ⟨e, he, h⟩
  obtain ⟨_, _, _, _, h, _⟩ := h e he le_rfl ⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  exact h
end GlobalTheory.EX.DC
end


