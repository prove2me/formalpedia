-- Prove2me | Definitions.hex_6d.hex_a5.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_IterSt
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_IterSt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:12:08.510707+00:00
-- url     : https://prove2.me/theorems/6da505cb-93c7-5282-8671-d14f6590843a
-- title:
--   Iter St
-- statement:
--   Definitions and structural lemmas for Iter St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/IterSt.lean

import Definitions.hex_46.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_ParabSt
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
namespace Formalism.IndefR.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def embS (S T : HSp D) {ρ : ℕ} (CS : Matrix (Fin S.rank) (Fin ρ) D.host.E) (M : Mx D T.rank ρ) : WO S T :=
  HMul.hMul M ((Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) CS * S.gram).map (incA D))
def embP (S T : HSp D) {ρ : ℕ} (CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E) (M' : Mx D T.rank ρ) : WO S T :=
  HMul.hMul M' ((Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) CS' * S.gram).map (incA D))
def embQ (S T S0 : HSp D) (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E) (x : WO S0 T) : WO S T :=
  HMul.hMul x ((S0.gram⁻¹ * Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) BS * S.gram).map (incA D))
def ellS (S T : HSp D) {ρ : ℕ} (CS : Matrix (Fin S.rank) (Fin ρ) D.host.E) (μ : Measure (Mx D T.rank ρ))
    (𝓕 : Set (Mx D T.rank ρ)) (F : WO S T → ℂ) : ℂ :=
  ∫ M in 𝓕, F (embS S T CS M) ∂μ
def RedS (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {ρ : ℕ} (CS : Matrix (Fin S.rank) (Fin ρ) D.host.E)
    (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)) (F : WO S T → ℂ) : WO S T → ℂ :=
  fun w => ellS S T CS μ 𝓕 (heisO ψ S T w F)
def descS (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {ρ : ℕ} (CS : Matrix (Fin S.rank) (Fin ρ) D.host.E)
    (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)) (S0 : HSp D)
    (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E) (f : WO S T → ℂ) : WO S0 T → ℂ :=
  fun x => RedS ψ S T CS μ 𝓕 f (embQ S T S0 BS x)
def IsDescSOf (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {ρ : ℕ} (CS CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E)
    (S0 : HSp D) (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E) (μ : Measure (Mx D T.rank ρ))
    (𝓕 : Set (Mx D T.rank ρ)) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
    (om0 : GA D S0 × GA D T →* Module.End ℂ (WO S0 T → ℂ)) : Prop :=
  ∀ g0 g h, IsLeviEmb S CS CS' S0 BS g0 g → ∀ f, IsThetaFunO ψ S T f →
    descS ψ S T CS μ 𝓕 S0 BS (om (g, h) f) = om0 (g0, h) (descS ψ S T CS μ 𝓕 S0 BS f)
def DescSTheta (D : D7) : Prop :=
  ∀ ψ : AddChar (AF D.host.F) ℂ, IsStdChar D ψ (-1) → ∀ (S T : HSp D), ∀ (ρ : ℕ) (CS CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E) (S0 : HSp D)
      (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E), IsQuotFrame S CS CS' S0 BS →
    ∀ (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)), μ.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D T.rank ρ) 𝓕 μ →
      ∀ f, IsThetaFunO ψ S T f → IsThetaFunO ψ S0 T (descS ψ S T CS μ 𝓕 S0 BS f)
def DescSWeil (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    Formalism.IndefR.Fin.SvNSchurO ψ S T →
    ∀ (ρ : ℕ) (CS CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E) (S0 : HSp D)
      (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E), IsQuotFrame S CS CS' S0 BS →
    ∀ (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)), μ.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D T.rank ρ) 𝓕 μ →
      ∃ om0 : GA D S0 × GA D T →* Module.End ℂ (WO S0 T → ℂ),
        IsWeilDatumO ψ S0 T χS χT om0 ∧ IsDescSOf ψ S T CS CS' S0 BS μ 𝓕 om om0
def ParabSN (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    Formalism.IndefR.Fin.SvNSchurO ψ S T →
    ∀ (ρ : ℕ) (CS : Matrix (Fin S.rank) (Fin ρ) D.host.E), IsIsoFrame S CS →
      ∀ (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)), μ.IsAddHaarMeasure →
        IsAddFundamentalDomain (ratMx D T.rank ρ) 𝓕 μ →
        ∀ n ∈ NI S CS, ∀ f, IsThetaFunO ψ S T f → ∀ w,
          RedS ψ S T CS μ 𝓕 (om (n, 1) f) w = RedS ψ S T CS μ 𝓕 f (actO S T n⁻¹ 1 w)
def ParabSM1 (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    Formalism.IndefR.Fin.SvNSchurO ψ S T →
    ∀ (ρ : ℕ) (CS : Matrix (Fin S.rank) (Fin ρ) D.host.E), IsIsoFrame S CS →
      ∀ (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)), μ.IsAddHaarMeasure →
        IsAddFundamentalDomain (ratMx D T.rank ρ) 𝓕 μ →
        ∀ g : GA D S, IsParI S CS g → ∀ (α : Fin ρ → D.host.E) (β : Fin ρ → AE D),
          ∑ i, β i * incA D (α i) = 0 →
          HMul.hMul (mt S g) (CS.map (incA D)) =
            HMul.hMul (CS.map (incA D)) (1 + Matrix.vecMulVec (fun i => incA D (α i)) β) →
          ∀ f, IsThetaFunO ψ S T f → ∀ w,
            RedS ψ S T CS μ 𝓕 (om (g, 1) f) w = RedS ψ S T CS μ 𝓕 f (actO S T g⁻¹ 1 w)
def MixedLawS (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    Formalism.IndefR.Fin.SvNSchurO ψ S T →
    ∀ (ρ : ℕ) (CS CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E) (S0 : HSp D)
      (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E), IsQuotFrame S CS CS' S0 BS →
    ∀ (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)), μ.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D T.rank ρ) 𝓕 μ →
      ∀ om0 : GA D S0 × GA D T →* Module.End ℂ (WO S0 T → ℂ), IsDescSOf ψ S T CS CS' S0 BS μ 𝓕 om om0 →
        ∀ g0 g h, IsLeviEmb S CS CS' S0 BS g0 g → ∀ f, IsThetaFunO ψ S T f →
          ∀ (M' : Mx D T.rank ρ) (x : WO S0 T),
            RedS ψ S T CS μ 𝓕 (om (g, h) f) (embP S T CS' M' + embQ S T S0 BS x) =
              om0 (g0, h) (fun x' => RedS ψ S T CS μ 𝓕 f
                (embP S T CS' (HMul.hMul (mt T h⁻¹) M') + embQ S T S0 BS x')) x
def HeisS (D : D7) : Prop :=
  ∀ ψ : AddChar (AF D.host.F) ℂ, IsStdChar D ψ (-1) → ∀ (S T : HSp D) (ρ : ℕ)
    (CS : Matrix (Fin S.rank) (Fin ρ) D.host.E), IsIsoFrame S CS →
    ∀ (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)), μ.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D T.rank ρ) 𝓕 μ → ∀ f, IsThetaFunO ψ S T f → ∀ (M : Mx D T.rank ρ) w,
        RedS ψ S T CS μ 𝓕 (heisO ψ S T (embS S T CS M) f) w =
          ψ (symplO S T w (embS S T CS M)) * RedS ψ S T CS μ 𝓕 f w
def RedInvS (D : D7) : Prop :=
  ∀ ψ : AddChar (AF D.host.F) ℂ, IsStdChar D ψ (-1) → ∀ (S T : HSp D), ∀ (ρ : ℕ) (CS CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E) (S0 : HSp D)
      (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E), IsQuotFrame S CS CS' S0 BS →
    ∀ (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)), μ.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D T.rank ρ) 𝓕 μ →
      ∀ f, IsThetaFunO ψ S T f →
        Summable (fun M' : Matrix (Fin T.rank) (Fin ρ) D.host.E =>
          ‖RedS ψ S T CS μ 𝓕 (heisO ψ S T (embP S T CS' (M'.map (incA D))) f) 0‖) ∧
        ((μ 𝓕).toReal : ℂ) * f 0 =
          ∑' M' : Matrix (Fin T.rank) (Fin ρ) D.host.E,
            RedS ψ S T CS μ 𝓕 (heisO ψ S T (embP S T CS' (M'.map (incA D))) f) 0
def modelA (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {r ρ : ℕ} (C C' : Matrix (Fin T.rank) (Fin r) D.host.E)
    (T0 : HSp D) (B0 : Matrix (Fin T.rank) (Fin T0.rank) D.host.E) (CS : Matrix (Fin S.rank) (Fin ρ) D.host.E)
    (S0 : HSp D) (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E) (μ : Measure (Mx D r S.rank))
    (𝓕 : Set (Mx D r S.rank)) (μS : Measure (Mx D T0.rank ρ)) (𝓕S : Set (Mx D T0.rank ρ)) (f : WO S T → ℂ)
    (k : Mx D r ρ) (z : WO S0 T0) : ℂ :=
  RedS ψ S T0 CS μS 𝓕S
    (fun x0 => Red ψ S T C μ 𝓕 f (embI S T C' (HMul.hMul k
      ((Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) CS * S.gram).map (incA D))) + embI S T B0 x0))
    (embQ S T0 S0 BS z)
def modelB (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {r ρ : ℕ} (C : Matrix (Fin T.rank) (Fin r) D.host.E)
    (T0 : HSp D) (B0 : Matrix (Fin T.rank) (Fin T0.rank) D.host.E) (CS CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E)
    (S0 : HSp D) (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E) (μS' : Measure (Mx D T.rank ρ))
    (𝓕S' : Set (Mx D T.rank ρ)) (μ0 : Measure (Mx D r S0.rank)) (𝓕0 : Set (Mx D r S0.rank)) (f : WO S T → ℂ)
    (p : Mx D r ρ) (z : WO S0 T0) : ℂ :=
  Red ψ S0 T C μ0 𝓕0
    (fun x' => RedS ψ S T CS μS' 𝓕S' f (embP S T CS' (HMul.hMul (C.map (incA D)) p) + embQ S T S0 BS x'))
    (embI S0 T B0 z)
def TwoModel (D : D7) : Prop :=
  ∀ ψ : AddChar (AF D.host.F) ℂ, IsStdChar D ψ (-1) → ∀ (S T : HSp D) (r ρ : ℕ)
    (C C' : Matrix (Fin T.rank) (Fin r) D.host.E) (T0 : HSp D) (B0 : Matrix (Fin T.rank) (Fin T0.rank) D.host.E),
    IsQuotFrame T C C' T0 B0 →
    ∀ (CS CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E) (S0 : HSp D) (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E),
    IsQuotFrame S CS CS' S0 BS →
    ∀ (μ : Measure (Mx D r S.rank)) (𝓕 : Set (Mx D r S.rank)), μ.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D r S.rank) 𝓕 μ → μ 𝓕 = 1 →
    ∀ (μS : Measure (Mx D T0.rank ρ)) (𝓕S : Set (Mx D T0.rank ρ)), μS.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D T0.rank ρ) 𝓕S μS → μS 𝓕S = 1 →
    ∀ (μS' : Measure (Mx D T.rank ρ)) (𝓕S' : Set (Mx D T.rank ρ)), μS'.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D T.rank ρ) 𝓕S' μS' → μS' 𝓕S' = 1 →
    ∀ (μ0 : Measure (Mx D r S0.rank)) (𝓕0 : Set (Mx D r S0.rank)), μ0.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D r S0.rank) 𝓕0 μ0 → μ0 𝓕0 = 1 →
    ∀ (ν : Measure (Mx D r ρ)) (𝓕ν : Set (Mx D r ρ)), ν.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratMx D r ρ) 𝓕ν ν → ν 𝓕ν = 1 →
    ∀ f, IsThetaFunO ψ S T f → ∀ (p : Mx D r ρ) (z : WO S0 T0),
      Integrable (fun k : Mx D r ρ =>
        ψ (symplO S T (embI S T C' (HMul.hMul k
            ((Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) CS * S.gram).map (incA D))))
          (embP S T CS' (HMul.hMul (C.map (incA D)) p))) *
        modelA ψ S T C C' T0 B0 CS S0 BS μ 𝓕 μS 𝓕S f k z) ν ∧
      modelB ψ S T C T0 B0 CS CS' S0 BS μS' 𝓕S' μ0 𝓕0 f p z =
        ∫ k, ψ (symplO S T (embI S T C' (HMul.hMul k
            ((Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) CS * S.gram).map (incA D))))
          (embP S T CS' (HMul.hMul (C.map (incA D)) p))) *
        modelA ψ S T C C' T0 B0 CS S0 BS μ 𝓕 μS 𝓕S f k z ∂ν
example (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {ρ : ℕ} (CS CS' : Matrix (Fin S.rank) (Fin ρ) D.host.E)
    (S0 : HSp D) (BS : Matrix (Fin S.rank) (Fin S0.rank) D.host.E) (μ : Measure (Mx D T.rank ρ))
    (𝓕 : Set (Mx D T.rank ρ)) : IsDescSOf ψ S T CS CS' S0 BS μ 𝓕 1 1 := by
  intro g0 g h _ f _
  simp
end Formalism.IndefR.Mi
end


