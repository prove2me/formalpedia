-- Prove2me | Definitions.hex_cb.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GammaMembershipConditions
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GammaMembershipConditions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T19:01:15.695481+00:00
-- url     : https://prove2.me/theorems/cb72522d-6f78-5605-aedf-55991aca35a6
-- title:
--   Gamma Membership Conditions
-- statement:
--   Definitions and structural lemmas for Gamma Membership Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GammaMembershipConditions.lean

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open GlobalTheory.Ker
open scoped TensorProduct ComplexConjugate ENNReal
namespace GlobalTheory.IndefiniteRowSideFullHecke.RealPointEmbeddings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev WRe (S T : HSp D) : Type := D.what₂.Tau → Matrix (Fin T.rank) (Fin S.rank) ℂ
abbrev Sq (T : HSp D) : Type := D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ
variable {S T : HSp D}
def ptR (θ : InfFam D) (z : WRe S T) : WO S T := ∑ τ, lineAt θ τ (z τ) 1
def embQ (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) : WRe S T := fun τ => γ.map (tauE D τ)
def EFr (x x' : WRe S T) : ℝ :=
  -∑ τ, 2 * (tauE D τ D.host.xi0 * ((gramAt D S τ)⁻¹ * (x' τ)ᴴ * gramAt D T τ * x τ).trace).re
def Jc (s : Sq T) (x : WRe S T) : WRe S T := fun τ => cplxO 1 (s τ) (x τ)
def Hc (s : Sq T) (u v : WRe S T) : ℂ := (EFr (Jc s u) v : ℂ) + Complex.I * (EFr u v : ℂ)
def gInf (θ : InfFam D) (g : GA D T) : Sq T := fun τ => compAt θ τ (mt T g)
def mvS (θ : InfFam D) (g : GA D T) (s : Sq T) : Sq T := fun τ => gInf θ g τ * s τ * gInf θ g⁻¹ τ
def mvO (θ : InfFam D) (g : GA D T) (B : Sq T) : Sq T := fun τ => gInf θ g τ * B τ
def lie (s B : Sq T) (ζ : FVar D T.rank S.rank → ℂ) : WRe S T := fun τ =>
  ∑ i, ∑ j, ((2 / fockScale D τ : ℝ) : ℂ) •
    (((ζ (τ, i, j)).re : ℂ) • unitMap 1 (B τ) i j + ((ζ (τ, i, j)).im : ℂ) • cplxO 1 (s τ) (unitMap 1 (B τ) i j))
def InGam (L : Lt D.host.E T.rank) (g : GA D T) (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) : Prop :=
  ∃ u ∈ latO S T (stdL D.host.E S.rank) L (fun _ => True),
    (ratW T S γ).map (finPart D) = (actO S T 1 g u).map (finPart D)
def IsLatOf (L : Lt D.host.E T.rank) (g : GA D T) (H : Lt D.host.E T.rank) : Prop :=
  ∀ v, v ∈ H ↔ ∃ u ∈ latHat D.host.F D.host.E {x | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ t ∈ L, x = a • t},
    toAf v = fmt T g *ᵥ u
def hQ (x x' : Matrix (Fin T.rank) (Fin S.rank) D.host.E) : D.host.E :=
  (S.gram⁻¹ * x'ᴴ * T.gram * x).trace
def HasQ (x : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (m : ℤ) : Prop :=
  Algebra.trace D.host.K D.host.E (hQ x x) = (Ideal.absNorm D.host.ccK : D.host.K) * (m : D.host.K)
def wZero (D : D7) : D.host.E := (1 + D.host.sqrtMinusD) / 2
def IsCanTheta (L : Lt D.host.E T.rank) (g : GA D T) (s B : Sq T) (G : WRe S T → ℂ) : Prop :=
  Differentiable ℂ (fun ζ : FVar D T.rank S.rank → ℂ => G (lie s B ζ)) ∧
    ∀ γ, InGam L g γ → ∃ m : ℤ, HasQ γ m ∧ ∀ z : WRe S T,
      G (z + embQ γ) = (-1 : ℂ) ^ m *
        Complex.exp (Real.pi * Hc s z (embQ γ) + Real.pi * Hc s (embQ γ) (embQ γ) / 2) * G z
def latC (S : HSp D) (L : Lt D.host.E T.rank) (g : GA D T) (s B : Sq T) :
    AddSubgroup (FVar D T.rank S.rank → ℂ) :=
  AddSubgroup.closure {ζ | ∃ γ, InGam (S := S) L g γ ∧ lie s B ζ = embQ γ}
def HasMeanSq (L : Lt D.host.E T.rank) (g : GA D T) (s B : Sq T) (G : WRe S T → ℂ) (m : ℝ≥0∞) : Prop :=
  AllSome (fun 𝓕 : Set (FVar D T.rank S.rank → ℂ) => IsAddFundamentalDomain (latC S L g s B) 𝓕 volume) fun 𝓕 =>
    0 < volume 𝓕 ∧ volume 𝓕 < ⊤ ∧
      ∫⁻ ζ in 𝓕, ‖G (lie s B ζ)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(Real.pi * (Hc s (lie (S := S) s B ζ) (lie s B ζ)).re))) = m * volume 𝓕
def IsInertIdem (D : D7) (ε : AF D.host.F) : Prop :=
  (∃ v, IsPlaceIdem D v ε) ∧ ¬ ∃ e, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) ε
def UnramInert (χ : (AE D)ˣ →* Circle) : Prop :=
  ∀ ε, IsInertIdem D ε → ∀ x : (AE D)ˣ,
    algebraMap (AF D.host.F) (AE D) ε * ((x : AE D) - 1) = (x : AE D) - 1 →
    finPart D (x : AE D) ∈ intAE D → finPart D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ intAE D → χ x = 1
def IsSplitDet (k : GA D T) (x : (AE D)ˣ) : Prop :=
  infPart D (x : AE D) = 1 ∧
    (∀ e, IsSplitIdem D e →
      (e * (x : AE D) = e * (mt T k).det ∧ cA D e * (x : AE D) = cA D e) ∨
      (cA D e * (x : AE D) = cA D e * (mt T k).det ∧ e * (x : AE D) = e)) ∧
    ∀ ε, IsInertIdem D ε →
      algebraMap (AF D.host.F) (AE D) ε * (x : AE D) = algebraMap (AF D.host.F) (AE D) ε
def detOn {m : ℕ} (s k : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ((1 / 2 : ℂ) • (1 + s) * k + (1 / 2 : ℂ) • (1 - s)).det
def jChar (n : ℕ) (a : D.what₂.Tau → ℤ) (s k : Sq T) : ℂ :=
  ∏ τ, detOn (s τ) (k τ) ^ (a τ + ((n / 2 : ℕ) : ℤ)) * detOn (-s τ) (k τ) ^ (a τ - ((n / 2 : ℕ) : ℤ))
def eFr (θ : InfFam D) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (s : Sq T) (f : WO S T → ℂ)
    (g : GA D T) (z : WRe S T) : ℂ :=
  Complex.exp (Real.pi * Hc (mvS θ g s) z z / 2) * om (1, g) f (ptR θ z)
open Classical in

structure FrameLaws (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (χS : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (L : Lt D.host.E T.rank) (s B : Sq T)
    (f : WO S T → ℂ) : Prop where

  can : ∀ g, IsCanTheta L g (mvS θ g s) (mvO θ g B) (eFr θ om s f g)

  line : ∀ g (G : WRe S T → ℂ), IsCanTheta L g (mvS θ g s) (mvO θ g B) G → ∃ c : ℂ, G = c • eFr θ om s f g

  norm : ∀ g, HasMeanSq L g (mvS θ g s) (mvO θ g B) (eFr θ om s f g) 1

  jet : ∀ g (P : MvPolynomial (FVar D T.rank S.rank) ℂ),
    I2.polyDeriv P (fun k => (Pi.single k 1 : FVar D T.rank S.rank → ℂ))
        (fun ζ => eFr θ om s f g (lie (mvS θ g s) (mvO θ g B) ζ)) 0 =
      om (1, g) (pureTensorO ψ θ S T (fun _ => 1) s (fun _ => 1) B f P) 0

  rat : ∀ γ ∈ GQ T, ∀ g (z : WRe S T),
    eFr θ om s f (γ * g) (fun τ => gInf θ γ τ * z τ) = eFr θ om s f g z

  fin : UnramInert χS → ∀ k ∈ GfC T, IsMov (fmt T k) L L → AllSome (IsSplitDet k) fun x =>
    ∀ g, eFr θ om s f (g * k) = ((χS x : Circle) : ℂ) • eFr θ om s f g

  inf : ∀ a : D.what₂.Tau → ℤ, (∀ τ, HasInfExp D χS τ (a τ)) →
    ∀ k ∈ GinfC T, (∀ τ, gInf θ k τ * s τ = s τ * gInf θ k τ) →
      ∀ g, eFr θ om s f (g * k) = jChar S.rank a s (gInf θ k) • eFr θ om s f g

  classical : ∀ C : Ctx S T, C.θ = θ → C.IsB B → ∀ g, AllSome (IsLatOf L g) fun H =>
    (∀ γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E, InGam L g γ ↔ γᵀ ∈ tens (stdL D.host.E S.rank) H) ∧
    AllSome (IsVac C.X C.bas (wZero D) (tens (stdL D.host.E S.rank) H)) fun φ =>
      ∃ c : ℂ,
        (∀ z : WRe S T, eFr θ om s f g z =
          c * thA C.X C.bas C.idx φ (C.xB (C.mvB g B)) (C.zOf (C.xB (C.mvB g B)) (ptR θ z))) ∧
        (∃ m : ℝ≥0∞, HasMeanSq L g (mvS θ g s) (mvO θ g B)
          (fun z : WRe S T => thA C.X C.bas C.idx φ (C.xB (C.mvB g B)) (C.zOf (C.xB (C.mvB g B)) (ptR θ z))) m ∧
          ‖c‖ₑ ^ 2 * m = 1) ∧
        ∀ P : MvPolynomial (FVar D T.rank S.rank) ℂ,
          om (1, g) (pureTensorO ψ θ S T (fun _ => 1) s (fun _ => 1) B f P) 0 =
            c * thP C.X C.hr C.bas C.idx φ (C.toH P) (C.xB (C.mvB g B))
def VacuumFrame : Prop :=
  ∀ (D : D7) (S T : HSp D), S.gram = 1 → Even S.rank →
    ∀ (ψ : AddChar (AF D.host.F) ℂ) (χS χT : (AE D)ˣ →* Circle)
      (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om →
    ∀ (L : Lt D.host.E T.rank), IsSelfDualC T L →
    ∀ (p : ℕ) (s B : Sq T), (∀ τ, IsCartanInv (gramAt D T τ) (s τ)) →
      (∀ τ, IsONBasis (gramAt D T τ) (s τ) (B τ) p) →
    ∀ (θ : InfFam D) (f : WO S T → ℂ),
      IsVacO ψ θ S T (fun _ => 1) s (stdL D.host.E S.rank) L f → FrameLaws ψ θ χS om L s B f
example (u v : ℂ) : detOn !![1, 0; 0, -1] !![u, 0; 0, v] = u := by
  simp [detOn, Matrix.det_fin_two, Matrix.one_fin_two]; ring
example (u v : ℂ) : detOn (-!![1, 0; 0, -1]) !![u, 0; 0, v] = v := by
  simp [detOn, Matrix.det_fin_two, Matrix.one_fin_two]; ring
end GlobalTheory.IndefiniteRowSideFullHecke.RealPointEmbeddings
end


