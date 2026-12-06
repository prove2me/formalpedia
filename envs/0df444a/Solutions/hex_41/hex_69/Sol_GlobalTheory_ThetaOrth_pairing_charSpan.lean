-- Prove2me | solution 1 for GlobalTheory.ThetaOrth.pairing_charSpan
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:18:11.967985+00:00
-- url     : https://prove2.me/submissions/2cbba592-df78-4525-b0f0-88b2fc27b14f

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_9d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitian
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslates
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairAction
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTranslateOrthogonalOfSupportMovedOff
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv
import Theorems.hex_d0.hex_5c.Thm_GlobalTheory_HeisThetaLaws_heis_theta_laws
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_07.hex_2a.Thm_GlobalTheory_SymplOInv_symplO_actO
import Theorems.hex_fb.hex_8f.Thm_GlobalTheory_ThetaOrth_conj_psi
import Theorems.hex_12.hex_7e.Thm_GlobalTheory_ThetaOrth_isHalf_neg
import Theorems.hex_2b.hex_08.Thm_GlobalTheory_ThetaOrth_symplO_neg_right
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_ThetaPairingLaws_ipO_laws
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_WeilVacMove_isTheta_add
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
noncomputable section
open GlobalTheory GlobalTheory.ThetaOrth
variable {D : D7}
theorem solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hw : IsWeilDatumO ψ S T χS χT om)
    {a : AE D} {Λ : AddSubgroup (WO S T)} {f₀ Φ f : WO S T → ℂ} {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
    (hTm : IsPlaceModel ψ (symplO S T) (heisO ψ S T) a Λ 1 f₀ Tm) (hΦ : IsSBHalf a Λ Φ) (hfT : f = Tm Φ)
    (hf : IsThetaFunO ψ S T f) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)} (hμ : IsCovolOne (ratL T S) μ 𝓕)
    (g : GA D T) {p : WO S T → ℂ} (hp : p ∈ charSpan ψ S T (cA D a)) :
    IsThetaFunO ψ S T (Tm fun t => p t * Φ t) ∧
      IsThetaFunO ψ S T (Tm fun t => (starRingEnd ℂ) (p (actO S T 1 g t)) * Φ t) ∧
      ipO μ 𝓕 (om (1, g) f) (Tm fun t => p t * Φ t) =
        ipO μ 𝓕 (om (1, g) (Tm fun t => (starRingEnd ℂ) (p (actO S T 1 g t)) * Φ t)) f := by
  have hψ := hw.std
  have hF := hw.om_pres (1, g) f hf
  have laws := fun {u v : WO S T → ℂ} (hu : IsThetaFunO ψ S T u) (hv : IsThetaFunO ψ S T v) =>
    GlobalTheory.ThetaPairingLaws.ipO_laws D ψ S T μ 𝓕 hψ hμ u v hu hv
  have hzero : IsThetaFunO ψ S T (0 : WO S T → ℂ) := by
    have := GlobalTheory.WeilVacMove.isTheta_smul (0 : ℂ) hf
    rwa [zero_smul] at this
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨y, hy, rfl⟩ := h
    have hθ := (GlobalTheory.HeisThetaLaws.heis_theta_laws D ψ hψ S T).1
    set w : WO S T := actO S T 1⁻¹ g⁻¹ (-y) with hwdef
    have hact : actO S T 1 g w = -y := GlobalTheory.AdelicLatMove.actO_actO_inv S T 1 g (-y)
    have hwh : IsHalf (cA D a) w := GlobalTheory.SplitHecke.isHalf_actO _ _ (isHalf_neg hy)
    have e1 : (Tm fun t => ψ (symplO S T t y) * Φ t) = heisO ψ S T y f := by
      rw [hfT]; exact hTm.modul Φ hΦ y hy
    have e2 : (fun t => (starRingEnd ℂ) (ψ (symplO S T (actO S T 1 g t) y)) * Φ t) =
        fun t => ψ (symplO S T t w) * Φ t := by
      funext t
      rw [conj_psi hψ, ← GlobalTheory.SymplOInv.symplO_actO D S T 1 g t w, hact, symplO_neg_right]
    have e3 : (Tm fun t => ψ (symplO S T t w) * Φ t) = heisO ψ S T w f := by
      rw [hfT]; exact hTm.modul Φ hΦ w hwh
    show IsThetaFunO ψ S T (Tm fun t => ψ (symplO S T t y) * Φ t) ∧
      IsThetaFunO ψ S T (Tm fun t => (starRingEnd ℂ) (ψ (symplO S T (actO S T 1 g t) y)) * Φ t) ∧
      ipO μ 𝓕 (om (1, g) f) (Tm fun t => ψ (symplO S T t y) * Φ t) =
        ipO μ 𝓕 (om (1, g) (Tm fun t => (starRingEnd ℂ) (ψ (symplO S T (actO S T 1 g t) y)) * Φ t)) f
    rw [e2, e1, e3]
    refine ⟨hθ y f hf, hθ w f hf, ?_⟩
    rw [hw.om_heis 1 g w f hf, hact]
    have := ((laws hF hf).2.2.2.2.2.2.1 (-y)).2
    rw [neg_neg] at this
    exact this.symm
  | zero =>
    have e1 : (Tm fun t => (0 : WO S T → ℂ) t * Φ t) = 0 := by
      have : (fun t => (0 : WO S T → ℂ) t * Φ t) = 0 := by funext t; simp
      rw [this, map_zero]
    have e2 : (Tm fun t => (starRingEnd ℂ) ((0 : WO S T → ℂ) (actO S T 1 g t)) * Φ t) = 0 := by
      have : (fun t => (starRingEnd ℂ) ((0 : WO S T → ℂ) (actO S T 1 g t)) * Φ t) = 0 := by funext t; simp
      rw [this, map_zero]
    rw [e1, e2, map_zero]
    refine ⟨hzero, hzero, ?_⟩
    simp [ipO]
  | add p₁ p₂ _ _ h₁ h₂ =>
    obtain ⟨a₁, b₁, c₁⟩ := h₁
    obtain ⟨a₂, b₂, c₂⟩ := h₂
    have e1 : (Tm fun t => (p₁ + p₂) t * Φ t) = (Tm fun t => p₁ t * Φ t) + Tm fun t => p₂ t * Φ t := by
      rw [← map_add]; congr 1; funext t; simp [add_mul]
    have e2 : (Tm fun t => (starRingEnd ℂ) ((p₁ + p₂) (actO S T 1 g t)) * Φ t) =
        (Tm fun t => (starRingEnd ℂ) (p₁ (actO S T 1 g t)) * Φ t) +
          Tm fun t => (starRingEnd ℂ) (p₂ (actO S T 1 g t)) * Φ t := by
      rw [← map_add]; congr 1; funext t; simp [add_mul]
    rw [e1, e2, map_add]
    refine ⟨GlobalTheory.WeilVacMove.isTheta_add a₁ a₂, GlobalTheory.WeilVacMove.isTheta_add b₁ b₂, ?_⟩
    rw [((laws a₁ hF).2.2.2.1 _ a₂).2, ((laws (hw.om_pres _ _ b₁) hf).2.2.2.1 _ (hw.om_pres _ _ b₂)).1, c₁, c₂]
  | smul c p _ h =>
    obtain ⟨a₁, b₁, c₁⟩ := h
    have e1 : (Tm fun t => (c • p) t * Φ t) = c • Tm fun t => p t * Φ t := by
      rw [← map_smul]; congr 1; funext t; simp [mul_assoc]
    have e2 : (Tm fun t => (starRingEnd ℂ) ((c • p) (actO S T 1 g t)) * Φ t) =
        (starRingEnd ℂ) c • Tm fun t => (starRingEnd ℂ) (p (actO S T 1 g t)) * Φ t := by
      rw [← map_smul]; congr 1; funext t; simp [mul_assoc]
    rw [e1, e2, map_smul]
    refine ⟨GlobalTheory.WeilVacMove.isTheta_smul _ a₁, GlobalTheory.WeilVacMove.isTheta_smul _ b₁, ?_⟩
    rw [((laws hF a₁).2.2.1 c).2, ((laws (hw.om_pres _ _ b₁) hf).2.2.1 _).1, c₁]
