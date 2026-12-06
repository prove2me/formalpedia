-- Prove2me | Definitions.hex_35.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_BigProjP
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_BigProjP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:11:34.654483+00:00
-- url     : https://prove2.me/theorems/359bc1dc-5611-5ecf-bd91-5efe4a6df193
-- title:
--   Big Proj P
-- statement:
--   Definitions and structural lemmas for Big Proj P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/SchurEigenProjections/BigProjP.lean

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
import Definitions.hex_ac.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_IsGenLevel
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S PI.DSInfCharCap GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace ComplexConjugate
namespace PositivityTheory.RgHe.A
def SchurEigenProjectionExists : Prop := GlobalTheory.CompanionTheory.PairingAnalysis.ForPairs fun {n} ε lam ε' mu _ e H H' _ _ _ _ _ _ π σ ν =>
  GlobalTheory.CompanionTheory.PairingAnalysis.HeWord ε lam ε' mu → ∀ κ : ℝ, PositivityTheory.RgHe.SchurK ε' σ ν κ → ∀ w ∈ lowKSub ε' mu σ, ‖w‖ = 1 →
    Integrable (fun h : UJ ε' => ⟪w, σ (GlobalTheory.CompanionTheory.PairingAnalysis.um h) w⟫_ℂ) ν ∧
    ∃ (i : H' →L[ℂ] H) (η : H), (∀ x, ‖i x‖ = ‖x‖) ∧
      (∀ h : UJ ε', ∀ x, i (σ (GlobalTheory.CompanionTheory.PairingAnalysis.um h) x) = π (GlobalTheory.CompanionTheory.PairingAnalysis.emb e (GlobalTheory.CompanionTheory.PairingAnalysis.um h)) (i x)) ∧
      η ∈ PI.PhMeasCore.smoothVecs (Jm ε) π ∧ ⟪η, i w⟫_ℂ ≠ 0 ∧
      ∀ a : H, ∫ h : UJ ε', conj ⟪w, σ (GlobalTheory.CompanionTheory.PairingAnalysis.um h) w⟫_ℂ * ⟪η, π (GlobalTheory.CompanionTheory.PairingAnalysis.emb e (GlobalTheory.CompanionTheory.PairingAnalysis.um h)) a⟫_ℂ ∂ν =
        κ * (⟪η, i w⟫_ℂ * ⟪i w, a⟫_ℂ)
def MomentP : Prop := GlobalTheory.CompanionTheory.PairingAnalysis.ForPairs fun {n} ε lam ε' _ B e H H' _ _ _ _ _ _ π σ ν =>
  ∀ (P : H →L[ℂ] H') (w : H') (κ : ℝ), GlobalTheory.CompanionTheory.PairingAnalysis.Intertw ε' e π σ P → ‖w‖ = 1 →
    ‖ContinuousLinearMap.adjoint P w‖ = 1 → 0 < κ →
    Integrable (fun h : UJ ε' => ⟪w, σ (GlobalTheory.CompanionTheory.PairingAnalysis.um h) w⟫_ℂ) ν →
    (∀ x : UJ ε', ∫ h : UJ ε', conj ⟪w, σ (GlobalTheory.CompanionTheory.PairingAnalysis.um h) w⟫_ℂ * conj ⟪w, σ (GlobalTheory.CompanionTheory.PairingAnalysis.um (h⁻¹ * x)) w⟫_ℂ ∂ν =
      κ * conj ⟪w, σ (GlobalTheory.CompanionTheory.PairingAnalysis.um x) w⟫_ℂ) →
    (∃ η ∈ PI.PhMeasCore.smoothVecs (Jm ε) π, ⟪η, ContinuousLinearMap.adjoint P w⟫_ℂ ≠ 0 ∧
      ∀ a : H, ∫ h : UJ ε', conj ⟪w, σ (GlobalTheory.CompanionTheory.PairingAnalysis.um h) w⟫_ℂ * ⟪η, π (GlobalTheory.CompanionTheory.PairingAnalysis.emb e (GlobalTheory.CompanionTheory.PairingAnalysis.um h)) a⟫_ℂ ∂ν =
        κ * (⟪η, ContinuousLinearMap.adjoint P w⟫_ℂ * ⟪ContinuousLinearMap.adjoint P w, a⟫_ℂ)) →
    ∀ v ∈ lowKSub ε lam π, ‖v‖ = 1 →
      ∫⁻ g : UJ ε, ENNReal.ofReal (GlobalTheory.CompanionTheory.PairingAnalysis.colSq (GlobalTheory.CompanionTheory.PairingAnalysis.um g⁻¹) (GlobalTheory.CompanionTheory.PairingAnalysis.zi e) *
          ‖⟪ContinuousLinearMap.adjoint P w, π (GlobalTheory.CompanionTheory.PairingAnalysis.um g) v⟫_ℂ‖ ^ 2) ∂(muG ε) ≤
        ENNReal.ofReal ((8 * ((n : ℝ) + 1) * B) ^ (8 * (n + 1))) *
          ∫⁻ g : UJ ε, ENNReal.ofReal (‖⟪ContinuousLinearMap.adjoint P w, π (GlobalTheory.CompanionTheory.PairingAnalysis.um g) v⟫_ℂ‖ ^ 2) ∂(muG ε)
def BigProjP : Prop := GlobalTheory.CompanionTheory.PairingAnalysis.ForPairs fun {n} ε lam ε' mu B e H H' _ _ _ _ _ _ π σ ν =>
  ∀ κ : ℝ, PositivityTheory.RgHe.SchurK ε' σ ν κ → ∀ w ∈ lowKSub ε' mu σ, ‖w‖ = 1 →
    Integrable (fun h : UJ ε' => ⟪w, σ (GlobalTheory.CompanionTheory.PairingAnalysis.um h) w⟫_ℂ) ν → ∀ (i : H' →L[ℂ] H) (η : H), (∀ x, ‖i x‖ = ‖x‖) →
    (∀ h : UJ ε', ∀ x, i (σ (GlobalTheory.CompanionTheory.PairingAnalysis.um h) x) = π (GlobalTheory.CompanionTheory.PairingAnalysis.emb e (GlobalTheory.CompanionTheory.PairingAnalysis.um h)) (i x)) →
    η ∈ PI.PhMeasCore.smoothVecs (Jm ε) π → ⟪η, i w⟫_ℂ ≠ 0 →
    (∀ a : H, ∫ h : UJ ε', conj ⟪w, σ (GlobalTheory.CompanionTheory.PairingAnalysis.um h) w⟫_ℂ * ⟪η, π (GlobalTheory.CompanionTheory.PairingAnalysis.emb e (GlobalTheory.CompanionTheory.PairingAnalysis.um h)) a⟫_ℂ ∂ν =
      κ * (⟪η, i w⟫_ℂ * ⟪i w, a⟫_ℂ)) →
    ∀ v ∈ lowKSub ε lam π, ‖v‖ = 1 → ∃ g₀ : UJ ε, hs (GlobalTheory.CompanionTheory.PairingAnalysis.um g₀) ≤ (8 * ((n : ℝ) + 1) * B) ^ (20 * (n + 1)) ∧
      Real.exp (-(100 * ((n : ℝ) + 1) ^ 3 * Real.log (8 * (n + 1) * B))) ≤
        ‖ContinuousLinearMap.adjoint i (π (GlobalTheory.CompanionTheory.PairingAnalysis.um g₀) v)‖
end PositivityTheory.RgHe.A


