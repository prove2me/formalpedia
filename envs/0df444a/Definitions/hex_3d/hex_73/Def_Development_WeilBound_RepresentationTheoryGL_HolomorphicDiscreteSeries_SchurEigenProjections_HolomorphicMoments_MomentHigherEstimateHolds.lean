-- Prove2me | Definitions.hex_3d.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_HolomorphicMoments_MomentHigherEstimateHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_HolomorphicMoments_MomentHigherEstimateHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T22:50:08.685893+00:00
-- url     : https://prove2.me/theorems/3d73380e-2975-51a4-8e58-6585f0cede9f
-- title:
--   Moment Higher Estimate Holds
-- statement:
--   Definitions and structural lemmas for Moment Higher Estimate Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/SchurEigenProjections/HolomorphicMoments/MomentHigherEstimateHolds.lean

import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_08.hex_38.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ComatrixWordBound
import Definitions.hex_71.hex_7b.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_UnitaryDecompositionExists
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Definitions.hex_35.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_BigProjP
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_7b.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_Lev0_conj
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace PositivityTheory.UnitaryDecomposition
open Formalism.REAL Formalism.MainNotions.S Formalism.MainNotions.BridgeCSchur CompanionTheory.D.Upq.Sm
def MomentHeA : Prop := ForPairs fun {n} ε lam ε' _ B e H H' _ _ _ _ _ _ π σ ν =>
  ∀ (P : H →L[ℂ] H') (w : H') (κ : ℝ), Intertw ε' e π σ P → ‖w‖ = 1 → ‖ContinuousLinearMap.adjoint P w‖ = 1 → 0 < κ →
    Integrable (fun h : UJ ε' => ⟪w, σ (um h) w⟫_ℂ) ν →
    (∀ x : UJ ε', ∫ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * conj ⟪w, σ (um (h⁻¹ * x)) w⟫_ℂ ∂ν = κ * conj ⟪w, σ (um x) w⟫_ℂ) →
    (∃ η ∈ PI.PhMeasCore.smoothVecs (Jm ε) π, ⟪η, ContinuousLinearMap.adjoint P w⟫_ℂ ≠ 0 ∧
      ∀ a : H, ∫ h : UJ ε', conj ⟪w, σ (um h) w⟫_ℂ * ⟪η, π (emb e (um h)) a⟫_ℂ ∂ν =
        κ * (⟪η, ContinuousLinearMap.adjoint P w⟫_ℂ * ⟪ContinuousLinearMap.adjoint P w, a⟫_ℂ)) →
    ∀ v ∈ lowKSub ε lam π, ‖v‖ = 1 →
      ∫⁻ g : UJ ε, ENNReal.ofReal (colSq (um g⁻¹) (zi e) * ‖⟪ContinuousLinearMap.adjoint P w, π (um g) v⟫_ℂ‖ ^ 2) ∂(muG ε) ≤
        ENNReal.ofReal ((8 * ((n : ℝ) + 1) * B) ^ (8 * (n + 1))) *
          ∫⁻ g : UJ ε, ENNReal.ofReal (‖⟪ContinuousLinearMap.adjoint P w, π (um g) v⟫_ℂ‖ ^ 2) ∂(muG ε)
end PositivityTheory.UnitaryDecomposition
namespace PositivityTheory.RgHe.A.Pf
end PositivityTheory.RgHe.A.Pf


