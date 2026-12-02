-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb.differentiableOn_moebBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T17:37:54.537895+00:00
-- url     : https://prove2.me/submissions/7593dc7d-5b71-4ed2-a6b0-6b7061fb5fe7

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_20.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChange
import Theorems.hex_5e.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_den_det_ne
import Theorems.hex_b0.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_analyticAt_moebW_entry
import Theorems.hex_c0.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_ball_transpose
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
theorem _root_.solution (q : Ψ × Fin j × Fin j' ≃ Fin n) (u : Ψ → Matrix (Sg j j') (Sg j j') ℂ)
    (hu : ∀ τ, IsSgU (u τ)) : DifferentiableOn ℂ (moebBall q u) (ballDom q) := by
  refine differentiableOn_pi.2 fun k t ht => ?_
  exact (analyticAt_moebW_entry q (u (q.symm k).1) (q.symm k).1 t
    (den_det_ne (hu _) (ball_transpose ht _)) _ _).differentiableAt.differentiableWithinAt
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
