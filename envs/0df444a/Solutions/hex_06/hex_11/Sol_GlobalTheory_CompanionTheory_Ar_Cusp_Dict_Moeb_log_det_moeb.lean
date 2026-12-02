-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb.log_det_moeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T17:40:11.704626+00:00
-- url     : https://prove2.me/submissions/2f8555e6-2d37-4412-a0dc-38b14560e9d6

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_20.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChange
import Theorems.hex_7b.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_det_transpose_eq
import Theorems.hex_5e.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_den_det_ne
import Theorems.hex_29.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_moeb_det
import Theorems.hex_c0.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_ball_transpose
import Theorems.hex_da.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_ballMat_moebBall
import Theorems.hex_52.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_mapsTo_moebBall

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
    (hu : ∀ τ, IsSgU (u τ)) {t : Fin n → ℂ} (ht : t ∈ ballDom q) (τ : Ψ) :
    Real.log (1 - (ballMat q (moebBall q u t) τ)ᴴ * ballMat q (moebBall q u t) τ).det.re =
      Real.log (1 - (ballMat q t τ)ᴴ * ballMat q t τ).det.re -
        2 * Real.log ‖(den (u τ) (ballMat q t τ)ᵀ).det‖ := by
  have hW := ball_transpose ht τ
  have hd := den_det_ne (hu τ) hW
  have hD := moeb_det (hu τ) hW
  have hpos : 0 < (1 - (ballMat q (moebBall q u t) τ)ᴴ * ballMat q (moebBall q u t) τ).det.re :=
    (Complex.lt_def.1 (mapsTo_moebBall q u hu ht τ).det_pos).1
  have e' := det_transpose_eq (ballMat q (moebBall q u t) τ)
  rw [ballMat_moebBall, Matrix.transpose_transpose, ← ballMat_moebBall] at e'
  rw [← e', ← det_transpose_eq] at hD
  rw [hD, Complex.re_ofReal_mul, Real.log_mul (by positivity) hpos.ne', Real.log_pow]
  push_cast; ring
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
