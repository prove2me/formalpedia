-- Prove2me | solution 1 for Formalism.L2.S.Pv.ConvG.double_integral_finite_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:33:34.565775+00:00
-- url     : https://prove2.me/submissions/a214048a-3d19-4aa6-b6a0-97d4ad3cd1a9

import Mathlib
import Definitions.hex_d3.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGOne
import Definitions.hex_f5.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGG
import Theorems.hex_ff.hex_18.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_tens
import Theorems.hex_f0.hex_39.Thm_Formalism_L2_S_Pv_ConvG_lint_GG_prod
import Theorems.hex_bc.hex_04.Thm_Formalism_L2_S_Pv_ConvG_norm_Wu_S
import Theorems.hex_df.hex_2b.Thm_Formalism_L2_S_Pv_ConvG_quad_eq_GG
import Theorems.hex_be.hex_22.Thm_Formalism_L2_S_Pv_HaarSubS_stepSubG_holds
import Theorems.hex_22.hex_7c.Thm_Formalism_L2_S_Pv_SchurTens_stepSchurG_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ConvG
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.ConvG
theorem _root_.solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (sc : ℝ) (hsc : 0 < sc)
    (hL : ∀ (v : InfinitePlace X.B.I.F) (cv : Fin (D.R.rS + 1) → ℂ),
      cv ∈ Formalism.L2.SG.RealObj.EnergyCut.GoodV (D := D) u u' → ∀ g : Formalism.REAL.UJ (X.B.I.ε v),
        Zhat (X.B.I.ε v) (frm X u sc v) (frm X u' sc v) (uMat g) = Matrix.diagonal cv →
        ∫⁻ x, ∫⁻ y, ‖⟪X.B.σ v (uMat x) (X.B.w v), X.B.σ v (uMat g) (X.B.σ v (uMat y) (X.B.w v))⟫_ℂ‖ₑ *
          ‖X.Wloc u v x‖ₑ * ‖X.Wloc u' v y‖ₑ ∂(Formalism.REAL.muG (X.B.I.ε v)) ∂(Formalism.REAL.muG (X.B.I.ε v)) < ⊤)
    (c : Cinf X) (hc : c ∈ Good X u u') (γ : X.B.I.Ginf) (hγ : HasDiag X u u' sc c γ) :
    ∫⁻ z, ∫⁻ z', ∫⁻ s, ∫⁻ s', ‖⟪X.B.σs z (X.B.tens X.B.w),
        X.B.σs (s * γ * s'⁻¹) (X.B.σs z' (X.B.tens X.B.w))⟫_ℂ‖ₑ * ‖X.Wu u z‖ₑ * ‖X.Wu u' z'‖ₑ
      ∂(muS X u') ∂(muS X u) ∂(X.nuQ u') ∂(X.nuQ u) < ⊤ := by
  obtain ⟨hH, -, -, -, hsf⟩ := Formalism.L2.S.Pv.HaarSubS.stepSubG_holds D X u
  obtain ⟨hH', -, -, -, hsf'⟩ := Formalism.L2.S.Pv.HaarSubS.stepSubG_holds D X u'
  obtain ⟨-, -, -, hiS, hsig, -, h0, -, -, -, hinv⟩ := hH
  obtain ⟨-, -, -, hiS', hsig', -, h0', -, -, -, hinv'⟩ := hH'
  have := hsig
  have := hsig'
  have := hsf
  have := hsf'
  have hrep := (Formalism.L2.S.Pv.SchurTens.stepSchurG_holds D X).1
  rw [quad_eq_GG (μ := Formalism.L2.SG.ProjRows.muInf X.B.I) (μS := muS X u) (μS' := muS X u') hrep
    (X.B.tens X.B.w) (X.Wu_spec u).2.2.1 (X.Wu_spec u').2.2.1 (X.nuQ_weil u) (X.nuQ_weil u') hinv hinv' h0 h0'
    hiS hiS' (norm_Wu_S X u) (norm_Wu_S X u') γ, lint_GG_prod]
  refine ENNReal.prod_lt_top fun v _ => ?_
  unfold phiV
  exact hL v (c v) (hc v) (γ v) (hγ v)
end Formalism.L2.S.Pv.ConvG
