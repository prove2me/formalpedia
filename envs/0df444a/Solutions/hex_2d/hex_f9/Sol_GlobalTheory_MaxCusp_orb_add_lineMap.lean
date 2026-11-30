-- Prove2me | solution 1 for GlobalTheory.MaxCusp.orb_add_lineMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:24:07.906059+00:00
-- url     : https://prove2.me/submissions/3ff9bd11-9c29-4891-9aab-2ed338175910

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_f5.hex_57.Thm_GlobalTheory_MaxCusp_orb_add
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_MaxCusp_flow_eq_Zb
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeCountable_flow_eq_Zb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution {u : Fin d → Fin r → E} (hu : ∀ i k, herm X.Gm (u i) (u k) = 0)
    (G : Frame X.Ψ r → ℂ) (x : Frame X.Ψ r) (a : Fin d → E) (b : hermSub X.Ψ d) (s : X.Ψ → ℝ) :
    orb X u G x (b + lineMap X (embC X a) s) =
      G (X.flow (∑ i, a i • u i) (fun τ => (s τ : ℂ)) (Zb X u b.1 x)) := by
  rw [orb_add X hu, flow_eq_Zb]; rfl
end GlobalTheory.MaxCusp
