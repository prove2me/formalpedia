-- Prove2me | solution 1 for GlobalTheory.MaxCusp.continuous_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:13:30.191058+00:00
-- url     : https://prove2.me/submissions/ffb53f60-a146-4b6c-8bf9-0eea47307cf7

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_MaxCusp_Zb_dom
import Theorems.hex_a7.hex_78.Thm_GlobalTheory_MaxCusp_continuous_Zb
import Theorems.hex_d7.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Zb_dom
import Theorems.hex_0f.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCubeVolume_Zb_dom
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
    {G : Frame X.Ψ r → ℂ} (hG : ContinuousOn G X.dom) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    Continuous (orb X u G x) :=
  hG.comp_continuous ((continuous_Zb X u x).comp continuous_subtype_val)
    fun b => Zb_dom X u hu _ b.2 hx
end GlobalTheory.MaxCusp
