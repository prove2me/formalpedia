-- Prove2me | solution 1 for GlobalTheory.FrameB.thU_polDel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:09:44.290724+00:00
-- url     : https://prove2.me/submissions/1530699c-83af-45be-9147-c92ba8e9d5c9

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_89.hex_33.Thm_GlobalTheory_FrameB_thU_subD
import Theorems.hex_eb.hex_2a.Thm_GlobalTheory_FrameB_thU_numD
import Theorems.hex_0f.hex_d3.Thm_GlobalTheory_FrameB_thU_denD
import Theorems.hex_b3.hex_b0.Thm_GlobalTheory_FrameB_kD_ne
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_FrameB_thU_injective
import Theorems.hex_8c.hex_52.Thm_Formalism_L2_G_Pend_denD_ne_zero
import Theorems.hex_8b.hex_ae.Thm_Formalism_L2_G_Pend_polDel_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
  {U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc}
  {κ : ∀ v : X.Pl, Fin (X.G.P.n' v) → Kc}
namespace GlobalTheory.FrameB
theorem _root_.solution (h : FrRel X Kc j U W κ) (hW : ∀ v s, (W v s).det ≠ 0) (hk : ∀ v s, κ v s ≠ 0)
    (hU : ∀ v s, IsUnit (U v s).det) (G : (X.Pj j).Xsp) (hG : GoodG X Kc j G) (hO : OddDeg X j G) :
    thU X Kc j U (polDel X Kc j G) =
      cD X Kc j (sS X Kc j κ * kN X Kc j W κ * (kD X Kc j W κ)⁻¹) * mapT X Kc j W (polDel X Kc j G) := by
  obtain ⟨R, hR⟩ := hG
  rw [polDel_eq X Kc j G R hR]
  have h1 := congrArg (thU X Kc j U) hR
  have h2 := congrArg (mapT X Kc j W) hR
  rw [map_mul, map_mul, thU_subD h G hO, thU_numD h hW, thU_denD h hW] at h1
  rw [map_mul, map_mul] at h2
  have hD : thU X Kc j U (denD X Kc j) ≠ 0 := by
    intro h0
    exact denD_ne_zero X Kc j (thU_injective hU (by rw [h0, map_zero]))
  rw [thU_denD h hW] at hD
  refine mul_left_cancel₀ hD ?_
  have hk' := kD_ne (X := X) (j := j) hW hk
  calc cD X Kc j (kD X Kc j W κ) * mapT X Kc j W (denD X Kc j) * thU X Kc j U R
      = cD X Kc j (sS X Kc j κ) * mapT X Kc j W (subD X Kc j G) * (cD X Kc j (kN X Kc j W κ) * mapT X Kc j W (numD X Kc j)) := h1.symm
    _ = cD X Kc j (sS X Kc j κ * kN X Kc j W κ) * (mapT X Kc j W (subD X Kc j G) * mapT X Kc j W (numD X Kc j)) := by
        rw [map_mul]; ring
    _ = cD X Kc j (sS X Kc j κ * kN X Kc j W κ) * (mapT X Kc j W (denD X Kc j) * mapT X Kc j W R) := by rw [h2]
    _ = _ := by
        have hinv : cD X Kc j (kD X Kc j W κ) * cD X Kc j (kD X Kc j W κ)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hk', map_one]
        rw [map_mul (cD X Kc j) (sS X Kc j κ * kN X Kc j W κ) (kD X Kc j W κ)⁻¹]
        linear_combination (-(cD X Kc j (sS X Kc j κ * kN X Kc j W κ) * mapT X Kc j W (denD X Kc j) * mapT X Kc j W R)) * hinv
end GlobalTheory.FrameB
