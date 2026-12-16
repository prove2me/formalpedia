-- Prove2me | solution 1 for GlobalTheory.PolFan.TameZ.cutFun_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:34:28.106126+00:00
-- url     : https://prove2.me/submissions/9be27a40-c920-4a34-944b-e64658744ce6

import Mathlib
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Definitions.hex_27.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransfer
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_PolFan_TameZ_cutFun_of
import Theorems.hex_b2.hex_dc.Thm_GlobalTheory_PolFan_TameZ_cutFun_of_not
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_53.hex_43.Thm_GlobalTheory_PolFan_IsPolFanOn_evalR_nonneg
import Theorems.hex_64.hex_1f.Thm_GlobalTheory_PolFan_IsPosDef_mem_psdCone
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.TameZ
variable {g n m : ℕ}
variable {φ : InvFun ℤ}
namespace GlobalTheory.PolFan.TameZ
theorem _root_.solution (hpol : IsPolFan id g φ) (n : ℕ) (B : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) :
    0 ≤ (cutFun g φ).toFun n B := by
  by_cases h : IsDom g n B
  · rw [cutFun_of h]
    obtain ⟨X₁, _, _, s, B₁, hs, hq, hB, hd, he⟩ := h
    obtain rfl : B = fun a b => B₁ (s a) (s b) := funext fun a => funext fun b => he a b
    have : Module.Finite ℤ X₁ := Module.Finite.of_surjective s hs
    have e : φ.toFun n (fun a b => B₁ (s a) (s b)) = evalR φ B₁ := by
      rw [evalR, φ.eval_eq hs]
    rw [e]
    exact (hpol X₁ hq).evalR_nonneg (hd.mem_psdCone hB)
  · rw [cutFun_of_not h]
end GlobalTheory.PolFan.TameZ
