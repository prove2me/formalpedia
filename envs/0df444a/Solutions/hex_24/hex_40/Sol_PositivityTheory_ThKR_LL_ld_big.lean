-- Prove2me | solution 1 for PositivityTheory.ThKR.LL.ld_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T12:54:04.421+00:00
-- url     : https://prove2.me/submissions/c2905170-957e-4a95-96ff-9bb34d23dadf

import Definitions.hex_d5.hex_94.Def_Development_WeilBound_ThetaLifts_Reductions_IsoOfIntegral
import Definitions.hex_a2.hex_32.Def_Development_WeilBound_ThetaLifts_Reductions_NormExpSubLe
import Theorems.hex_24.hex_a6.Thm_PositivityTheory_ThKR_LL_ld_ph
import Theorems.hex_61.hex_3c.Thm_PositivityTheory_ThKR_LL_ld_dil
import Theorems.hex_ac.hex_92.Thm_PositivityTheory_ThKR_LL_Intw_mul
import Theorems.hex_82.hex_28.Thm_PositivityTheory_ThKR_LL_Intw_smul
import Theorems.hex_21.hex_39.Thm_PositivityTheory_ThKR_LL_Iso_mul
import Theorems.hex_ca.hex_6a.Thm_PositivityTheory_ThKR_LL_LD_const
import Theorems.hex_68.hex_c3.Thm_PositivityTheory_ThKR_LL_LD_mul
import Theorems.hex_2b.hex_71.Thm_PositivityTheory_ThKR_LL_LD_smul
import Theorems.hex_26.hex_6e.Thm_PositivityTheory_ThKR_LL_dil_one
import Theorems.hex_ab.hex_25.Thm_PositivityTheory_ThKR_LL_fou_mul_fouInv
import Theorems.hex_23.hex_e6.Thm_PositivityTheory_ThKR_LL_iso_dil
import Theorems.hex_ca.hex_cc.Thm_PositivityTheory_ThKR_LL_iso_fou
import Theorems.hex_25.hex_c2.Thm_PositivityTheory_ThKR_LL_iso_ph
import Theorems.hex_41.hex_f3.Thm_PositivityTheory_ThKR_LL_ph_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil PositivityTheory.ThKF.E Filter Topology
open scoped Real RealInnerProductSpace FourierTransform
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.LL
variable {l : Type} [Fintype l]
namespace PositivityTheory.ThKR.LL
theorem _root_.solution {Ai B C : ℝ → Eu l →L[ℝ] Eu l} {Ai' B' C' : Eu l →L[ℝ] Eu l} {c : ℝ → ℝ} {c' t₀ : ℝ}
    (hA : HasDerivAt Ai Ai' t₀) (hB : HasDerivAt B B' t₀) (hC : HasDerivAt C C' t₀) (hc : HasDerivAt c c' t₀)
    (h : ∀ᶠ t in 𝓝 t₀, IsUnit (Ai t) ∧ c t ^ 2 = |(Ai t).det|) :
    ∃ Q, LD (fun t => big (Ai t) (B t) (C t) (c t)) Q t₀ ∧ (Ai t₀ = 1 → B t₀ = 0 → C t₀ = 0 → c t₀ = 1 → ∀ f,
      Q f = mq C' f + vf Ai' f + fou l (mq (-B') (fouInv l f)) + (c' : ℂ) • f) := by
  have h1 := (ld_ph (hA.mul hB).neg).mul (LD.const (fouInv l) t₀) (.of_forall fun t => iso_ph _)
  have h2 := (LD.const (fou l) t₀).mul h1 (.of_forall fun t => iso_fou)
  have h3 := ((ld_dil hA h.self_of_nhds.1).smul hc.ofReal_comp).mul h2 (h.mono fun t ht => iso_dil ht.1 ht.2)
  have h4 := (ld_ph (hC.mul hA)).mul h3 (.of_forall fun t => iso_ph _)
  refine ⟨_, h4, fun e1 e2 e3 e4 f => ?_⟩
  have e5 : fou l (fouInv l f) = f := by
    rw [← ContinuousLinearMap.mul_apply, fou_mul_fouInv, ContinuousLinearMap.one_apply]
  simp [e1, e2, e3, e4, ph_zero, dil_one, e5]
  abel
end PositivityTheory.ThKR.LL
