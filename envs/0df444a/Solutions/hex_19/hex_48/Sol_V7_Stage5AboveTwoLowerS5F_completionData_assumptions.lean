-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.completionData_assumptions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:29.286448+00:00
-- url     : https://prove2.me/submissions/77f17fbb-dbaa-459b-82fd-a6134b4589f6

import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Theorems.hex_82.hex_8f.Thm_V7_Stage5AboveTwoLowerS5F_stepG_resisting
import Theorems.hex_9f.hex_cb.Thm_V7_Stage5AboveTwoLowerS5F_sigma_step_spec
import Theorems.hex_ac.hex_4d.Thm_V7_Stage5AboveTwoLowerS5F_xi_step_spec
import Theorems.hex_86.hex_4f.Thm_V7_Stage5AboveTwoLowerS5F_query_chronology


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (P : PrefixParameters p d T) (Delta : ℝ)
    (hp : 2 < p) (hd : 2 ≤ d)
    (hkernel : SmoothingKernelAssumptions P.kernel)
    (hDelta : Delta = (T : ℝ) ^ (-1 / p))
    (hdelta : P.delta = Delta / (2 * T))
    (hchi : P.chi = P.delta / 2)
    (hbeta : P.beta = P.chi / P.kernel.Mpd) :
    LowerCompletionAssumptions (completionData P Delta) := by
  refine ⟨hp, hd, P.T_pos, P.T_le_d, rfl, hkernel,
    hDelta, hdelta, hchi, hbeta, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact query_chronology P t
  · intro t ht
    obtain ⟨hsigma, hval, hmax⟩ := sigma_step_spec P ht
    obtain ⟨hxi, hsign⟩ := xi_step_spec P t
    refine ⟨hsigma, hval, hmax, hxi, hsign, ?_, ?_, ?_, ?_⟩
    · exact stepG_resisting P t
    · intro x
      rfl
    · intro x
      rfl
    · intro x
      rfl
  · intro x
    rfl
  · intro x
    rfl
end V7.Stage5AboveTwoLowerS5F
