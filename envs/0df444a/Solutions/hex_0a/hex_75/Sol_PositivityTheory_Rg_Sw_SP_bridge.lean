-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:07.88338+00:00
-- url     : https://prove2.me/submissions/3419e800-112d-463e-94a2-9f6393ddca5f

import Mathlib
import Definitions.hex_4d.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeC
import Definitions.hex_e9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_Bridge
import Theorems.hex_f0.hex_cf.Thm_PositivityTheory_Rg_Sw_SP_cay_fQ
import Theorems.hex_87.hex_6d.Thm_PositivityTheory_Rg_Sw_SP_fQ_one
import Theorems.hex_a6.hex_11.Thm_PositivityTheory_Rg_Sw_WR_Z_isOpen_OmS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.Z
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.SP
theorem _root_.solution : Bridge := by
  intro n s hs m N z B hB
  have key : ∀ N : ℕ, ∀ B : MC n, B ∈ OmS s → (cay^[N] (clsC s z m 0 1)) B = fQ s z m ((cayF s m)^[N] 1) B := by
    intro N
    induction N with
    | zero =>
      intro B _
      simp [fQ_one]
    | succ N ih =>
      intro B hB
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (cay^[N] (clsC s z m 0 1)) =ᶠ[𝓝 B] fQ s z m ((cayF s m)^[N] 1) := by
        filter_upwards [(isOpen_OmS s).mem_nhds hB] with y hy
        exact ih y hy
      have e : cay (cay^[N] (clsC s z m 0 1)) B = cay (fQ s z m ((cayF s m)^[N] 1)) B := by
        simp only [cay]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [(heq.iteratedFDeriv ℂ n).eq_of_nhds]
      rw [e, cay_fQ s hs z m _ B hB]
  rw [key N B hB]
  rfl
end PositivityTheory.Rg.Sw.SP
