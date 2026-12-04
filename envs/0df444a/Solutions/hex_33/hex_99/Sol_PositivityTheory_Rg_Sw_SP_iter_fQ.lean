-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.iter_fQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:59:57.227326+00:00
-- url     : https://prove2.me/submissions/09111293-685c-46d7-8190-8c3d283e303e

import Mathlib
import Definitions.hex_4d.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_BridgeC
import Definitions.hex_e9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_Bridge
import Theorems.hex_7c.hex_9f.Thm_PositivityTheory_Rg_Sw_SP_anN_fQ
import Theorems.hex_b7.hex_cd.Thm_PositivityTheory_Rg_Sw_SP_fderiv_fQ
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
theorem _root_.solution (s : ℂ) (hs : s = 1 ∨ s = -1) (z : ℂ) (m : ℕ) :
    ∀ (k : ℕ) (dirs : Fin k → Fin n × Fin n) (Q : Fm n) (x : MC n), x ∈ OmS s →
      iteratedFDeriv ℂ k (fQ s z m Q) x (fun i => eU (dirs i).1 (dirs i).2) = fQ s z m (opsSeq s m k dirs Q) x
  | 0, dirs, Q, x, hx => by simp [opsSeq]
  | k + 1, dirs, Q, x, hx => by
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ k (fQ s z m Q)) x :=
      ((anN_fQ s z m Q).iteratedFDeriv k x hx).differentiableAt
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have heq : (fun y => iteratedFDeriv ℂ k (fQ s z m Q) y (Fin.tail fun i => eU (dirs i).1 (dirs i).2)) =ᶠ[𝓝 x]
        fQ s z m (opsSeq s m k (Fin.tail dirs) Q) := by
      filter_upwards [(isOpen_OmS s).mem_nhds hx] with y hy
      exact solution s hs z m k (Fin.tail dirs) Q y hy
    rw [heq.fderiv_eq]
    exact fderiv_fQ s hs z m _ x hx (dirs 0).1 (dirs 0).2
end PositivityTheory.Rg.Sw.SP
