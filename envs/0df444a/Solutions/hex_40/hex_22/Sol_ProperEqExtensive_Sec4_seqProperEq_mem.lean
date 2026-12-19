-- Prove2me | solution 1 for ProperEqExtensive.Sec4.seqProperEq_mem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:32:53.77237+00:00
-- url     : https://prove2.me/submissions/ca8ed32b-a6ce-4d25-86f0-9a72b6140e61

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqPoly_isClosed' (T : TFDP) : IsClosed T.seqPoly := by
  have : T.seqPoly = {x | x T.root = 1} ∩ (⋂ j, {x | x (T.parent j) = ∑ σ ∈ T.acts j, x σ}) ∩
      ⋂ σ, {x | 0 ≤ x σ} := by
    ext x; simp [TFDP.seqPoly, and_assoc]
  rw [this]
  refine IsClosed.inter (IsClosed.inter ?_ (isClosed_iInter fun j => ?_)) (isClosed_iInter fun σ => ?_)
  · exact isClosed_eq (continuous_apply _) continuous_const
  · exact isClosed_eq (continuous_apply _) (continuous_finsetSum _ fun σ _ => continuous_apply σ)
  · exact isClosed_le continuous_const (continuous_apply _)

theorem seqProperEq_mem' (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsSeqProperEq x) :
    ∀ i, x i ∈ (Γ.T i).seqPoly := by
  obtain ⟨xt, εt, -, -, hlim, hxt⟩ := hx
  intro i
  have hi : Tendsto (fun t => xt t i) atTop (𝓝 (x i)) := tendsto_pi_nhds.1 hlim i
  exact (seqPoly_isClosed' (Γ.T i)).mem_of_tendsto hi (Eventually.of_forall fun t => (hxt t i).1)

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsSeqProperEq x) :
    ∀ i, x i ∈ (Γ.T i).seqPoly :=
  ProperEqExtensive.Sec4.seqProperEq_mem' Γ x hx
