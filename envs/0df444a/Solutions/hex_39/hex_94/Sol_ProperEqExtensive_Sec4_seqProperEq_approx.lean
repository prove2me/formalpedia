-- Prove2me | solution 1 for ProperEqExtensive.Sec4.seqProperEq_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:54:54.034578+00:00
-- url     : https://prove2.me/submissions/12082fe9-1a38-4c5a-8868-d6e6e7c44db5

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperEq_approx' (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsSeqProperEq x) (δ ε₀ : ℝ)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) :
    ∃ ε y, 0 < ε ∧ ε < ε₀ ∧ Γ.IsEpsSeqProperEq ε y ∧ Γ.profDist y x < δ := by
  obtain ⟨xt, εt, hpos, hε, hlim, hxt⟩ := hx
  have hc : Continuous fun y : Γ.Profile => Γ.profDist y x := by
    unfold EFG.profDist
    fun_prop
  have hd : Tendsto (fun t => Γ.profDist (xt t) x) atTop (𝓝 (Γ.profDist x x)) :=
    (hc.tendsto x).comp hlim
  have h0 : Γ.profDist x x = 0 := by simp [EFG.profDist]
  rw [h0] at hd
  have e1 : ∀ᶠ t in atTop, Γ.profDist (xt t) x < δ := hd.eventually (gt_mem_nhds hδ)
  have e2 : ∀ᶠ t in atTop, εt t < ε₀ := hε.eventually (gt_mem_nhds hε₀)
  obtain ⟨t, h1, h2⟩ := (e1.and e2).exists
  exact ⟨εt t, xt t, hpos t, h2, hxt t, h1⟩

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsSeqProperEq x) (δ ε₀ : ℝ)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) :
    ∃ ε y, 0 < ε ∧ ε < ε₀ ∧ Γ.IsEpsSeqProperEq ε y ∧ Γ.profDist y x < δ :=
  ProperEqExtensive.Sec4.seqProperEq_approx' Γ x hx δ ε₀ hδ hε₀
