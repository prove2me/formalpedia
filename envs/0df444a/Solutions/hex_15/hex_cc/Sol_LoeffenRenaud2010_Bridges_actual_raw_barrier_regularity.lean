-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_raw_barrier_regularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:22:55.408476+00:00
-- url     : https://prove2.me/submissions/1756d0bb-eeea-4f94-b304-583824e12014

import Theorems.hex_2b.hex_62.Thm_LoeffenRenaud2010_Bridges_positive_c1_compact_lipschitz
import Theorems.hex_e7.hex_62.Thm_LoeffenRenaud2010_Bridges_causal_primitive_c1_data
import Theorems.hex_8a.hex_44.Thm_LoeffenRenaud2010_Bridges_barrier_base_expansion_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K : ℝ)
    (hM : Monotone W) (h0 : ∀ t, 0 ≤ W t) (hN : ∀ t < 0, W t=0)
    (hC : ContinuousOn W (Ici 0)) (hC1 : ContDiffOn ℝ 1 W (Ioi 0))
    (hL : LoeffenRenaud2010.LocallyLipschitzDerivative W) :
    let B := LoeffenRenaud2010.base W q m S K
    ContinuousOn B (Ici 0) ∧ ContDiffOn ℝ 2 B (Ioi 0) ∧
      ∀ c : ℝ, LoeffenRenaud2010.LocallyLipschitzDerivative (fun t => B t+c*W t) := by
  let I := LoeffenRenaud2010.integratedScale W
  let J := LoeffenRenaud2010.integratedScale I
  let A := LoeffenRenaud2010.A W q m S K
  let B := LoeffenRenaud2010.base W q m S K
  obtain ⟨hmI,hI0,hIN,hI,hIC,_⟩ :=
    LoeffenRenaud2010.Bridges.causal_primitive_c1_data W hM h0 hN hC1
  obtain ⟨_,_,_,hJ,_,_⟩ :=
    LoeffenRenaud2010.Bridges.causal_primitive_c1_data I hmI hI0 hIN (hIC.of_le (by norm_num))
  obtain ⟨hBf,hBd⟩ := LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative W q m S K hC
  have hBC : ContinuousOn B (Ici 0) := by
    let V := fun t => S+K*(t-m*I t+q*J t)+S*q*I t
    have H : Continuous V := by dsimp [V]; fun_prop
    exact H.continuousOn.congr (fun t ht => hBf t ht)
  have hA : ContDiffOn ℝ 1 A (Ioi 0) := by
    change ContDiffOn ℝ 1 (fun t => K*(1-m*W t+q*I t)+S*q*W t) (Ioi 0)
    have hI1 : ContDiffOn ℝ 1 I (Ioi 0) := hIC.of_le (by norm_num)
    fun_prop
  have hB2 : ContDiffOn ℝ 2 B (Ioi 0) := by
    change ContDiffOn ℝ (1+1) B (Ioi 0)
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (hBd t ht).differentiableAt.differentiableWithinAt,by norm_num,?_⟩
    exact hA.congr (fun t ht => (hBd t ht).deriv)
  refine ⟨hBC,hB2,fun c a b ha hab => ?_⟩
  obtain ⟨L,hL0,hLA⟩ := LoeffenRenaud2010.Bridges.positive_c1_compact_lipschitz A hA a b ha
  obtain ⟨M,hM0,hLW⟩ := hL a b ha hab
  have hd (t : ℝ) (ht : 0 < t) : deriv (fun z => B z+c*W z) t=A t+c*deriv W t := by
    have H := ((hC1.differentiableOn (by norm_num)) t ht).differentiableAt (Ioi_mem_nhds ht)
    exact ((hBd t ht).add (H.hasDerivAt.const_mul c)).deriv
  refine ⟨L + |c| * M,add_nonneg hL0 (mul_nonneg (abs_nonneg _) hM0),fun u hu v hv => ?_⟩
  rw [hd u (ha.trans_le hu.1),hd v (ha.trans_le hv.1),show A u+c*deriv W u-(A v+c*deriv W v) =
    (A u-A v)+c*(deriv W u-deriv W v) by ring]
  have h := abs_add_le (A u-A v) (c*(deriv W u-deriv W v))
  rw [abs_mul] at h
  have hh := add_le_add (hLA u hu v hv) (mul_le_mul_of_nonneg_left (hLW u hu v hv) (abs_nonneg c))
  exact h.trans (hh.trans_eq (by ring))
