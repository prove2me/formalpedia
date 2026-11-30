-- Prove2me | solution 1 for CollectiveTreeExploration.Async.theorem_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:57:24.709798+00:00
-- url     : https://prove2.me/submissions/10939bcd-d6d4-432c-ae73-d8407f9fba40

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy
import Theorems.hex_3f.hex_bf.Thm_CollectiveTreeExploration_Async_proposition_3_2
import Theorems.hex_23.hex_40.Thm_CollectiveTreeExploration_Async_proposition_3_3
import Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

namespace T22Aux
open Classical

lemma iter_par_val (T : WTree) (B : PolylogKServer.HST.WTree {v // v ∈ T.V}) (hB : T.Represents B)
    (n : ℕ) (v : {v // v ∈ T.V}) : (B.parent^[n] v).val = T.par^[n] v.val := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hB.2.1]

lemma iter_depth_root (T : WTree) (B : PolylogKServer.HST.WTree {v // v ∈ T.V}) :
    ∀ n (v : {v // v ∈ T.V}), B.depth v = n → B.parent^[n] v = B.root := by
  intro n
  induction n with
  | zero =>
    intro v hv
    by_contra hne
    have := B.depth_parent v hne
    omega
  | succ n ih =>
    intro v hv
    by_cases hr : v = B.root
    · subst hr; rw [B.depth_root] at hv; omega
    · have := B.depth_parent v hr
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

lemma desc_root (T : WTree) (hT : T.IsGameTree) (u : ℕ) (hu : u ∈ T.V) : T.Desc u T.root := by
  obtain ⟨B, hB⟩ := hT.positiveTree
  refine ⟨B.depth ⟨u, hu⟩, ?_⟩
  have h1 := iter_par_val T B hB (B.depth ⟨u, hu⟩) ⟨u, hu⟩
  rw [iter_depth_root T B _ _ rfl] at h1
  simp only at h1
  rw [← h1, hB.1]

lemma Phi_le (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (D : ℝ) (hD : T.DepthLE D)
    (x : ℕ → ℕ) (hx : T.IsIntConfig k x) :
    T.Phi k (T.fracMin k) ≤ (k : ℝ) ^ pexp k * D := by
  obtain ⟨hmin, -⟩ := CollectiveTreeExploration.Async.Aux.fracMin_static k hk T hT
  -- a leaf exists
  have hne : T.leaves.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hx.2.2
    rw [h, Finset.sum_empty] at this
    omega
  obtain ⟨ℓ, hℓ⟩ := hne
  let e : ℕ → ℝ := fun v => if v = ℓ then (k : ℝ) else 0
  have he : T.IsFracConfig k e := by
    refine ⟨fun v hv => ?_, fun v => ?_, ?_⟩
    · simp only [e]; rw [if_neg]; rintro rfl; exact hv hℓ
    · simp only [e]; split_ifs <;> positivity
    · simp only [e]; rw [Finset.sum_ite_eq' T.leaves ℓ]; simp [hℓ]
  have h1 := hmin.2 e he
  refine h1.trans ?_
  have hℓV : ℓ ∈ T.V := (Finset.mem_filter.mp hℓ).1
  have hmass : ∀ u, T.mass e u = if T.Desc ℓ u then (k : ℝ) else 0 := by
    intro u
    unfold WTree.mass
    simp only [e]
    rw [Finset.sum_ite_eq' (T.V.filter (fun v => T.Desc v u)) ℓ]
    simp [Finset.mem_filter, hℓV]
  have hp : 0 < pexp k := by
    unfold pexp eps
    have : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos (by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith)
    positivity
  have hPhi : T.Phi k e = (k : ℝ) ^ pexp k * T.distRoot ℓ := by
    unfold WTree.Phi WTree.distRoot WTree.dist WTree.pathVerts
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (T.V.erase T.root) (fun u => T.Desc ℓ u)]
    have h0 : ∑ u ∈ (T.V.erase T.root).filter (fun u => ¬ T.Desc ℓ u),
        T.len u * T.mass e u ^ pexp k = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [hmass, if_neg hu.2, Real.zero_rpow hp.ne', mul_zero]
    rw [h0, add_zero]
    apply Finset.sum_congr
    · ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3, desc_root T hT u h2, h1⟩
      · rintro ⟨h2, h3, -, h1⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [hmass, if_pos hu.2.1]; ring
  rw [hPhi]
  have := hD ℓ hℓV
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ pexp k := by positivity
  exact mul_le_mul_of_nonneg_left this hk0

lemma kp_le (k : ℕ) (hk : 2 ≤ k) : (k : ℝ) ^ pexp k ≤ 4 / 3 * k := by
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hl2 : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos (by linarith)
  unfold pexp
  rw [Real.rpow_add hkpos, Real.rpow_one]
  have h2k : (k : ℝ) ^ eps k ≤ (2 * k) ^ eps k := by
    apply Real.rpow_le_rpow hkpos.le (by linarith)
    unfold eps; have := Real.log_pos (show (1:ℝ) < 4/3 by norm_num); positivity
  have h43 : (2 * (k : ℝ)) ^ eps k = 4 / 3 := by
    rw [Real.rpow_def_of_pos (by linarith)]
    unfold eps
    rw [mul_div_cancel₀ _ hl2.ne', Real.exp_log (by norm_num)]
  nlinarith

end T22Aux

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    ∃ S : CTMStrategy k, MaintainsCost S
      (fun D => 8192 / Real.log (4 / 3) * (k : ℝ) * Real.log (2 * (k : ℝ)) ^ 2 * D) := by
  refine ⟨powerStrategy k, ?_, ?_⟩
  · exact (proposition_3_2 k hk [] [] rfl).1
  intro D es recs h hD0 hD
  have hD0' : 0 ≤ D := by
    have := hD0 0 (by simp [initState])
    unfold WTree.distRoot WTree.dist at this
    simpa [initState] using this
  have hl43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨?_, by
    have : (0:ℝ) ≤ Real.log (2 * (k : ℝ)) ^ 2 := sq_nonneg _
    positivity⟩
  obtain ⟨hWF, -, -, -, h128⟩ := proposition_3_2 k hk es recs h
  have h33 := proposition_3_3 k hk es recs h
  obtain ⟨-, hGT, hInt, -⟩ := hWF es recs h
  set F := finalState k recs with hF
  have hFD : F.tree.DepthLE D := by
    rw [hF]; unfold finalState
    cases hr : recs.getLast? with
    | none => exact hD0
    | some r => exact hD r (List.mem_of_getLast? hr)
  have hPhi := T22Aux.Phi_le k hk F.tree hGT D hFD F.x hInt
  have hkp := T22Aux.kp_le k hk
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos (by linarith)
  have heps : eps k = Real.log (4 / 3) / Real.log (2 * (k : ℝ)) := rfl
  have hepos : 0 < eps k := by rw [heps]; positivity
  have hPhi0 : 0 ≤ F.tree.Phi k (F.tree.fracMin k) := by
    obtain ⟨hmin, -⟩ := CollectiveTreeExploration.Async.Aux.fracMin_static k hk F.tree hGT
    unfold WTree.Phi
    apply Finset.sum_nonneg
    intro u hu
    have hlen : 0 ≤ F.tree.len u := by
      obtain ⟨B, hB⟩ := hGT.positiveTree
      have hu' := Finset.mem_erase.mp hu
      have := B.W_pos ⟨u, hu'.2⟩ (by intro h; apply hu'.1; rw [← hB.1, ← h])
      rw [hB.2.2 ⟨u, hu'.2⟩ (by exact hu'.1)] at this; exact this.le
    have : 0 ≤ F.tree.mass (F.tree.fracMin k) u := by
      unfold WTree.mass; exact Finset.sum_nonneg (fun v _ => hmin.1.2.1 v)
    positivity
  refine h128.trans ?_
  refine (mul_le_mul_right h33 128).trans ?_
  rw [show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  -- arithmetic
  have key : 32 * Real.log (2 * (k : ℝ)) / eps k = 32 * Real.log (2 * (k : ℝ)) ^ 2 / Real.log (4 / 3) := by
    rw [heps]; field_simp
  rw [key]
  have h1 : F.tree.Phi k (F.tree.fracMin k) ≤ 4 / 3 * k * D := by
    calc F.tree.Phi k (F.tree.fracMin k) ≤ (k : ℝ) ^ pexp k * D := hPhi
      _ ≤ 4 / 3 * k * D := mul_le_mul_of_nonneg_right hkp hD0'
  have hX : 0 ≤ Real.log (2 * (k : ℝ)) ^ 2 / Real.log (4 / 3) * k * D := by positivity
  show 128 * (32 * Real.log (2 * (k : ℝ)) ^ 2 / Real.log (4 / 3) * F.tree.Phi k (F.tree.fracMin k)) ≤
    8192 / Real.log (4 / 3) * (k : ℝ) * Real.log (2 * (k : ℝ)) ^ 2 * D
  have hc : 0 ≤ 32 * Real.log (2 * (k : ℝ)) ^ 2 / Real.log (4 / 3) := by positivity
  calc 128 * (32 * Real.log (2 * (k : ℝ)) ^ 2 / Real.log (4 / 3) * F.tree.Phi k (F.tree.fracMin k))
      ≤ 128 * (32 * Real.log (2 * (k : ℝ)) ^ 2 / Real.log (4 / 3) * (4 / 3 * k * D)) := by gcongr
    _ = 16384 / 3 * (Real.log (2 * (k : ℝ)) ^ 2 / Real.log (4 / 3) * k * D) := by ring
    _ ≤ 8192 * (Real.log (2 * (k : ℝ)) ^ 2 / Real.log (4 / 3) * k * D) := by nlinarith
    _ = 8192 / Real.log (4 / 3) * (k : ℝ) * Real.log (2 * (k : ℝ)) ^ 2 * D := by ring
