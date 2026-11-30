-- Prove2me | Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:13.739136+00:00
-- url     : https://prove2.me/theorems/f3ffee52-dff7-53af-aa75-95dae8ec5ed9
-- title:
--   Submatrix Gram
-- statement:
--   Definitions and structural lemmas for Submatrix Gram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SubmatrixGram.lean

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
namespace LevelTowerAlt.MuBd
section Mat
end Mat
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
structure Gr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (l : Filter V) (L E : V → ℝ) (f : V → F) : Prop where
  diff : ∀ᶠ t in l, DifferentiableAt ℝ f t
  bdd : f =O[l] L
  der : fderiv ℝ f =O[l] E
variable {l : Filter V} {L E : V → ℝ}
section Gen
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem Gr.zero : Gr l L E (fun _ => (0 : F)) :=
  ⟨Eventually.of_forall fun _ => differentiableAt_const _, isBigO_zero _ _, by
    rw [fderiv_fun_const]; exact isBigO_zero _ _⟩
theorem Gr.add {f g : V → F} (hf : Gr l L E f) (hg : Gr l L E g) : Gr l L E fun t => f t + g t := by
  refine ⟨(hf.diff.and hg.diff).mono fun t h => h.1.fun_add h.2, hf.bdd.add hg.bdd,
    (hf.der.add hg.der).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hf.diff, hg.diff] with t h1 h2
  rw [fderiv_fun_add h1 h2]
theorem Gr.sum {σ : Type} (s : Finset σ) {f : σ → V → F} (h : ∀ i ∈ s, Gr l L E (f i)) :
    Gr l L E fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gr.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
end Gen
local notation "𝟙" => (fun _ => (1 : ℝ))
theorem Gr.const (c : ℂ) : Gr l 𝟙 E (fun _ => c) :=
  ⟨Eventually.of_forall fun _ => differentiableAt_const _, isBigO_const_const _ one_ne_zero _, by
    rw [fderiv_fun_const]; exact isBigO_zero _ _⟩
theorem Gr.mul {f g : V → ℂ} (hf : Gr l 𝟙 E f) (hg : Gr l 𝟙 E g) : Gr l 𝟙 E fun t => f t * g t := by
  refine ⟨(hf.diff.and hg.diff).mono fun t h => h.1.fun_mul h.2, by simpa using hf.bdd.mul hg.bdd, ?_⟩
  have h1 : (fun t => f t • fderiv ℝ g t) =O[l] E := by simpa using hf.bdd.smul hg.der
  have h2 : (fun t => g t • fderiv ℝ f t) =O[l] E := by simpa using hg.bdd.smul hf.der
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hf.diff, hg.diff] with t h1 h2
  rw [fderiv_fun_mul h1 h2]
theorem Gr.prod {σ : Type} (s : Finset σ) {f : σ → V → ℂ} (h : ∀ i ∈ s, Gr l 𝟙 E (f i)) :
    Gr l 𝟙 E fun t => ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gr.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem Gr.det {n : ℕ} {M : V → Matrix (Fin n) (Fin n) ℂ} (h : ∀ p q, Gr l 𝟙 E fun t => M t p q) :
    Gr l 𝟙 E fun t => (M t).det := by
  simp only [det_apply']
  exact Gr.sum _ fun σ _ => (Gr.const _).mul (Gr.prod _ fun i _ => h _ _)
theorem Gr.log {g R : V → ℝ} (hg : Gr l 𝟙 E g) (hR : ∀ᶠ t in l, Real.exp 1 ≤ R t) {c : ℝ} (hc : 0 < c) {m : ℕ}
    (hlo : ∀ᶠ t in l, c / R t ^ m ≤ g t) :
    Gr l (fun t => Real.log (R t)) (fun t => R t ^ m * E t) fun t => Real.log (g t) := by
  have hpos : ∀ᶠ t in l, 0 < R t ∧ 0 < g t := by
    filter_upwards [hR, hlo] with t h1 h2
    have := (Real.exp_pos 1).trans_le h1
    exact ⟨this, (by positivity : 0 < c / R t ^ m).trans_le h2⟩
  refine ⟨(hg.diff.and hpos).mono fun t h => h.1.log h.2.2.ne', ?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hg.bdd.exists_pos
    refine IsBigO.of_bound (|Real.log c| + m + |Real.log C|) ?_
    filter_upwards [hC.bound, hR, hlo, hpos] with t h1 h2 h3 h4
    have hL : 1 ≤ Real.log (R t) := by
      rw [Real.le_log_iff_exp_le h4.1]; exact h2
    rw [norm_one, mul_one, Real.norm_of_nonneg h4.2.le] at h1
    have u := Real.log_le_log h4.2 h1
    have hRp := h4.1
    have d := Real.log_le_log (by positivity) h3
    rw [Real.log_div hc.ne' (pow_pos h4.1 m).ne', Real.log_pow] at d
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (R t)), Real.norm_eq_abs, abs_le]
    have a1 := le_mul_of_one_le_right (abs_nonneg (Real.log c)) hL
    have a2 := le_mul_of_one_le_right (abs_nonneg (Real.log C)) hL
    have a3 := neg_abs_le (Real.log c)
    have a4 := le_abs_self (Real.log C)
    have a5 := abs_nonneg (Real.log C)
    have a6 := abs_nonneg (Real.log c)
    have a7 : (0 : ℝ) ≤ m * Real.log (R t) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
    constructor <;> nlinarith
  · have h1 : (fun t => (g t)⁻¹) =O[l] fun t => R t ^ m := by
      refine IsBigO.of_bound c⁻¹ ?_
      filter_upwards [hlo, hpos] with t h3 h4
      have hRp := h4.1
      rw [Real.norm_of_nonneg (inv_pos.2 h4.2).le, Real.norm_of_nonneg (pow_pos hRp m).le]
      refine (inv_anti₀ (by positivity) h3).trans_eq ?_
      rw [inv_div, div_eq_inv_mul]
    refine (h1.smul hg.der).congr' ?_ EventuallyEq.rfl
    filter_upwards [hg.diff, hpos] with t h h4
    rw [fderiv.log h h4.2.ne']
end LevelTowerAlt.MuBd


