-- Prove2me | solution 1 for TDHamSim.QueryOptimal.Supplement.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:17:48.638057+00:00
-- url     : https://prove2.me/submissions/18c1cdaa-816c-4fad-bf3a-ee85d593f40d

import Mathlib
import Definitions.hex_f3.hex_7c.Def_TDHamSim_QueryOptimal_Supplement_Reparam

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix.Norms.L2Operator
open TDHamSim.QueryOptimal TDHamSim.QueryOptimal.Supplement
open Set

section clock

variable (h : ℝ → ℝ) (T : ℝ) (hT : 0 < T)

/-- The rate clamped to `[0,T]`; continuous on `ℝ`. -/
private noncomputable def gc : ℝ → ℝ := fun t => gReg h T (projIcc 0 T hT.le t)

/-- The clock built from the clamped rate. -/
private noncomputable def Fc : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, gc h T hT x

variable (hhc : ContinuousOn h (Icc 0 T)) (hh0 : ∀ t ∈ Icc 0 T, 0 ≤ h t) (hΛ : 0 < intNorm h T)

include hhc in
private lemma gc_cont : Continuous (gc h T hT) := by
  unfold gc gReg
  exact (hhc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun t => (projIcc 0 T hT.le t).2)).add continuous_const

private lemma mu_pos' (hT : 0 < T) (hΛ : 0 < intNorm h T) : 0 < mu h T := div_pos hΛ hT

include hh0 hΛ in
private lemma gc_ge (t : ℝ) : mu h T ≤ gc h T hT t := by
  unfold gc gReg
  have := hh0 _ (projIcc 0 T hT.le t).2
  linarith

include hh0 hΛ in
private lemma gReg_ge (t : ℝ) (ht : t ∈ Icc 0 T) : mu h T ≤ gReg h T t := by
  unfold gReg
  have := hh0 t ht
  linarith

private lemma gc_eq (t : ℝ) (ht : t ∈ Icc 0 T) : gc h T hT t = gReg h T t := by
  simp [gc, projIcc_of_mem hT.le ht]

include hhc in
private lemma Fc_deriv (t : ℝ) : HasDerivAt (Fc h T hT) (gc h T hT t) t := by
  have hc := gc_cont h T hT hhc
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt

include hhc hh0 hΛ in
private lemma Fc_sub (x y : ℝ) (hxy : x ≤ y) : mu h T * (y - x) ≤ Fc h T hT y - Fc h T hT x := by
  have hc := gc_cont h T hT hhc
  unfold Fc
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have : ∫ u in x..y, mu h T = mu h T * (y - x) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← this]
  apply intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hc.intervalIntegrable _ _)
  intro u _
  exact gc_ge h T hT hh0 hΛ u

include hhc hh0 hΛ in
private lemma Fc_strictMono : StrictMono (Fc h T hT) := by
  intro x y hxy
  have := Fc_sub h T hT hhc hh0 hΛ x y hxy.le
  have hμ := mu_pos' h T hT hΛ
  nlinarith

private lemma Fc_zero : Fc h T hT 0 = 0 := by simp [Fc]

private lemma Fclock_eq (t : ℝ) (ht : t ∈ Icc 0 T) : Fclock h T t = Fc h T hT t := by
  unfold Fclock Fc
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  exact (gc_eq h T hT u ⟨hu.1, hu.2.trans ht.2⟩).symm

include hhc in
private lemma Fc_T : Fc h T hT T = 2 * intNorm h T := by
  rw [← Fclock_eq h T hT T ⟨hT.le, le_rfl⟩]
  unfold Fclock gReg
  have hint : IntervalIntegrable h MeasureTheory.volume 0 T := hhc.intervalIntegrable_of_Icc hT.le
  rw [intervalIntegral.integral_add hint intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul]
  unfold mu
  rw [← intNorm, sub_zero]
  field_simp
  ring

include hhc hh0 hΛ in
private lemma Fc_surj : Function.Surjective (Fc h T hT) := by
  intro s
  have hμ := mu_pos' h T hT hΛ
  have hc : Continuous (Fc h T hT) := continuous_iff_continuousAt.2
    (fun t => (Fc_deriv h T hT hhc t).continuousAt)
  have h1 : Fc h T hT (-(|s| / mu h T)) ≤ s := by
    have := Fc_sub h T hT hhc hh0 hΛ (-(|s| / mu h T)) 0 (by
      have : 0 ≤ |s| / mu h T := div_nonneg (abs_nonneg _) hμ.le
      linarith)
    rw [Fc_zero] at this
    have e : mu h T * (0 - -(|s| / mu h T)) = |s| := by field_simp; ring
    rw [e] at this
    linarith [neg_abs_le s]
  have h2 : s ≤ Fc h T hT (|s| / mu h T) := by
    have := Fc_sub h T hT hhc hh0 hΛ 0 (|s| / mu h T) (div_nonneg (abs_nonneg _) hμ.le)
    rw [Fc_zero] at this
    have e : mu h T * (|s| / mu h T - 0) = |s| := by field_simp; ring
    rw [e] at this
    linarith [le_abs_self s]
  have hle : -(|s| / mu h T) ≤ |s| / mu h T := by
    have : 0 ≤ |s| / mu h T := div_nonneg (abs_nonneg _) hμ.le
    linarith
  obtain ⟨c, _, hc'⟩ := intermediate_value_Icc hle hc.continuousOn ⟨h1, h2⟩
  exact ⟨c, hc'⟩

end clock

section inverse

variable (h : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
variable (hhc : ContinuousOn h (Icc 0 T)) (hh0 : ∀ t ∈ Icc 0 T, 0 ≤ h t) (hΛ : 0 < intNorm h T)

include hhc hh0 hΛ in
private lemma exists_inv : ∃ G : ℝ → ℝ, Continuous G ∧ (∀ s, Fc h T hT (G s) = s) ∧
    (∀ t, G (Fc h T hT t) = t) ∧ StrictMono G := by
  let e := StrictMono.orderIsoOfSurjective (Fc h T hT) (Fc_strictMono h T hT hhc hh0 hΛ)
    (Fc_surj h T hT hhc hh0 hΛ)
  refine ⟨e.symm, e.symm.continuous, fun s => ?_, fun t => ?_, e.symm.strictMono⟩
  · exact StrictMono.orderIsoOfSurjective_self_symm_apply _ _ _ s
  · exact e.symm_apply_apply t

include hhc hh0 hΛ in
private lemma tau_facts : ∃ G : ℝ → ℝ, (∀ s, HasDerivAt G (gc h T hT (G s))⁻¹ s) ∧
    (∀ s ∈ Icc 0 (2 * intNorm h T), G s ∈ Icc 0 T ∧ tau h T s = G s ∧ Fclock h T (G s) = s) ∧
    (∀ t ∈ Icc 0 T, G (Fclock h T t) = t) ∧ StrictMono G ∧ (∀ s, Fc h T hT (G s) = s) := by
  obtain ⟨G, hGc, hFG, hGF, hGm⟩ := exists_inv h T hT hhc hh0 hΛ
  have hμ := mu_pos' h T hT hΛ
  refine ⟨G, fun s => ?_, fun s hs => ?_, fun t ht => ?_, hGm, hFG⟩
  · apply HasDerivAt.of_local_left_inverse hGc.continuousAt (Fc_deriv h T hT hhc (G s))
    · exact ne_of_gt (lt_of_lt_of_le hμ (gc_ge h T hT hh0 hΛ (G s)))
    · exact Filter.Eventually.of_forall (fun y => hFG y)
  · have hG0 : G 0 = 0 := by
      have := hGF 0; rwa [Fc_zero] at this
    have hGT : G (2 * intNorm h T) = T := by
      have := hGF T; rwa [Fc_T h T hT hhc] at this
    have hmem : G s ∈ Icc 0 T := ⟨hG0 ▸ hGm.monotone hs.1, hGT ▸ hGm.monotone hs.2⟩
    have hF : Fclock h T (G s) = s := by rw [Fclock_eq h T hT _ hmem, hFG]
    refine ⟨hmem, ?_, hF⟩
    have hex : ∃ t ∈ Icc 0 T, Fclock h T t = s := ⟨G s, hmem, hF⟩
    have h1 := Function.invFunOn_pos hex
    have h2 : Fc h T hT (tau h T s) = Fc h T hT (G s) := by
      unfold tau
      rw [← Fclock_eq h T hT _ h1.1, hFG]
      exact h1.2
    exact (Fc_strictMono h T hT hhc hh0 hΛ).injective h2
  · rw [Fclock_eq h T hT t ht, hGF]

end inverse

section ode

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Local existence for the linear ODE `V' = -i A(t) V` on `[s, s + δ]`, `δ = 1/(2M+2)`. -/
private lemma local_exist (A : ℝ → Mat ι) (hA : Continuous A) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t, ‖A t‖ ≤ M) (s : ℝ) (x₀ : Mat ι) :
    ∃ V : ℝ → Mat ι, V s = x₀ ∧ ∀ t ∈ Icc s (s + 1 / (2 * M + 2)),
      HasDerivWithinAt V ((-Complex.I) • (A t * V t)) (Icc s (s + 1 / (2 * M + 2))) t := by
  set δ := 1 / (2 * M + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hs : s ∈ Icc s (s + δ) := ⟨le_rfl, by linarith⟩
  set f : ℝ → Mat ι → Mat ι := fun t x => (-Complex.I) • (A t * x) with hf
  have hlip : ∀ t, ∀ x y : Mat ι, dist (f t x) (f t y) ≤ M * dist x y := by
    intro t x y
    rw [dist_eq_norm, dist_eq_norm]
    simp only [hf]
    rw [← smul_sub, norm_smul, ← Matrix.mul_sub]
    have : ‖(-Complex.I)‖ = 1 := by simp
    rw [this, one_mul]
    calc ‖A t * (x - y)‖ ≤ ‖A t‖ * ‖x - y‖ := norm_mul_le _ _
      _ ≤ M * ‖x - y‖ := by gcongr; exact hM t
  have hP : IsPicardLindelof f (⟨s, hs⟩ : Icc s (s + δ)) x₀ ⟨‖x₀‖ + 1, by positivity⟩ 0
      ⟨M * (2 * ‖x₀‖ + 1), by positivity⟩ ⟨M, hM0⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      exact hlip t x y
    · intro x _
      apply Continuous.continuousOn
      simp only [hf]
      exact (hA.mul continuous_const).const_smul (-Complex.I)
    · intro t _ x hx
      show ‖(-Complex.I) • (A t * x)‖ ≤ M * (2 * ‖x₀‖ + 1)
      rw [norm_smul]
      have : ‖(-Complex.I)‖ = 1 := by simp
      rw [this, one_mul]
      have hx' : ‖x‖ ≤ ‖x₀‖ + (‖x₀‖ + 1) := by
        have : dist x x₀ ≤ ‖x₀‖ + 1 := Metric.mem_closedBall.1 hx
        calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + (‖x₀‖ + 1) := by rw [← dist_eq_norm]; linarith
      calc ‖A t * x‖ ≤ ‖A t‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ M * (‖x₀‖ + (‖x₀‖ + 1)) := by
            apply mul_le_mul (hM t) hx' (norm_nonneg _) hM0
        _ = M * (2 * ‖x₀‖ + 1) := by ring
    · have h1 : max (s + δ - s) (s - s) = δ := by
        rw [show s + δ - s = δ by ring, sub_self]; exact max_eq_left hδ0.le
      simp only [NNReal.coe_zero, sub_zero, h1]
      show M * (2 * ‖x₀‖ + 1) * δ ≤ ‖x₀‖ + 1
      rw [hδ, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg x₀]
  obtain ⟨V, hV0, hV⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨V, hV0, hV⟩


private lemma glue_step (A : ℝ → Mat ι) (b δ : ℝ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (U V : ℝ → Mat ι)
    (hU : ∀ t ∈ Icc 0 b, HasDerivWithinAt U ((-Complex.I) • (A t * U t)) (Icc 0 b) t)
    (hV : ∀ t ∈ Icc b (b + δ), HasDerivWithinAt V ((-Complex.I) • (A t * V t)) (Icc b (b + δ)) t)
    (hUV : V b = U b) :
    ∀ t ∈ Icc 0 (b + δ), HasDerivWithinAt (fun t => if t ≤ b then U t else V t)
      ((-Complex.I) • (A t * (if t ≤ b then U t else V t))) (Icc 0 (b + δ)) t := by
  intro t ht
  set W : ℝ → Mat ι := fun t => if t ≤ b then U t else V t with hW
  have hset : Icc 0 (b + δ) = Icc 0 b ∪ Icc b (b + δ) :=
    (Icc_union_Icc_eq_Icc hb (by linarith)).symm
  rw [hset]
  apply HasDerivWithinAt.union
  · by_cases htb : t ≤ b
    · have hEq : EqOn W U (Icc 0 b) := by
        intro y hy; simp [hW, hy.2]
      have := (hU t ⟨ht.1, htb⟩).congr_of_mem hEq ⟨ht.1, htb⟩
      simpa [hW, htb] using this
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [closure_Icc]
      intro h; exact htb h.2
  · by_cases htb : b ≤ t
    · have hEq : EqOn W V (Icc b (b + δ)) := by
        intro y hy
        by_cases hyb : y ≤ b
        · have : y = b := le_antisymm hyb hy.1
          subst this; simp [hW, hUV]
        · simp [hW, hyb]
      have := (hV t ⟨htb, ht.2⟩).congr_of_mem hEq ⟨htb, ht.2⟩
      have hWt : W t = V t := hEq ⟨htb, ht.2⟩
      rw [show (if t ≤ b then U t else V t) = W t from rfl, hWt]
      exact this
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [closure_Icc]
      intro h; exact htb h.1

private lemma global_exist (A : ℝ → Mat ι) (hA : Continuous A) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t, ‖A t‖ ≤ M) (T : ℝ) (hT : 0 ≤ T) :
    ∃ U : ℝ → Mat ι, U 0 = 1 ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt U ((-Complex.I) • (A t * U t)) (Icc 0 T) t := by
  set δ := 1 / (2 * M + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have key : ∀ k : ℕ, ∃ U : ℝ → Mat ι, U 0 = 1 ∧ ∀ t ∈ Icc 0 ((k + 1 : ℝ) * δ),
      HasDerivWithinAt U ((-Complex.I) • (A t * U t)) (Icc 0 ((k + 1 : ℝ) * δ)) t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨V, hV0, hV⟩ := local_exist A hA M hM0 hM 0 1
      refine ⟨V, hV0, ?_⟩
      have : ((0 : ℕ) + 1 : ℝ) * δ = 0 + 1 / (2 * M + 2) := by simp [hδ]
      rw [this]
      exact hV
    | succ k ih =>
      obtain ⟨U, hU0, hU⟩ := ih
      set b := ((k : ℝ) + 1) * δ with hb
      have hb0 : 0 ≤ b := by positivity
      obtain ⟨V, hV0, hV⟩ := local_exist A hA M hM0 hM b (U b)
      refine ⟨fun t => if t ≤ b then U t else V t, by simp [hb0, hU0], ?_⟩
      have hk : (((k + 1 : ℕ) : ℝ) + 1) * δ = b + 1 / (2 * M + 2) := by
        rw [hb, hδ]; push_cast; ring
      rw [hk]
      exact glue_step A b _ hb0 (by positivity) U V hU hV hV0
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  obtain ⟨U, hU0, hU⟩ := key k
  have hTk : T ≤ (k + 1 : ℝ) * δ := by
    rw [div_le_iff₀ hδ0] at hk
    nlinarith
  refine ⟨U, hU0, fun t ht => ?_⟩
  exact (hU t ⟨ht.1, ht.2.trans hTk⟩).mono (Icc_subset_Icc le_rfl hTk)

end ode

section prop

variable {n : ℕ}

private lemma propagator_isProp (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T)
    (hHc : ContinuousOn H (Icc 0 T)) : IsPropagator H (propagator H T) T := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn hHc
  set M := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  set A : ℝ → Mat (Bits n) := fun t => H (projIcc 0 T hT.le t) with hAdef
  have hA : Continuous A :=
    hHc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc 0 T hT.le t).2)
  have hAM : ∀ t, ‖A t‖ ≤ M := fun t => (hC _ (projIcc 0 T hT.le t).2).trans (le_max_left _ _)
  have hAH : ∀ t ∈ Icc 0 T, A t = H t := by
    intro t ht
    simp only [hAdef, projIcc_of_mem hT.le ht]
  obtain ⟨U, hU0, hU⟩ := global_exist A hA M hM0 hAM T hT.le
  have hUp : IsPropagator H U T := by
    refine ⟨hU0, fun t ht => (hU t ht).continuousWithinAt, fun t ht => ?_⟩
    rw [← hAH t ht]
    exact hU t ht
  unfold propagator
  rw [if_neg hT.ne']
  exact Classical.epsilon_spec (p := fun U => IsPropagator H U T) ⟨U, hUp⟩

end prop

section parts

variable {n : ℕ} (H : ℝ → Mat (Bits n)) (h : ℝ → ℝ) (β βh T : ℝ) (hT : 0 < T)
variable (hhc : ContinuousOn h (Icc 0 T)) (hh0 : ∀ t ∈ Icc 0 T, 0 ≤ h t) (hΛ : 0 < intNorm h T)

include hT hhc hh0 hΛ in
private lemma part1 :
    StrictMonoOn (Fclock h T) (Set.Icc 0 T) ∧
    Set.BijOn (Fclock h T) (Set.Icc 0 T) (Set.Icc 0 (2 * intNorm h T)) ∧
    ContDiffOn ℝ 1 (Fclock h T) (Set.Icc 0 T) ∧
    ∀ s ∈ Set.Icc 0 (2 * intNorm h T),
      HasDerivWithinAt (tau h T) (1 / gReg h T (tau h T s)) (Set.Icc 0 (2 * intNorm h T)) s := by
  obtain ⟨G, hGd, hGs, hGF, hGm, _⟩ := tau_facts h T hT hhc hh0 hΛ
  have hFm := Fc_strictMono h T hT hhc hh0 hΛ
  have hsm : StrictMonoOn (Fclock h T) (Set.Icc 0 T) := by
    intro x hx y hy hxy
    rw [Fclock_eq h T hT x hx, Fclock_eq h T hT y hy]
    exact hFm hxy
  refine ⟨hsm, ⟨?_, hsm.injOn, ?_⟩, ?_, ?_⟩
  · intro t ht
    rw [Fclock_eq h T hT t ht]
    constructor
    · rw [← Fc_zero h T hT]; exact hFm.monotone ht.1
    · rw [← Fc_T h T hT hhc]; exact hFm.monotone ht.2
  · intro s hs
    exact ⟨G s, (hGs s hs).1, (hGs s hs).2.2⟩
  · have hd : ContDiff ℝ 1 (Fc h T hT) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (Fc_deriv h T hT hhc t).differentiableAt, ?_⟩
      have : deriv (Fc h T hT) = gc h T hT := funext (fun t => (Fc_deriv h T hT hhc t).deriv)
      rw [this]
      exact gc_cont h T hT hhc
    exact hd.contDiffOn.congr (fun t ht => Fclock_eq h T hT t ht)
  · intro s hs
    have hEq : Set.EqOn (tau h T) G (Set.Icc 0 (2 * intNorm h T)) := fun r hr => (hGs r hr).2.1
    have := ((hGd s).hasDerivWithinAt (s := Set.Icc 0 (2 * intNorm h T))).congr_of_mem hEq hs
    rw [(hGs s hs).2.1, one_div, ← gc_eq h T hT _ (hGs s hs).1]
    exact this

include hT hh0 hΛ in
private lemma part2 (hHh : ∀ t ∈ Set.Icc 0 T, opNorm (H t) ≤ h t)
    (hGs : ∀ s ∈ Icc 0 (2 * intNorm h T), tau h T s ∈ Icc 0 T) :
    ∀ s ∈ Set.Icc 0 (2 * intNorm h T), opNorm (Htilde H h T s) ≤ 1 := by
  intro s hs
  have hm := hGs s hs
  have hμ := mu_pos' h T hT hΛ
  have hg := gReg_ge h T hh0 hΛ _ hm
  have hgpos : 0 < gReg h T (tau h T s) := lt_of_lt_of_le hμ hg
  unfold opNorm Htilde
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgpos]
  rw [inv_mul_le_iff₀ hgpos, mul_one]
  calc ‖H (tau h T s)‖ = opNorm (H (tau h T s)) := rfl
    _ ≤ h (tau h T s) := hHh _ hm
    _ ≤ gReg h T (tau h T s) := by unfold gReg; linarith

end parts

section part3

variable {n : ℕ} (H : ℝ → Mat (Bits n)) (h : ℝ → ℝ) (β βh T : ℝ) (hT : 0 < T)
variable (hhc : ContinuousOn h (Icc 0 T)) (hh0 : ∀ t ∈ Icc 0 T, 0 ≤ h t) (hΛ : 0 < intNorm h T)

include hT hhc hh0 hΛ in
private lemma G_lip (G : ℝ → ℝ) (hFG : ∀ s, Fc h T hT (G s) = s) (s r : ℝ) :
    |G s - G r| ≤ |s - r| / mu h T := by
  have hμ := mu_pos' h T hT hΛ
  rw [le_div_iff₀ hμ]
  rcases le_total (G r) (G s) with hle | hle
  · have := Fc_sub h T hT hhc hh0 hΛ (G r) (G s) hle
    rw [hFG, hFG] at this
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]
    linarith
  · have := Fc_sub h T hT hhc hh0 hΛ (G s) (G r) hle
    rw [hFG, hFG] at this
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]
    linarith

/-- The pointwise estimate behind clause 3. -/
private lemma smul_diff_le {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ℝ) (A B : Mat ι)
    (μ β βh d : ℝ) (hμ : 0 < μ) (ha : μ ≤ a) (hb : μ ≤ b) (hβ : 0 ≤ β) (hβh : 0 ≤ βh)
    (hAB : ‖A - B‖ ≤ β * d) (hab : |a - b| ≤ βh * d) (hB : ‖B‖ ≤ b) (hd : 0 ≤ d) :
    ‖((a : ℂ)⁻¹) • A - ((b : ℂ)⁻¹) • B‖ ≤ (β + βh) / μ * d := by
  have ha0 : 0 < a := lt_of_lt_of_le hμ ha
  have hb0 : 0 < b := lt_of_lt_of_le hμ hb
  have e : ((a : ℂ)⁻¹) • A - ((b : ℂ)⁻¹) • B = ((a : ℂ)⁻¹) • (A - B) + (((a : ℂ)⁻¹ - (b : ℂ)⁻¹)) • B := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  have h1 : ‖((a : ℂ)⁻¹) • (A - B)‖ ≤ β / μ * d := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    calc a⁻¹ * ‖A - B‖ ≤ μ⁻¹ * (β * d) := by
          apply mul_le_mul (inv_anti₀ hμ ha) hAB (norm_nonneg _) (inv_nonneg.2 hμ.le)
      _ = β / μ * d := by ring
  have h2 : ‖(((a : ℂ)⁻¹ - (b : ℂ)⁻¹)) • B‖ ≤ βh / μ * d := by
    rw [norm_smul]
    have : ((a : ℂ)⁻¹ - (b : ℂ)⁻¹) = (((b - a) / (a * b) : ℝ) : ℂ) := by
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
      push_cast; field_simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ha0 hb0),
      abs_sub_comm]
    calc |a - b| / (a * b) * ‖B‖ ≤ (βh * d) / (a * b) * b := by
          apply mul_le_mul _ hB (norm_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right hab (by positivity)
      _ = βh * d / a := by field_simp
      _ ≤ βh * d / μ := by
          apply div_le_div_of_nonneg_left (by positivity) hμ ha
      _ = βh / μ * d := by ring
  calc ‖((a : ℂ)⁻¹) • (A - B) + (((a : ℂ)⁻¹ - (b : ℂ)⁻¹)) • B‖
      ≤ ‖((a : ℂ)⁻¹) • (A - B)‖ + ‖(((a : ℂ)⁻¹ - (b : ℂ)⁻¹)) • B‖ := norm_add_le _ _
    _ ≤ β / μ * d + βh / μ * d := add_le_add h1 h2
    _ = (β + βh) / μ * d := by ring

include hT hhc hh0 hΛ in
private lemma part3
    (hHLip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, opNorm (H t - H s) ≤ β * |t - s|)
    (hhLip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |h t - h s| ≤ βh * |t - s|)
    (hHh : ∀ t ∈ Set.Icc 0 T, opNorm (H t) ≤ h t) :
    ∃ βt : ℝ,
      (∀ s ∈ Set.Icc 0 (2 * intNorm h T), ∀ r ∈ Set.Icc 0 (2 * intNorm h T),
        opNorm (Htilde H h T s - Htilde H h T r) ≤ βt * |s - r|) ∧
      βt ≤ (β + βh) * T ^ 2 / intNorm h T ^ 2 := by
  obtain ⟨G, hGd, hGs, hGF, hGm, hFG⟩ := tau_facts h T hT hhc hh0 hΛ
  have hμ := mu_pos' h T hT hΛ
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hβ : 0 ≤ β := by
    have := hHLip 0 h0T T hTT
    have h1 : 0 ≤ opNorm (H T - H 0) := norm_nonneg _
    rw [sub_zero, abs_of_pos hT] at this
    by_contra hc; push Not at hc; nlinarith
  have hβh : 0 ≤ βh := by
    have := hhLip 0 h0T T hTT
    rw [sub_zero, abs_of_pos hT] at this
    by_contra hc; push Not at hc; nlinarith [abs_nonneg (h T - h 0)]
  refine ⟨(β + βh) / mu h T ^ 2, ?_, ?_⟩
  · intro s hs r hr
    obtain ⟨hxs, hτs, _⟩ := hGs s hs
    obtain ⟨hxr, hτr, _⟩ := hGs r hr
    have hd := G_lip h T hT hhc hh0 hΛ G hFG s r
    unfold opNorm Htilde
    rw [hτs, hτr]
    have key := smul_diff_le (gReg h T (G s)) (gReg h T (G r)) (H (G s)) (H (G r)) (mu h T) β βh
      |G s - G r| hμ (gReg_ge h T hh0 hΛ _ hxs) (gReg_ge h T hh0 hΛ _ hxr) hβ hβh
      (hHLip _ hxr _ hxs) (by unfold gReg; simpa using hhLip _ hxr _ hxs)
      ((hHh _ hxr).trans (by unfold gReg; linarith)) (abs_nonneg _)
    calc ‖((gReg h T (G s) : ℂ)⁻¹) • H (G s) - ((gReg h T (G r) : ℂ)⁻¹) • H (G r)‖
        ≤ (β + βh) / mu h T * |G s - G r| := key
      _ ≤ (β + βh) / mu h T * (|s - r| / mu h T) := by
          apply mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (β + βh) / mu h T ^ 2 * |s - r| := by ring
  · apply le_of_eq
    unfold mu
    field_simp

end part3

section part4

variable {n : ℕ} (H : ℝ → Mat (Bits n)) (h : ℝ → ℝ) (β βh T : ℝ) (hT : 0 < T)
variable (hhc : ContinuousOn h (Icc 0 T)) (hh0 : ∀ t ∈ Icc 0 T, 0 ≤ h t) (hΛ : 0 < intNorm h T)

private lemma deriv_ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (f' : E)
    (b t : ℝ) (ht : t ∈ Ico 0 b) (hf : HasDerivWithinAt f f' (Icc 0 b) t) :
    HasDerivWithinAt f f' (Ici t) t := by
  apply hf.mono_of_mem_nhdsWithin
  exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

include hT hhc hh0 hΛ in
private lemma part4 (hHc : ContinuousOn H (Icc 0 T))
    (hHh : ∀ t ∈ Set.Icc 0 T, opNorm (H t) ≤ h t) :
    propagator (Htilde H h T) (2 * intNorm h T) (2 * intNorm h T) = propagator H T T := by
  obtain ⟨G, hGd, hGs, hGF, hGm, hFG⟩ := tau_facts h T hT hhc hh0 hΛ
  set Λ := intNorm h T with hΛdef
  have h2Λ : 0 < 2 * Λ := by positivity
  have hU := propagator_isProp H T hT hHc
  set U := propagator H T with hUdef
  have hF0 : Fclock h T 0 = 0 := by simp [Fclock]
  have hG0 : G 0 = 0 := by
    have := hGF 0 ⟨le_rfl, hT.le⟩; rwa [hF0] at this
  have hFT : Fclock h T T = 2 * Λ := by
    rw [Fclock_eq h T hT T ⟨hT.le, le_rfl⟩, Fc_T h T hT hhc]
  have hGT : G (2 * Λ) = T := by
    have := hGF T ⟨hT.le, le_rfl⟩; rwa [hFT] at this
  -- the reparameterized solution
  set V : ℝ → Mat (Bits n) := fun s => U (G s) with hVdef
  have hVd : ∀ s ∈ Icc 0 (2 * Λ),
      HasDerivWithinAt V ((-Complex.I) • (Htilde H h T s * V s)) (Icc 0 (2 * Λ)) s := by
    intro s hs
    have hm := (hGs s hs).1
    have h1 := (hU.2.2 (G s) hm).scomp s ((hGd s).hasDerivWithinAt (s := Icc 0 (2 * Λ)))
      (fun r hr => (hGs r hr).1)
    have hval : (gc h T hT (G s))⁻¹ • ((-Complex.I) • (H (G s) * U (G s))) =
        (-Complex.I) • (Htilde H h T s * V s) := by
      unfold Htilde
      rw [(hGs s hs).2.1, gc_eq h T hT _ hm, ← Complex.coe_smul, smul_mul_assoc, smul_comm]
      push_cast
      rfl
    rw [← hval]
    exact h1
  have hVp : IsPropagator (Htilde H h T) V (2 * Λ) := by
    refine ⟨?_, fun s hs => (hVd s hs).continuousWithinAt, hVd⟩
    simp only [hVdef, hG0]
    exact hU.1
  have hP : IsPropagator (Htilde H h T) (propagator (Htilde H h T) (2 * Λ)) (2 * Λ) := by
    unfold propagator
    rw [if_neg h2Λ.ne']
    exact Classical.epsilon_spec (p := fun W => IsPropagator (Htilde H h T) W (2 * Λ)) ⟨V, hVp⟩
  have hbound := part2 H h T hT hh0 hΛ hHh (fun s hs => by rw [(hGs s hs).2.1]; exact (hGs s hs).1)
  have huniq : EqOn (propagator (Htilde H h T) (2 * Λ)) V (Icc 0 (2 * Λ)) := by
    apply ODE_solution_unique_of_mem_Icc_right (v := fun t x => (-Complex.I) • (Htilde H h T t * x))
      (s := fun _ => Set.univ) (K := 1)
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, ← Matrix.mul_sub]
      have : ‖(-Complex.I)‖ = 1 := by simp
      rw [this, one_mul, NNReal.coe_one, one_mul]
      calc ‖Htilde H h T t * (x - y)‖ ≤ ‖Htilde H h T t‖ * ‖x - y‖ := norm_mul_le _ _
        _ ≤ 1 * ‖x - y‖ := by
            gcongr
            exact hbound t (Ico_subset_Icc_self ht)
        _ = ‖x - y‖ := one_mul _
    · exact hP.2.1
    · intro t ht
      exact deriv_ici _ _ _ t ht (hP.2.2 t (Ico_subset_Icc_self ht))
    · intro t _; trivial
    · exact hVp.2.1
    · intro t ht
      exact deriv_ici _ _ _ t ht (hVd t (Ico_subset_Icc_self ht))
    · intro t _; trivial
    · rw [hP.1, hVp.1]
  rw [huniq ⟨h2Λ.le, le_rfl⟩]
  simp only [hVdef, hGT]

end part4

/-- Lemma 14, pp.36–37: all four clauses of the time reparameterization. Derivatives on the
closed intervals are one-sided at the endpoints; nothing is assumed outside `[0,T]`. -/
theorem solution {n : ℕ} (H : ℝ → Mat (Bits n)) (h : ℝ → ℝ) (β βh T : ℝ)
    (hT : 0 < T)
    (hHerm : ∀ t ∈ Set.Icc 0 T, (H t).IsHermitian)
    (hHLip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, opNorm (H t - H s) ≤ β * |t - s|)
    (hh0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ h t)
    (hhLip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |h t - h s| ≤ βh * |t - s|)
    (hHh : ∀ t ∈ Set.Icc 0 T, opNorm (H t) ≤ h t)
    (hΛ : 0 < intNorm h T) :
    -- 1. `F` is a strictly increasing `C¹` bijection `[0,T] → [0,2Λ_h]`, and `τ' = 1/g(τ)`.
    (StrictMonoOn (Fclock h T) (Set.Icc 0 T) ∧
      Set.BijOn (Fclock h T) (Set.Icc 0 T) (Set.Icc 0 (2 * intNorm h T)) ∧
      ContDiffOn ℝ 1 (Fclock h T) (Set.Icc 0 T) ∧
      ∀ s ∈ Set.Icc 0 (2 * intNorm h T),
        HasDerivWithinAt (tau h T) (1 / gReg h T (tau h T s))
          (Set.Icc 0 (2 * intNorm h T)) s) ∧
    -- 2. `‖H̃(s)‖ ≤ 1` on `[0,2Λ_h]`.
    (∀ s ∈ Set.Icc 0 (2 * intNorm h T), opNorm (Htilde H h T s) ≤ 1) ∧
    -- 3. `H̃` is `β̃`-Lipschitz on `[0,2Λ_h]` with `β̃ ≤ (β+β_h)T²/Λ_h²`.
    (∃ βt : ℝ,
      (∀ s ∈ Set.Icc 0 (2 * intNorm h T), ∀ r ∈ Set.Icc 0 (2 * intNorm h T),
        opNorm (Htilde H h T s - Htilde H h T r) ≤ βt * |s - r|) ∧
      βt ≤ (β + βh) * T ^ 2 / intNorm h T ^ 2) ∧
    -- 4. `U_{H̃}(2Λ_h) = U_H(T)`.
    propagator (Htilde H h T) (2 * intNorm h T) (2 * intNorm h T) = propagator H T T := by
  have hHc : ContinuousOn H (Icc 0 T) := by
    have : LipschitzOnWith (Real.toNNReal β) H (Icc 0 T) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [dist_eq_norm, Real.dist_eq]
      calc ‖H x - H y‖ = opNorm (H x - H y) := rfl
        _ ≤ β * |x - y| := hHLip y hy x hx
        _ ≤ (Real.toNNReal β : ℝ) * |x - y| := by
            gcongr
            exact Real.le_coe_toNNReal β
    exact this.continuousOn
  have hhc : ContinuousOn h (Icc 0 T) := by
    have : LipschitzOnWith (Real.toNNReal βh) h (Icc 0 T) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Real.dist_eq, Real.dist_eq]
      calc |h x - h y| ≤ βh * |x - y| := hhLip y hy x hx
        _ ≤ (Real.toNNReal βh : ℝ) * |x - y| := by
            gcongr
            exact Real.le_coe_toNNReal βh
    exact this.continuousOn
  obtain ⟨G, _, hGs, _, _, _⟩ := tau_facts h T hT hhc hh0 hΛ
  refine ⟨part1 h T hT hhc hh0 hΛ,
    part2 H h T hT hh0 hΛ hHh (fun s hs => by rw [(hGs s hs).2.1]; exact (hGs s hs).1),
    part3 H h β βh T hT hhc hh0 hΛ hHLip hhLip hHh,
    part4 H h T hT hhc hh0 hΛ hHc hHh⟩
