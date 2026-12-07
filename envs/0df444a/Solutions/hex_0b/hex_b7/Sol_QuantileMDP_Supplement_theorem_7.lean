-- Prove2me | solution 1 for QuantileMDP.Supplement.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:17:42.398745+00:00
-- url     : https://prove2.me/submissions/882c086b-0122-44da-86dc-999324e50ff6

import Mathlib
import Definitions.hex_d6.hex_78.Def_QuantileMDP_quantile
import Definitions.hex_7f.hex_30.Def_QuantileMDP_Model
import Definitions.hex_3b.hex_ad.Def_QuantileMDP_opt
import Definitions.hex_cf.hex_07.Def_QuantileMDP_augmentedPolicy
import Definitions.hex_6a.hex_df.Def_QuantileMDP_discountedPath
import Definitions.hex_8e.hex_1c.Def_QuantileMDP_trajectory
import Definitions.hex_30.hex_d9.Def_QuantileMDP_Supplement_infiniteValue

open MeasureTheory

open QuantileMDP
open QuantileMDP.Supplement

/-- Theorem 7 (Infinite-Horizon Optimal Policy), corrected budget. Let `v` be the optimal value
function (13) and `ṽ(s, τ, a) = OPT(s, τ, a, γ v(·,·))`. Augment the state with a quantile level:
start at `τ_0 = τ`, play `μ_t(S_t, τ_t) = act S_t τ_t`, an `argmax_a ṽ(S_t, τ_t, a)` over the
admissible actions, and after reaching `S_{t+1} = s_i` set `τ_{t+1} = q*_i`, where
`q* = next S_t τ_t` is a solution of `OPT(S_t, μ_t(S_t, τ_t), τ_t, γ v(·,·))`. For every such
choice, the policy `π = {μ_t}` is admissible, optimal for the objective (13), and obtains
`v(s_0, τ_0)`.
Li, Zhong, Brandeau, *Quantile Markov Decision Processes*, arXiv:1711.05788v5, §5.3, Theorem 7,
pp.23–24.

**Formalization Note** The model is stationary (§5.3: `r_t = r(S_t, a_t, w_t)` and the value
iteration carry no time index): `M.P k = M.P 0`, `M.r k = M.r 0`, `M.adm k = M.adm 0`; `γ ∈ (0,1)`.
`v = infiniteValue M γ`, the supremum (13) over all admissible history-dependent policies.
`OPT(s, τ, a, γ v)` is `opt` with `p_i = P(s_i | s, a)`, `g_i(q) = γ v(s_i, q) + r(s, a, s_i)` (the
immediate reward is part of OPT, (8)) and the corrected budget `∑ p_i q_i < τ ∨ ∑ p_i q_i = 0`.
"Let `q*` be the solution to OPT(S_t, μ_t(S_t, τ_t), τ_t, γ v)" is a hypothesis on the selection
`next` at the pairs `(S_t, τ_t)` the process reaches: for every state history `h = (S_0, …, S_t)`
with `S_0 = s₀` and positive probability under the policy, `next S_t τ_t` is feasible and attains
`opt`, where `τ_t = policyLevel … t 0 τ₀ h` is the level the policy carries. A maximizer of OPT need
not exist at every level (two states, uniform transitions, reward `1` on entering the second state,
`γ = 1/2`, `τ = 1/2`: the supremum `1` of `OPT` is not attained), so its existence is neither
asserted nor required at levels the process does not reach. The action map is admissible
everywhere and maximizes `ṽ` at every level in `[0,1]` (an admissible maximizer always exists: `A`
is finite and `adm` nonempty). The maps do not depend on time; the policy is `augmentedPolicy`
with the constant maps. Every start state `s₀` and every `τ₀ ∈ [0,1]`. -/
theorem solution {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] (M : Model S A)
    (hP : ∀ k, M.P k = M.P 0) (hr : ∀ k, M.r k = M.r 0) (ha : ∀ k, M.adm k = M.adm 0)
    (γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (act : S → ℝ → A) (next : S → ℝ → S → ℝ)
    (hadm : ∀ s τ, act s τ ∈ M.adm 0 s)
    (hmax : ∀ s τ, τ ∈ Set.Icc (0 : ℝ) 1 → ∀ a ∈ M.adm 0 s,
      opt (fun i => (M.P 0 s a i).toReal)
          (fun i q => (γ : EReal) * infiniteValue M γ i q + ((M.r 0 s a i : ℝ) : EReal)) τ ≤
        opt (fun i => (M.P 0 s (act s τ) i).toReal)
          (fun i q => (γ : EReal) * infiniteValue M γ i q + ((M.r 0 s (act s τ) i : ℝ) : EReal)) τ)
    (s₀ : S) (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hsol : ∀ (t : ℕ) (h : Fin (t + 1) → S), h 0 = s₀ →
      pathWeight M (augmentedPolicy (fun _ => act) (fun _ => next) 0 τ₀) h ≠ 0 →
      let s := h (Fin.last t)
      let τ := policyLevel (fun _ => next) t 0 τ₀ h
      next s τ ∈ Feasible (fun i => (M.P 0 s (act s τ) i).toReal) τ ∧
        (⨅ i, ⨅ (_ : next s τ i ≠ 1),
            ((γ : EReal) * infiniteValue M γ i (next s τ i) +
              ((M.r 0 s (act s τ) i : ℝ) : EReal))) =
          opt (fun i => (M.P 0 s (act s τ) i).toReal)
            (fun i q => (γ : EReal) * infiniteValue M γ i q +
              ((M.r 0 s (act s τ) i : ℝ) : EReal)) τ) :
    let π₀ : Policy S A := augmentedPolicy (fun _ => act) (fun _ => next) 0 τ₀
    let Q : Policy S A → EReal := fun π =>
      quantile ((trajectoryLaw M π s₀).map (fun w => ∑' k, γ ^ k * stepReward M π k w)) τ₀
    M.Admissible π₀ ∧ (∀ π : Policy S A, M.Admissible π → Q π ≤ Q π₀) ∧
      Q π₀ = infiniteValue M γ s₀ τ₀ := by
        intro π₀ Q
        classical
        -- notation
        let Zf : Policy S A → (ℕ → S) → ℝ := fun π w => ∑' k, γ ^ k * stepReward M π k w
        let L : Policy S A → S → Measure ℝ := fun π s => (trajectoryLaw M π s).map (Zf π)
        let Low : ENNReal → ℝ → Prop := fun m τ => m < ENNReal.ofReal τ ∨ m = 0
        let R : ℝ := ∑ s, ∑ a, ∑ s', |M.r 0 s a s'|
        have hR : ∀ s a s', |M.r 0 s a s'| ≤ R := by
          intro s a s'
          calc |M.r 0 s a s'| ≤ ∑ s'', |M.r 0 s a s''| :=
                Finset.single_le_sum (f := fun s'' => |M.r 0 s a s''|) (fun _ _ => abs_nonneg _)
                  (Finset.mem_univ s')
            _ ≤ ∑ a', ∑ s'', |M.r 0 s a' s''| :=
                Finset.single_le_sum (f := fun a' => ∑ s'', |M.r 0 s a' s''|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
            _ ≤ R :=
                Finset.single_le_sum (f := fun s₁ => ∑ a', ∑ s'', |M.r 0 s₁ a' s''|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  (Finset.mem_univ s)
        let B : ℝ := R / (1 - γ)
        have hB0 : 0 ≤ B := by
          have : 0 ≤ R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          exact div_nonneg this (by linarith)
        -- infrastructure
        have H_meas : ∀ π, Measurable (Zf π) := by
          intro π
          have hstep : ∀ k, Measurable (fun w : ℕ → S => γ ^ k * stepReward M π k w) := by
            intro k
            let F : (Fin (k + 2) → S) → ℝ := fun g =>
              γ ^ k * M.r k (g ⟨k, by omega⟩) (π k (fun i => g (Fin.castSucc i))) (g (Fin.last (k + 1)))
            have : (fun w : ℕ → S => γ ^ k * stepReward M π k w) = F ∘ (fun w j => w j.val) := rfl
            rw [this]
            exact (measurable_of_countable F).comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
          have hsum : ∀ w : ℕ → S, Summable (fun k => γ ^ k * stepReward M π k w) := by
            intro w
            refine Summable.of_norm_bounded (g := fun k => R * γ ^ k)
              ((summable_geometric_of_lt_one hγ₀.le hγ₁).mul_left R) (fun k => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le k), mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ₀.le k)
            simp only [stepReward, hr k]
            exact hR _ _ _
          refine measurable_of_tendsto_metrizable (f := fun n w => ∑ k ∈ Finset.range n, γ ^ k * stepReward M π k w)
            (fun n => Finset.measurable_sum _ fun k _ => hstep k) ?_
          exact tendsto_pi_nhds.mpr fun w => (hsum w).hasSum.tendsto_sum_nat
        have H_Zbound : ∀ π w, |Zf π w| ≤ B := by
          intro π w
          have hb : ∀ k, ‖γ ^ k * stepReward M π k w‖ ≤ R * γ ^ k := by
            intro k
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le k), mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ₀.le k)
            simp only [stepReward, hr k]
            exact hR _ _ _
          have hs : HasSum (fun k => R * γ ^ k) (R * (1 - γ)⁻¹) :=
            (hasSum_geometric_of_lt_one hγ₀.le hγ₁).mul_left R
          have := tsum_of_norm_bounded hs hb
          rw [Real.norm_eq_abs] at this
          simpa [B, div_eq_mul_inv] using this
        have H_prob : ∀ π s, IsProbabilityMeasure (L π s) := by
          intro π s
          have : IsProbabilityMeasure (trajectoryLaw M π s) := by
            unfold trajectoryLaw; infer_instance
          exact Measure.isProbabilityMeasure_map (H_meas π).aemeasurable
        have H_cyl : ∀ (π : Policy S A) (s : S) (n : ℕ) (g : Fin (n + 1) → S),
            trajectoryLaw M π s {w | infinitePrefix w n = g} =
              if g 0 = s then pathWeight M π g else 0 := by
          classical
          intro π s
          let κ := policyKernel M π
          have hms : ∀ (b : ℕ) (T : Set (Finset.Iic b → S)), MeasurableSet T := fun b T =>
            (Set.to_countable T).measurableSet
          have hdet : ∀ (b : ℕ) (z : Finset.Iic b → S) (T : Set (Finset.Iic b → S)),
              ProbabilityTheory.Kernel.traj κ b z (Preorder.frestrictLe (π := fun _ : ℕ => S) b ⁻¹' T) = Measure.dirac z T := by
            intro b z T
            rw [← ProbabilityTheory.Kernel.map_apply' _ (Preorder.measurable_frestrictLe b) _ (hms b T),
              ProbabilityTheory.Kernel.traj_map_frestrictLe_of_le le_rfl,
              ProbabilityTheory.Kernel.deterministic_apply]
            rfl
          have hcylEq : ∀ (n : ℕ) (g : Fin (n + 1) → S), {w : ℕ → S | infinitePrefix w n = g} =
              Preorder.frestrictLe (π := fun _ : ℕ => S) n ⁻¹' {(historyEquiv S n).symm g} := by
            intro n g
            ext w
            simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
              infinitePrefix, Preorder.frestrictLe, historyEquiv, Equiv.coe_fn_symm_mk,
              Finset.restrict]
            constructor
            · intro h i; exact h ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
            · intro h i; exact h ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩
          intro n
          induction n with
          | zero =>
            intro g
            rw [hcylEq, trajectoryLaw, hdet 0 (fun _ => s), Measure.dirac_apply' _ (hms 0 _)]
            have e : ((historyEquiv S 0).symm g = fun _ => s) ↔ g 0 = s := by
              constructor
              · intro h; have := congrFun h ⟨0, by simp⟩; simpa [historyEquiv] using this
              · intro h; funext i
                have hi : i = ⟨0, by simp⟩ := Subtype.ext (by have := Finset.mem_Iic.mp i.2; show i.1 = 0; omega)
                subst hi; simpa [historyEquiv] using h
            by_cases h0 : g 0 = s
            · rw [if_pos h0, Set.indicator_of_mem (by simpa [eq_comm] using e.mpr h0)]
              simp [pathWeight]
            · rw [if_neg h0, Set.indicator_of_notMem (by simpa [eq_comm] using mt e.mp h0)]
          | succ n ih =>
            intro g
            let g' : Finset.Iic n → S := (historyEquiv S n).symm (Fin.init g)
            have hC : {w : ℕ → S | infinitePrefix w (n + 1) = g} =
                Preorder.frestrictLe (π := fun _ : ℕ => S) n ⁻¹' {g'} ∩
                  {w | w (n + 1) = g (Fin.last (n + 1))} := by
              ext w
              simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
                Set.mem_singleton_iff, funext_iff, infinitePrefix, Preorder.frestrictLe,
                Finset.restrict, g', historyEquiv, Equiv.coe_fn_symm_mk, Fin.init]
              constructor
              · intro h
                refine ⟨fun i => h ⟨i.1, by have := Finset.mem_Iic.mp i.2; omega⟩, h (Fin.last _)⟩
              · rintro ⟨h1, h2⟩ i
                induction i using Fin.lastCases with
                | last => exact h2
                | cast j =>
                  have := h1 ⟨j.1, Finset.mem_Iic.mpr (by omega)⟩
                  exact this
            have hmC : MeasurableSet {w : ℕ → S | infinitePrefix w (n + 1) = g} := by
              rw [hcylEq]; exact Preorder.measurable_frestrictLe _ (hms _ _)
            have hstep : ∀ z : Finset.Iic n → S,
                ProbabilityTheory.Kernel.traj κ n z {w : ℕ → S | infinitePrefix w (n + 1) = g} =
                  if z = g' then κ n z {g (Fin.last (n + 1))} else 0 := by
              intro z
              rw [hC]
              by_cases hz : z = g'
              · rw [if_pos hz, Set.inter_comm, measure_inter_conull]
                · have e1 : (ProbabilityTheory.Kernel.traj κ n z)
                      {w : ℕ → S | w (n + 1) = g (Fin.last (n + 1))} =
                      ((ProbabilityTheory.Kernel.traj κ n).map (fun w : ℕ → S => w (n + 1))) z
                        {g (Fin.last (n + 1))} := by
                    rw [ProbabilityTheory.Kernel.map_apply' _ (measurable_pi_apply _) _
                      (measurableSet_singleton _)]
                    rfl
                  rw [e1, ProbabilityTheory.Kernel.map_traj_succ_self]
                · rw [← Set.preimage_compl, hdet, Measure.dirac_apply' _ (hms _ _),
                    Set.indicator_of_notMem]
                  simp [hz]
              · rw [if_neg hz]
                apply measure_mono_null Set.inter_subset_left
                rw [hdet, Measure.dirac_apply' _ (hms _ _), Set.indicator_of_notMem]
                simpa using hz
            have hx0 : trajectoryLaw M π s = ProbabilityTheory.Kernel.traj κ 0 (fun _ => s) := rfl
            rw [hx0, ← ProbabilityTheory.Kernel.traj_comp_partialTraj (Nat.zero_le n),
              ProbabilityTheory.Kernel.comp_apply' _ _ _ hmC, lintegral_fintype]
            simp_rw [hstep]
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            have hpart : ProbabilityTheory.Kernel.partialTraj (X := fun _ => S) κ 0 n (fun _ => s) {g'} =
                if g 0 = s then pathWeight M π (Fin.init g) else 0 := by
              rw [← ProbabilityTheory.Kernel.traj_map_frestrictLe,
                ProbabilityTheory.Kernel.map_apply' _ (Preorder.measurable_frestrictLe (X := fun _ : ℕ => S) n) _ (hms _ _),
                ← hcylEq, ← hx0, ih]
              rfl
            rw [hpart]
            have hκ : κ n g' {g (Fin.last (n + 1))} =
                M.P n (g (Fin.last n).castSucc) (π n (pathPrefix g (Fin.last n))) (g (Fin.last n).succ) := by
              show (M.P n _ _).toMeasure _ = _
              rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
              rfl
            have h0 : Fin.init g 0 = g 0 := rfl
            rw [hκ]
            by_cases hg : g 0 = s
            · rw [if_pos hg, if_pos hg, pathWeight, pathWeight, Fin.prod_univ_castSucc, mul_comm]
              rfl
            · rw [if_neg hg, if_neg hg, mul_zero]
        have H_cdf : ∀ (π : Policy S A) (s : S) (x : ℝ),
            L π s (Set.Iic x) = ∑ i, M.P 0 s (π 0 (fun _ => s)) i *
              L (π.tail s) i (Set.Iic ((x - M.r 0 s (π 0 (fun _ => s)) i) / γ)) := by
          intro π s x
          have H_step_bound : ∀ π k w, ‖γ ^ k * stepReward M π k w‖ ≤ R * γ ^ k := by
            intro π k w
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le _), mul_comm]
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hγ₀.le _)
            simp only [stepReward, hr k]
            exact hR _ _ _
          have H_geom : HasSum (fun k : ℕ => R * γ ^ k) B := by
            have := (hasSum_geometric_of_lt_one hγ₀.le hγ₁).mul_left R
            simpa [B, div_eq_mul_inv] using this
          have H_summ : ∀ π w, Summable (fun k => γ ^ k * stepReward M π k w) := fun π w =>
            Summable.of_norm_bounded H_geom.summable (H_step_bound π · w)
          have hTP : ∀ (π : Policy S A) (s : S), IsProbabilityMeasure (trajectoryLaw M π s) := by
            intro π s; unfold trajectoryLaw; infer_instance
          have hcylm : ∀ n (g : Fin (n+1) → S), MeasurableSet {w : ℕ → S | infinitePrefix w n = g} :=
            fun n g => (measurable_pi_lambda (fun w : ℕ → S => infinitePrefix w n) fun i => measurable_pi_apply _)
              (measurableSet_singleton g)
          -- uniqueness
          have huniq : ∀ (μ ν : Measure (ℕ → S)), IsFiniteMeasure μ → IsFiniteMeasure ν →
              (∀ n (g : Fin (n+1) → S), μ {w | infinitePrefix w n = g} =
                ν {w | infinitePrefix w n = g}) → μ = ν := by
            intro μ ν hμ hν hcyl
            have hn : ∀ n, μ.map ((Finset.Iic n).restrict (π := fun _ : ℕ => S)) =
                ν.map ((Finset.Iic n).restrict (π := fun _ : ℕ => S)) := by
              intro n
              rw [Measure.ext_iff_singleton]
              intro x
              rw [Measure.map_apply (Finset.measurable_restrict (X := fun _ : ℕ => S) _)
                  (measurableSet_singleton x),
                Measure.map_apply (Finset.measurable_restrict (X := fun _ : ℕ => S) _)
                  (measurableSet_singleton x)]
              have : (Finset.Iic n).restrict (π := fun _ : ℕ => S) ⁻¹' {x} =
                  {w : ℕ → S | infinitePrefix w n = historyEquiv S n x} := by
                ext w
                simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
                constructor
                · rintro rfl; funext i; rfl
                · intro h; funext i
                  exact congrFun h ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
              rw [this, hcyl]
            have hproj : IsProjectiveLimit ν (fun I => μ.map I.restrict) := by
              intro I
              obtain ⟨n, hn'⟩ : ∃ n, I ⊆ Finset.Iic n :=
                ⟨I.sup id, fun i hi => Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi)⟩
              have hc : (I.restrict : (ℕ → S) → _) =
                  Finset.restrict₂ hn' ∘ (Finset.Iic n).restrict := rfl
              simp only []
              rw [hc, ← Measure.map_map (Finset.measurable_restrict₂ _) (Finset.measurable_restrict _),
                ← Measure.map_map (Finset.measurable_restrict₂ _) (Finset.measurable_restrict _), hn]
            exact (IsProjectiveLimit.unique (P := fun I => μ.map I.restrict) (fun I => rfl) hproj)
          let consS : S → (ℕ → S) → (ℕ → S) := fun s w n => Nat.casesOn (motive := fun _ => S) n s w
          have hcons_meas : ∀ s, Measurable (consS s) := by
            intro s
            refine measurable_pi_lambda _ fun n => ?_
            cases n with
            | zero => exact measurable_const
            | succ k => exact measurable_pi_apply k
          have hpre : ∀ s n w, infinitePrefix (consS s w) (n+1) = Fin.cons s (infinitePrefix w n) := by
            intro s n w; funext j
            refine Fin.cases ?_ (fun j => ?_) j <;> rfl
          have hpre0 : ∀ s w, infinitePrefix (consS s w) 0 = fun _ => s := by
            intro s w; funext j
            have : j = 0 := Fin.fin_one_eq_zero _
            subst this; rfl
          have hπ0 : ∀ (π : Policy S A) (t : ℕ) (ht : t = 0) (h : Fin (t+1) → S), (∀ j, h j = s) →
              π t h = π 0 (fun _ => s) := by
            intro π t ht h hh; subst ht; congr; funext j; exact hh j
          have hpw : ∀ n (g : Fin (n+2) → S), g 0 = s →
              pathWeight M π g = M.P 0 s (π 0 (fun _ => s)) (g 1) *
                pathWeight M (π.tail s) (Fin.tail g) := by
            intro n g hg
            unfold pathWeight
            rw [Fin.prod_univ_succ]
            congr 1
            · rw [hP]
              simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hg]
              rw [hπ0 π _ (by simp) _ (fun j => ?_)]
              simp only [pathPrefix]
              rw [← hg]; congr 1
              apply Fin.ext
              have h1 : (j:ℕ) < (0 : Fin (n+1)).val + 1 := j.isLt
              have h0 : (0 : Fin (n+1)).val = 0 := Fin.val_zero _
              exact (by omega : (j:ℕ) = 0).trans (Fin.val_zero _).symm
            · refine Finset.prod_congr rfl fun t _ => ?_
              rw [hP, hP t.val]
              have e1 : g t.succ.castSucc = Fin.tail g t.castSucc := by
                show g _ = g _; congr 1
              rw [e1]
              congr 1
              congr 1
              show π (t.val+1) (pathPrefix g t.succ) =
                π (t.val+1) (Fin.cons s (pathPrefix (Fin.tail g) t))
              congr 1
              funext j
              refine Fin.cases ?_ (fun j => ?_) j
              · simp [pathPrefix, ← hg]
              · simp [pathPrefix, Fin.tail]
          set a := π 0 (fun _ => s) with ha_def
          have hdec : trajectoryLaw M π s =
              ∑ i, M.P 0 s a i • (trajectoryLaw M (π.tail s) i).map (consS s) := by
            have hfin : IsFiniteMeasure (∑ i, M.P 0 s a i • (trajectoryLaw M (π.tail s) i).map (consS s)) :=
              ⟨by
                rw [Measure.coe_finset_sum, Finset.sum_apply]
                exact ENNReal.sum_lt_top.2 fun i _ => by
                  rw [Measure.smul_apply, smul_eq_mul]
                  exact ENNReal.mul_lt_top ((M.P 0 s a).apply_lt_top i) (measure_lt_top _ _)⟩
            apply huniq _ _ inferInstance hfin
            intro n g
            rw [H_cyl]
            simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
            simp_rw [Measure.map_apply (hcons_meas s) (hcylm _ _)]
            cases n with
            | zero =>
              by_cases hg : g 0 = s
              · have : consS s ⁻¹' {w | infinitePrefix w 0 = g} = Set.univ := by
                  ext w; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
                  rw [hpre0]; funext j
                  have : j = 0 := Fin.fin_one_eq_zero _
                  subst this; exact hg.symm
                simp only [this, measure_univ, mul_one, hg, if_true, pathWeight]
                simp only [Finset.univ_eq_empty, Finset.prod_empty]
                have h1 := (M.P 0 s a).tsum_coe
                rw [tsum_fintype] at h1; exact h1.symm
              · have : consS s ⁻¹' {w | infinitePrefix w 0 = g} = ∅ := by
                  ext w; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false,
                    iff_false]
                  rw [hpre0]; intro h; exact hg (congrFun h 0).symm
                simp [this, hg]
            | succ n =>
              by_cases hg : g 0 = s
              · have : consS s ⁻¹' {w | infinitePrefix w (n+1) = g} =
                    {w | infinitePrefix w n = Fin.tail g} := by
                  ext w; simp only [Set.mem_preimage, Set.mem_setOf_eq]
                  rw [hpre]
                  constructor
                  · rintro rfl; rfl
                  · intro h; rw [h, ← hg]; exact Fin.cons_self_tail g
                simp only [this, H_cyl, hg, if_true]
                rw [hpw n g hg]
                simp only [mul_ite, mul_zero]
                rw [Finset.sum_ite_eq]
                simp [Fin.tail]
              · have : consS s ⁻¹' {w | infinitePrefix w (n+1) = g} = ∅ := by
                  ext w; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false,
                    iff_false]
                  rw [hpre]; intro h; exact hg (by rw [← h]; rfl)
                simp [this, hg]
          have hZ : ∀ w, Zf π (consS s w) = M.r 0 s a (w 0) + γ * Zf (π.tail s) w := by
            intro w
            show (∑' k, γ ^ k * stepReward M π k (consS s w)) = _
            rw [(H_summ π _).tsum_eq_zero_add]
            congr 1
            · simp only [pow_zero, one_mul, stepReward, hpre0, hr 0]
              rfl
            · rw [show Zf (π.tail s) w = ∑' k, γ ^ k * stepReward M (π.tail s) k w from rfl,
                ← tsum_mul_left]
              congr 1; funext k
              simp only [stepReward, hpre, Policy.tail, hr (k+1), hr k, pow_succ]
              show γ ^ k * γ * M.r 0 (w k) _ (w (k+1)) = _
              ring
          have hL : ∀ (π' : Policy S A) s' (A' : Set ℝ), MeasurableSet A' →
              L π' s' A' = trajectoryLaw M π' s' (Zf π' ⁻¹' A') := fun π' s' A' hA =>
            Measure.map_apply (H_meas π') hA
          rw [hL _ _ _ measurableSet_Iic, hdec]
          simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [Measure.map_apply (hcons_meas s) ((H_meas π) measurableSet_Iic),
            hL _ _ _ measurableSet_Iic]
          have h0 : ∀ᵐ w ∂(trajectoryLaw M (π.tail s) i), w 0 = i := by
            have h1 := H_cyl (π.tail s) i 0 (fun _ => i)
            simp only [if_true, pathWeight, Finset.univ_eq_empty, Finset.prod_empty] at h1
            have he : {w : ℕ → S | infinitePrefix w 0 = fun _ => i} = {w | w 0 = i} := by
              ext w; simp only [Set.mem_setOf_eq]
              constructor
              · intro h; exact congrFun h 0
              · intro h; funext j
                have : j = 0 := Fin.fin_one_eq_zero _
                subst this; exact h
            rw [he] at h1
            have hm : MeasurableSet {w : ℕ → S | w 0 = i} :=
              (show Measurable (fun w : ℕ → S => w 0) from measurable_pi_apply 0)
                (measurableSet_singleton i)
            rw [ae_iff]
            have := (prob_compl_eq_zero_iff hm).2 h1
            simpa [Set.compl_def] using this
          apply measure_congr
          filter_upwards [h0] with w hw
          show (Zf π (consS s w) ≤ x) = (Zf (π.tail s) w ≤ (x - M.r 0 s a i) / γ)
          rw [hZ w, hw]
          apply propext
          rw [le_div_iff₀ hγ₀]
          constructor <;> intro h <;> linarith
        have H_tail_adm : ∀ π, M.Admissible π → ∀ s, M.Admissible (π.tail s) := by
          intro π hπ s k h
          have := hπ (k + 1) (Fin.cons s h)
          rw [ha (k + 1), ← Fin.succ_last, Fin.cons_succ] at this
          show π (k + 1) (Fin.cons s h) ∈ M.adm k (h (Fin.last k))
          rw [ha k]; exact this
        -- quantile lemmas
        have Qa : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ c : EReal,
            (∀ x : ℝ, (x : EReal) < c → Low (μ (Set.Iic x)) τ) → c ≤ quantile μ τ := by
          intro μ hμ τ hτ c hc
          unfold quantile
          split_ifs with h0 h1
          · subst h0
            rw [← EReal.ge_of_forall_gt_iff_ge]
            intro x hx
            apply le_sSup
            refine ⟨x, ?_, rfl⟩
            have h := hc x hx
            have hz : μ (Set.Iic x) = 0 := by
              rcases h with h | h
              · simp at h
              · exact h
            have h2 : μ (Set.Iio x) = 0 := measure_mono_null Set.Iio_subset_Iic_self hz
            show μ (Set.Ici x) = 1
            rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, h2, tsub_zero]
          · subst h1
            apply le_sInf
            rintro _ ⟨U, hU, rfl⟩
            by_contra hlt
            push Not at hlt
            have h := hc U hlt
            have hU' : μ (Set.Iic U) = 1 := hU
            rcases h with h | h
            · rw [hU'] at h; simp at h
            · rw [hU'] at h; simp at h
          · apply le_sInf
            rintro _ ⟨U, hU, rfl⟩
            by_contra hlt
            push Not at hlt
            have h := hc U hlt
            have hU' : ENNReal.ofReal τ ≤ μ (Set.Iic U) := hU
            rcases h with h | h
            · exact absurd hU' (not_le.mpr h)
            · rw [h] at hU'
              have : τ ≤ 0 := by simpa using hU'
              exact h0 (le_antisymm this hτ.1)
        have Qa' : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ,
            (x : EReal) < quantile μ τ → Low (μ (Set.Iic x)) τ := by
          intro μ hμ τ hτ x hx
          unfold quantile at hx
          split_ifs at hx with h0 h1
          · right
            obtain ⟨_, ⟨D, hD, rfl⟩, hxD⟩ := lt_sSup_iff.mp hx
            have hD' : μ (Set.Ici D) = 1 := hD
            have hxD' : x < D := EReal.coe_lt_coe_iff.mp hxD
            have hc : μ (Set.Ici D)ᶜ = 0 := by
              rw [prob_compl_eq_one_sub measurableSet_Ici, hD', tsub_self]
            refine measure_mono_null ?_ hc
            intro y hy
            simp only [Set.mem_Iic] at hy
            simp only [Set.mem_compl_iff, Set.mem_Ici, not_le]
            linarith
          · subst h1
            left
            by_contra hn
            push Not at hn
            have h1 : μ (Set.Iic x) = 1 := le_antisymm prob_le_one (by simpa using hn)
            have : sInf ((fun x : ℝ => (x : EReal)) '' {U : ℝ | μ (Set.Iic U) = 1}) ≤ x :=
              sInf_le ⟨x, h1, rfl⟩
            exact absurd hx (not_lt.mpr this)
          · left
            by_contra hn
            push Not at hn
            have : sInf ((fun x : ℝ => (x : EReal)) '' {x : ℝ | ENNReal.ofReal τ ≤ μ (Set.Iic x)}) ≤ x :=
              sInf_le ⟨x, hn, rfl⟩
            exact absurd hx (not_lt.mpr this)
        have Qb : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ c : EReal,
            (∀ x : ℝ, c < x → ¬ Low (μ (Set.Iic x)) τ) → quantile μ τ ≤ c := by
          intro μ hμ τ hτ c hc
          unfold quantile
          split_ifs with h0 h1
          · subst h0
            apply sSup_le
            rintro _ ⟨D, hD, rfl⟩
            by_contra hlt
            push Not at hlt
            obtain ⟨x, hcx, hxD⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
            have hxD' : x < D := EReal.coe_lt_coe_iff.mp hxD
            have hD' : μ (Set.Ici D) = 1 := hD
            have hcpl : μ (Set.Ici D)ᶜ = 0 := by
              rw [prob_compl_eq_one_sub measurableSet_Ici, hD', tsub_self]
            have hz : μ (Set.Iic x) = 0 := by
              refine measure_mono_null ?_ hcpl
              intro y hy
              simp only [Set.mem_Iic] at hy
              simp only [Set.mem_compl_iff, Set.mem_Ici, not_le]
              linarith
            exact hc x hcx (Or.inr hz)
          · subst h1
            rw [← EReal.le_of_forall_lt_iff_le]
            intro z hz
            apply sInf_le
            refine ⟨z, ?_, rfl⟩
            have h : ¬ (μ (Set.Iic z) < ENNReal.ofReal 1 ∨ μ (Set.Iic z) = 0) := hc z hz
            simp only [not_or] at h
            show μ (Set.Iic z) = 1
            exact le_antisymm prob_le_one (by simpa using h.1)
          · rw [← EReal.le_of_forall_lt_iff_le]
            intro z hz
            apply sInf_le
            refine ⟨z, ?_, rfl⟩
            have h : ¬ (μ (Set.Iic z) < ENNReal.ofReal τ ∨ μ (Set.Iic z) = 0) := hc z hz
            simp only [not_or, not_lt] at h
            exact h.1
        have QBound : ∀ π s, ∀ τ ∈ Set.Icc (0:ℝ) 1,
            ((-B : ℝ) : EReal) ≤ quantile (L π s) τ ∧ quantile (L π s) τ ≤ (B : EReal) := by
          intro π s τ hτ
          have := H_prob π s
          constructor
          · apply Qa (L π s) (H_prob π s) τ hτ
            intro x hx
            right
            have hx' : x < -B := EReal.coe_lt_coe_iff.mp hx
            show (trajectoryLaw M π s).map (Zf π) (Set.Iic x) = 0
            rw [Measure.map_apply (H_meas π) measurableSet_Iic]
            have : Zf π ⁻¹' Set.Iic x = ∅ := by
              ext w
              simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
              have := H_Zbound π w
              have := neg_abs_le (Zf π w)
              linarith
            rw [this, measure_empty]
          · apply Qb (L π s) (H_prob π s) τ hτ
            intro x hx
            have hx' : B < x := EReal.coe_lt_coe_iff.mp hx
            have h1 : L π s (Set.Iic x) = 1 := by
              rw [← measure_univ (μ := L π s)]
              show (trajectoryLaw M π s).map (Zf π) (Set.Iic x) =
                (trajectoryLaw M π s).map (Zf π) Set.univ
              rw [Measure.map_apply (H_meas π) measurableSet_Iic,
                Measure.map_apply (H_meas π) MeasurableSet.univ]
              congr 1
              ext w
              simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
              have := H_Zbound π w
              have := le_abs_self (Zf π w)
              linarith
            show ¬ (L π s (Set.Iic x) < ENNReal.ofReal τ ∨ L π s (Set.Iic x) = 0)
            rw [h1]
            rintro (h | h)
            · have : ENNReal.ofReal τ ≤ 1 := by
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hτ.2
              exact absurd h (not_lt.mpr this)
            · exact one_ne_zero h
        have vBound : ∀ s, ∀ τ ∈ Set.Icc (0:ℝ) 1,
            ((-B : ℝ) : EReal) ≤ infiniteValue M γ s τ ∧ infiniteValue M γ s τ ≤ (B : EReal) := by
          intro s τ hτ
          constructor
          · let π1 : Policy S A := fun t h => (M.adm_nonempty t (h (Fin.last t))).some
            have hπ1 : M.Admissible π1 := fun t h => (M.adm_nonempty t (h (Fin.last t))).some_mem
            unfold infiniteValue
            exact le_iSup₂_of_le (f := fun π (_ : M.Admissible π) => quantile ((trajectoryLaw M π s).map
              (fun w => ∑' k, γ ^ k * stepReward M π k w)) τ) π1 hπ1 (QBound π1 s τ hτ).1
          · unfold infiniteValue
            exact iSup₂_le fun π _ => (QBound π s τ hτ).2
        let vr : S → ℝ → ℝ := fun s τ => (infiniteValue M γ s τ).toReal
        have hvr : ∀ s, ∀ τ ∈ Set.Icc (0:ℝ) 1, infiniteValue M γ s τ = ((vr s τ : ℝ) : EReal) := by
          intro s τ hτ
          have h := vBound s τ hτ
          symm
          apply EReal.coe_toReal
          · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h.2
          · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h.1
        have hvrB : ∀ s, ∀ τ ∈ Set.Icc (0:ℝ) 1, -B ≤ vr s τ ∧ vr s τ ≤ B := by
          intro s τ hτ
          have h := vBound s τ hτ
          rw [hvr s τ hτ] at h
          exact ⟨EReal.coe_le_coe_iff.mp h.1, EReal.coe_le_coe_iff.mp h.2⟩
        -- Bellman upper bound
        have BU : ∀ s, ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ π, M.Admissible π →
            quantile (L π s) τ ≤ opt (fun i => (M.P 0 s (π 0 (fun _ => s)) i).toReal)
                (fun i q => (γ : EReal) * infiniteValue M γ i q +
                  ((M.r 0 s (π 0 (fun _ => s)) i : ℝ) : EReal)) τ := by
          intro s τ hτ π hπ
          by_contra hcon
          rw [not_le] at hcon
          obtain ⟨x, hx1, hx2⟩ := EReal.exists_between_coe_real hcon
          refine absurd hx1 (not_lt.2 ?_)
          have hLow := Qa' (L π s) (H_prob π s) τ hτ x hx2
          have hF := H_cdf π s x
          set a := π 0 (fun _ => s) with ha_def
          set P : S → ENNReal := fun i => M.P 0 s a i with hP_def
          set F : ENNReal := L π s (Set.Iic x) with hF_def
          set y : S → ℝ := fun i => (x - M.r 0 s a i) / γ with hy_def
          set Fi : S → ENNReal := fun i => L (π.tail s) i (Set.Iic (y i)) with hFi_def
          have hFi_le : ∀ i, Fi i ≤ 1 := fun i => by
            have := H_prob (π.tail s) i
            exact prob_le_one
          have hFi_ne : ∀ i, Fi i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hFi_le i)
          have hP_ne : ∀ i, P i ≠ ⊤ := fun i => PMF.apply_ne_top _ _
          have hPsum : ∑ i, (P i).toReal = 1 := by
            rw [← ENNReal.toReal_sum (fun i _ => hP_ne i)]
            have := (M.P 0 s a).tsum_coe
            rw [tsum_fintype] at this
            simp only [hP_def, this, ENNReal.toReal_one]
          have hFsum : F.toReal = ∑ i, (P i).toReal * (Fi i).toReal := by
            rw [hF, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (hP_ne i) (hFi_ne i))]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ENNReal.toReal_mul]
          let δ : ℝ := if F = 0 then 0 else (τ - F.toReal) / 2
          have hδ0 : 0 ≤ δ := by
            by_cases h0 : F = 0
            · simp [δ, h0]
            · simp only [δ, h0, if_false]
              rcases hLow with h | h
              · have := ENNReal.toReal_lt_of_lt_ofReal h; linarith
              · exact absurd h h0
          let q : S → ℝ := fun i => if P i = 0 then 1 else min 1 ((Fi i).toReal + δ)
          have hq01 : ∀ i, q i ∈ Set.Icc (0:ℝ) 1 := by
            intro i
            by_cases h0 : P i = 0
            · simp [q, h0]
            · simp only [q, h0, if_false]
              exact ⟨le_min zero_le_one (add_nonneg ENNReal.toReal_nonneg hδ0), min_le_left _ _⟩
          have hfeas : q ∈ Feasible (fun i => (M.P 0 s a i).toReal) τ := by
            refine ⟨hq01, ?_⟩
            show ∑ i, (P i).toReal * q i < τ ∨ ∑ i, (P i).toReal * q i = 0
            by_cases h0 : F = 0
            · right
              refine Finset.sum_eq_zero fun i _ => ?_
              by_cases hPi : P i = 0
              · simp [hPi]
              · have : P i * Fi i = 0 := by
                  have hz : ∑ j, P j * Fi j = 0 := by rw [← hF]; exact h0
                  exact (Finset.sum_eq_zero_iff.1 hz) i (Finset.mem_univ _)
                have hFi0 : Fi i = 0 := (mul_eq_zero.1 this).resolve_left hPi
                simp [q, hPi, hFi0, δ, h0]
            · left
              have hlt : F.toReal < τ := by
                rcases hLow with h | h
                · exact ENNReal.toReal_lt_of_lt_ofReal h
                · exact absurd h h0
              have hδ : δ = (τ - F.toReal) / 2 := by simp [δ, h0]
              calc ∑ i, (P i).toReal * q i ≤ ∑ i, ((P i).toReal * (Fi i).toReal + (P i).toReal * δ) := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    by_cases hPi : P i = 0
                    · simp [hPi]
                    · simp only [q, hPi, if_false]
                      rw [← mul_add]
                      exact mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg
                _ = F.toReal + δ := by
                    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hPsum, hFsum, one_mul]
                _ < τ := by rw [hδ]; linarith
          have hbound : ∀ i, q i ≠ 1 → (x : EReal) ≤ (γ : EReal) * infiniteValue M γ i (q i) +
              ((M.r 0 s a i : ℝ) : EReal) := by
            intro i hqi
            have hPi : P i ≠ 0 := by
              intro h0; apply hqi; simp [q, h0]
            have hQi : ((y i : ℝ) : EReal) ≤ quantile (L (π.tail s) i) (q i) := by
              apply Qa (L (π.tail s) i) (H_prob _ i) (q i) (hq01 i)
              intro z hz
              have hzy : z ≤ y i := by exact_mod_cast hz.le
              have hmono : L (π.tail s) i (Set.Iic z) ≤ Fi i := measure_mono (Set.Iic_subset_Iic.2 hzy)
              by_cases h0 : F = 0
              · right
                have : P i * Fi i = 0 := by
                  have hz : ∑ j, P j * Fi j = 0 := by rw [← hF]; exact h0
                  exact (Finset.sum_eq_zero_iff.1 hz) i (Finset.mem_univ _)
                have hFi0 : Fi i = 0 := (mul_eq_zero.1 this).resolve_left hPi
                exact le_antisymm (hFi0 ▸ hmono) zero_le
              · left
                have hδpos : 0 < δ := by
                  have hlt : F.toReal < τ := by
                    rcases hLow with h | h
                    · exact ENNReal.toReal_lt_of_lt_ofReal h
                    · exact absurd h h0
                  simp only [δ, h0, if_false]; linarith
                have hqeq : q i = (Fi i).toReal + δ := by
                  simp only [q, hPi, if_false] at hqi ⊢
                  rcases min_choice (1:ℝ) ((Fi i).toReal + δ) with h | h
                  · exact absurd h hqi
                  · exact h
                refine lt_of_le_of_lt hmono ?_
                rw [hqeq, ← ENNReal.ofReal_toReal (hFi_ne i)]
                exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by
                  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
            have hQv : quantile (L (π.tail s) i) (q i) ≤ infiniteValue M γ i (q i) := by
              unfold infiniteValue
              exact le_iSup₂ (f := fun π (_ : M.Admissible π) => quantile (L π i) (q i))
                (π.tail s) (H_tail_adm π hπ s)
            have hyv := hQi.trans hQv
            rw [hvr i (q i) (hq01 i)] at hyv ⊢
            have hyv' : y i ≤ vr i (q i) := by exact_mod_cast hyv
            rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
            have : x = γ * y i + M.r 0 s a i := by
              simp only [hy_def]; field_simp; ring
            rw [this]
            have := mul_le_mul_of_nonneg_left hyv' hγ₀.le
            linarith
          unfold opt
          refine le_trans ?_ (le_iSup₂ (f := fun q (_ : q ∈ Feasible (fun i => (M.P 0 s a i).toReal) τ) =>
            ⨅ i, ⨅ (_ : q i ≠ 1), (γ : EReal) * infiniteValue M γ i (q i) +
              ((M.r 0 s a i : ℝ) : EReal)) q hfeas)
          exact le_iInf₂ fun i hi => hbound i hi
        have hv_le : ∀ s, ∀ τ ∈ Set.Icc (0:ℝ) 1, infiniteValue M γ s τ ≤
            opt (fun i => (M.P 0 s (act s τ) i).toReal)
                (fun i q => (γ : EReal) * infiniteValue M γ i q +
                  ((M.r 0 s (act s τ) i : ℝ) : EReal)) τ := by
          intro s τ hτ
          unfold infiniteValue
          refine iSup₂_le fun π hπ => ?_
          have h0 : π 0 (fun _ => s) ∈ M.adm 0 s := hπ 0 (fun _ => s)
          exact (BU s τ hτ π hπ).trans (hmax s τ hτ _ h0)
        -- mixture lower bound
        have L7 : ∀ (π : Policy S A) (s : S) (τ : ℝ) (q : S → ℝ) (x : ℝ),
            q ∈ Feasible (fun i => (M.P 0 s (π 0 (fun _ => s)) i).toReal) τ →
            (∀ i, M.P 0 s (π 0 (fun _ => s)) i ≠ 0 → q i ≠ 1 →
              (((x - M.r 0 s (π 0 (fun _ => s)) i) / γ : ℝ) : EReal) ≤ quantile (L (π.tail s) i) (q i)) →
            τ ∈ Set.Icc (0:ℝ) 1 → (x : EReal) ≤ quantile (L π s) τ := by
          intro π s τ q x hq hQ hτ
          apply Qa (L π s) (H_prob π s) τ hτ
          intro z hz
          have hzx : z < x := by exact_mod_cast hz
          rw [H_cdf π s z]
          have hterm : ∀ i, M.P 0 s (π 0 (fun _ => s)) i *
              L (π.tail s) i (Set.Iic ((z - M.r 0 s (π 0 (fun _ => s)) i) / γ)) ≤
              M.P 0 s (π 0 (fun _ => s)) i * ENNReal.ofReal (q i) := by
            intro i
            by_cases hP0 : M.P 0 s (π 0 (fun _ => s)) i = 0
            · simp [hP0]
            by_cases hq1 : q i = 1
            · gcongr
              rw [hq1, ENNReal.ofReal_one]
              have := H_prob (π.tail s) i
              exact prob_le_one
            · gcongr
              have hqi := hq.1 i
              have hlow := Qa' (L (π.tail s) i) (H_prob _ i) (q i) hqi
                ((z - M.r 0 s (π 0 (fun _ => s)) i) / γ) ?_
              · rcases hlow with h | h
                · exact h.le
                · rw [h]; exact zero_le
              · refine lt_of_lt_of_le ?_ (hQ i hP0 hq1)
                exact_mod_cast (div_lt_div_of_pos_right (by linarith) hγ₀)
          have hsum : ∑ i, M.P 0 s (π 0 (fun _ => s)) i *
              L (π.tail s) i (Set.Iic ((z - M.r 0 s (π 0 (fun _ => s)) i) / γ)) ≤
              ENNReal.ofReal (∑ i, (M.P 0 s (π 0 (fun _ => s)) i).toReal * q i) := by
            calc _ ≤ ∑ i, M.P 0 s (π 0 (fun _ => s)) i * ENNReal.ofReal (q i) :=
                  Finset.sum_le_sum fun i _ => hterm i
              _ = ENNReal.ofReal (∑ i, (M.P 0 s (π 0 (fun _ => s)) i).toReal * q i) := by
                rw [ENNReal.ofReal_sum_of_nonneg]
                · refine Finset.sum_congr rfl fun i _ => ?_
                  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
                · intro i _; exact mul_nonneg ENNReal.toReal_nonneg (hq.1 i).1
          rcases hq.2 with h | h
          · left
            refine lt_of_le_of_lt hsum ?_
            have hpos : 0 < τ := lt_of_le_of_lt
              (Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (hq.1 i).1) h
            exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 h
          · right
            have h' : ∑ i, (M.P 0 s (π 0 (fun _ => s)) i).toReal * q i = 0 := h
            rw [h', ENNReal.ofReal_zero] at hsum
            exact le_antisymm hsum zero_le
        -- goodness
        let aug : ℝ → Policy S A := fun τ => augmentedPolicy (fun _ => act) (fun _ => next) 0 τ
        have hPL : ∀ k t t' τ (h : Fin (k + 1) → S),
            policyLevel (fun _ => next) k t τ h = policyLevel (fun _ => next) k t' τ h := by
          intro k
          induction k with
          | zero => intros; rfl
          | succ k ih => intro t t' τ h; simp only [policyLevel]; exact ih _ _ _ _
        have hAgree_tail : ∀ (π : Policy S A) s τ, (∀ k (h : Fin (k + 1) → S), h 0 = s → π k h = aug τ k h) →
            ∀ i, ∀ k (h : Fin (k + 1) → S), h 0 = i → π.tail s k h = aug (next s τ i) k h := by
          intro π s τ hπ i k h hi
          simp only [Policy.tail]
          rw [hπ (k + 1) (Fin.cons s h) (by simp)]
          simp only [aug, augmentedPolicy, policyLevel]
          have e1 : (Fin.cons s h : Fin (k + 2) → S) (Fin.last (k + 1)) = h (Fin.last k) := by
            rw [← Fin.succ_last, Fin.cons_succ]
          have e2 : (Fin.cons s h : Fin (k + 2) → S) 1 = h 0 := by
            exact Fin.cons_succ (α := fun _ => S) s h 0
          rw [e1, e2, Fin.tail_cons, hi, hPL k (0 + 1) 0, Fin.cons_zero]
        have hPW : ∀ (π : Policy S A) s (t : ℕ) (h : Fin (t + 1) → S),
            pathWeight M π (Fin.cons s h : Fin (t + 2) → S) =
              M.P 0 s (π 0 (fun _ => s)) (h 0) * pathWeight M (π.tail s) h := by
          intro π s t h
          unfold pathWeight
          rw [Fin.prod_univ_succ]
          congr 1
          · have : pathPrefix (Fin.cons s h : Fin (t + 2) → S) (0 : Fin (t + 1)) = fun _ => s := by
              funext j
              simp only [pathPrefix]
              have : (Fin.castLE (by omega) j : Fin (t + 2)) = 0 :=
                Fin.ext (by
                  show j.val = 0
                  have := j.isLt
                  simp only [Fin.val_zero] at this
                  omega)
              rw [this, Fin.cons_zero]
            simp only [Fin.val_zero, Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, this]
            rfl
          · refine Finset.prod_congr rfl (fun j _ => ?_)
            have hpp : pathPrefix (Fin.cons s h : Fin (t + 2) → S) j.succ =
                (Fin.cons s (pathPrefix h j) : Fin (j.val + 2) → S) := by
              funext m
              refine Fin.cases ?_ (fun m => ?_) m
              · simp [pathPrefix]
              · simp only [pathPrefix, Fin.cons_succ]
                have : (Fin.castLE (by have := j.succ.isLt; omega) m.succ : Fin (t + 2)) =
                    (Fin.castLE (by have := j.isLt; omega) m : Fin (t + 1)).succ := by
                  ext; simp
                rw [this, Fin.cons_succ]
            simp only [Fin.val_succ, hP, Policy.tail]
            rw [hpp, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        let Good : S → ℝ → Prop := fun s τ => ∀ (t : ℕ) (h : Fin (t + 1) → S), h 0 = s →
            pathWeight M (aug τ) h ≠ 0 →
            next (h (Fin.last t)) (policyLevel (fun _ => next) t 0 τ h) ∈
              Feasible (fun i => (M.P 0 (h (Fin.last t)) (act (h (Fin.last t))
                (policyLevel (fun _ => next) t 0 τ h)) i).toReal) (policyLevel (fun _ => next) t 0 τ h) ∧
            (⨅ i, ⨅ (_ : next (h (Fin.last t)) (policyLevel (fun _ => next) t 0 τ h) i ≠ 1),
                  ((γ : EReal) * infiniteValue M γ i (next (h (Fin.last t))
                    (policyLevel (fun _ => next) t 0 τ h) i) +
                    ((M.r 0 (h (Fin.last t)) (act (h (Fin.last t))
                      (policyLevel (fun _ => next) t 0 τ h)) i : ℝ) : EReal))) =
                opt (fun i => (M.P 0 (h (Fin.last t)) (act (h (Fin.last t))
                    (policyLevel (fun _ => next) t 0 τ h)) i).toReal)
                  (fun i q => (γ : EReal) * infiniteValue M γ i q +
                    ((M.r 0 (h (Fin.last t)) (act (h (Fin.last t))
                      (policyLevel (fun _ => next) t 0 τ h)) i : ℝ) : EReal))
                  (policyLevel (fun _ => next) t 0 τ h)
        have hGood0 : Good s₀ τ₀ := fun t h h0 hw => hsol t h h0 hw
        have hGood_now : ∀ s τ, Good s τ →
            next s τ ∈ Feasible (fun i => (M.P 0 s (act s τ) i).toReal) τ ∧
            (⨅ i, ⨅ (_ : next s τ i ≠ 1),
                  ((γ : EReal) * infiniteValue M γ i (next s τ i) +
                    ((M.r 0 s (act s τ) i : ℝ) : EReal))) =
                opt (fun i => (M.P 0 s (act s τ) i).toReal)
                  (fun i q => (γ : EReal) * infiniteValue M γ i q +
                    ((M.r 0 s (act s τ) i : ℝ) : EReal)) τ := by
          intro s τ hG
          exact hG 0 (fun _ => s) rfl (by simp [pathWeight])
        have hGood_succ : ∀ s τ, Good s τ → ∀ i, M.P 0 s (act s τ) i ≠ 0 → Good i (next s τ i) := by
          intro s τ hG i hpi t h h0 hw
          have hw' : pathWeight M (aug τ) (Fin.cons s h : Fin (t + 2) → S) ≠ 0 := by
            rw [hPW]
            refine mul_ne_zero ?_ ?_
            · rw [h0]; exact hpi
            · have : pathWeight M ((aug τ).tail s) h = pathWeight M (aug (next s τ i)) h := by
                unfold pathWeight
                refine Finset.prod_congr rfl (fun j _ => ?_)
                rw [hAgree_tail (aug τ) s τ (fun _ _ _ => rfl) i j (pathPrefix h j)
                  (by simp only [pathPrefix]; rw [← h0]; rfl)]
              rw [this]; exact hw
          have := hG (t + 1) (Fin.cons s h) rfl hw'
          have e1 : (Fin.cons s h : Fin (t + 2) → S) (Fin.last (t + 1)) = h (Fin.last t) := by
            rw [← Fin.succ_last, Fin.cons_succ]
          have e2 : policyLevel (fun _ => next) (t + 1) 0 τ (Fin.cons s h : Fin (t + 2) → S) =
              policyLevel (fun _ => next) t 0 (next s τ i) h := by
            simp only [policyLevel]
            have e3 : (Fin.cons s h : Fin (t + 2) → S) 1 = h 0 := Fin.cons_succ (α := fun _ => S) s h 0
            rw [e3, Fin.tail_cons, h0, hPL t (0 + 1) 0, Fin.cons_zero]
          rw [e1, e2] at this
          exact this
        -- main induction
        have Claim : ∀ T : ℕ, ∀ s τ, Good s τ → τ ∈ Set.Icc (0:ℝ) 1 → ∀ π : Policy S A,
            (∀ k (h : Fin (k + 1) → S), h 0 = s → π k h = aug τ k h) →
            ∀ x : ℝ, x + 2 * B * γ ^ T ≤ vr s τ → (x : EReal) ≤ quantile (L π s) τ := by
          intro T
          induction T with
          | zero =>
            intro s τ _ hτ π _ x hx
            have h1 := (hvrB s τ hτ).2
            have h2 := (QBound π s τ hτ).1
            simp only [pow_zero, mul_one] at hx
            exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) h2
          | succ T ih =>
            intro s τ hG hτ π hπ x hx
            have ha0 : π 0 (fun _ => s) = act s τ := hπ 0 _ rfl
            have hGn := hGood_now s τ hG
            have hL7 := L7 π s τ (next s τ) x
            rw [ha0] at hL7
            refine hL7 hGn.1 (fun i hpi hqi => ?_) hτ
            have hq : next s τ i ∈ Set.Icc (0:ℝ) 1 := hGn.1.1 i
            refine ih i (next s τ i) (hGood_succ s τ hG i hpi) hq (π.tail s)
              (hAgree_tail π s τ hπ i) _ ?_
            have key : infiniteValue M γ s τ ≤ (γ : EReal) * infiniteValue M γ i (next s τ i) +
                ((M.r 0 s (act s τ) i : ℝ) : EReal) := by
              have hvle := hv_le s τ hτ
              rw [← hGn.2] at hvle
              exact hvle.trans ((iInf_le _ i).trans (iInf_le _ hqi))
            rw [hvr s τ hτ, hvr i _ hq, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at key
            have e : (x - M.r 0 s (act s τ) i) / γ + 2 * B * γ ^ T =
                (x - M.r 0 s (act s τ) i + 2 * B * γ ^ (T + 1)) / γ := by
              field_simp; ring
            rw [e, div_le_iff₀ hγ₀]
            linarith
        have hπ₀adm : M.Admissible π₀ := by
          intro t h
          show act (h (Fin.last t)) _ ∈ M.adm t (h (Fin.last t))
          rw [ha t]; exact hadm _ _
        have hQ₀ : Q π₀ = infiniteValue M γ s₀ τ₀ := by
          refine le_antisymm ?_ ?_
          · exact le_iSup₂ (f := fun π (_ : M.Admissible π) => quantile ((trajectoryLaw M π s₀).map
              (fun w => ∑' k, γ ^ k * stepReward M π k w)) τ₀) π₀ hπ₀adm
          · rw [hvr s₀ τ₀ hτ₀]
            by_contra hlt
            push_neg at hlt
            obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
            rw [EReal.coe_lt_coe_iff] at hx2
            have hpos : 0 < (vr s₀ τ₀ - x) / (2 * B + 1) := div_pos (by linarith) (by linarith)
            obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hγ₁
            have hγn : 0 ≤ γ ^ n := pow_nonneg hγ₀.le n
            have hlt2 : x + 2 * B * γ ^ n ≤ vr s₀ τ₀ := by
              rw [lt_div_iff₀ (by linarith)] at hn
              nlinarith
            have := Claim n s₀ τ₀ hGood0 hτ₀ π₀ (fun _ _ _ => rfl) x hlt2
            exact absurd (lt_of_le_of_lt this hx1) (lt_irrefl _)
        refine ⟨hπ₀adm, fun π hπ => ?_, hQ₀⟩
        rw [hQ₀]
        exact le_iSup₂ (f := fun π (_ : M.Admissible π) => quantile ((trajectoryLaw M π s₀).map
          (fun w => ∑' k, γ ^ k * stepReward M π k w)) τ₀) π hπ
