-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_9_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:08:50.097913+00:00
-- url     : https://prove2.me/submissions/01fcab2a-36f2-424c-9348-069814d9c873

import Mathlib
import Definitions.hex_c2.hex_85.Def_BauerleRiederMDP_RegimeSwitching_IsUtilityFunction
import Definitions.hex_ba.hex_33.Def_BauerleRiederMDP_PDMDP_ControlFn
import Definitions.hex_7a.hex_28.Def_BauerleRiederMDP_PDMDP_RelaxedControl
import Definitions.hex_83.hex_9d.Def_BauerleRiederMDP_PDMDP_DecisionRule
import Definitions.hex_a6.hex_e3.Def_BauerleRiederMDP_PDMDP_StageModel
import Definitions.hex_4d.hex_ac.Def_BauerleRiederMDP_LQ_Supplement_JumpMarket
import Definitions.hex_2a.hex_1a.Def_BauerleRiederMDP_LQ_Supplement_Ufrac
import Definitions.hex_9f.hex_04.Def_BauerleRiederMDP_LQ_Supplement_JumpMarket_flow
import Definitions.hex_79.hex_64.Def_BauerleRiederMDP_LQ_Supplement_JumpMarket_relaxedStage
import Definitions.hex_08.hex_d5.Def_BauerleRiederMDP_LQ_Supplement_JumpMarket_stage
import Definitions.hex_1f.hex_15.Def_BauerleRiederMDP_LQ_Supplement_JumpMarket_Jinf
import Definitions.hex_42.hex_6b.Def_BauerleRiederMDP_LQ_Supplement_JMStrategy
import Definitions.hex_46.hex_cd.Def_BauerleRiederMDP_LQ_Supplement_JumpMarket_state
import Definitions.hex_e9.hex_e4.Def_BauerleRiederMDP_LQ_Supplement_JumpMarket_Vstrat
import Definitions.hex_12.hex_0b.Def_BauerleRiederMDP_LQ_Supplement_JumpMarket_V
import Definitions.hex_da.hex_0b.Def_BauerleRiederMDP_LQ_Supplement_markovJMStrategy
import Definitions.hex_1a.hex_03.Def_BauerleRiederMDP_LQ_Supplement_JumpMarket_Eset

open MeasureTheory
open BauerleRiederMDP.PDMDP
open BauerleRiederMDP.RegimeSwitching (IsUtilityFunction)

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 9.3.6** (uncontrolled drift) (Bäuerle & Rieder, *Markov Decision Processes with
Applications to Finance* (2011), Theorem 9.3.6, p.289, PDF 299, subsection "Uncontrolled Drift",
p.289). Let `ρ = μ_i` for all `i = 1, …, d`. If `U` is continuously differentiable and
`U′(x + u · Y)Y` is integrable for all `x > 0` and `‖u‖` small, then "invest all the money in the
bond" is optimal if and only if `𝔼Y ≤ 0`.

**Formalization Note.** The subsection's standing hypothesis `ρ = μ_i` for all `i` is a hypothesis.
`U` is a utility function on `[0, ∞)` with values in `ℝ_+`, continuously differentiable on
`(0, ∞)`; the integrability is required for `u` in the admissible set `U` with `‖u‖ < δ(x)`.
"Invest all the money in the bond" is the Markov strategy with fractions `0`; optimal means
`V_{f_*}(t, x) = V(t, x)` at every `(t, x) ∈ E`, `V` the supremum over all predictable strategies.
`𝔼Y ≤ 0` is componentwise. -/
theorem solution {d : ℕ} (Mk : JumpMarket d) (U : ℝ → ℝ)
    (hU : IsUtilityFunction U (Set.Ici 0)) (hU0 : ∀ x, 0 ≤ x → 0 ≤ U x)
    (hρ : ∀ i, Mk.μ i = Mk.ρ) (hC1 : ContDiffOn ℝ 1 U (Set.Ioi 0))
    (hint : ∀ x : ℝ, 0 < x → ∃ δ : ℝ, 0 < δ ∧ ∀ u : Ufrac d, ‖u.1‖ < δ →
      Integrable (fun y => deriv U (x + u.1 ⬝ᵥ y) • y) Mk.QY) :
    (∀ p ∈ Mk.Eset,
        Mk.Vstrat U (markovJMStrategy fun _ =>
          (⟨fun _ => ⟨0, fun _ => le_rfl, by simp⟩, measurable_const⟩ :
            DecisionRule (ℝ × ℝ) (Ufrac d))) p = Mk.V U p) ↔
      ∀ k, ∫ y, y k ∂Mk.QY ≤ 0 := by
        have hflow : ∀ (α : RelaxedControl (Ufrac d)) (x s : ℝ), Mk.flow α x s = x * Real.exp (Mk.ρ * s) := by
          intro α x s
          unfold JumpMarket.flow
          have : ∀ u : Ufrac d, (u.1 ⬝ᵥ fun k => Mk.μ k - Mk.ρ) = 0 := by
            intro u; simp [hρ]
          simp only [this, MeasureTheory.integral_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring_nf
        haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure Mk.lam) := ProbabilityTheory.isProbabilityMeasure_expMeasure Mk.lam_pos
        set ν : Measure (ℝ × (Fin d → ℝ)) := (ProbabilityTheory.expMeasure Mk.lam).prod Mk.QY with hν
        set P : Measure (ℕ → ℝ × (Fin d → ℝ)) := Measure.infinitePi fun _ : ℕ => ν with hP
        have hstep : ∀ (R : JMStrategy d) t x ω n, Mk.state R t x ω (n+1) =
            ((Mk.state R t x ω n).1 + (ω n).1, (Mk.state R t x ω n).2 * Real.exp (Mk.ρ * (ω n).1) *
              (1 + ((R n).1 ((ω n).1, ((fun j : Fin n => ω j), Mk.state R t x ω n))).1 ⬝ᵥ (ω n).2)) := by
          intro R t x ω n
          simp only [JumpMarket.state, hflow]
          rfl
        have hV : ∀ (R : JMStrategy d) (p : ℝ × ℝ), Mk.Vstrat U R p = ((∫⁻ ω, ENNReal.ofReal (U (
            (Mk.state R p.1 p.2 ω (sSup {n : ℕ | (Mk.state R p.1 p.2 ω n).1 ≤ Mk.T})).2 *
              Real.exp (Mk.ρ * (Mk.T - (Mk.state R p.1 p.2 ω (sSup {n : ℕ | (Mk.state R p.1 p.2 ω n).1 ≤ Mk.T})).1)))) ∂P : ENNReal) : EReal) := by
          intro R p
          simp only [JumpMarket.Vstrat, hflow]
          rfl
        set R0 : JMStrategy d := markovJMStrategy fun _ =>
                (⟨fun _ => ⟨0, fun _ => le_rfl, by simp⟩, measurable_const⟩ :
                  DecisionRule (ℝ × ℝ) (Ufrac d)) with hR0
        have hbond : ∀ p : ℝ × ℝ, Mk.Vstrat U R0 p = ((ENNReal.ofReal (U (p.2 * Real.exp (Mk.ρ * (Mk.T - p.1)))) : ENNReal) : EReal) := by
          intro p
          have hs : ∀ ω n, (Mk.state R0 p.1 p.2 ω n).2 = p.2 * Real.exp (Mk.ρ * ((Mk.state R0 p.1 p.2 ω n).1 - p.1)) := by
            intro ω n
            induction n with
            | zero => simp [JumpMarket.state]
            | succ n ih =>
              rw [hstep, ih]
              simp only [hR0, markovJMStrategy, zero_dotProduct, add_zero, mul_one]
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          rw [hV]
          congr 1
          have : ∀ ω, ENNReal.ofReal (U (
            (Mk.state R0 p.1 p.2 ω (sSup {n : ℕ | (Mk.state R0 p.1 p.2 ω n).1 ≤ Mk.T})).2 *
              Real.exp (Mk.ρ * (Mk.T - (Mk.state R0 p.1 p.2 ω (sSup {n : ℕ | (Mk.state R0 p.1 p.2 ω n).1 ≤ Mk.T})).1)))) = ENNReal.ofReal (U (p.2 * Real.exp (Mk.ρ * (Mk.T - p.1)))) := by
            intro ω
            rw [hs, mul_assoc, ← Real.exp_add]; ring_nf
          simp only [this, lintegral_const, measure_univ, mul_one]
        have hLHS : (∀ p ∈ Mk.Eset, Mk.Vstrat U R0 p = Mk.V U p) ↔ ∀ p ∈ Mk.Eset, ∀ R : JMStrategy d,
            Mk.Vstrat U R p ≤ Mk.Vstrat U R0 p := by
          constructor
          · intro h p hp R
            rw [h p hp]; exact le_iSup (fun R => Mk.Vstrat U R p) R
          · intro h p hp
            exact le_antisymm (le_iSup (fun R => Mk.Vstrat U R p) R0) (iSup_le (h p hp))
        rw [hLHS]
        let cons : (ℝ × (Fin d → ℝ)) × (ℕ → ℝ × (Fin d → ℝ)) → (ℕ → ℝ × (Fin d → ℝ)) :=
          fun q n => Nat.casesOn n q.1 q.2
        have hcons_meas : Measurable cons := by
          refine measurable_pi_lambda _ (fun n => ?_)
          cases n with
          | zero => exact measurable_fst
          | succ n => exact (measurable_pi_apply n).comp measurable_snd
        let consE : (ℝ × (Fin d → ℝ)) × (ℕ → ℝ × (Fin d → ℝ)) ≃ᵐ (ℕ → ℝ × (Fin d → ℝ)) :=
          { toFun := cons
            invFun := fun ω => (ω 0, fun n => ω (n+1))
            left_inv := fun q => rfl
            right_inv := fun ω => by funext n; cases n <;> rfl
            measurable_toFun := hcons_meas
            measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ (fun n => measurable_pi_apply (n+1))) }
        have hPeq : (ν.prod P).map consE = P := by
          refine Measure.eq_infinitePi _ (fun s t ht => ?_)
          classical
          obtain ⟨M, hM⟩ : ∃ M, s ⊆ Finset.range M := ⟨s.sup id + 1, fun i hi => by
            simp only [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
          let t' : ℕ → Set (ℝ × (Fin d → ℝ)) := fun i => if i ∈ s then t i else Set.univ
          have ht' : ∀ i, MeasurableSet (t' i) := fun i => by
            simp only [t']; split_ifs; exacts [ht i, MeasurableSet.univ]
          have h1 : Set.pi (↑s) t = Set.pi (↑(Finset.range (M+1))) t' := by
            ext ω; simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, t']
            constructor
            · intro h i _; split_ifs with hi; exacts [h i hi, trivial]
            · intro h i hi; have := h i (by have := hM hi; simp at this; omega); simpa [hi] using this
          have h2 : ∏ i ∈ s, ν (t i) = ∏ i ∈ Finset.range (M+1), ν (t' i) := by
            rw [← Finset.prod_subset (hM.trans (Finset.range_subset_range.2 (Nat.le_succ M)))]
            · exact Finset.prod_congr rfl (fun i hi => by simp [t', hi])
            · intro i _ hi; simp [t', hi]
          have h3 : consE ⁻¹' Set.pi (↑(Finset.range (M+1))) t' = t' 0 ×ˢ Set.pi (↑(Finset.range M)) (fun j => t' (j+1)) := by
            ext q
            simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_prod]
            constructor
            · intro h; exact ⟨h 0 (by omega), fun j hj => h (j+1) (by omega)⟩
            · intro h i hi; cases i with
              | zero => exact h.1
              | succ j => exact h.2 j (by omega)
          rw [h1, h2, Measure.map_apply consE.measurable (MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => ht' i)), h3,
            Measure.prod_prod, hP, Measure.infinitePi_pi _ (fun i _ => ht' (i+1)), Finset.prod_range_succ']
          ring
        have hshiftint : ∀ f : (ℕ → ℝ × (Fin d → ℝ)) → ENNReal, ∫⁻ ω, f ω ∂P = ∫⁻ q, f (cons q) ∂(ν.prod P) := by
          intro f
          calc ∫⁻ ω, f ω ∂P = ∫⁻ ω, f ω ∂((ν.prod P).map consE) := by rw [hPeq]
            _ = _ := lintegral_map_equiv f consE
        have hfincons : ∀ (n : ℕ) (a : ℝ × (Fin d → ℝ)), Measurable fun h : Fin n → ℝ × (Fin d → ℝ) => (Fin.cons a h : Fin (n+1) → ℝ × (Fin d → ℝ)) := by
          intro n a
          refine measurable_pi_lambda _ (fun i => ?_)
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]; exact measurable_const
          · simp only [Fin.cons_succ]; exact measurable_pi_apply j
        let shiftR : JMStrategy d → (ℝ × (Fin d → ℝ)) → JMStrategy d := fun R a n =>
          ⟨fun q => (R (n+1)).1 (q.1, ((Fin.cons a q.2.1 : Fin (n+1) → ℝ × (Fin d → ℝ)), q.2.2)),
            (R (n+1)).2.comp (measurable_fst.prodMk (((hfincons n a).comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))⟩
        have hshift : ∀ (R : JMStrategy d) t x (q : (ℝ × (Fin d → ℝ)) × (ℕ → ℝ × (Fin d → ℝ))) n,
            Mk.state R t x (cons q) (n+1) = Mk.state (shiftR R q.1) (Mk.state R t x (cons q) 1).1 (Mk.state R t x (cons q) 1).2 q.2 n := by
          intro R t x q n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [hstep, hstep (shiftR R q.1), ← ih]
            have hh : (fun j : Fin (n+1) => cons q ↑j) = Fin.cons q.1 (fun j : Fin n => q.2 ↑j) := by
              funext j; refine Fin.cases rfl (fun j => rfl) j
            rw [hh]
        have hmeas : ∀ (R : JMStrategy d) t x n, Measurable fun ω => Mk.state R t x ω n := by
          intro R t x n
          induction n with
          | zero => exact measurable_const
          | succ n ih =>
            simp only [hstep]
            have hA : Measurable fun ω : ℕ → ℝ × (Fin d → ℝ) => ((R n).1 ((ω n).1, ((fun j : Fin n => ω j), Mk.state R t x ω n))).1 :=
              measurable_subtype_coe.comp ((R n).2.comp ((measurable_pi_apply n).fst.prodMk
                ((measurable_pi_lambda _ (fun j => measurable_pi_apply _)).prodMk ih)))
            have hdot : Measurable fun ω : ℕ → ℝ × (Fin d → ℝ) => ((R n).1 ((ω n).1, ((fun j : Fin n => ω j), Mk.state R t x ω n))).1 ⬝ᵥ (ω n).2 :=
              (continuous_fst.dotProduct continuous_snd).measurable.comp (hA.prodMk (measurable_pi_apply n).snd)
            exact (ih.fst.add (measurable_pi_apply n).fst).prodMk
              ((ih.snd.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply n).fst))).mul
                (measurable_const.add hdot))
        have hexpI : ∀ a : ℝ, ProbabilityTheory.expMeasure Mk.lam (Set.Iic a) = ENNReal.ofReal (if 0 ≤ a then 1 - Real.exp (-(Mk.lam * a)) else 0) := by
          intro a
          rw [← ProbabilityTheory.lintegral_exponentialPDF_eq_antiDeriv Mk.lam_pos]
          show (volume.withDensity (ProbabilityTheory.gammaPDF 1 Mk.lam)) (Set.Iic a) = _
          rw [withDensity_apply _ measurableSet_Iic]
          rfl
        have hexpneg : ∀ᵐ s ∂(ProbabilityTheory.expMeasure Mk.lam), 0 ≤ s := by
          rw [ae_iff]
          show (volume.withDensity (ProbabilityTheory.gammaPDF 1 Mk.lam)) {a | ¬ 0 ≤ a} = 0
          have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
          rw [this, withDensity_apply _ measurableSet_Iio]
          exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl
        have hS0 : ∀ᵐ ω ∂P, ∀ j, 0 ≤ (ω j).1 := by
          rw [ae_all_iff]; intro j
          exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).quasiMeasurePreserving.ae
            ((measurePreserving_fst (μ := ProbabilityTheory.expMeasure Mk.lam) (ν := Mk.QY)).quasiMeasurePreserving.ae hexpneg)
        have hY1 : ∀ᵐ ω ∂P, ∀ j k, -1 < (ω j).2 k := by
          rw [ae_all_iff]; intro j
          exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).quasiMeasurePreserving.ae
            ((measurePreserving_snd (μ := ProbabilityTheory.expMeasure Mk.lam) (ν := Mk.QY)).quasiMeasurePreserving.ae Mk.QY_carried)
        have hbig : ∀ᵐ ω ∂P, ∃ j, Mk.T < (ω j).1 := by
          rw [ae_iff]
          have hq : ν {a | a.1 ≤ Mk.T} < 1 := by
            have : {a : ℝ × (Fin d → ℝ) | a.1 ≤ Mk.T} = Set.Iic Mk.T ×ˢ Set.univ := by ext; simp
            rw [hν, this, Measure.prod_prod, measure_univ, mul_one, hexpI, if_pos Mk.T_pos.le, ENNReal.ofReal_lt_one]
            have := Real.exp_pos (-(Mk.lam * Mk.T)); linarith
          have hle : ∀ N, P {ω | ¬ ∃ j, Mk.T < (ω j).1} ≤ (ν {a | a.1 ≤ Mk.T}) ^ N := by
            intro N
            calc P {ω | ¬ ∃ j, Mk.T < (ω j).1} ≤ P (Set.pi (↑(Finset.range N)) (fun _ => {a | a.1 ≤ Mk.T})) := by
                  apply measure_mono; intro ω hω; simp only [Set.mem_setOf_eq, not_exists, not_lt] at hω
                  simp only [Set.mem_pi, Finset.mem_coe, Set.mem_setOf_eq]; exact fun j _ => hω j
              _ = _ := by
                  rw [hP, Measure.infinitePi_pi _ (fun i _ => measurableSet_le measurable_fst measurable_const)]
                  simp
          exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) hle) bot_le
        have hid : Integrable (fun y : Fin d → ℝ => y) Mk.QY := ⟨aestronglyMeasurable_id, Mk.QY_moment⟩
        have hYi : ∀ k, Integrable (fun y : Fin d → ℝ => y k) Mk.QY := fun k =>
          hid.norm.mono' (measurable_pi_apply k).aestronglyMeasurable (ae_of_all _ fun y => norm_le_pi_norm y k)
        have hdotI : ∀ u : Ufrac d, Integrable (fun y : Fin d → ℝ => u.1 ⬝ᵥ y) Mk.QY := by
          intro u
          simp only [dotProduct]
          exact integrable_finset_sum _ (fun k _ => (hYi k).const_mul (u.1 k))
        have hdotpos : ∀ u : Ufrac d, ∀ y : Fin d → ℝ, (∀ k, -1 < y k) → 0 ≤ 1 + u.1 ⬝ᵥ y := by
          intro u y hy
          have h1 : ∑ k, u.1 k * (-1) ≤ u.1 ⬝ᵥ y := by
            simp only [dotProduct]
            exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hy k).le (u.2.1 k))
          have h2 : ∑ k, u.1 k * (-1) = - ∑ k, u.1 k := by simp
          linarith [u.2.2]
        have hkey : (∀ k, ∫ y, y k ∂Mk.QY ≤ 0) → ∀ (G : ℝ) (u : Ufrac d), ∫⁻ y, ENNReal.ofReal (G * (1 + u.1 ⬝ᵥ y)) ∂Mk.QY ≤ ENNReal.ofReal G := by
          intro hEY G u
          rcases le_or_gt 0 G with hG | hG
          · simp_rw [ENNReal.ofReal_mul hG]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            calc ENNReal.ofReal G * ∫⁻ y, ENNReal.ofReal (1 + u.1 ⬝ᵥ y) ∂Mk.QY
                = ENNReal.ofReal G * ENNReal.ofReal (∫ y, (1 + u.1 ⬝ᵥ y) ∂Mk.QY) := by
                  rw [ofReal_integral_eq_lintegral_ofReal (show Integrable (fun y => 1 + u.1 ⬝ᵥ y) Mk.QY from (integrable_const 1).add (hdotI u))]
                  filter_upwards [Mk.QY_carried] with y hy using hdotpos u y hy
              _ ≤ ENNReal.ofReal G * ENNReal.ofReal 1 := by
                  gcongr
                  rw [integral_add (integrable_const 1) (hdotI u)]
                  have hc : ∫ y, (1:ℝ) ∂Mk.QY = 1 := by simp
                  rw [hc]
                  simp only [dotProduct]
                  rw [integral_finset_sum _ (fun k _ => (hYi k).const_mul (u.1 k))]
                  have : ∑ k, ∫ y, u.1 k * y k ∂Mk.QY ≤ 0 := by
                    apply Finset.sum_nonpos; intro k _
                    rw [integral_const_mul]; exact mul_nonpos_of_nonneg_of_nonpos (u.2.1 k) (hEY k)
                  linarith
              _ = ENNReal.ofReal G := by simp
          · have : ∀ᵐ y ∂Mk.QY, ENNReal.ofReal (G * (1 + u.1 ⬝ᵥ y)) = 0 := by
              filter_upwards [Mk.QY_carried] with y hy
              rw [ENNReal.ofReal_eq_zero]
              exact mul_nonpos_of_nonpos_of_nonneg hG.le (hdotpos u y hy)
            rw [lintegral_congr_ae this]; simp
        have htime : ∀ (R : JMStrategy d) t x ω n, (Mk.state R t x ω n).1 = t + ∑ i ∈ Finset.range n, (ω i).1 := by
          intro R t x ω n
          induction n with
          | zero => simp [JumpMarket.state]
          | succ n ih => rw [hstep, ih, Finset.sum_range_succ]; ring
        have h0 : ∀ (q : (ℝ × (Fin d → ℝ)) × (ℕ → ℝ × (Fin d → ℝ))), (fun j : Fin 0 => cons q ↑j) = Fin.elim0 := fun q => funext (fun j => j.elim0)
        have hstate1 : ∀ (R : JMStrategy d) t x q, Mk.state R t x (cons q) 1 = (t + q.1.1, x * Real.exp (Mk.ρ * q.1.1) *
            (1 + ((R 0).1 (q.1.1, (Fin.elim0, (t, x)))).1 ⬝ᵥ q.1.2)) := by
          intro R t x q
          rw [hstep, h0]; rfl
        classical
        let g : JMStrategy d → ℝ → ℝ → (ℕ → ℝ × (Fin d → ℝ)) → ℕ → ENNReal := fun R t x ω n =>
          ENNReal.ofReal ((Mk.state R t x ω n).2 * Real.exp (Mk.ρ * (Mk.T - (Mk.state R t x ω n).1)))
        let b : JMStrategy d → ℝ → ℝ → (ℕ → ℝ × (Fin d → ℝ)) → ℕ → Prop := fun R t x ω n =>
          ∀ j ≤ n, (Mk.state R t x ω j).1 ≤ Mk.T
        let W : JMStrategy d → ℝ → ℝ → (ℕ → ℝ × (Fin d → ℝ)) → ℕ → ENNReal := fun R t x ω N =>
          (∑ n ∈ Finset.range N, if b R t x ω n ∧ ¬ b R t x ω (n+1) then g R t x ω n else 0) +
            if b R t x ω N then g R t x ω N else 0
        have hb0 : ∀ R t x ω, b R t x ω 0 ↔ t ≤ Mk.T := by
          intro R t x ω; simp only [b, Nat.le_zero, forall_eq]; rfl
        have hbcons : ∀ R t x q n, b R t x (cons q) (n+1) ↔ t ≤ Mk.T ∧
            b (shiftR R q.1) (Mk.state R t x (cons q) 1).1 (Mk.state R t x (cons q) 1).2 q.2 n := by
          intro R t x q n
          simp only [b]
          constructor
          · intro h
            refine ⟨h 0 (Nat.zero_le _), fun j hj => ?_⟩
            rw [← hshift]; exact h (j+1) (by omega)
          · rintro ⟨h1, h2⟩ j hj
            cases j with
            | zero => exact h1
            | succ j => rw [hshift]; exact h2 j (by omega)
        have hgcons : ∀ R t x q n, g R t x (cons q) (n+1) =
            g (shiftR R q.1) (Mk.state R t x (cons q) 1).1 (Mk.state R t x (cons q) 1).2 q.2 n := by
          intro R t x q n; simp only [g]; rw [hshift]
        have hW : (∀ k, ∫ y, y k ∂Mk.QY ≤ 0) → ∀ N R t x, ∫⁻ ω, W R t x ω N ∂P ≤
            if t ≤ Mk.T then ENNReal.ofReal (x * Real.exp (Mk.ρ * (Mk.T - t))) else 0 := by
          intro hEY N
          induction N with
          | zero =>
            intro R t x
            have : ∀ ω, W R t x ω 0 = if t ≤ Mk.T then ENNReal.ofReal (x * Real.exp (Mk.ρ * (Mk.T - t))) else 0 := by
              intro ω; simp only [W, Finset.range_zero, Finset.sum_empty, zero_add]; rw [if_congr (hb0 R t x ω) rfl rfl]; rfl
            simp only [this, lintegral_const, measure_univ, mul_one, le_refl]
          | succ N ih =>
            intro R t x
            by_cases ht : t ≤ Mk.T
            · rw [if_pos ht, hshiftint]
              set G := x * Real.exp (Mk.ρ * (Mk.T - t)) with hG
              let uf : ℝ → Ufrac d := fun s => (R 0).1 (s, (Fin.elim0, (t, x)))
              have hpt : ∀ q, W R t x (cons q) (N+1) = (if Mk.T < t + q.1.1 then ENNReal.ofReal G else 0) +
                  W (shiftR R q.1) (t + q.1.1) (x * Real.exp (Mk.ρ * q.1.1) * (1 + (uf q.1.1).1 ⬝ᵥ q.1.2)) q.2 N := by
                intro q
                simp only [W]
                rw [Finset.sum_range_succ']
                simp only [hbcons, hgcons, hb0, ht, true_and]
                rw [hstate1]
                have hb0' := hb0 (shiftR R q.1) (t + q.1.1) (x * Real.exp (Mk.ρ * q.1.1) * (1 + (uf q.1.1).1 ⬝ᵥ q.1.2)) q.2
                have hg0 : g R t x (cons q) 0 = ENNReal.ofReal G := rfl
                simp only [hb0', hg0, not_le]
                ring
              simp_rw [hpt]
              have hexp : ∀ s, Real.exp (Mk.ρ * s) * Real.exp (Mk.ρ * (Mk.T - (t + s))) = Real.exp (Mk.ρ * (Mk.T - t)) := by
                intro s; rw [← Real.exp_add]; ring_nf
              calc ∫⁻ q, ((if Mk.T < t + q.1.1 then ENNReal.ofReal G else 0) +
                    W (shiftR R q.1) (t + q.1.1) (x * Real.exp (Mk.ρ * q.1.1) * (1 + (uf q.1.1).1 ⬝ᵥ q.1.2)) q.2 N) ∂(ν.prod P)
                  ≤ ∫⁻ a, ∫⁻ ω', ((if Mk.T < t + a.1 then ENNReal.ofReal G else 0) +
                    W (shiftR R a) (t + a.1) (x * Real.exp (Mk.ρ * a.1) * (1 + (uf a.1).1 ⬝ᵥ a.2)) ω' N) ∂P ∂ν :=
                    lintegral_prod_le _
                _ = ∫⁻ a, ((if Mk.T < t + a.1 then ENNReal.ofReal G else 0) + ∫⁻ ω',
                    W (shiftR R a) (t + a.1) (x * Real.exp (Mk.ρ * a.1) * (1 + (uf a.1).1 ⬝ᵥ a.2)) ω' N ∂P) ∂ν := by
                    congr 1; funext a
                    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
                _ ≤ ∫⁻ a, ((if Mk.T < t + a.1 then ENNReal.ofReal G else 0) +
                    (if t + a.1 ≤ Mk.T then ENNReal.ofReal (x * Real.exp (Mk.ρ * a.1) * (1 + (uf a.1).1 ⬝ᵥ a.2) *
                      Real.exp (Mk.ρ * (Mk.T - (t + a.1)))) else 0)) ∂ν := by
                    apply lintegral_mono; intro a
                    dsimp only
                    exact add_le_add le_rfl (ih _ _ _)
                _ ≤ ∫⁻ s, ∫⁻ y, ((if Mk.T < t + s then ENNReal.ofReal G else 0) +
                    (if t + s ≤ Mk.T then ENNReal.ofReal (x * Real.exp (Mk.ρ * s) * (1 + (uf s).1 ⬝ᵥ y) *
                      Real.exp (Mk.ρ * (Mk.T - (t + s)))) else 0)) ∂Mk.QY ∂(ProbabilityTheory.expMeasure Mk.lam) := by
                    rw [hν]; exact lintegral_prod_le _
                _ ≤ ∫⁻ s, ENNReal.ofReal G ∂(ProbabilityTheory.expMeasure Mk.lam) := by
                    apply lintegral_mono; intro s
                    by_cases hs : t + s ≤ Mk.T
                    · have hs' : ¬ Mk.T < t + s := not_lt.2 hs
                      simp only [hs, hs', if_true, if_false, zero_add]
                      have : ∀ y : Fin d → ℝ, x * Real.exp (Mk.ρ * s) * (1 + (uf s).1 ⬝ᵥ y) * Real.exp (Mk.ρ * (Mk.T - (t + s)))
                          = G * (1 + (uf s).1 ⬝ᵥ y) := by
                        intro y; rw [hG, ← hexp s]; ring
                      simp_rw [this]
                      exact hkey hEY G (uf s)
                    · have hs' : Mk.T < t + s := not_le.1 hs
                      simp only [hs, hs', if_true, if_false, add_zero, lintegral_const, measure_univ, mul_one, le_refl]
                _ = ENNReal.ofReal G := by simp
            · have hbf : ∀ ω n, ¬ b R t x ω n := fun ω n h => ht (h 0 (Nat.zero_le _))
              simp [W, hbf, ht]
        have hgood : ∀ (R : JMStrategy d) t x (ω : ℕ → ℝ × (Fin d → ℝ)), 0 ≤ t → t ≤ Mk.T → (∀ j, 0 ≤ (ω j).1) → (∃ j, Mk.T < (ω j).1) →
            (∀ n, b R t x ω n ↔ n ≤ sSup {n : ℕ | (Mk.state R t x ω n).1 ≤ Mk.T}) ∧
            (Mk.state R t x ω (sSup {n : ℕ | (Mk.state R t x ω n).1 ≤ Mk.T})).1 ≤ Mk.T := by
          intro R t x ω ht0 htT hS hj
          obtain ⟨j, hj⟩ := hj
          have hmono : Monotone (fun n => (Mk.state R t x ω n).1) := by
            apply monotone_nat_of_le_succ; intro n
            simp only [hstep]; linarith [hS n]
          have hbdd : BddAbove {n : ℕ | (Mk.state R t x ω n).1 ≤ Mk.T} := by
            refine ⟨j, fun n hn => ?_⟩
            by_contra hjn
            simp only [Set.mem_setOf_eq] at hn
            rw [htime] at hn
            have : (ω j).1 ≤ ∑ i ∈ Finset.range n, (ω i).1 :=
              Finset.single_le_sum (fun i _ => hS i) (Finset.mem_range.2 (by omega))
            linarith
          have hne : ({n : ℕ | (Mk.state R t x ω n).1 ≤ Mk.T}).Nonempty := ⟨0, htT⟩
          have hK := Nat.sSup_mem hne hbdd
          refine ⟨fun n => ⟨fun h => le_csSup hbdd (h n le_rfl), fun h i hi => le_trans (hmono (hi.trans h)) hK⟩, hK⟩
        have hWeq : ∀ (R : JMStrategy d) t x (ω : ℕ → ℝ × (Fin d → ℝ)) (K : ℕ), (∀ n, b R t x ω n ↔ n ≤ K) →
            ∀ N, K ≤ N → W R t x ω N = g R t x ω K := by
          intro R t x ω K hK N hN
          simp only [W, hK]
          have : ∀ n, (n ≤ K ∧ ¬ n + 1 ≤ K) ↔ n = K := by intro n; omega
          simp only [this, Finset.sum_ite_eq', Finset.mem_range]
          rcases eq_or_lt_of_le hN with h | h
          · subst h; simp
          · simp [h, show ¬ N ≤ K by omega]
        have hbmeas : ∀ (R : JMStrategy d) t x n, MeasurableSet {ω | b R t x ω n} := by
          intro R t x n
          simp only [b]
          refine measurableSet_setOf.2 (Measurable.forall fun j => Measurable.imp measurable_const ?_)
          exact measurableSet_setOf.1 (measurableSet_le (hmeas R t x j).fst measurable_const)
        have hgmeas : ∀ (R : JMStrategy d) t x n, Measurable fun ω => g R t x ω n := by
          intro R t x n
          exact ENNReal.measurable_ofReal.comp ((hmeas R t x n).snd.mul
            (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub (hmeas R t x n).fst))))
        have hWmeas : ∀ (R : JMStrategy d) t x N, Measurable fun ω => W R t x ω N := by
          intro R t x N
          refine Measurable.add (Finset.measurable_sum _ fun n _ => ?_) ?_
          · exact Measurable.ite ((hbmeas R t x n).inter (hbmeas R t x (n+1)).compl) (hgmeas R t x n) measurable_const
          · exact Measurable.ite (hbmeas R t x N) (hgmeas R t x N) measurable_const
        have hEX : (∀ k, ∫ y, y k ∂Mk.QY ≤ 0) → ∀ (R : JMStrategy d) t x, 0 ≤ t → t ≤ Mk.T →
            ∫⁻ ω, ENNReal.ofReal ((Mk.state R t x ω (sSup {n : ℕ | (Mk.state R t x ω n).1 ≤ Mk.T})).2 *
              Real.exp (Mk.ρ * (Mk.T - (Mk.state R t x ω (sSup {n : ℕ | (Mk.state R t x ω n).1 ≤ Mk.T})).1))) ∂P
            ≤ ENNReal.ofReal (x * Real.exp (Mk.ρ * (Mk.T - t))) := by
          intro hEY R t x ht0 htT
          calc _ = ∫⁻ ω, Filter.liminf (fun N => W R t x ω N) Filter.atTop ∂P := by
                apply lintegral_congr_ae
                filter_upwards [hS0, hbig] with ω h1 h2
                obtain ⟨hK, -⟩ := hgood R t x ω ht0 htT h1 h2
                rw [Filter.liminf_congr (Filter.eventually_atTop.2 ⟨_, hWeq R t x ω _ hK⟩), Filter.liminf_const]
            _ ≤ Filter.liminf (fun N => ∫⁻ ω, W R t x ω N ∂P) Filter.atTop := lintegral_liminf_le (hWmeas R t x)
            _ ≤ _ := by
                apply Filter.liminf_le_of_frequently_le'
                apply Filter.Frequently.of_forall
                intro N
                have := hW hEY N R t x
                rwa [if_pos htT] at this
        have hconc : ConcaveOn ℝ (Set.Ici 0) U := hU.2.1.concaveOn
        have hdiff : ∀ c : ℝ, 0 < c → DifferentiableAt ℝ U c := fun c hc =>
          (hC1.differentiableOn one_ne_zero c hc).differentiableAt (Ioi_mem_nhds hc)
        have hsup : ∀ c : ℝ, 0 < c → ∀ y : ℝ, 0 ≤ y → U y ≤ U c + deriv U c * (y - c) := by
          intro c hc y hy
          rcases lt_trichotomy y c with h | h | h
          · have := hconc.deriv_le_slope (Set.mem_Ici.2 hy) (Set.mem_Ici.2 hc.le) h (hdiff c hc)
            rw [slope_def_field, le_div_iff₀ (by linarith)] at this
            linarith
          · subst h; simp
          · have := hconc.slope_le_deriv (Set.mem_Ici.2 hc.le) (Set.mem_Ici.2 hy) h (hdiff c hc)
            rw [slope_def_field, div_le_iff₀ (by linarith)] at this
            linarith
        have hDpos : ∀ c : ℝ, 0 < c → 0 ≤ deriv U c := by
          intro c hc
          have h1 := hsup c hc (c + 1) (by linarith)
          have h2 := hU.1 (Set.mem_Ici.2 hc.le) (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ c + 1)) (by linarith : c < c + 1)
          nlinarith
        have hJensen : ∀ (F : (ℕ → ℝ × (Fin d → ℝ)) → ℝ) (c : ℝ), 0 < c → (∀ᵐ ω ∂P, 0 ≤ F ω) →
            ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal c → ∫⁻ ω, ENNReal.ofReal (U (F ω)) ∂P ≤ ENNReal.ofReal (U c) := by
          intro F c hc hF hint'
          set D := deriv U c
          have hD := hDpos c hc
          apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := D * c))
          calc ∫⁻ ω, ENNReal.ofReal (U (F ω)) ∂P + ENNReal.ofReal (D * c)
              = ∫⁻ ω, (ENNReal.ofReal (U (F ω)) + ENNReal.ofReal (D * c)) ∂P := by
                rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
            _ ≤ ∫⁻ ω, (ENNReal.ofReal (U c) + ENNReal.ofReal D * ENNReal.ofReal (F ω)) ∂P := by
                apply lintegral_mono_ae
                filter_upwards [hF] with ω hω
                rw [← ENNReal.ofReal_add (hU0 _ hω) (mul_nonneg hD hc.le), ← ENNReal.ofReal_mul hD,
                  ← ENNReal.ofReal_add (hU0 _ hc.le) (mul_nonneg hD hω)]
                apply ENNReal.ofReal_le_ofReal
                have := hsup c hc (F ω) hω
                linarith
            _ = ENNReal.ofReal (U c) + ENNReal.ofReal D * ∫⁻ ω, ENNReal.ofReal (F ω) ∂P := by
                rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            _ ≤ ENNReal.ofReal (U c) + ENNReal.ofReal D * ENNReal.ofReal c := by gcongr
            _ = ENNReal.ofReal (U c) + ENNReal.ofReal (D * c) := by rw [ENNReal.ofReal_mul hD]
        simp only [hbond]
        simp only [hV, EReal.coe_ennreal_le_coe_ennreal_iff]
        have hanti : ∀ a b : ℝ, 0 < a → a ≤ b → deriv U b ≤ deriv U a := by
          intro a b ha hab
          rcases eq_or_lt_of_le hab with h | h
          · rw [h]
          · have h1 := hconc.deriv_le_slope (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 (by linarith)) h (hdiff b (by linarith))
            have h2 := hconc.slope_le_deriv (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 (by linarith)) h (hdiff a ha)
            linarith
        have hD1 : 0 < deriv U 1 := by
          have h1 := hsup 1 one_pos 2 (by norm_num)
          have h2 := hU.1 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (1:ℝ) < 2)
          linarith
        have hfmeas : ∀ (k : Fin d) (e : ℝ), Measurable (fun y : Fin d → ℝ => deriv U (1 + e * y k) * y k) := fun k e =>
          ((measurable_deriv U).comp (measurable_const.add (measurable_const.mul (measurable_pi_apply k)))).mul (measurable_pi_apply k)
        have hexe : ∀ k : Fin d, 0 < ∫ y, y k ∂Mk.QY → ∃ e : ℝ, 0 < e ∧ e ≤ 1/2 ∧
            Integrable (fun y => deriv U (1 + e * y k) * y k) Mk.QY ∧ 0 < ∫ y, deriv U (1 + e * y k) * y k ∂Mk.QY := by
          intro k hk
          obtain ⟨δ, hδ, hδint⟩ := hint 1 one_pos
          set e0 := min (1/2 : ℝ) (δ/2) with he0
          have he0pos : 0 < e0 := lt_min (by norm_num) (by linarith)
          have he0half : e0 ≤ 1/2 := min_le_left _ _
          have he0δ : e0 < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          have hfi : ∀ e, 0 ≤ e → e ≤ e0 → Integrable (fun y => deriv U (1 + e * y k) * y k) Mk.QY := by
            intro e he1 he2
            let u : Ufrac d := ⟨Pi.single k e, fun i => by
                by_cases h : i = k
                · subst h; simp [he1]
                · simp [Pi.single_apply, h], by
                rw [Finset.sum_pi_single']; simp; linarith⟩
            have hu : ‖u.1‖ < δ := by
              rw [pi_norm_lt_iff hδ]; intro i
              by_cases h : i = k
              · subst h; simp [u, abs_of_nonneg he1]; linarith
              · simp [u, Pi.single_apply, h, hδ]
            have := hδint u hu
            refine this.norm.mono' (hfmeas k e).aestronglyMeasurable (ae_of_all _ fun y => ?_)
            have h1 := norm_le_pi_norm (deriv U (1 + u.1 ⬝ᵥ y) • y) k
            have hd : u.1 ⬝ᵥ y = e * y k := single_dotProduct (v := y) e k
            rw [hd]
            simp only [Pi.smul_apply, smul_eq_mul] at h1
            rw [hd] at h1
            exact h1
          have hcont : ContinuousAt (deriv U) 1 :=
            (hC1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt (Ioi_mem_nhds one_pos)
          have hlim := tendsto_integral_of_dominated_convergence
            (F := fun (n : ℕ) (y : Fin d → ℝ) => deriv U (1 + e0 / n * y k) * y k)
            (f := fun y => deriv U 1 * y k) (μ := Mk.QY)
            (fun y => ‖deriv U (1 + e0 * y k) * y k‖ + deriv U 1 * ‖y k‖)
            (fun n => (hfmeas k _).aestronglyMeasurable)
            ((hfi e0 he0pos.le le_rfl).norm.add ((hYi k).norm.const_mul _))
            (fun n => by
              filter_upwards [Mk.QY_carried] with y hy
              have hy := hy k
              have hen : 0 ≤ e0 / n ∧ e0 / n ≤ e0 := by
                rcases Nat.eq_zero_or_pos n with h | h
                · subst h; simp [he0pos.le]
                · exact ⟨div_nonneg he0pos.le (Nat.cast_nonneg _), div_le_self he0pos.le (by exact_mod_cast h)⟩
              rcases le_or_gt 0 (y k) with hy0 | hy0
              · have hz : 1 ≤ 1 + e0 / n * y k := by nlinarith
                have h1 := hanti 1 _ one_pos hz
                have h2 := hDpos _ (by linarith : (0:ℝ) < 1 + e0 / n * y k)
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2, Real.norm_eq_abs (y k)]
                have : deriv U (1 + e0 / n * y k) * |y k| ≤ deriv U 1 * |y k| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
                linarith [norm_nonneg (deriv U (1 + e0 * y k) * y k)]
              · have hz0 : 0 < 1 + e0 * y k := by nlinarith
                have hz : 1 + e0 * y k ≤ 1 + e0 / n * y k := by nlinarith
                have h1 := hanti _ _ hz0 hz
                have h2 := hDpos _ (by linarith : (0:ℝ) < 1 + e0 / n * y k)
                have h3 := hDpos _ hz0
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
                have : deriv U (1 + e0 / n * y k) * |y k| ≤ deriv U (1 + e0 * y k) * |y k| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
                have : 0 ≤ deriv U 1 * ‖y k‖ := mul_nonneg hD1.le (norm_nonneg _)
                linarith)
            (ae_of_all _ fun y => by
              have : Filter.Tendsto (fun n : ℕ => 1 + e0 / n * y k) Filter.atTop (nhds (1 + 0 * y k)) :=
                tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat e0).mul_const _)
              simp only [zero_mul, add_zero] at this
              exact (hcont.tendsto.comp this).mul_const _)
          have hpos : 0 < ∫ y, deriv U 1 * y k ∂Mk.QY := by
            rw [integral_const_mul]; exact mul_pos hD1 hk
          obtain ⟨n, hn1, hn2⟩ := ((hlim.eventually (lt_mem_nhds hpos)).and (Filter.eventually_ge_atTop 1)).exists
          have hnpos : (0:ℝ) < n := by exact_mod_cast hn2
          refine ⟨e0 / n, div_pos he0pos hnpos, (div_le_self he0pos.le (by exact_mod_cast hn2)).trans he0half,
            hfi _ (div_pos he0pos hnpos).le (div_le_self he0pos.le (by exact_mod_cast hn2)), hn1⟩
        constructor
        · intro hopt k
          by_contra hk; push_neg at hk
          obtain ⟨e, he0, he1, hei, hepos⟩ := hexe k hk
          set x0 := Real.exp (-(Mk.ρ * Mk.T)) with hx0def
          have hx0 : x0 * Real.exp (Mk.ρ * Mk.T) = 1 := by rw [hx0def, ← Real.exp_add]; simp
          let uε : Ufrac d := ⟨Pi.single k e, fun i => by
                by_cases h : i = k
                · subst h; simp [he0.le]
                · simp [Pi.single_apply, h], by
                rw [Finset.sum_pi_single']; simp; linarith⟩
          let u0 : Ufrac d := ⟨0, fun _ => le_rfl, by simp⟩
          let Rε : JMStrategy d := fun n => ⟨fun _ => if n = 0 then uε else u0, measurable_const⟩
          have hRε : ∀ n q, (Rε n).1 q = if n = 0 then uε else u0 := fun n q => rfl
          have hst : ∀ ω n, (Mk.state Rε 0 x0 ω n).2 = x0 * Real.exp (Mk.ρ * (Mk.state Rε 0 x0 ω n).1) *
              (if n = 0 then 1 else 1 + e * (ω 0).2 k) := by
            intro ω n
            induction n with
            | zero => simp [JumpMarket.state]
            | succ n ih =>
              rw [hstep, ih, hRε]
              rcases Nat.eq_zero_or_pos n with h | h
              · subst h
                have hd : uε.1 ⬝ᵥ (ω 0).2 = e * (ω 0).2 k := single_dotProduct (v := (ω 0).2) e k
                simp only [↓reduceIte, Nat.add_one_ne_zero, hd, JumpMarket.state]
                rw [zero_add]; simp only [mul_zero, Real.exp_zero, mul_one]
              · have hn : n ≠ 0 := by omega
                simp only [hn, ↓reduceIte, Nat.add_one_ne_zero, u0, zero_dotProduct, add_zero, mul_one]
                rw [mul_add Mk.ρ, Real.exp_add]; ring
          have h := hopt (0, x0) ⟨⟨le_rfl, Mk.T_pos.le⟩, (Real.exp_pos _).le⟩ Rε
          simp only [sub_zero, hx0] at h
          let G : ℝ × (Fin d → ℝ) → ℝ := fun a => U 1 + (Set.Iic Mk.T).indicator 1 a.1 * (e * (deriv U (1 + e * a.2 k) * a.2 k))
          have hLF : ∀ᵐ ω ∂P, ENNReal.ofReal (G (ω 0)) ≤ ENNReal.ofReal (U (
              (Mk.state Rε 0 x0 ω (sSup {n : ℕ | (Mk.state Rε 0 x0 ω n).1 ≤ Mk.T})).2 *
              Real.exp (Mk.ρ * (Mk.T - (Mk.state Rε 0 x0 ω (sSup {n : ℕ | (Mk.state Rε 0 x0 ω n).1 ≤ Mk.T})).1)))) := by
            filter_upwards [hS0, hbig, hY1] with ω h1 h2 h3
            obtain ⟨hK, -⟩ := hgood Rε 0 x0 ω le_rfl Mk.T_pos.le h1 h2
            apply ENNReal.ofReal_le_ofReal
            have hcancel : ∀ a c : ℝ, x0 * Real.exp (Mk.ρ * a) * c * Real.exp (Mk.ρ * (Mk.T - a)) = c := by
              intro a c
              have : Real.exp (Mk.ρ * a) * Real.exp (Mk.ρ * (Mk.T - a)) = Real.exp (Mk.ρ * Mk.T) := by
                rw [← Real.exp_add]; ring_nf
              calc x0 * Real.exp (Mk.ρ * a) * c * Real.exp (Mk.ρ * (Mk.T - a))
                  = c * (x0 * (Real.exp (Mk.ρ * a) * Real.exp (Mk.ρ * (Mk.T - a)))) := by ring
                _ = c := by rw [this, hx0, mul_one]
            rw [hst, hcancel]
            have hb1 : b Rε 0 x0 ω 1 ↔ (ω 0).1 ≤ Mk.T := by
              simp only [b]
              constructor
              · intro hb; have := hb 1 le_rfl; rw [hstep] at this; simpa [JumpMarket.state] using this
              · intro hb j hj
                rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
                · exact Mk.T_pos.le
                · rw [hstep]; simpa [JumpMarket.state] using hb
            by_cases hS : (ω 0).1 ≤ Mk.T
            · have hK1 : 1 ≤ sSup {n : ℕ | (Mk.state Rε 0 x0 ω n).1 ≤ Mk.T} := (hK 1).1 (hb1.2 hS)
              have hK0 : sSup {n : ℕ | (Mk.state Rε 0 x0 ω n).1 ≤ Mk.T} ≠ 0 := by omega
              rw [if_neg hK0]
              simp only [G, Set.indicator_of_mem (Set.mem_Iic.2 hS), Pi.one_apply, one_mul]
              have hY := h3 0 k
              have hz : 0 < 1 + e * (ω 0).2 k := by nlinarith
              have := hsup _ hz 1 zero_le_one
              nlinarith
            · have hK0 : sSup {n : ℕ | (Mk.state Rε 0 x0 ω n).1 ≤ Mk.T} = 0 := by
                by_contra hne
                exact hS (hb1.1 ((hK 1).2 (by omega)))
              rw [if_pos hK0]
              simp only [G, Set.indicator_of_notMem (show (ω 0).1 ∉ Set.Iic Mk.T from hS), zero_mul, add_zero, le_refl]
          have hindI : Integrable ((Set.Iic Mk.T).indicator (1 : ℝ → ℝ)) (ProbabilityTheory.expMeasure Mk.lam) :=
            (integrable_const (1:ℝ)).indicator measurableSet_Iic
          have hGi : Integrable G ν := by
            rw [hν]
            exact (integrable_const _).add (Integrable.mul_prod (f := (Set.Iic Mk.T).indicator (1 : ℝ → ℝ))
              (g := fun y : Fin d → ℝ => e * (deriv U (1 + e * y k) * y k)) hindI (hei.const_mul e))
          have hmapP : P.map (fun ω => ω 0) = ν := by rw [hP]; exact Measure.infinitePi_map_eval _ 0
          have hGP : ∫ ω, G (ω 0) ∂P = ∫ a, G a ∂ν := by
            rw [← integral_map (measurable_pi_apply 0).aemeasurable (by rw [hmapP]; exact hGi.aestronglyMeasurable), hmapP]
          have hGPi : Integrable (fun ω => G (ω 0)) P := by
            rw [← hmapP] at hGi; exact hGi.comp_measurable (measurable_pi_apply 0)
          have hpT : 0 < (ProbabilityTheory.expMeasure Mk.lam).real (Set.Iic Mk.T) := by
            have hlt : Real.exp (-(Mk.lam * Mk.T)) < 1 := by
              have := Real.exp_lt_exp.2 (show -(Mk.lam * Mk.T) < 0 by nlinarith [Mk.lam_pos, Mk.T_pos]); simpa using this
            rw [measureReal_def, hexpI, if_pos Mk.T_pos.le, ENNReal.toReal_ofReal (by linarith)]
            linarith
          have hGint : ∫ a, G a ∂ν = U 1 + (ProbabilityTheory.expMeasure Mk.lam).real (Set.Iic Mk.T) *
              (e * ∫ y, deriv U (1 + e * y k) * y k ∂Mk.QY) := by
            simp only [G]
            rw [hν, integral_add (integrable_const _) (Integrable.mul_prod (f := (Set.Iic Mk.T).indicator (1 : ℝ → ℝ))
              (g := fun y : Fin d → ℝ => e * (deriv U (1 + e * y k) * y k)) hindI (hei.const_mul e)), integral_const,
              integral_prod_mul (f := (Set.Iic Mk.T).indicator (1 : ℝ → ℝ)) (g := fun y : Fin d → ℝ => e * (deriv U (1 + e * y k) * y k)),
              integral_indicator_one measurableSet_Iic, integral_const_mul]
            simp
          have hlt : U 1 < ∫ ω, G (ω 0) ∂P := by
            rw [hGP, hGint]; have := mul_pos hpT (mul_pos he0 hepos); linarith
          have hfin : ENNReal.ofReal (U 1) < ENNReal.ofReal (U 1) :=
            calc ENNReal.ofReal (U 1) < ENNReal.ofReal (∫ ω, G (ω 0) ∂P) :=
                  (ENNReal.ofReal_lt_ofReal_iff (by linarith [hU0 1 zero_le_one])).2 hlt
              _ ≤ ∫⁻ ω, ENNReal.ofReal (G (ω 0)) ∂P := by
                  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hGPi]
                  calc _ ≤ ENNReal.ofReal ((∫⁻ ω, ENNReal.ofReal (G (ω 0)) ∂P).toReal) :=
                        ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)
                    _ ≤ _ := ENNReal.ofReal_toReal_le
              _ ≤ _ := lintegral_mono_ae hLF
              _ ≤ _ := h
          exact lt_irrefl _ hfin
        · intro hEY p hp R
          obtain ⟨t, x⟩ := p
          obtain ⟨⟨ht0, htT⟩, hx⟩ := hp
          simp only at ht0 htT hx ⊢
          rcases eq_or_lt_of_le hx with hx0 | hxpos
          · subst hx0
            have hzero : ∀ ω n, (Mk.state R t 0 ω n).2 = 0 := by
              intro ω n
              induction n with
              | zero => rfl
              | succ n ih => rw [hstep]; simp [ih]
            simp [hzero]
          · have hpos : ∀ ω : ℕ → ℝ × (Fin d → ℝ), (∀ j k, -1 < (ω j).2 k) → ∀ n, 0 ≤ (Mk.state R t x ω n).2 := by
              intro ω hω n
              induction n with
              | zero => exact hx
              | succ n ih =>
                rw [hstep]
                exact mul_nonneg (mul_nonneg ih (Real.exp_pos _).le) (hdotpos _ _ (hω n))
            apply hJensen _ _ (mul_pos hxpos (Real.exp_pos _))
            · filter_upwards [hY1] with ω hω
              exact mul_nonneg (hpos ω hω _) (Real.exp_pos _).le
            · exact hEX hEY R t x ht0 htT
