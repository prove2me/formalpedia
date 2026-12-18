-- Prove2me | Definitions.hex_e8.hex_bd.Def_PayPersuade_PPA_EX3
-- name    : PayPersuade_PPA_EX3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:53:05.486485+00:00
-- url     : https://prove2.me/theorems/e8bd6559-52bd-5482-8738-e35c905e4eb5
-- title:
--   Paying and Persuading: upper bound by the recursive program
-- statement:
--   Upper bound by the value of the recursive program (Appendix B of *Paying and Persuading*), i.i.d. states.
--
--   Let $(V,p^*,w_0)$ solve the functional equation over promises (see `PayPersuade_PPA_EX1`). The proved result (`upper_bound`) states that every contract that uses only experiments in $\mathcal S$ and is obedient under the constant penal code $\underline\rho$ gives the Sender at most $V(w_0)$:
--   $$
--   V^S(\sigma)\le V(w_0).
--   $$
--   At each history, the contract's continuation (recommendation law, transfer, continuation promise) is a feasible choice at the Receiver's current promise, which lies in $[w_{lo},w_{hi}]$; hence $V^S_n-V(U_n)\le\delta\,\mathbb E[V^S_{n+1}-V(U_{n+1})]$, and iterating this contraction gives the bound.
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
import Definitions.hex_9d.hex_f1.Def_PayPersuade_PPA_BelB
import Definitions.hex_72.hex_57.Def_PayPersuade_PPA_OSD
import Definitions.hex_c4.hex_31.Def_PayPersuade_PPA_SL
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
namespace EX3
section Gen
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
theorem intg [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)
theorem abs_int_le [IsProbabilityMeasure μ] {f : α → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)
  simpa [Real.norm_eq_abs] using this
theorem int_le_of_ae_le [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) {c : ℝ} (hle : ∀ᵐ x ∂μ, f x ≤ c) : ∫ x, f x ∂μ ≤ c := by
  have := integral_mono_ae (intg hf hb) (integrable_const c) hle
  simpa using this
theorem le_int_of_ae_le [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) {c : ℝ} (hle : ∀ᵐ x ∂μ, c ≤ f x) : c ≤ ∫ x, f x ∂μ := by
  have := integral_mono_ae (integrable_const c) (intg hf hb) hle
  simpa using this
end Gen
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
section Step
variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {E : Env Θ A S} {μ₀ : Belief Θ}
theorem integral_step (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) (hd : ¬ Deviated h) (F : Rec Θ A S → ℝ) (hF : Measurable F)
    (B : ℝ) (hb : ∀ r, |F r| ≤ B) :
    ∫ r, F r ∂(stepKernel c pen σR n h) =
      ∫ z, ∫ b, ∫ y, F (z.1, z.2, b, y.1, y.2)
        ∂((E.signalKernel z.1).prod (volume : Measure unitInterval))
        ∂(σR.act n (h, z)) ∂(c.stage n h) := by
  classical
  have hg : Measurable fun x : (((Belief Θ × A) × A) × S) × unitInterval =>
      ((x.1.1.1.1, x.1.1.1.2, x.1.1.2, x.1.2, x.2) : Rec Θ A S) := by fun_prop
  simp only [stepKernel]
  rw [Kernel.map_apply _ hg, integral_map hg.aemeasurable hF.aestronglyMeasurable,
    Kernel.prod_apply, Kernel.const_apply,
    integral_prod (fun x : (((Belief Θ × A) × A) × S) × unitInterval =>
      F (x.1.1.1.1, x.1.1.1.2, x.1.1.2, x.1.2, x.2)) (intg (hF.comp hg) (fun _ => hb _))]
  have m1 : Measurable fun x : ((Belief Θ × A) × A) × S =>
      ∫ ω, F (x.1.1.1, x.1.1.2, x.1.2, x.2, ω) ∂(volume : Measure unitInterval) :=
    (StronglyMeasurable.integral_prod_right' (f := fun p : (((Belief Θ × A) × A) × S) × unitInterval =>
      F (p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2)) (hF.comp hg).stronglyMeasurable).measurable
  rw [ProbabilityTheory.integral_compProd (intg m1 (fun x => abs_int_le (fun ω => hb _)))]
  rw [ProbabilityTheory.integral_compProd]
  swap
  · refine intg ?_ (fun x => abs_int_le fun s => abs_int_le fun ω => hb _)
    exact (StronglyMeasurable.integral_kernel_prod_right' ((m1.comp
      (by fun_prop : Measurable fun p : (Hist Θ A S n × ((Belief Θ × A) × A)) × S =>
        (p.1.2, p.2))).stronglyMeasurable)).measurable.comp measurable_prodMk_left
  rw [Kernel.piecewise_apply, if_neg (show h ∉ {h : Hist Θ A S n | Deviated h} from hd)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only [Kernel.comap_apply]
  rw [integral_prod (fun y : S × unitInterval => F (z.1, z.2, b, y.1, y.2))
    (intg (hF.comp (by fun_prop)) (fun _ => hb _))]
end Step
theorem integral_comp_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) [IsProbabilityMeasure ν] (K : Kernel α β) [IsMarkovKernel K]
    (f : β → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂(K ∘ₘ ν) = ∫ a, ∫ x, f x ∂K a ∂ν := by
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
    hf.aestronglyMeasurable, Measure.integral_compProd (intg (f := fun x : α × β => f x.2)
      (hf.comp measurable_snd) (fun _ => hb _))]
theorem abs_bcf_le {X : Type*} [TopologicalSpace X] (f : BoundedContinuousFunction X ℝ) (x : X) :
    |f x| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
theorem exists_coupling (ρbar ρ : ProbabilityMeasure (Belief Θ))
    (hB : BlackwellDominates (ρbar : Measure (Belief Θ)) (ρ : Measure (Belief Θ))) :
    ∃ π : Cpl Θ, CouplingOf (ρ : Measure (Belief Θ)) ρbar π := by
  obtain ⟨κ, hκ, hcomp, hmart⟩ := hB
  refine ⟨⟨(ρ : Measure (Belief Θ)) ⊗ₘ κ, inferInstance⟩, ?_, ?_, ?_⟩
  · exact Measure.fst_compProd _ _
  · have := Measure.snd_compProd (ρ : Measure (Belief Θ)) κ
    rw [Measure.snd] at this
    rw [← hcomp]; exact this
  · intro g f
    have hfm : Measurable fun μ : Belief Θ => ∫ θ, f θ ∂(μ : Measure Θ) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).measurable
    have hgm : Measurable fun μ : Belief Θ => g μ := g.continuous.measurable
    have hb1 : ∀ μ : Belief Θ, |∫ θ, f θ ∂(μ : Measure Θ)| ≤ ‖f‖ :=
      fun μ => abs_int_le (fun θ => abs_bcf_le f θ)
    show ∫ p, g p.1 * (∫ θ, f θ ∂(p.2 : Measure Θ) - ∫ θ, f θ ∂(p.1 : Measure Θ))
      ∂((ρ : Measure (Belief Θ)) ⊗ₘ κ) = 0
    rw [Measure.integral_compProd (intg (f := fun p : Belief Θ × Belief Θ =>
        g p.1 * (∫ θ, f θ ∂(p.2 : Measure Θ) - ∫ θ, f θ ∂(p.1 : Measure Θ)))
      ((hgm.comp measurable_fst).mul
      ((hfm.comp measurable_snd).sub (hfm.comp measurable_fst)))
      (B := ‖g‖ * (‖f‖ + ‖f‖)) (fun p => by
        rw [abs_mul]
        exact mul_le_mul (abs_bcf_le g _) ((abs_sub _ _).trans (add_le_add (hb1 _) (hb1 _)))
          (abs_nonneg _) (norm_nonneg _)))]
    rw [← integral_zero (Belief Θ) ℝ]
    refine integral_congr_ae (hmart.mono fun μ hμ => ?_)
    dsimp only
    rw [integral_const_mul, integral_sub (intg hfm hb1) (integrable_const _), integral_const]
    have : ∫ μ', ∫ θ, f θ ∂(μ' : Measure Θ) ∂(κ μ) = ∫ θ, f θ ∂(μ : Measure Θ) := by
      rw [← hμ, integral_comp_kernel (κ μ) (beliefKernel Θ) (fun θ => f θ) f.continuous.measurable
        ‖f‖ (abs_bcf_le f)]
      rfl
    rw [this]; simp
section UnitS
variable {E : Env Θ A Unit} {μ₀ : Belief Θ}
theorem sig_unit (E : Env Θ A Unit) (μ : Belief Θ) : E.signalKernel μ = Measure.dirac () := by
  ext s hs
  rcases Set.eq_empty_or_nonempty s with h | ⟨x, hx⟩
  · simp [h]
  · have : s = univ := Set.eq_univ_of_forall (fun y => by cases y; cases x; exact hx)
    subst this; simp
theorem integral_sigvol (E : Env Θ A Unit) (μ : Belief Θ) (f : Unit × unitInterval → ℝ) :
    ∫ y, f y ∂((E.signalKernel μ).prod (volume : Measure unitInterval)) =
      ∫ ω, f ((), ω) ∂(volume : Measure unitInterval) := by
  rw [sig_unit, Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).integral_map]
theorem integral_step_det (c : Contract E μ₀) (pen : PenalCode Θ A Unit) (σR : RStrategy Θ A Unit)
    (n : ℕ) (h : Hist Θ A Unit n) (hd : ¬ Deviated h) (f : Belief Θ × A → A)
    (hσ : ∀ z, σR.act n (h, z) = Measure.dirac (f z))
    (F : Rec Θ A Unit → ℝ) (hF : Measurable F) (B : ℝ) (hb : ∀ r, |F r| ≤ B) :
    ∫ r, F r ∂(stepKernel c pen σR n h) =
      ∫ z, ∫ ω, F (z.1, z.2, f z, (), ω) ∂(volume : Measure unitInterval) ∂(c.stage n h) := by
  rw [integral_step c pen σR n h hd F hF B hb]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [hσ z, integral_dirac, integral_sigvol]
theorem integral_step_obey (c : Contract E μ₀) (pen : PenalCode Θ A Unit)
    (n : ℕ) (h : Hist Θ A Unit n) (hd : ¬ Deviated h)
    (F : Rec Θ A Unit → ℝ) (hF : Measurable F) (B : ℝ) (hb : ∀ r, |F r| ≤ B) :
    ∫ r, F r ∂(stepKernel c pen RStrategy.obey n h) =
      ∫ z, ∫ ω, F (z.1, z.2, z.2, (), ω) ∂(volume : Measure unitInterval) ∂(c.stage n h) :=
  integral_step_det c pen RStrategy.obey n h hd (fun z => z.2)
    (fun z => by simp [RStrategy.obey, Kernel.deterministic_apply]) F hF B hb
end UnitS
theorem conv_abs {δ x y M : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(1 - δ) * x + δ * y| ≤ M := by
  rw [abs_le] at *
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
section Main
variable (E : Env Θ A Unit) (μ₀ : Belief Θ)
theorem staticInt_eq (c : Contract E μ₀) (n : ℕ) (h : Hist Θ A Unit n) :
    ∫ z, E.staticValue z.1 ∂(c.stage n h) = E.noTransferValue (c.experiment n h) := by
  unfold Env.noTransferValue Contract.experiment
  rw [integral_map measurable_fst.aemeasurable (measurable_staticValue E).aestronglyMeasurable]
theorem intSV {X : Type*} [MeasurableSpace X] (ν : Measure (Belief Θ × X)) [IsProbabilityMeasure ν] :
    Integrable (fun z : Belief Θ × X => E.staticValue z.1) ν :=
  intg (f := fun z : Belief Θ × X => E.staticValue z.1) ((measurable_staticValue E).comp measurable_fst)
    (fun z => abs_staticValue_le E z.1)
theorem meas_recF (c : Contract E μ₀) (pen : PenalCode Θ A Unit) (σR : RStrategy Θ A Unit)
    (n : ℕ) (h : Hist Θ A Unit n) :
    Measurable fun r : Rec Θ A Unit => (1 - E.δ) * (E.expU r.post r.act + paidTransfer c n h r) +
      E.δ * recValueAt c pen σR (n + 1) (h.append r) := by
  have h1 : Measurable fun r : Rec Θ A Unit => E.expU r.post r.act :=
    (measurable_expU E).comp (measurable_fst.prodMk (measurable_fst.comp
      (measurable_snd.comp measurable_snd)))
  have h2 : Measurable fun r : Rec Θ A Unit => paidTransfer c n h r :=
    (measurable_paidTransfer c n).comp measurable_prodMk_left
  have h3 : Measurable fun r : Rec Θ A Unit => recValueAt c pen σR (n + 1) (h.append r) :=
    (measurable_recValueAt c pen σR (n + 1)).comp ((measurable_append n).comp measurable_prodMk_left)
  exact (measurable_const.mul (h1.add h2)).add (measurable_const.mul h3)
theorem abs_recF_le (c : Contract E μ₀) (pen : PenalCode Θ A Unit) (σR : RStrategy Θ A Unit)
    (n : ℕ) (h : Hist Θ A Unit n) (r : Rec Θ A Unit) :
    |(1 - E.δ) * (E.expU r.post r.act + paidTransfer c n h r) +
      E.δ * recValueAt c pen σR (n + 1) (h.append r)| ≤ supNorm E.u + E.C := by
  refine conv_abs E.δ_pos E.δ_lt_one ?_ (abs_recValueAt_le c pen σR _ _)
  have := abs_expU_le E r.post r.act
  have h0 := paidTransfer_nonneg c n h r
  have h1 := paidTransfer_le c n h r
  rw [abs_le] at *; constructor <;> linarith [this.1, this.2]
theorem abs_obeyValue_le (c : Contract E μ₀) (pen : PenalCode Θ A Unit) (n : ℕ)
    (h : Hist Θ A Unit n) (μ : Belief Θ) (a : A) :
    |obeyValue c pen n h μ a| ≤ supNorm E.u + E.C := by
  unfold obeyValue
  refine conv_abs E.δ_pos E.δ_lt_one ?_ (abs_int_le fun _ => abs_recValueAt_le c pen _ _ _)
  have := abs_expU_le E μ a
  have h0 := c.transfer_nonneg n (h, μ, a)
  have h1 := c.transfer_le n (h, μ, a)
  rw [abs_le] at *; constructor <;> linarith [this.1, this.2]
theorem meas_obeyValue_z (c : Contract E μ₀) (pen : PenalCode Θ A Unit) (n : ℕ)
    (h : Hist Θ A Unit n) : Measurable fun z : Belief Θ × A => obeyValue c pen n h z.1 z.2 :=
  (measurable_obeyValue c pen n).comp measurable_prodMk_left
theorem notDev_append {n : ℕ} (h : Hist Θ A Unit n) (hd : ¬ Deviated h) (μ : Belief Θ) (a : A)
    (y : Unit × unitInterval) : ¬ Deviated (h.append (μ, a, a, y.1, y.2)) := by
  rw [deviated_append]; simp [hd, Rec.recAct, Rec.act]
theorem whi_ge (ρbar : ProbabilityMeasure (Belief Θ)) : -supNorm E.u + E.C ≤ whi E ρbar := by
  unfold whi; have := abs_noTransferValue_le E ρbar; rw [abs_le] at this; linarith [this.1]
theorem wlo_le_whi (ρbar : ProbabilityMeasure (Belief Θ)) : wlo E ≤ whi E ρbar := by
  have := whi_ge E ρbar; have := C_nonneg E; have := supNorm_nonneg' E.u; unfold wlo; linarith
theorem U_le_whi (c : Contract E μ₀) (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (hc : UsesOnly Sx c)
    (hbar : IsBoundedPosetWith Sx ρbar) :
    ∀ n (h : Hist Θ A Unit n), ¬ Deviated h →
      recValueAt c (constPenal ρlow) RStrategy.obey n h ≤ whi E ρbar := by
  set B := 2 * supNorm E.u
  have hδ0 := E.δ_pos; have hδ1 := E.δ_lt_one
  have key : ∀ k n (h : Hist Θ A Unit n), ¬ Deviated h →
      recValueAt c (constPenal ρlow) RStrategy.obey n h ≤ whi E ρbar + E.δ ^ k * B := by
    intro k
    induction k with
    | zero =>
      intro n h hd
      have := (abs_le.1 (abs_recValueAt_le c (constPenal ρlow) RStrategy.obey n h)).2
      have := whi_ge E ρbar
      simp only [pow_zero, one_mul, B]; linarith
    | succ k ih =>
      intro n h hd
      rw [recValueAt_obey_eq c _ n h hd]
      have hpt : ∀ z : Belief Θ × A, obeyValue c (constPenal ρlow) n h z.1 z.2 ≤
          (1 - E.δ) * E.staticValue z.1 +
            ((1 - E.δ) * E.C + E.δ * (whi E ρbar + E.δ ^ k * B)) := by
        intro z
        unfold obeyValue
        have hi : ∫ y, recValueAt c (constPenal ρlow) RStrategy.obey (n + 1)
            (h.append (z.1, z.2, z.2, y.1, y.2))
            ∂((E.signalKernel z.1).prod (volume : Measure unitInterval)) ≤
              whi E ρbar + E.δ ^ k * B :=
          int_le_of_ae_le ((measurable_recValueAt c _ _ (n + 1)).comp
            ((measurable_append n).comp (measurable_prodMk_left.comp (by fun_prop))))
            (fun _ => abs_recValueAt_le c _ _ _ _)
            (Eventually.of_forall fun y => ih (n + 1) _ (notDev_append h hd z.1 z.2 y))
        have := expU_le_staticValue E z.1 z.2
        have := c.transfer_le n (h, z.1, z.2)
        nlinarith
      have hint : ∫ z, obeyValue c (constPenal ρlow) n h z.1 z.2 ∂(c.stage n h) ≤
          ∫ z, ((1 - E.δ) * E.staticValue z.1 +
            ((1 - E.δ) * E.C + E.δ * (whi E ρbar + E.δ ^ k * B))) ∂(c.stage n h) :=
        integral_mono (intg (meas_obeyValue_z E μ₀ c _ n h) (fun z => abs_obeyValue_le E μ₀ c _ n h _ _))
          (((intSV E _).const_mul _).add (integrable_const _)) hpt
      rw [integral_add ((intSV E _).const_mul _) (integrable_const _),
        integral_const_mul, integral_const, staticInt_eq] at hint
      simp only [probReal_univ, one_smul] at hint
      obtain ⟨ρ, hρ, hρe⟩ := hc n h
      haveI := isProbabilityMeasure_experiment c n h
      have hm := noTransferValue_mono E (ρbar : Measure (Belief Θ)) (c.experiment n h)
        (hρe ▸ hbar.2 ρ hρ)
      have : whi E ρbar = E.noTransferValue (ρbar : Measure (Belief Θ)) + E.C := rfl
      rw [pow_succ]
      nlinarith
  intro n h hd
  have ht : Tendsto (fun k : ℕ => whi E ρbar + E.δ ^ k * B) atTop (𝓝 (whi E ρbar + 0 * B)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one E.δ_pos.le E.δ_lt_one).mul
      tendsto_const_nhds)
  simp only [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht (fun k => key k n h hd)
theorem meas_psi : Measurable fun p : (Belief Θ × A) × unitInterval =>
    ((p.1.1, p.1.2, p.1.2, (), p.2) : Rec Θ A Unit) := by fun_prop
theorem step_obey_eq (c : Contract E μ₀) (pen : PenalCode Θ A Unit) (n : ℕ)
    (h : Hist Θ A Unit n) (hd : ¬ Deviated h) :
    stepKernel c pen RStrategy.obey n h =
      ((c.stage n h).prod (volume : Measure unitInterval)).map
        (fun p => ((p.1.1, p.1.2, p.1.2, (), p.2) : Rec Θ A Unit)) := by
  haveI : IsProbabilityMeasure (((c.stage n h).prod (volume : Measure unitInterval)).map
        (fun p => ((p.1.1, p.1.2, p.1.2, (), p.2) : Rec Θ A Unit))) :=
    Measure.isProbabilityMeasure_map (meas_psi (Θ := Θ) (A := A)).aemeasurable
  ext s hs
  have hb : ∀ r : Rec Θ A Unit, |s.indicator (1 : Rec Θ A Unit → ℝ) r| ≤ 1 := by
    intro r; by_cases hr : r ∈ s <;> simp [hr]
  have e := integral_step_obey c pen n h hd (s.indicator 1) (measurable_one.indicator hs) 1 hb
  rw [integral_indicator_one hs] at e
  have e2 : ∫ r, s.indicator (1 : Rec Θ A Unit → ℝ) r ∂(((c.stage n h).prod
      (volume : Measure unitInterval)).map
        (fun p => ((p.1.1, p.1.2, p.1.2, (), p.2) : Rec Θ A Unit))) =
      ∫ z, ∫ ω, s.indicator (1 : Rec Θ A Unit → ℝ) (z.1, z.2, z.2, (), ω)
        ∂(volume : Measure unitInterval) ∂(c.stage n h) := by
    rw [integral_map meas_psi.aemeasurable (measurable_one.indicator hs).aestronglyMeasurable,
      integral_prod (fun p : (Belief Θ × A) × unitInterval =>
        s.indicator (1 : Rec Θ A Unit → ℝ) (p.1.1, p.1.2, p.1.2, (), p.2))
        (intg ((measurable_one.indicator hs).comp meas_psi) (fun _ => hb _))]
  rw [integral_indicator_one hs, ← e] at e2
  rw [← ENNReal.ofReal_toReal (measure_ne_top (stepKernel c pen RStrategy.obey n h) s),
    ← ENNReal.ofReal_toReal (measure_ne_top (((c.stage n h).prod
      (volume : Measure unitInterval)).map
        (fun p => ((p.1.1, p.1.2, p.1.2, (), p.2) : Rec Θ A Unit))) s)]
  exact congrArg ENNReal.ofReal e2.symm
theorem ae_step_obey (c : Contract E μ₀) (pen : PenalCode Θ A Unit) (n : ℕ)
    (h : Hist Θ A Unit n) (hd : ¬ Deviated h) (P : Rec Θ A Unit → Prop)
    (hP : MeasurableSet {r | P r}) (hae : ∀ᵐ r ∂(stepKernel c pen RStrategy.obey n h), P r) :
    ∀ᵐ z ∂(c.stage n h), ∀ᵐ ω ∂(volume : Measure unitInterval), P (z.1, z.2, z.2, (), ω) := by
  rw [step_obey_eq E μ₀ c pen n h hd, ae_map_iff meas_psi.aemeasurable hP] at hae
  exact Measure.ae_ae_of_ae_prod hae
theorem integral_histLaw_succ (c : Contract E μ₀) (pen : PenalCode Θ A Unit) (n : ℕ)
    (G : Hist Θ A Unit (n + 1) → ℝ) (hG : Measurable G) (B : ℝ) (hb : ∀ x, |G x| ≤ B) :
    ∫ x, G x ∂(histLaw c pen (n + 1)) =
      ∫ h, ∫ r, G (h.append r) ∂(stepKernel c pen RStrategy.obey n h) ∂(histLaw c pen n) := by
  haveI := isProbabilityMeasure_histLaw c pen n
  rw [histLaw_succ, integral_map (measurable_append n).aemeasurable hG.aestronglyMeasurable,
    Measure.integral_compProd (intg (f := fun p : Hist Θ A Unit n × Rec Θ A Unit =>
      G (p.1.append p.2)) (hG.comp (measurable_append n)) (fun _ => hb _))]
theorem ae_histLaw_succ (c : Contract E μ₀) (pen : PenalCode Θ A Unit) (n : ℕ)
    (P : Hist Θ A Unit (n + 1) → Prop) (hP : MeasurableSet {x | P x})
    (hae : ∀ᵐ x ∂(histLaw c pen (n + 1)), P x) :
    ∀ᵐ h ∂(histLaw c pen n), ∀ᵐ z ∂(c.stage n h), ∀ᵐ ω ∂(volume : Measure unitInterval),
      P (h.append (z.1, z.2, z.2, (), ω)) := by
  haveI := isProbabilityMeasure_histLaw c pen n
  rw [histLaw_succ, ae_map_iff (measurable_append n).aemeasurable hP] at hae
  have := Measure.ae_ae_of_ae_compProd hae
  filter_upwards [this, ae_notDeviated_histLaw c pen n] with h h1 hd
  exact ae_step_obey E μ₀ c pen n h hd (fun r => P (h.append r))
    (hP.preimage ((measurable_append n).comp measurable_prodMk_left)) h1
theorem U_ge_D (hiid : E.IsIID μ₀) (c : Contract E μ₀) (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (ρlow : ProbabilityMeasure (Belief Θ)) (hc : UsesOnly Sx c)
    (hlow : IsLeastInformative E Sx ρlow) (hob : Obedient c (constPenal ρlow)) :
    ∀ n, ∀ᵐ h ∂(histLaw c (constPenal ρlow) n),
      E.noTransferValue (ρlow : Measure (Belief Θ)) ≤
        recValueAt c (constPenal ρlow) RStrategy.obey n h := by
  obtain ⟨am, ham, hamv, hatt⟩ := penalAttain_const E μ₀ hiid ρlow
  set D := E.noTransferValue (ρlow : Measure (Belief Θ))
  set pen : PenalCode Θ A Unit := constPenal ρlow
  let σAm : RStrategy Θ A Unit :=
    ⟨fun n => Kernel.deterministic (fun x : Hist Θ A Unit n × (Belief Θ × A) => am x.2.1)
      (ham.comp (measurable_fst.comp measurable_snd)), fun _ => inferInstance⟩
  have hσ : ∀ n (h : Hist Θ A Unit n) z, σAm.act n (h, z) = Measure.dirac (am z.1) :=
    fun n h z => rfl
  have hatt' := hatt c σAm (fun n h z _ => hσ n h z)
  set B' := 2 * supNorm E.u + E.C
  have hδ0 := E.δ_pos; have hδ1 := E.δ_lt_one
  have hD := abs_noTransferValue_le E ρlow
  have hu := supNorm_nonneg' E.u
  have hC := C_nonneg E
  have key : ∀ k n (h : Hist Θ A Unit n), D - E.δ ^ k * B' ≤ recValueAt c pen σAm n h := by
    intro k
    induction k with
    | zero =>
      intro n h
      have := (abs_le.1 (abs_recValueAt_le c pen σAm n h)).1
      rw [abs_le] at hD
      simp only [pow_zero, one_mul, B']; linarith [hD.2]
    | succ k ih =>
      intro n h
      by_cases hd : Deviated h
      · rw [hatt' n h hd]
        have : 0 ≤ E.δ ^ (k + 1) * B' := mul_nonneg (pow_nonneg hδ0.le _) (by positivity)
        linarith
      · rw [recValueAt_succ]
        have e := integral_step_det c pen σAm n h hd (fun z => am z.1) (hσ n h)
          (fun r : Rec Θ A Unit => (1 - E.δ) * (E.expU r.post r.act + paidTransfer c n h r) +
            E.δ * recValueAt c pen σAm (n + 1) (h.append r))
          (meas_recF E μ₀ c pen σAm n h) _ (abs_recF_le E μ₀ c pen σAm n h)
        rw [e]
        have hpt : ∀ z : Belief Θ × A, (1 - E.δ) * E.staticValue z.1 +
            E.δ * (D - E.δ ^ k * B') ≤
            ∫ ω, ((1 - E.δ) * (E.expU z.1 (am z.1) +
              paidTransfer c n h (z.1, z.2, am z.1, (), ω)) +
              E.δ * recValueAt c pen σAm (n + 1) (h.append (z.1, z.2, am z.1, (), ω)))
              ∂(volume : Measure unitInterval) := by
          intro z
          refine le_int_of_ae_le ((meas_recF E μ₀ c pen σAm n h).comp
            (show Measurable fun ω : unitInterval => ((z.1, z.2, am z.1, (), ω) : Rec Θ A Unit)
              by fun_prop))
            (fun ω => abs_recF_le E μ₀ c pen σAm n h (z.1, z.2, am z.1, (), ω))
            (Eventually.of_forall fun ω => ?_)
          have h1 := paidTransfer_nonneg c n h (z.1, z.2, am z.1, (), ω)
          have h2 := ih (n + 1) (h.append (z.1, z.2, am z.1, (), ω))
          have h3 := hamv z.1
          show _ ≤ (1 - E.δ) * (E.expU z.1 (am z.1) +
              paidTransfer c n h (z.1, z.2, am z.1, (), ω)) +
              E.δ * recValueAt c pen σAm (n + 1) (h.append (z.1, z.2, am z.1, (), ω))
          rw [h3]; nlinarith
        have hint := integral_mono (((intSV E (c.stage n h)).const_mul (1 - E.δ)).add
          (integrable_const (E.δ * (D - E.δ ^ k * B'))))
          (intg (μ := c.stage n h) (StronglyMeasurable.integral_prod_right' (f := fun p : (Belief Θ × A) × unitInterval =>
            (1 - E.δ) * (E.expU p.1.1 (am p.1.1) +
              paidTransfer c n h (p.1.1, p.1.2, am p.1.1, (), p.2)) +
              E.δ * recValueAt c pen σAm (n + 1) (h.append (p.1.1, p.1.2, am p.1.1, (), p.2)))
            ((meas_recF E μ₀ c pen σAm n h).comp
              (show Measurable fun p : (Belief Θ × A) × unitInterval =>
                ((p.1.1, p.1.2, am p.1.1, (), p.2) : Rec Θ A Unit) by fun_prop)).stronglyMeasurable).measurable
            (fun x => abs_int_le fun ω => abs_recF_le E μ₀ c pen σAm n h
              (x.1, x.2, am x.1, (), ω))) hpt
        refine le_trans ?_ hint
        show D - _ ≤ ∫ x, ((1 - E.δ) * E.staticValue x.1 + E.δ * (D - E.δ ^ k * B')) ∂(c.stage n h)
        rw [integral_add ((intSV E _).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, staticInt_eq]
        simp only [probReal_univ, one_smul]
        obtain ⟨ρ, hρ, hρe⟩ := hc n h
        have hl := hlow.2 ρ hρ
        rw [hρe] at hl
        rw [pow_succ]
        have : 0 ≤ E.δ ^ k * B' := mul_nonneg (pow_nonneg hδ0.le _) (by positivity)
        nlinarith
  intro n
  filter_upwards [hob n] with h hh
  refine le_trans ?_ (hh σAm)
  have ht : Tendsto (fun k : ℕ => D - E.δ ^ k * B') atTop (𝓝 (D - 0 * B')) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one E.δ_pos.le E.δ_lt_one).mul
      tendsto_const_nhds)
  simp only [zero_mul, sub_zero] at ht
  exact le_of_tendsto' ht (fun k => key k n h)
theorem IC_static (hiid : E.IsIID μ₀) (c : Contract E μ₀)
    (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (ρlow : ProbabilityMeasure (Belief Θ)) (hc : UsesOnly Sx c)
    (hlow : IsLeastInformative E Sx ρlow) (hob : Obedient c (constPenal ρlow)) (n : ℕ) :
    ∀ᵐ h ∂(histLaw c (constPenal ρlow) n), ∀ᵐ z ∂(c.stage n h),
      (1 - E.δ) * E.staticValue z.1 + E.δ * E.noTransferValue (ρlow : Measure (Belief Θ)) ≤
        obeyValue c (constPenal ρlow) n h z.1 z.2 := by
  set D := E.noTransferValue (ρlow : Measure (Belief Θ))
  have hic := intIC_of_obedient c (constPenal ρlow) (fun _ _ => D) (fun _ => measurable_const)
    ⟨|D|, fun _ _ => le_rfl⟩ (fun _ _ _ _ _ _ _ _ => rfl) (penalAttain_const E μ₀ hiid ρlow) hob
  have hU := ae_histLaw_succ E μ₀ c (constPenal ρlow) n
    (fun x => D ≤ recValueAt c (constPenal ρlow) RStrategy.obey (n + 1) x)
    (measurableSet_le measurable_const (measurable_recValueAt c _ _ _))
    (U_ge_D E μ₀ hiid c Sx ρlow hc hlow hob (n + 1))
  obtain ⟨am, ham, hamv⟩ := exists_amax E
  have hδ0 := E.δ_pos; have hδ1 := E.δ_lt_one
  filter_upwards [hic n, hU] with h h1 h2
  filter_upwards [h1, h2] with z hz1 hz2
  rw [← hamv z.1]
  by_cases hb : am z.1 = z.2
  · rw [hb]
    unfold obeyValue
    rw [integral_sigvol]
    have hi : D ≤ ∫ ω, recValueAt c (constPenal ρlow) RStrategy.obey (n + 1)
        (h.append (z.1, z.2, z.2, (), ω)) ∂(volume : Measure unitInterval) :=
      le_int_of_ae_le ((measurable_recValueAt c _ _ (n + 1)).comp
        ((measurable_append n).comp (measurable_prodMk_left.comp (by fun_prop))))
        (fun _ => abs_recValueAt_le c _ _ _ _) hz2
    have := c.transfer_nonneg n (h, z.1, z.2)
    show (1 - E.δ) * E.expU z.1 z.2 + E.δ * D ≤ (1 - E.δ) * (E.expU z.1 z.2 +
      c.transfer n (h, z.1, z.2)) + E.δ * ∫ ω, recValueAt c (constPenal ρlow) RStrategy.obey
        (n + 1) (h.append (z.1, z.2, z.2, (), ω)) ∂(volume : Measure unitInterval)
    nlinarith [mul_le_mul_of_nonneg_left hi hδ0.le, mul_nonneg (sub_pos.2 hδ1).le this]
  · have := hz1 (am z.1) hb
    unfold devVal at this
    simpa using this
noncomputable def enc (ρbar : ProbabilityMeasure (Belief Θ)) (u : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((u - wlo E) / (whi E ρbar - wlo E))
noncomputable def xenc (t : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one (t / E.C)
theorem measurable_enc (ρbar : ProbabilityMeasure (Belief Θ)) : Measurable (enc E ρbar) :=
  continuous_projIcc.measurable.comp ((measurable_id.sub measurable_const).div_const _)
theorem measurable_xenc : Measurable (xenc E) :=
  continuous_projIcc.measurable.comp (measurable_id.div_const _)
theorem wval_mem (ρbar : ProbabilityMeasure (Belief Θ)) (y : unitInterval) :
    wval E ρbar y ∈ Icc (wlo E) (whi E ρbar) := by
  have h := wlo_le_whi E ρbar
  have hy0 := y.2.1; have hy1 := y.2.2
  unfold wval; constructor <;> nlinarith
theorem wval_enc (ρbar : ProbabilityMeasure (Belief Θ)) {u : ℝ}
    (hu : u ∈ Icc (wlo E) (whi E ρbar)) : wval E ρbar (enc E ρbar u) = u := by
  unfold wval enc
  rcases eq_or_lt_of_le (wlo_le_whi E ρbar) with heq | hlt
  · have : u = wlo E := le_antisymm (heq ▸ hu.2) hu.1
    rw [← heq]; simp [this]
  · have hpos : 0 < whi E ρbar - wlo E := sub_pos.2 hlt
    have h0 : (0:ℝ) ≤ (u - wlo E) / (whi E ρbar - wlo E) :=
      div_nonneg (sub_nonneg.2 hu.1) hpos.le
    have h1 : (u - wlo E) / (whi E ρbar - wlo E) ≤ 1 :=
      (div_le_one hpos).2 (by linarith [hu.2])
    rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]
    field_simp; ring
theorem tval_xenc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ E.C) : tval E (xenc E t) = t := by
  unfold tval xenc
  rcases eq_or_lt_of_le (C_nonneg E) with heq | hlt
  · have : t = 0 := le_antisymm (heq ▸ h1) h0
    rw [← heq]; simp [this]
  · rw [Set.projIcc_of_mem _ ⟨div_nonneg h0 hlt.le, (div_le_one hlt).2 h1⟩]
    field_simp
theorem abs_wval_le (ρbar : ProbabilityMeasure (Belief Θ)) (y : unitInterval) :
    |wval E ρbar y| ≤ |wlo E| + |whi E ρbar| := by
  have := wval_mem E ρbar y
  rw [abs_le]; constructor
  · linarith [neg_abs_le (wlo E), abs_nonneg (whi E ρbar), this.1]
  · linarith [le_abs_self (whi E ρbar), abs_nonneg (wlo E), this.2]
theorem measurable_wval (ρbar : ProbabilityMeasure (Belief Θ)) : Measurable (wval E ρbar) :=
  measurable_const.add (measurable_const.mul measurable_subtype_coe)
theorem measurable_tval : Measurable (tval E) := measurable_const.mul measurable_subtype_coe
theorem tval_mem (x : unitInterval) : 0 ≤ tval E x ∧ tval E x ≤ E.C := by
  have := C_nonneg E; have hx0 := x.2.1; have hx1 := x.2.2
  unfold tval; constructor <;> nlinarith
theorem measurable_obeyPay (ρbar : ProbabilityMeasure (Belief Θ)) :
    Measurable (obeyPay E ρbar) := by
  unfold obeyPay
  exact (measurable_const.mul (((measurable_expU E).comp
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))).add
    ((measurable_tval E).comp (measurable_fst.comp measurable_snd)))).add
    (measurable_const.mul ((measurable_wval E ρbar).comp (measurable_snd.comp measurable_snd)))
theorem abs_obeyPay_le (ρbar : ProbabilityMeasure (Belief Θ)) (x : ChoicePt Θ A) :
    |obeyPay E ρbar x| ≤ supNorm E.u + E.C + |wlo E| + |whi E ρbar| := by
  unfold obeyPay
  have h1 := abs_expU_le E x.1.2.1 x.1.2.2
  have h2 := tval_mem E x.2.1
  have h3 := abs_wval_le E ρbar x.2.2
  refine conv_abs E.δ_pos E.δ_lt_one ?_ ?_
  · rw [abs_le] at *; constructor <;> linarith [abs_nonneg (wlo E), abs_nonneg (whi E ρbar)]
  · linarith [supNorm_nonneg' E.u, C_nonneg E]
noncomputable def Fh (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (c : Contract E μ₀) (π : Cpl Θ)
    (n : ℕ) (h : Hist Θ A Unit n) (p : (Belief Θ × A) × unitInterval) : ChoicePt Θ A :=
  ((π, p.1.1, p.1.2), (xenc E (c.transfer n (h, p.1.1, p.1.2)),
    enc E ρbar (recValueAt c (constPenal ρlow) RStrategy.obey (n + 1)
      (h.append (p.1.1, p.1.2, p.1.2, (), p.2)))))
theorem measurable_Fh (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (c : Contract E μ₀)
    (π : Cpl Θ) (n : ℕ) (h : Hist Θ A Unit n) : Measurable (Fh E μ₀ ρbar ρlow c π n h) := by
  unfold Fh
  have ht : Measurable fun p : (Belief Θ × A) × unitInterval => c.transfer n (h, p.1.1, p.1.2) :=
    (c.transfer_measurable n).comp (by fun_prop)
  have hU : Measurable fun p : (Belief Θ × A) × unitInterval =>
      recValueAt c (constPenal ρlow) RStrategy.obey (n + 1)
        (h.append (p.1.1, p.1.2, p.1.2, (), p.2)) :=
    (measurable_recValueAt c _ _ (n + 1)).comp ((measurable_append n).comp
      (measurable_prodMk_left.comp meas_psi))
  exact (measurable_const.prodMk (by fun_prop)).prodMk
    (((measurable_xenc E).comp ht).prodMk ((measurable_enc E ρbar).comp hU))
noncomputable def pch (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (c : Contract E μ₀)
    (π : Cpl Θ) (n : ℕ) (h : Hist Θ A Unit n) : Choice Θ A :=
  ⟨((c.stage n h).prod (volume : Measure unitInterval)).map (Fh E μ₀ ρbar ρlow c π n h),
    Measure.isProbabilityMeasure_map (measurable_Fh E μ₀ ρbar ρlow c π n h).aemeasurable⟩
theorem integral_pch (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (c : Contract E μ₀)
    (π : Cpl Θ) (n : ℕ) (h : Hist Θ A Unit n) (G : ChoicePt Θ A → ℝ) (hG : Measurable G)
    (B : ℝ) (hb : ∀ x, |G x| ≤ B) :
    ∫ x, G x ∂(pch E μ₀ ρbar ρlow c π n h : Measure (ChoicePt Θ A)) =
      ∫ z, ∫ ω, G (Fh E μ₀ ρbar ρlow c π n h (z, ω)) ∂(volume : Measure unitInterval)
        ∂(c.stage n h) := by
  show ∫ x, G x ∂(((c.stage n h).prod (volume : Measure unitInterval)).map
    (Fh E μ₀ ρbar ρlow c π n h)) = _
  rw [integral_map (measurable_Fh E μ₀ ρbar ρlow c π n h).aemeasurable hG.aestronglyMeasurable,
    integral_prod (fun p => G (Fh E μ₀ ρbar ρlow c π n h p))
      (intg (hG.comp (measurable_Fh E μ₀ ρbar ρlow c π n h)) (fun _ => hb _))]
theorem inner_obey (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (c : Contract E μ₀)
    (π : Cpl Θ) (n : ℕ) (h : Hist Θ A Unit n) (z : Belief Θ × A)
    (hz : ∀ᵐ ω ∂(volume : Measure unitInterval), recValueAt c (constPenal ρlow) RStrategy.obey
      (n + 1) (h.append (z.1, z.2, z.2, (), ω)) ∈ Icc (wlo E) (whi E ρbar)) :
    ∫ ω, obeyPay E ρbar (Fh E μ₀ ρbar ρlow c π n h (z, ω)) ∂(volume : Measure unitInterval) =
      obeyValue c (constPenal ρlow) n h z.1 z.2 := by
  have hU : Measurable fun ω : unitInterval => recValueAt c (constPenal ρlow) RStrategy.obey
      (n + 1) (h.append (z.1, z.2, z.2, (), ω)) :=
    (measurable_recValueAt c _ _ (n + 1)).comp ((measurable_append n).comp
      (measurable_prodMk_left.comp (by fun_prop)))
  have e : ∀ᵐ ω ∂(volume : Measure unitInterval),
      obeyPay E ρbar (Fh E μ₀ ρbar ρlow c π n h (z, ω)) =
        (1 - E.δ) * (E.expU z.1 z.2 + c.transfer n (h, z.1, z.2)) +
          E.δ * recValueAt c (constPenal ρlow) RStrategy.obey (n + 1)
            (h.append (z.1, z.2, z.2, (), ω)) := by
    filter_upwards [hz] with ω hω
    unfold obeyPay Fh
    simp only
    rw [tval_xenc E (c.transfer_nonneg _ _) (c.transfer_le _ _), wval_enc E ρbar hω]
  rw [integral_congr_ae e, integral_add (integrable_const _)
    ((intg hU (fun _ => abs_recValueAt_le c _ _ _ _)).const_mul _), integral_const,
    integral_const_mul]
  unfold obeyValue
  rw [integral_sigvol]
  simp
theorem feas_pch (ρbar ρlow : ProbabilityMeasure (Belief Θ))
    (Sx : Set (ProbabilityMeasure (Belief Θ))) (c : Contract E μ₀)
    (π : Cpl Θ) (n : ℕ) (h : Hist Θ A Unit n) (hd : ¬ Deviated h)
    (hπ : CouplingOf (c.experiment n h) ρbar π) (hπS : MartCpl Sx ρbar π)
    (hIC : ∀ᵐ z ∂(c.stage n h), (1 - E.δ) * E.staticValue z.1 +
      E.δ * E.noTransferValue (ρlow : Measure (Belief Θ)) ≤
        obeyValue c (constPenal ρlow) n h z.1 z.2)
    (hnx : ∀ᵐ z ∂(c.stage n h), ∀ᵐ ω ∂(volume : Measure unitInterval),
      recValueAt c (constPenal ρlow) RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, (), ω)) ∈
        Icc (wlo E) (whi E ρbar)) :
    FeasC E Sx ρbar ρlow (recValueAt c (constPenal ρlow) RStrategy.obey n h)
      (pch E μ₀ ρbar ρlow c π n h) := by
  haveI : OpensMeasurableSpace (Cpl Θ × Belief Θ × A) := Prod.opensMeasurableSpace
  set D := E.noTransferValue (ρlow : Measure (Belief Θ))
  have hπae : ∀ᵐ x ∂(pch E μ₀ ρbar ρlow c π n h : Measure (ChoicePt Θ A)), x.1.1 = π :=
    (ae_map_iff (measurable_Fh E μ₀ ρbar ρlow c π n h).aemeasurable
      (show MeasurableSet {x : ChoicePt Θ A | x.1.1 = π} from
        (measurable_fst.comp measurable_fst) (measurableSet_singleton π))).2
      (Eventually.of_forall fun p => rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hπae.mono fun x hx => hx ▸ hπS
  · intro g f
    set K := ∫ μ, f μ ∂((π : Measure (Belief Θ × Belief Θ)).map Prod.fst)
    have hfb : ∀ μ, |f μ| ≤ ‖f‖ := abs_bcf_le f
    rw [integral_congr_ae (g := fun x : ChoicePt Θ A => g x.1.1 * (f x.1.2.1 - K))
      (hπae.mono fun x hx => by simp only [K, hx])]
    rw [integral_pch E μ₀ ρbar ρlow c π n h (fun x => g x.1.1 * (f x.1.2.1 - K))
      ((g.continuous.measurable.comp (measurable_fst.comp measurable_fst)).mul
        ((f.continuous.measurable.comp (measurable_fst.comp (measurable_snd.comp
          measurable_fst))).sub measurable_const)) (‖g‖ * (‖f‖ + |K|))
      (fun x => by
        rw [abs_mul]
        exact mul_le_mul (abs_bcf_le g _) ((abs_sub _ _).trans (add_le_add (hfb _) le_rfl))
          (abs_nonneg _) (norm_nonneg _))]
    have e : ∀ z : Belief Θ × A, ∫ ω, (fun x : ChoicePt Θ A => g x.1.1 * (f x.1.2.1 - K))
        (Fh E μ₀ ρbar ρlow c π n h (z, ω)) ∂(volume : Measure unitInterval) =
        g π * (f z.1 - K) := fun z => by simp [Fh]
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul,
      integral_sub (intg (f := fun z : Belief Θ × A => f z.1)
        (f.continuous.measurable.comp measurable_fst) (fun z => hfb z.1)) (integrable_const _),
      integral_const]
    have hK : ∫ z, f z.1 ∂(c.stage n h) = K := by
      simp only [K]
      rw [hπ.1, Contract.experiment, integral_map measurable_fst.aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
    rw [hK]; simp
  · intro g hg
    rw [integral_pch E μ₀ ρbar ρlow c π n h
      (fun x => g x.1 * (obeyPay E ρbar x - (1 - E.δ) * E.staticValue x.1.2.1 - E.δ * D))
      ((g.continuous.measurable.comp measurable_fst).mul
        (((measurable_obeyPay E ρbar).sub (measurable_const.mul ((measurable_staticValue E).comp
          (measurable_fst.comp (measurable_snd.comp measurable_fst))))).sub measurable_const))
      (‖g‖ * ((supNorm E.u + E.C + |wlo E| + |whi E ρbar|) + supNorm E.u + |E.δ * D|))
      (fun x => by
        rw [abs_mul]
        refine mul_le_mul (abs_bcf_le g _) ?_ (abs_nonneg _) (norm_nonneg _)
        have h1 := abs_obeyPay_le E ρbar x
        have h2 := abs_staticValue_le E x.1.2.1
        have h3 : |(1 - E.δ) * E.staticValue x.1.2.1| ≤ supNorm E.u := by
          rw [abs_mul, abs_of_pos (sub_pos.2 E.δ_lt_one)]
          nlinarith [E.δ_pos, abs_nonneg (E.staticValue x.1.2.1)]
        exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h3)) le_rfl))]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hIC, hnx] with z hz1 hz2
    show 0 ≤ ∫ ω, g (π, z.1, z.2) * (obeyPay E ρbar (Fh E μ₀ ρbar ρlow c π n h (z, ω)) -
      (1 - E.δ) * E.staticValue z.1 - E.δ * D) ∂(volume : Measure unitInterval)
    have hm : Measurable fun ω : unitInterval => obeyPay E ρbar (Fh E μ₀ ρbar ρlow c π n h (z, ω)) :=
      (measurable_obeyPay E ρbar).comp ((measurable_Fh E μ₀ ρbar ρlow c π n h).comp
        measurable_prodMk_left)
    have hi : Integrable (fun ω : unitInterval =>
        obeyPay E ρbar (Fh E μ₀ ρbar ρlow c π n h (z, ω))) (volume : Measure unitInterval) :=
      intg hm (fun _ => abs_obeyPay_le E ρbar _)
    rw [integral_const_mul]
    refine mul_nonneg (hg _) ?_
    rw [integral_sub (f := fun ω => obeyPay E ρbar (Fh E μ₀ ρbar ρlow c π n h (z, ω)) -
        (1 - E.δ) * E.staticValue z.1) (hi.sub (integrable_const _)) (integrable_const _),
      integral_sub hi (integrable_const _), integral_const, integral_const,
      inner_obey E μ₀ ρbar ρlow c π n h z hz2]
    simp only [probReal_univ, one_smul]
    linarith
  · rw [integral_pch E μ₀ ρbar ρlow c π n h (obeyPay E ρbar) (measurable_obeyPay E ρbar) _
      (abs_obeyPay_le E ρbar), recValueAt_obey_eq c _ n h hd]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [hnx] with z hz
    exact (inner_obey E μ₀ ρbar ρlow c π n h z hz).symm
theorem meas_int_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X × Y → ℝ) (hf : Measurable f) (ν : Measure Y) [SFinite ν] :
    Measurable fun x => ∫ y, f (x, y) ∂ν :=
  (hf.stronglyMeasurable.integral_prod_right').measurable
theorem meas_app (n : ℕ) (h : Hist Θ A Unit n) :
    Measurable fun p : (Belief Θ × A) × unitInterval =>
      h.append ((p.1.1, p.1.2, p.1.2, (), p.2) : Rec Θ A Unit) :=
  (measurable_append n).comp (measurable_prodMk_left.comp meas_psi)
noncomputable def Dlt (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (c : Contract E μ₀)
    (V : ℝ → ℝ) (n : ℕ) (h : Hist Θ A Unit n) : ℝ :=
  senValueAt c (constPenal ρlow) n h -
    V (wval E ρbar (enc E ρbar (recValueAt c (constPenal ρlow) RStrategy.obey n h)))
theorem measurable_Dlt (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (c : Contract E μ₀)
    (V : ℝ → ℝ) (hV : Measurable V) (n : ℕ) : Measurable (Dlt E μ₀ ρbar ρlow c V n) :=
  (measurable_senValueAt c _ n).sub (hV.comp ((measurable_wval E ρbar).comp
    ((measurable_enc E ρbar).comp (measurable_recValueAt c _ _ n))))
theorem abs_Dlt_le (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (c : Contract E μ₀)
    (V : ℝ → ℝ) (BV : ℝ) (hVb : ∀ w, |V w| ≤ BV) (n : ℕ) (h : Hist Θ A Unit n) :
    |Dlt E μ₀ ρbar ρlow c V n h| ≤ supNorm E.v + E.k * E.C + BV := by
  unfold Dlt
  exact (abs_sub _ _).trans (add_le_add (abs_senValueAt_le c _ n h) (hVb _))
theorem objC_pch (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (c : Contract E μ₀)
    (π : Cpl Θ) (n : ℕ) (h : Hist Θ A Unit n)
    (V : ℝ → ℝ) (hV : Measurable V) (BV : ℝ) (hVb : ∀ w, |V w| ≤ BV) :
    objC E ρbar V (pch E μ₀ ρbar ρlow c π n h) =
      ∫ z, ∫ ω, ((1 - E.δ) * (E.expV z.1 z.2 - E.k * c.transfer n (h, z.1, z.2)) +
        E.δ * V (wval E ρbar (enc E ρbar (recValueAt c (constPenal ρlow) RStrategy.obey (n + 1)
          (h.append (z.1, z.2, z.2, (), ω))))))
        ∂(volume : Measure unitInterval) ∂(c.stage n h) := by
  unfold objC
  have hG : Measurable fun x : ChoicePt Θ A => (1 - E.δ) * (E.expV x.1.2.1 x.1.2.2 -
      E.k * tval E x.2.1) + E.δ * V (wval E ρbar x.2.2) :=
    (measurable_const.mul (((measurable_expV E).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))).sub
      (measurable_const.mul ((measurable_tval E).comp (measurable_fst.comp measurable_snd))))).add
    (measurable_const.mul (hV.comp ((measurable_wval E ρbar).comp
      (measurable_snd.comp measurable_snd))))
  rw [integral_pch E μ₀ ρbar ρlow c π n h _ hG (supNorm E.v + E.k * E.C + BV) (fun x => by
    refine conv_abs E.δ_pos E.δ_lt_one ?_ ?_
    · have h1 := abs_expV_le E x.1.2.1 x.1.2.2
      have h2 := tval_mem E x.2.1
      have hk := E.k_pos
      have : |E.k * tval E x.2.1| ≤ E.k * E.C := by
        rw [abs_mul, abs_of_pos hk, abs_of_nonneg h2.1]
        exact mul_le_mul_of_nonneg_left h2.2 hk.le
      have := hVb 0
      have := abs_nonneg (V 0)
      exact (abs_sub _ _).trans (by linarith)
    · have := abs_expV_le E x.1.2.1 x.1.2.2
      have := abs_nonneg (E.expV x.1.2.1 x.1.2.2)
      have := mul_nonneg E.k_pos.le (C_nonneg E)
      linarith [hVb (wval E ρbar x.2.2)])]
  refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae
    (Eventually.of_forall fun ω => ?_))
  show (1 - E.δ) * (E.expV z.1 z.2 - E.k * tval E (xenc E (c.transfer n (h, z.1, z.2)))) + _ = _
  rw [tval_xenc E (c.transfer_nonneg _ _) (c.transfer_le _ _)]
  rfl
theorem rec_ineq (hiid : E.IsIID μ₀) (c : Contract E μ₀)
    (Sx : Set (ProbabilityMeasure (Belief Θ))) (ρbar ρlow : ProbabilityMeasure (Belief Θ))
    (hc : UsesOnly Sx c) (hbar : IsBoundedPosetWith Sx ρbar)
    (hlow : IsLeastInformative E Sx ρlow) (hob : Obedient c (constPenal ρlow))
    (sol : FESol E Sx ρbar ρlow) (BV : ℝ) (hVb : ∀ w, |sol.V w| ≤ BV) (n : ℕ) :
    ∀ᵐ h ∂(histLaw c (constPenal ρlow) n),
      Dlt E μ₀ ρbar ρlow c sol.V n h ≤
        E.δ * ∫ r, Dlt E μ₀ ρbar ρlow c sol.V (n + 1) (h.append r)
          ∂(stepKernel c (constPenal ρlow) RStrategy.obey n h) := by
  set D := E.noTransferValue (ρlow : Measure (Belief Θ))
  have hU1 := ae_histLaw_succ E μ₀ c (constPenal ρlow) n
    (fun x => D ≤ recValueAt c (constPenal ρlow) RStrategy.obey (n + 1) x)
    (measurableSet_le measurable_const (measurable_recValueAt c _ _ _))
    (U_ge_D E μ₀ hiid c Sx ρlow hc hlow hob (n + 1))
  have hwlo : wlo E ≤ D := by
    have := abs_noTransferValue_le E ρlow; rw [abs_le] at this; unfold wlo; linarith [this.1]
  filter_upwards [ae_notDeviated_histLaw c (constPenal ρlow) n,
    U_ge_D E μ₀ hiid c Sx ρlow hc hlow hob n, hU1,
    IC_static E μ₀ hiid c Sx ρlow hc hlow hob n] with h hd hu0 hu1 hic
  have hmem : recValueAt c (constPenal ρlow) RStrategy.obey n h ∈ Icc (wlo E) (whi E ρbar) :=
    ⟨hwlo.trans hu0, U_le_whi E μ₀ c Sx ρbar ρlow hc hbar n h hd⟩
  have hnx : ∀ᵐ z ∂(c.stage n h), ∀ᵐ ω ∂(volume : Measure unitInterval),
      recValueAt c (constPenal ρlow) RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, (), ω)) ∈
        Icc (wlo E) (whi E ρbar) :=
    hu1.mono fun z hz => hz.mono fun ω hω => ⟨hwlo.trans hω,
      U_le_whi E μ₀ c Sx ρbar ρlow hc hbar (n + 1) _ (notDev_append h hd z.1 z.2 ((), ω))⟩
  obtain ⟨ρ, hρ, hρe⟩ := hc n h
  obtain ⟨π, hπ⟩ := exists_coupling ρbar ρ (hbar.2 ρ hρ)
  have hπ' : CouplingOf (c.experiment n h) ρbar π := hρe ▸ hπ
  have hfeas := feas_pch E μ₀ ρbar ρlow Sx c π n h hd hπ' ⟨ρ, hρ, hπ⟩ hic hnx
  have hup := sol.upper _ hmem _ hfeas
  rw [objC_pch E μ₀ ρbar ρlow c π n h sol.V sol.V_meas BV hVb] at hup
  have hDm := measurable_Dlt E μ₀ ρbar ρlow c sol.V sol.V_meas (n + 1)
  have hDb := abs_Dlt_le E μ₀ ρbar ρlow c sol.V BV hVb (n + 1)
  rw [integral_step_obey c _ n h hd (fun r => Dlt E μ₀ ρbar ρlow c sol.V (n + 1) (h.append r))
    (hDm.comp (measurable_append n |>.comp measurable_prodMk_left)) _ (fun r => hDb _)]
  unfold Dlt
  rw [wval_enc E ρbar hmem, senValueAt_eq c _ n h hd]
  set F1 : (Belief Θ × A) × unitInterval → ℝ := fun p =>
    (1 - E.δ) * (E.expV p.1.1 p.1.2 - E.k * c.transfer n (h, p.1.1, p.1.2)) +
      E.δ * sol.V (wval E ρbar (enc E ρbar (recValueAt c (constPenal ρlow) RStrategy.obey (n + 1)
        (h.append (p.1.1, p.1.2, p.1.2, (), p.2)))))
  set F2 : (Belief Θ × A) × unitInterval → ℝ := fun p =>
    Dlt E μ₀ ρbar ρlow c sol.V (n + 1) (h.append (p.1.1, p.1.2, p.1.2, (), p.2))
  have hF1m : Measurable F1 :=
    (measurable_const.mul (((measurable_expV E).comp measurable_fst).sub
      (measurable_const.mul ((c.transfer_measurable n).comp (by fun_prop))))).add
    (measurable_const.mul (sol.V_meas.comp ((measurable_wval E ρbar).comp
      ((measurable_enc E ρbar).comp ((measurable_recValueAt c _ _ (n + 1)).comp (meas_app n h))))))
  have hF2m : Measurable F2 := hDm.comp (meas_app n h)
  have hF1b : ∀ p, |F1 p| ≤ supNorm E.v + E.k * E.C + BV := by
    intro p
    refine conv_abs E.δ_pos E.δ_lt_one ?_ ?_
    · have h1 := abs_expV_le E p.1.1 p.1.2
      have h2 := c.transfer_nonneg n (h, p.1.1, p.1.2)
      have h3 := c.transfer_le n (h, p.1.1, p.1.2)
      have hk := E.k_pos
      have := abs_nonneg (sol.V 0); have := hVb 0
      rw [abs_le] at h1 ⊢; constructor <;> nlinarith
    · have := abs_nonneg (E.expV p.1.1 p.1.2)
      have := mul_nonneg E.k_pos.le (C_nonneg E)
      have := supNorm_nonneg' E.v
      have h4 := hVb (wval E ρbar (enc E ρbar (recValueAt c (constPenal ρlow) RStrategy.obey (n + 1)
        (h.append (p.1.1, p.1.2, p.1.2, (), p.2)))))
      linarith
  have hpt : ∀ z : Belief Θ × A, senObey c (constPenal ρlow) n h z.1 z.2 =
      ∫ ω, F1 (z, ω) ∂(volume : Measure unitInterval) +
        E.δ * ∫ ω, F2 (z, ω) ∂(volume : Measure unitInterval) := by
    intro z
    have hS : Measurable fun ω : unitInterval => senValueAt c (constPenal ρlow) (n + 1)
        (h.append (z.1, z.2, z.2, (), ω)) :=
      (measurable_senValueAt c _ (n + 1)).comp ((meas_app n h).comp measurable_prodMk_left)
    have hW : Measurable fun ω : unitInterval => sol.V (wval E ρbar (enc E ρbar
        (recValueAt c (constPenal ρlow) RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, (), ω))))) :=
      (sol.V_meas.comp ((measurable_wval E ρbar).comp ((measurable_enc E ρbar).comp
        ((measurable_recValueAt c _ _ (n + 1)).comp ((meas_app n h).comp measurable_prodMk_left)))))
    have iS := intg (μ := (volume : Measure unitInterval)) hS
      (fun _ => abs_senValueAt_le c _ _ _)
    have iW := intg (μ := (volume : Measure unitInterval)) hW (fun _ => hVb _)
    unfold senObey
    rw [integral_sigvol]
    simp only [F1, F2, Dlt]
    rw [integral_add (integrable_const _) (iW.const_mul _), integral_const, integral_const_mul,
      integral_sub iS iW]
    simp only [probReal_univ, one_smul]
    ring
  have i1 : Integrable (fun z : Belief Θ × A => ∫ ω, F1 (z, ω) ∂(volume : Measure unitInterval))
      (c.stage n h) := intg (meas_int_prod F1 hF1m _) (fun z => abs_int_le fun ω => hF1b _)
  have i2 : Integrable (fun z : Belief Θ × A => ∫ ω, F2 (z, ω) ∂(volume : Measure unitInterval))
      (c.stage n h) := intg (meas_int_prod F2 hF2m _) (fun z => abs_int_le fun ω => hDb _)
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add i1 (i2.const_mul _),
    integral_const_mul]
  have : ∫ z, ∫ ω, F1 (z, ω) ∂(volume : Measure unitInterval) ∂(c.stage n h) ≤
      sol.V (recValueAt c (constPenal ρlow) RStrategy.obey n h) := hup
  show _ - _ ≤ E.δ * ∫ z, ∫ ω, F2 (z, ω) ∂(volume : Measure unitInterval) ∂(c.stage n h)
  linarith
end Main
end EX3
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
theorem upper_bound (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
    (ρbar : ProbabilityMeasure (Belief Θ)) (hbar : IsBoundedPosetWith Sx ρbar)
    (ρlow : ProbabilityMeasure (Belief Θ)) (hlow : IsLeastInformative E Sx ρlow)
    (sol : FESol E Sx ρbar ρlow) (c : Contract E μ₀) (hc : UsesOnly Sx c)
    (hob : Obedient c (constPenal ρlow)) :
    senValue c (constPenal ρlow) ≤ sol.V sol.w0 := by
  obtain ⟨BV, hVb⟩ := sol.V_bdd
  have hδ0 := E.δ_pos; have hδ1 := E.δ_lt_one
  have hP : ∀ n, IsProbabilityMeasure (histLaw c (constPenal ρlow) n) :=
    fun n => isProbabilityMeasure_histLaw c _ n
  set BD := supNorm E.v + E.k * E.C + BV
  let G : ∀ n, Hist Θ A Unit n → ℝ := fun n h => max (EX3.Dlt E μ₀ ρbar ρlow c sol.V n h) 0
  have hGm : ∀ n, Measurable (G n) := fun n =>
    (EX3.measurable_Dlt E μ₀ ρbar ρlow c sol.V sol.V_meas n).max measurable_const
  have hDb := EX3.abs_Dlt_le E μ₀ ρbar ρlow c sol.V BV hVb
  have hBD : 0 ≤ BD := by
    have := supNorm_nonneg' E.v; have := mul_nonneg E.k_pos.le (C_nonneg E)
    have := (abs_nonneg _).trans (hVb 0); simp only [BD]; linarith
  have hGb : ∀ n h, |G n h| ≤ BD := fun n h => by
    simp only [G]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hDb n h)) hBD
  let a : ℕ → ℝ := fun n => ∫ h, G n h ∂(histLaw c (constPenal ρlow) n)
  have hab : ∀ n, a n ≤ BD := fun n => by
    haveI := hP n
    exact EX3.int_le_of_ae_le (hGm n) (hGb n) (Eventually.of_forall fun h => (le_abs_self _).trans (hGb n h))
  have hstep : ∀ n, a n ≤ E.δ * a (n + 1) := by
    intro n
    haveI := hP n
    simp only [a]
    rw [EX3.integral_histLaw_succ E μ₀ c _ n (G (n + 1)) (hGm _) BD (hGb _), ← integral_const_mul]
    refine integral_mono_ae (EX3.intg (hGm n) (hGb n)) (EX3.intg (measurable_const.mul
      ((StronglyMeasurable.integral_kernel_prod_right'
        (κ := stepKernel c (constPenal ρlow) RStrategy.obey n)
        (f := fun p : Hist Θ A Unit n × Rec Θ A Unit => G (n + 1) (p.1.append p.2))
        ((hGm (n + 1)).comp (measurable_append n)).stronglyMeasurable).measurable)) (B := BD)
        (fun h => by
          rw [abs_mul, abs_of_pos hδ0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hδ1.le).trans
            (EX3.abs_int_le fun r => hGb _ _))) ?_
    filter_upwards [EX3.rec_ineq E μ₀ hiid c Sx ρbar ρlow hc hbar hlow hob sol BV hVb n] with h hh
    have hm := (EX3.measurable_Dlt E μ₀ ρbar ρlow c sol.V sol.V_meas (n + 1)).comp
      ((measurable_append n).comp (measurable_prodMk_left (x := h)))
    refine max_le (hh.trans (mul_le_mul_of_nonneg_left (integral_mono (EX3.intg hm
      (fun r => hDb _ _)) (EX3.intg ((hGm (n + 1)).comp ((measurable_append n).comp
        (measurable_prodMk_left (x := h)))) (fun r => hGb _ _))
      (fun r => le_max_left _ _)) hδ0.le)) (mul_nonneg hδ0.le
        (integral_nonneg fun r => le_max_right _ _))
  have hk : ∀ k, a 0 ≤ E.δ ^ k * a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a 0 ≤ E.δ ^ k * a k := ih
        _ ≤ E.δ ^ k * (E.δ * a (k + 1)) := mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg hδ0.le _)
        _ = E.δ ^ (k + 1) * a (k + 1) := by ring
  have ha0 : a 0 ≤ 0 := by
    have ht : Tendsto (fun k : ℕ => E.δ ^ k * BD) atTop (𝓝 (0 * BD)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).mul tendsto_const_nhds
    rw [zero_mul] at ht
    exact ge_of_tendsto' ht (fun k => (hk k).trans
      (mul_le_mul_of_nonneg_left (hab k) (pow_nonneg hδ0.le _)))
  rw [senValue_eq_integral]
  haveI := hP 0
  have hpt : ∀ h, senValueAt c (constPenal ρlow) 0 h ≤ sol.V sol.w0 + G 0 h := by
    intro h
    have h1 := sol.w0_max _ (EX3.wval_mem E ρbar (EX3.enc E ρbar
      (recValueAt c (constPenal ρlow) RStrategy.obey 0 h)))
    have h2 : EX3.Dlt E μ₀ ρbar ρlow c sol.V 0 h ≤ G 0 h := le_max_left _ _
    unfold EX3.Dlt at h2
    linarith
  calc ∫ h, senValueAt c (constPenal ρlow) 0 h ∂(histLaw c (constPenal ρlow) 0)
      ≤ ∫ h, (sol.V sol.w0 + G 0 h) ∂(histLaw c (constPenal ρlow) 0) :=
        integral_mono (EX3.intg (measurable_senValueAt c _ 0) (fun h => abs_senValueAt_le c _ 0 h))
          ((integrable_const _).add (EX3.intg (hGm 0) (hGb 0))) hpt
    _ = sol.V sol.w0 + a 0 := by
        rw [integral_add (integrable_const _) (EX3.intg (hGm 0) (hGb 0)), integral_const]
        simp [a]
    _ ≤ sol.V sol.w0 := by linarith
end PPA
end PayPersuade


