-- Prove2me | Definitions.hex_72.hex_57.Def_PayPersuade_PPA_OSD
-- name    : PayPersuade_PPA_OSD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:49:20.508925+00:00
-- url     : https://prove2.me/theorems/7257063e-492d-5115-a10a-f9ff65439d8e
-- title:
--   Paying and Persuading: one-shot deviation principle
-- statement:
--   The one-shot deviation principle for the dynamic persuasion model of *Paying and Persuading*.
--
--   Let $D_n(h)$ be a bounded measurable bound on the Receiver's continuation value at every off-path (deviated) history, valid for every contract and every Receiver strategy. Say that a contract satisfies *interim IC* if, almost surely on path, for every recommendation $(\mu,a)$ drawn at $h_n$ and every action $b\neq a$,
--   $$
--   (1-\delta)\,\mathbb E_\mu u(b,\theta)+\delta\,\mathbb E\big[D_{n+1}(h_n,(\mu,a,b,\hat s,\omega))\big]\ \le\ \text{Receiver's value from obeying }(\mu,a)\text{ at }h_n .
--   $$
--
--   1. (`obedient_of_intIC`) Interim IC implies obedience: at almost every on-path history, obeying is optimal among all Receiver continuation strategies.
--   2. (`intIC_of_obedient`) Conversely, if $D$ is attained off path by a fixed measurable static best response and $D_{n+1}$ does not depend on the deviating action, then obedience implies interim IC.
--
--   This is the standard reduction of dynamic obedience to one-period constraints used throughout Appendix A of the paper.
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
import Definitions.hex_9d.hex_f1.Def_PayPersuade_PPA_BelB
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
namespace OSD
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
theorem integral_bind_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) [IsProbabilityMeasure m] (K : α → Measure β)
    [IsProbabilityMeasure (m.bind K)] (F : β → ℝ) (hF : Measurable F) (M : ℝ)
    (hM : 0 ≤ M) (hFb : ∀ x, |F x| ≤ M) (g : α → ℝ) (hg : Integrable g m) (hgM : ∀ᵐ a ∂m, -M ≤ g a)
    (h : ∀ᵐ a ∂m, ∫⁻ x, ENNReal.ofReal (F x + M) ∂(K a) ≤ ENNReal.ofReal (g a + M)) :
    ∫ x, F x ∂(m.bind K) ≤ ∫ a, g a ∂m := by
  have hFi : Integrable F (m.bind K) :=
    Integrable.of_bound hF.aestronglyMeasurable M (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hFb x)
  have hFM : Integrable (fun x => F x + M) (m.bind K) := hFi.add (integrable_const M)
  have hgM' : Integrable (fun a => g a + M) m := hg.add (integrable_const M)
  have h1 : ENNReal.ofReal (∫ x, (F x + M) ∂(m.bind K)) =
      ∫⁻ x, ENNReal.ofReal (F x + M) ∂(m.bind K) :=
    ofReal_integral_eq_lintegral_ofReal hFM (Eventually.of_forall fun x => by
      have := hFb x; rw [abs_le] at this; simp only [Pi.zero_apply]; linarith)
  have h2 : ENNReal.ofReal (∫ a, (g a + M) ∂m) = ∫⁻ a, ENNReal.ofReal (g a + M) ∂m :=
    ofReal_integral_eq_lintegral_ofReal hgM' (hgM.mono fun a ha => by
      simp only [Pi.zero_apply]; linarith)
  have h3 : ∫⁻ x, ENNReal.ofReal (F x + M) ∂(m.bind K) ≤ ∫⁻ a, ENNReal.ofReal (g a + M) ∂m :=
    (Measure.lintegral_bind_le _ _ _).trans (lintegral_mono_ae h)
  rw [← h1, ← h2] at h3
  have hpos : 0 ≤ ∫ a, (g a + M) ∂m :=
    integral_nonneg_of_ae (hgM.mono fun a ha => by simp only [Pi.zero_apply]; linarith)
  have h4 := (ENNReal.ofReal_le_ofReal_iff hpos).1 h3
  rw [integral_add hFi (integrable_const M), integral_add hg (integrable_const M)] at h4
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h4
  linarith
theorem lintegral_map_le {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (ν : Measure γ) [IsProbabilityMeasure ν] (φ : γ → β) (hφ : Measurable φ) (F : β → ℝ)
    (hF : Measurable F) (M : ℝ) (hFb : ∀ x, |F x| ≤ M) (c : ℝ)
    (hc : ∫ y, F (φ y) ∂ν ≤ c) :
    ∫⁻ x, ENNReal.ofReal (F x + M) ∂(ν.map φ) ≤ ENNReal.ofReal (c + M) := by
  rw [lintegral_map (f := fun x => ENNReal.ofReal (F x + M))
    (ENNReal.measurable_ofReal.comp (hF.add_const M)) hφ]
  have hFi : Integrable (fun y => F (φ y)) ν :=
    Integrable.of_bound (hF.comp hφ).aestronglyMeasurable M (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hFb (φ x))
  have h1 : ENNReal.ofReal (∫ y, (F (φ y) + M) ∂ν) = ∫⁻ y, ENNReal.ofReal (F (φ y) + M) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (hFi.add (integrable_const M))
      (Eventually.of_forall fun x => by
        have := hFb (φ x); rw [abs_le] at this; simp only [Pi.zero_apply]; linarith)
  rw [← h1]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_add hFi (integrable_const M)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith
theorem lintegral_bind_le_const {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure γ) [IsProbabilityMeasure μ] (L : γ → Measure β) (f : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ b, ∫⁻ x, f x ∂(L b) ≤ c) : ∫⁻ x, f x ∂(μ.bind L) ≤ c := by
  refine (Measure.lintegral_bind_le _ _ _).trans ?_
  refine (lintegral_mono h).trans ?_
  simp
theorem abs_comb (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x y B : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |(1 - δ) * x + δ * y| ≤ B := by
  rw [abs_le] at *
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
theorem integrable_of_abs_le {γ : Type*} [MeasurableSpace γ] (μ : Measure γ) [IsFiniteMeasure μ]
    (f : γ → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hb x)
theorem measurable_nuObey (E : Env Θ A S) :
    Measurable (fun z : Belief Θ × A =>
      ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
        (fun y => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S))) := by
  let κ : Kernel (Belief Θ × A) ((Belief Θ × A) × (S × unitInterval)) :=
    Kernel.deterministic id measurable_id ×ₖ
      ((E.signalKernel.comap Prod.fst measurable_fst) ×ₖ
        Kernel.const (Belief Θ × A) (volume : Measure unitInterval))
  have hψ : Measurable fun p : (Belief Θ × A) × (S × unitInterval) =>
      ((p.1.1, p.1.2, p.1.2, p.2.1, p.2.2) : Rec Θ A S) := by fun_prop
  have : (fun z : Belief Θ × A =>
      ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
        (fun y => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S))) = fun z => (κ.map (fun p : (Belief Θ × A) × (S × unitInterval) =>
      ((p.1.1, p.1.2, p.1.2, p.2.1, p.2.2) : Rec Θ A S))) z := by
    funext z
    rw [Kernel.map_apply _ hψ]
    simp only [κ, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply,
      Kernel.const_apply, id]
    rw [Measure.dirac_prod, Measure.map_map hψ measurable_prodMk_left]
    rfl
  rw [this]
  exact Kernel.measurable _
section Good
variable {E : Env Θ A S} {μ₀ : Belief Θ}
def ICat (c : Contract E μ₀) (pen : PenalCode Θ A S) (D : (n : ℕ) → Hist Θ A S n → ℝ)
    (n : ℕ) (h : Hist Θ A S n) : Prop :=
  ¬ Deviated h ∧ ∀ᵐ z ∂(c.stage n h), ∀ b : A, b ≠ z.2 →
    devVal E D n h z.1 z.2 b ≤ obeyValue c pen n h z.1 z.2
def Good (c : Contract E μ₀) (pen : PenalCode Θ A S) (D : (n : ℕ) → Hist Θ A S n → ℝ)
    (n : ℕ) (h : Hist Θ A S n) : Prop :=
  ∀ s, n ≤ s → ∀ᵐ x ∂contLaw c pen RStrategy.obey n h, ICat c pen D s (x.hist s)
theorem good_ae (c : Contract E μ₀) (pen : PenalCode Θ A S) (D : (n : ℕ) → Hist Θ A S n → ℝ)
    (hic : IntIC c pen D) (n : ℕ) : ∀ᵐ h ∂histLaw c pen n, Good c pen D n h := by
  unfold Good
  have : ∀ s, ∀ᵐ h ∂histLaw c pen n, n ≤ s →
      ∀ᵐ x ∂contLaw c pen RStrategy.obey n h, ICat c pen D s (x.hist s) := by
    intro s
    by_cases hns : n ≤ s
    · have hs : ∀ᵐ h ∂histLaw c pen s, ICat c pen D s h :=
        (ae_notDeviated_histLaw c pen s).and (hic s)
      have h1 : ∀ᵐ x ∂pathLaw c pen RStrategy.obey, ICat c pen D s (x.hist s) :=
        ae_of_ae_map (Preorder.measurable_frestrictLe s).aemeasurable hs
      rw [pathLaw_eq_bind c pen RStrategy.obey n] at h1
      have h2 := Measure.ae_ae_of_ae_bind (measurable_contLaw c pen RStrategy.obey n).aemeasurable h1
      exact h2.mono fun h hh _ => hh
    · exact Eventually.of_forall fun h hh => absurd hh hns
  have := ae_all_iff.2 this
  exact this.mono fun h hh s => hh s
theorem hist_eq_of_extends {n : ℕ} (h h' : Hist Θ A S n) (he : Extends h' h) : h' = h := by
  obtain ⟨hle, he⟩ := he
  rw [← he]
  rfl
theorem good_icat (c : Contract E μ₀) (pen : PenalCode Θ A S) (D : (n : ℕ) → Hist Θ A S n → ℝ)
    (n : ℕ) (h : Hist Θ A S n) (hg : Good c pen D n h) : ICat c pen D n h := by
  have := isProbabilityMeasure_contLaw c pen RStrategy.obey n h
  obtain ⟨x, hx1, hx2⟩ := ((hg n le_rfl).and
    (ae_extends_contLaw c pen RStrategy.obey n h n le_rfl)).exists
  rwa [hist_eq_of_extends _ _ hx2] at hx1
theorem measurable_append_const {n : ℕ} (h : Hist Θ A S n) :
    Measurable fun r : Rec Θ A S => h.append r :=
  (measurable_append n).comp (measurable_const.prodMk measurable_id)
theorem good_succ (c : Contract E μ₀) (pen : PenalCode Θ A S) (D : (n : ℕ) → Hist Θ A S n → ℝ)
    (n : ℕ) (h : Hist Θ A S n) (hd : ¬ Deviated h) (hg : Good c pen D n h) :
    ∀ᵐ z ∂(c.stage n h), ∀ᵐ y ∂((E.signalKernel z.1).prod (volume : Measure unitInterval)),
      Good c pen D (n + 1) (h.append (z.1, z.2, z.2, y.1, y.2)) := by
  have hr : ∀ᵐ r ∂(stepKernel c pen RStrategy.obey n h), Good c pen D (n + 1) (h.append r) := by
    unfold Good
    have : ∀ s, ∀ᵐ r ∂(stepKernel c pen RStrategy.obey n h), n + 1 ≤ s →
        ∀ᵐ x ∂contLaw c pen RStrategy.obey (n + 1) (h.append r), ICat c pen D s (x.hist s) := by
      intro s
      by_cases hns : n + 1 ≤ s
      · have h1 := hg s (by omega)
        rw [contLaw_eq_bind] at h1
        have h2 := Measure.ae_ae_of_ae_bind
          ((measurable_contLaw c pen RStrategy.obey (n + 1)).comp
            (measurable_append_const h)).aemeasurable h1
        exact h2.mono fun r hh _ => hh
      · exact Eventually.of_forall fun r hh => absurd hh hns
    exact (ae_all_iff.2 this).mono fun r hh s => hh s
  rw [stepKernel_obey c pen n h hd] at hr
  have h3 := Measure.ae_ae_of_ae_bind (measurable_nuObey E).aemeasurable hr
  refine h3.mono fun z hz => ?_
  exact ae_of_ae_map (f := fun y : S × unitInterval => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S))
    (p := fun r => Good c pen D (n + 1) (h.append r)) (by fun_prop) hz
theorem abs_integral_le_of_abs_le {γ : Type*} [MeasurableSpace γ] (μ : Measure γ)
    [IsProbabilityMeasure μ] (f : γ → ℝ) (hf : Measurable f) (B : ℝ) (h : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := by
  have hi := integrable_of_abs_le μ f hf B h
  rw [abs_le]; constructor
  · have := integral_mono (integrable_const (-B)) hi (fun x => (abs_le.1 (h x)).1)
    simpa using this
  · have := integral_mono hi (integrable_const B) (fun x => (abs_le.1 (h x)).2)
    simpa using this
theorem measurable_post_act :
    Measurable fun r : Rec Θ A S => (r.post, r.act) := by
  unfold Rec.post Rec.act; fun_prop
theorem measurable_rec_mk (z : Belief Θ × A) (b : A) :
    Measurable fun y : S × unitInterval => ((z.1, z.2, b, y.1, y.2) : Rec Θ A S) := by
  fun_prop
theorem abs_obeyValue_le (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) (μ : Belief Θ) (a : A) :
    |obeyValue c pen n h μ a| ≤ supNorm E.u + E.C := by
  unfold obeyValue
  have hU := abs_expU_le E μ a
  have ht0 := c.transfer_nonneg n (h, μ, a)
  have ht1 := c.transfer_le n (h, μ, a)
  have hI := abs_integral_le_of_abs_le ((E.signalKernel μ).prod (volume : Measure unitInterval))
    (fun z => recValueAt c pen RStrategy.obey (n + 1) (h.append (μ, a, a, z.1, z.2)))
    ((measurable_recValueAt c pen RStrategy.obey (n + 1)).comp
      ((measurable_append_const h).comp (measurable_rec_mk (μ, a) a)))
    (supNorm E.u + E.C) (fun z => abs_recValueAt_le _ _ _ _ _)
  apply abs_comb E.δ E.δ_pos.le E.δ_lt_one.le _ _ _ _ hI
  rw [abs_le] at hU ⊢
  constructor <;> linarith [hU.1, hU.2]
theorem main_bound (c : Contract E μ₀) (pen : PenalCode Θ A S)
    (D : (n : ℕ) → Hist Θ A S n → ℝ) (hDm : ∀ n, Measurable (D n))
    (hDb : ∃ B, ∀ n h, |D n h| ≤ B) (hpen : PenalBound E μ₀ pen D) (σR : RStrategy Θ A S)
    (k : ℕ) : ∀ n (h : Hist Θ A S n), Good c pen D n h →
      recValueAt c pen σR n h ≤
        recValueAt c pen RStrategy.obey n h + 2 * (supNorm E.u + E.C) * E.δ ^ k := by
  have hδ0 := E.δ_pos.le
  have hδ1 := E.δ_lt_one.le
  have hU := supNorm_nonneg' E.u
  have hC := C_nonneg E
  obtain ⟨BD, hBD⟩ := hDb
  induction k with
  | zero =>
    intro n h _
    have h1 := abs_recValueAt_le c pen σR n h
    have h2 := abs_recValueAt_le c pen RStrategy.obey n h
    rw [abs_le] at h1 h2
    simp only [pow_zero, mul_one]
    linarith [h1.2, h2.1]
  | succ k ih =>
    intro n h hg
    obtain ⟨hd, hIC⟩ := good_icat c pen D n h hg
    have hsucc := good_succ c pen D n h hd hg
    set B := supNorm E.u + E.C with hB
    have hP : IsProbabilityMeasure (stepKernel c pen σR n h) := inferInstance
    rw [stepKernel_notDeviated c pen σR n h hd] at hP
    rw [recValueAt_succ c pen σR n h, stepKernel_notDeviated c pen σR n h hd,
      recValueAt_obey_eq c pen n h hd]
    set F : Rec Θ A S → ℝ := fun r => (1 - E.δ) * (E.expU r.post r.act + paidTransfer c n h r) +
      E.δ * recValueAt c pen σR (n + 1) (h.append r) with hFdef
    have hFm : Measurable F := by
      refine Measurable.add (Measurable.const_mul (Measurable.add
        ((measurable_expU E).comp measurable_post_act) ?_) _) (Measurable.const_mul ?_ _)
      · exact (measurable_paidTransfer c n).comp (measurable_const.prodMk measurable_id)
      · exact (measurable_recValueAt c pen σR (n + 1)).comp (measurable_append_const h)
    have hFb : ∀ r, |F r| ≤ B := by
      intro r
      apply abs_comb E.δ hδ0 hδ1 _ _ _ _ (abs_recValueAt_le _ _ _ _ _)
      have h1 := abs_expU_le E r.post r.act
      have h2 := paidTransfer_nonneg c n h r
      have h3 := paidTransfer_le c n h r
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    set ε := E.δ * (2 * B * E.δ ^ k) with hε
    have hε0 : 0 ≤ ε := by positivity
    set g : Belief Θ × A → ℝ := fun z => obeyValue c pen n h z.1 z.2 + ε with hgdef
    have hgo : Measurable fun z : Belief Θ × A => obeyValue c pen n h z.1 z.2 :=
      (measurable_obeyValue c pen n).comp (measurable_const.prodMk measurable_id)
    have hgoi : Integrable (fun z : Belief Θ × A => obeyValue c pen n h z.1 z.2) (c.stage n h) :=
      integrable_of_abs_le _ _ hgo B (fun z => abs_obeyValue_le c pen n h z.1 z.2)
    have key : ∫ r, F r ∂((c.stage n h).bind (fun z => ((σR.act n (h, z)).bind (fun b =>
        ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
          (fun y => (z.1, z.2, b, y.1, y.2)))))) ≤ ∫ z, g z ∂(c.stage n h) := by
      refine integral_bind_le _ _ F hFm (2 * B) (by positivity) (fun r => (hFb r).trans
        (by linarith)) g (hgoi.add (integrable_const ε)) (Eventually.of_forall fun z => by
          have := abs_obeyValue_le c pen n h z.1 z.2
          rw [abs_le] at this; simp only [g]; linarith [this.1]) ?_
      filter_upwards [hIC, hsucc] with z hz1 hz2
      apply lintegral_bind_le_const
      intro b
      apply lintegral_map_le _ _ (measurable_rec_mk z b) F hFm (2 * B)
        (fun r => (hFb r).trans (by linarith))
      by_cases hb : b = z.2
      · subst hb
        have hpaid : ∀ y : S × unitInterval,
            paidTransfer c n h (z.1, z.2, z.2, y.1, y.2) = c.transfer n (h, z.1, z.2) := by
          intro y; simp [paidTransfer, hd, Rec.recAct, Rec.act, Rec.post]
        have hVm : Measurable fun y : S × unitInterval =>
            recValueAt c pen RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, y.1, y.2)) :=
          (measurable_recValueAt c pen RStrategy.obey (n + 1)).comp
            ((measurable_append_const h).comp (measurable_rec_mk z z.2))
        have hVi := integrable_of_abs_le ((E.signalKernel z.1).prod (volume : Measure unitInterval))
          _ hVm B (fun y => abs_recValueAt_le _ _ _ _ _)
        calc ∫ y, F (z.1, z.2, z.2, y.1, y.2) ∂((E.signalKernel z.1).prod volume)
            ≤ ∫ y, ((1 - E.δ) * (E.expU z.1 z.2 + c.transfer n (h, z.1, z.2)) + ε +
                E.δ * recValueAt c pen RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, y.1, y.2)))
                ∂((E.signalKernel z.1).prod volume) := by
              refine integral_mono_ae (integrable_of_abs_le _ _ (hFm.comp (measurable_rec_mk z z.2))
                B (fun y => hFb _)) ((integrable_const _).add (hVi.const_mul _)) ?_
              filter_upwards [hz2] with y hy
              have := ih (n + 1) _ hy
              simp only [F, hpaid, Rec.post, Rec.act]
              nlinarith
          _ = g z := by
              rw [integral_add (integrable_const _) (hVi.const_mul _), integral_const,
                integral_const_mul]
              simp only [probReal_univ, smul_eq_mul, one_mul, g, obeyValue]
              ring
      · have hdev : ∀ y : S × unitInterval, Deviated (h.append (z.1, z.2, b, y.1, y.2)) :=
          fun y => (deviated_append _ _).2 (Or.inr (by
            simp only [Rec.recAct, Rec.act]; exact Ne.symm hb))
        have hpaid : ∀ y : S × unitInterval, paidTransfer c n h (z.1, z.2, b, y.1, y.2) = 0 := by
          intro y
          have hne : z.2 ≠ b := Ne.symm hb
          simp [paidTransfer, Rec.recAct, Rec.act, hne]
        have hDi := integrable_of_abs_le ((E.signalKernel z.1).prod (volume : Measure unitInterval))
          (fun y : S × unitInterval => D (n + 1) (h.append (z.1, z.2, b, y.1, y.2)))
          ((hDm (n + 1)).comp ((measurable_append_const h).comp (measurable_rec_mk z b))) BD
          (fun y => hBD _ _)
        calc ∫ y, F (z.1, z.2, b, y.1, y.2) ∂((E.signalKernel z.1).prod volume)
            ≤ ∫ y, ((1 - E.δ) * E.expU z.1 b +
                E.δ * D (n + 1) (h.append (z.1, z.2, b, y.1, y.2)))
                ∂((E.signalKernel z.1).prod volume) := by
              refine integral_mono (integrable_of_abs_le _ _ (hFm.comp (measurable_rec_mk z b))
                B (fun y => hFb _)) ((integrable_const _).add (hDi.const_mul _)) ?_
              intro y
              have := hpen c σR (n + 1) _ (hdev y)
              simp only [F, hpaid, Rec.post, Rec.act, add_zero]
              nlinarith
          _ = devVal E D n h z.1 z.2 b := by
              rw [integral_add (integrable_const _) (hDi.const_mul _), integral_const,
                integral_const_mul]
              simp only [probReal_univ, smul_eq_mul, one_mul, devVal]
          _ ≤ obeyValue c pen n h z.1 z.2 := hz1 b hb
          _ ≤ g z := by simp only [g]; linarith
    refine key.trans (le_of_eq ?_)
    simp only [g]
    rw [integral_add hgoi (integrable_const ε), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, ε, pow_succ]
    ring
theorem integral_le_add_of_ae {γ : Type*} [MeasurableSpace γ] (μ : Measure γ)
    [IsProbabilityMeasure μ] (f g : γ → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (c : ℝ)
    (h : ∀ᵐ x ∂μ, f x ≤ g x + c) : ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ + c := by
  have := integral_mono_ae hf (g := fun x => g x + c) (hg.add (integrable_const c)) h
  rw [integral_add hg (integrable_const c)] at this
  simpa using this
theorem measurableSet_obeyed : MeasurableSet {r : Rec Θ A S | ¬ r.recAct = r.act} :=
  (measurableSet_eq_fun (by unfold Rec.recAct; fun_prop) (by unfold Rec.act; fun_prop)).compl
theorem ae_obeyed (c : Contract E μ₀) (pen : PenalCode Θ A S) (m : ℕ) (h : Hist Θ A S m)
    (hd : ¬ Deviated h) : ∀ᵐ r ∂(stepKernel c pen RStrategy.obey m h), r.recAct = r.act := by
  rw [stepKernel_obey c pen m h hd, ae_iff,
    Measure.bind_apply measurableSet_obeyed (measurable_nuObey E).aemeasurable]
  have : ∀ z : Belief Θ × A, (((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
      (fun y => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S))) {r : Rec Θ A S | ¬ r.recAct = r.act} = 0 := by
    intro z
    rw [Measure.map_apply (measurable_rec_mk z z.2) measurableSet_obeyed]
    have he : (fun y : S × unitInterval => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S)) ⁻¹'
        {r : Rec Θ A S | ¬ r.recAct = r.act} = ∅ := by
      ext y; simp [Rec.recAct, Rec.act]
    rw [he, measure_empty]
  simp [this]
theorem obey_act_apply (m : ℕ) (x : Hist Θ A S m × (Belief Θ × A)) :
    (RStrategy.obey (Θ := Θ) (A := A) (S := S)).act m x = Measure.dirac x.2.2 := by
  simp [RStrategy.obey, Kernel.deterministic_apply]
theorem agree_bound (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) (N : ℕ)
    (hσ : ∀ m, N ≤ m → ∀ (h : Hist Θ A S m) (z : Belief Θ × A), ¬ Deviated h →
      σR.act m (h, z) = Measure.dirac z.2) (k : ℕ) :
    ∀ m, N ≤ m → ∀ h : Hist Θ A S m, ¬ Deviated h →
      |recValueAt c pen σR m h - recValueAt c pen RStrategy.obey m h| ≤
        2 * (supNorm E.u + E.C) * E.δ ^ k := by
  have hδ0 := E.δ_pos.le
  have hδ1 := E.δ_lt_one.le
  have hU := supNorm_nonneg' E.u
  have hC := C_nonneg E
  induction k with
  | zero =>
    intro m _ h _
    have h1 := abs_recValueAt_le c pen σR m h
    have h2 := abs_recValueAt_le c pen RStrategy.obey m h
    rw [abs_le] at h1 h2 ⊢
    simp only [pow_zero, mul_one]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  | succ k ih =>
    intro m hm h hd
    set B := supNorm E.u + E.C with hB
    have hstep : stepKernel c pen σR m h = stepKernel c pen RStrategy.obey m h := by
      rw [stepKernel_notDeviated c pen σR m h hd, stepKernel_notDeviated c pen _ m h hd]
      congr 1
      funext z
      rw [hσ m hm h z hd, obey_act_apply]
    rw [recValueAt_succ c pen σR m h, recValueAt_succ c pen RStrategy.obey m h, hstep]
    have hFm : ∀ σ' : RStrategy Θ A S, Measurable fun r : Rec Θ A S =>
        (1 - E.δ) * (E.expU r.post r.act + paidTransfer c m h r) +
          E.δ * recValueAt c pen σ' (m + 1) (h.append r) := by
      intro σ'
      refine Measurable.add (Measurable.const_mul (Measurable.add
        ((measurable_expU E).comp measurable_post_act) ?_) _) (Measurable.const_mul ?_ _)
      · exact (measurable_paidTransfer c m).comp (measurable_const.prodMk measurable_id)
      · exact (measurable_recValueAt c pen σ' (m + 1)).comp (measurable_append_const h)
    have hFb : ∀ σ' : RStrategy Θ A S, ∀ r : Rec Θ A S,
        |(1 - E.δ) * (E.expU r.post r.act + paidTransfer c m h r) +
          E.δ * recValueAt c pen σ' (m + 1) (h.append r)| ≤ B := by
      intro σ' r
      apply abs_comb E.δ hδ0 hδ1 _ _ _ _ (abs_recValueAt_le _ _ _ _ _)
      have h1 := abs_expU_le E r.post r.act
      have h2 := paidTransfer_nonneg c m h r
      have h3 := paidTransfer_le c m h r
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    have hi := fun σ' => integrable_of_abs_le (stepKernel c pen RStrategy.obey m h) _ (hFm σ') B
      (hFb σ')
    have hae : ∀ᵐ r ∂(stepKernel c pen RStrategy.obey m h),
        |recValueAt c pen σR (m + 1) (h.append r) -
          recValueAt c pen RStrategy.obey (m + 1) (h.append r)| ≤ 2 * B * E.δ ^ k := by
      filter_upwards [ae_obeyed c pen m h hd] with r hr
      refine ih (m + 1) (by omega) _ ?_
      rw [deviated_append]
      exact fun h' => h'.elim hd (fun h'' => h'' hr)
    have e1 := integral_le_add_of_ae _ _ _ (hi σR) (hi RStrategy.obey) (E.δ * (2 * B * E.δ ^ k))
      (hae.mono fun r hr => by
        rw [abs_le] at hr
        nlinarith [hr.1, hr.2])
    have e2 := integral_le_add_of_ae _ _ _ (hi RStrategy.obey) (hi σR) (E.δ * (2 * B * E.δ ^ k))
      (hae.mono fun r hr => by
        rw [abs_le] at hr
        nlinarith [hr.1, hr.2])
    rw [abs_le, pow_succ]
    constructor <;> nlinarith
theorem agree_eq (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) (N : ℕ)
    (hσ : ∀ m, N ≤ m → ∀ (h : Hist Θ A S m) (z : Belief Θ × A), ¬ Deviated h →
      σR.act m (h, z) = Measure.dirac z.2) (m : ℕ) (hm : N ≤ m) (h : Hist Θ A S m)
    (hd : ¬ Deviated h) : recValueAt c pen σR m h = recValueAt c pen RStrategy.obey m h := by
  have hb := fun k => agree_bound c pen σR N hσ k m hm h hd
  have ht : Tendsto (fun k : ℕ => 2 * (supNorm E.u + E.C) * E.δ ^ k) atTop
      (𝓝 (2 * (supNorm E.u + E.C) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one E.δ_pos.le E.δ_lt_one)
  simp only [mul_zero] at ht
  have := ge_of_tendsto' ht hb
  have := abs_nonneg (recValueAt c pen σR m h - recValueAt c pen RStrategy.obey m h)
  have h0 : |recValueAt c pen σR m h - recValueAt c pen RStrategy.obey m h| = 0 := by linarith
  rw [abs_eq_zero, sub_eq_zero] at h0
  exact h0
theorem measurable_devVal (D : (n : ℕ) → Hist Θ A S n → ℝ) (hDm : ∀ n, Measurable (D n))
    (n : ℕ) (q : A) :
    Measurable fun p : Hist Θ A S n × (Belief Θ × A) => devVal E D n p.1 p.2.1 p.2.2 q := by
  unfold devVal
  refine Measurable.add (Measurable.const_mul ((measurable_expU E).comp
    (f := fun p : Hist Θ A S n × (Belief Θ × A) => (p.2.1, q)) (by fun_prop)) _)
    (Measurable.const_mul ?_ _)
  let κ : Kernel (Hist Θ A S n × (Belief Θ × A)) (S × unitInterval) :=
    (E.signalKernel.comap (fun p : Hist Θ A S n × (Belief Θ × A) => p.2.1) (by fun_prop)) ×ₖ
      Kernel.const _ (volume : Measure unitInterval)
  let f : (Hist Θ A S n × (Belief Θ × A)) × (S × unitInterval) → ℝ :=
    fun x => D (n + 1) (x.1.1.append (x.1.2.1, x.1.2.2, q, x.2.1, x.2.2))
  have hf : Measurable f := (hDm (n + 1)).comp ((measurable_append n).comp
    (f := fun x : (Hist Θ A S n × (Belief Θ × A)) × (S × unitInterval) =>
      (x.1.1, ((x.1.2.1, x.1.2.2, q, x.2.1, x.2.2) : Rec Θ A S))) (by fun_prop))
  have : (fun p : Hist Θ A S n × (Belief Θ × A) =>
      ∫ y, D (n + 1) (p.1.append (p.2.1, p.2.2, q, y.1, y.2))
        ∂((E.signalKernel p.2.1).prod (volume : Measure unitInterval))) =
      fun p => ∫ y, f (p, y) ∂(κ p) := by
    funext p
    simp only [κ, f, Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply]
  rw [this]
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
theorem lintegral_bind_dirac_le {β : Type*} [MeasurableSpace β] (b : A) (L : A → Measure β)
    (f : β → ℝ≥0∞) : ∫⁻ x, f x ∂((Measure.dirac b).bind L) ≤ ∫⁻ x, f x ∂(L b) := by
  refine (Measure.lintegral_bind_le _ _ _).trans ?_
  rw [lintegral_dirac]
open Classical in
theorem no_bad (c : Contract E μ₀) (pen : PenalCode Θ A S)
    (D : (n : ℕ) → Hist Θ A S n → ℝ) (hDm : ∀ n, Measurable (D n))
    (hDb : ∃ B, ∀ n h, |D n h| ≤ B) (am : Belief Θ → A) (ham : Measurable am)
    (hatt : ∀ (c : Contract E μ₀) (σR : RStrategy Θ A S),
      (∀ n (h : Hist Θ A S n) (z : Belief Θ × A), Deviated h →
        σR.act n (h, z) = Measure.dirac (am z.1)) →
      ∀ n (h : Hist Θ A S n), Deviated h → recValueAt c pen σR n h = D n h)
    (hob : Obedient c pen) (n : ℕ) (q : A) :
    ∀ᵐ h ∂histLaw c pen n, ∀ᵐ z ∂(c.stage n h),
      ¬ (q ≠ z.2 ∧ obeyValue c pen n h z.1 z.2 < devVal E D n h z.1 z.2 q) := by
  have hδ0 := E.δ_pos.le
  have hδ1 := E.δ_lt_one.le
  have hU := supNorm_nonneg' E.u
  have hC := C_nonneg E
  obtain ⟨BD, hBD⟩ := hDb
  set B := supNorm E.u + E.C with hB
  let Bad : (m : ℕ) → Set (Hist Θ A S m × (Belief Θ × A)) := fun m =>
    {p | m = n ∧ q ≠ p.2.2 ∧ obeyValue c pen m p.1 p.2.1 p.2.2 < devVal E D m p.1 p.2.1 p.2.2 q}
  have hBad : ∀ m, MeasurableSet (Bad m) := by
    intro m
    by_cases hm : m = n
    · have : Bad m = {p | q ≠ p.2.2} ∩
          {p | obeyValue c pen m p.1 p.2.1 p.2.2 < devVal E D m p.1 p.2.1 p.2.2 q} := by
        ext p; simp [Bad, hm]
      rw [this]
      refine MeasurableSet.inter ?_ (measurableSet_lt
        ((measurable_obeyValue c pen m).comp measurable_id) (measurable_devVal D hDm m q))
      exact (measurableSet_eq_fun measurable_const (by fun_prop)).compl
    · have : Bad m = ∅ := by ext p; simp [Bad, hm]
      rw [this]; exact MeasurableSet.empty
  let β : (m : ℕ) → Hist Θ A S m × (Belief Θ × A) → A := fun m x =>
    if Deviated x.1 then am x.2.1 else if x ∈ Bad m then q else x.2.2
  have hβ : ∀ m, Measurable (β m) := fun m =>
    Measurable.ite ((measurableSet_deviated m).preimage measurable_fst)
      (ham.comp (measurable_fst.comp measurable_snd))
      (Measurable.ite (hBad m) measurable_const (measurable_snd.comp measurable_snd))
  let σq : RStrategy Θ A S :=
    ⟨fun m => Kernel.deterministic (β m) (hβ m), fun m => inferInstance⟩
  have hσq : ∀ m x, σq.act m x = Measure.dirac (β m x) := by
    intro m x; simp [σq, Kernel.deterministic_apply]
  have hdevσ : ∀ m (h : Hist Θ A S m) (z : Belief Θ × A), Deviated h →
      σq.act m (h, z) = Measure.dirac (am z.1) := by
    intro m h z hd; rw [hσq]; simp [β, hd]
  have hagr : ∀ m, n + 1 ≤ m → ∀ (h : Hist Θ A S m) (z : Belief Θ × A), ¬ Deviated h →
      σq.act m (h, z) = Measure.dirac z.2 := by
    intro m hm h z hd
    rw [hσq]
    have : (h, z) ∉ Bad m := fun hh => by
      have := hh.1; omega
    simp [β, hd, this]
  have hvd := hatt c σq hdevσ
  have hve := fun m hm h hd => agree_eq c pen σq (n + 1) hagr m hm h hd
  filter_upwards [hob n, ae_notDeviated_histLaw c pen n] with h hh hd
  have hle := hh σq
  rw [recValueAt_obey_eq c pen n h hd] at hle
  let G : Belief Θ × A → ℝ := fun z =>
    if (h, z) ∈ Bad n then devVal E D n h z.1 z.2 q else obeyValue c pen n h z.1 z.2
  have hdvm : Measurable fun z : Belief Θ × A => devVal E D n h z.1 z.2 q :=
    (measurable_devVal D hDm n q).comp (measurable_const.prodMk measurable_id)
  have hobm : Measurable fun z : Belief Θ × A => obeyValue c pen n h z.1 z.2 :=
    (measurable_obeyValue c pen n).comp (measurable_const.prodMk measurable_id)
  have hBz : MeasurableSet {z : Belief Θ × A | (h, z) ∈ Bad n} :=
    (hBad n).preimage (measurable_const.prodMk measurable_id)
  have hGm : Measurable G := Measurable.ite hBz hdvm hobm
  set B' := B + |BD| with hB'
  have hBD0 : 0 ≤ |BD| := abs_nonneg _
  have hdvb : ∀ z : Belief Θ × A, |devVal E D n h z.1 z.2 q| ≤ B' := by
    intro z
    unfold devVal
    apply abs_comb E.δ hδ0 hδ1
    · have := abs_expU_le E z.1 q; linarith
    · have := abs_integral_le_of_abs_le ((E.signalKernel z.1).prod (volume : Measure unitInterval))
        (fun y : S × unitInterval => D (n + 1) (h.append (z.1, z.2, q, y.1, y.2)))
        ((hDm (n + 1)).comp ((measurable_append_const h).comp (measurable_rec_mk z q))) BD
        (fun y => hBD _ _)
      have := le_abs_self BD
      linarith
  have hobb : ∀ z : Belief Θ × A, |obeyValue c pen n h z.1 z.2| ≤ B' := by
    intro z; have := abs_obeyValue_le c pen n h z.1 z.2; linarith
  have hGb : ∀ z, |G z| ≤ B' := by
    intro z; simp only [G]; split_ifs
    · exact hdvb z
    · exact hobb z
  have hGi : Integrable G (c.stage n h) := integrable_of_abs_le _ G hGm B' hGb
  have hobi : Integrable (fun z : Belief Θ × A => obeyValue c pen n h z.1 z.2) (c.stage n h) :=
    integrable_of_abs_le _ _ hobm B' hobb
  have hlow : ∫ z, G z ∂(c.stage n h) ≤ recValueAt c pen σq n h := by
    have hP : IsProbabilityMeasure (stepKernel c pen σq n h) := inferInstance
    rw [stepKernel_notDeviated c pen σq n h hd] at hP
    rw [recValueAt_succ c pen σq n h, stepKernel_notDeviated c pen σq n h hd]
    set F : Rec Θ A S → ℝ := fun r => (1 - E.δ) * (E.expU r.post r.act + paidTransfer c n h r) +
      E.δ * recValueAt c pen σq (n + 1) (h.append r) with hFdef
    have hFm : Measurable F := by
      refine Measurable.add (Measurable.const_mul (Measurable.add
        ((measurable_expU E).comp measurable_post_act) ?_) _) (Measurable.const_mul ?_ _)
      · exact (measurable_paidTransfer c n).comp (measurable_const.prodMk measurable_id)
      · exact (measurable_recValueAt c pen σq (n + 1)).comp (measurable_append_const h)
    have hFb : ∀ r, |F r| ≤ B := by
      intro r
      apply abs_comb E.δ hδ0 hδ1 _ _ _ _ (abs_recValueAt_le _ _ _ _ _)
      have h1 := abs_expU_le E r.post r.act
      have h2 := paidTransfer_nonneg c n h r
      have h3 := paidTransfer_le c n h r
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    have key := integral_bind_le (c.stage n h) (fun z => (σq.act n (h, z)).bind (fun b =>
        ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
          (fun y => ((z.1, z.2, b, y.1, y.2) : Rec Θ A S)))) (fun r => - F r) hFm.neg (2 * B')
      (by positivity) (fun r => by rw [abs_neg]; have := hFb r; linarith)
      (fun z => - G z) hGi.neg (Eventually.of_forall fun z => by
        have := hGb z; rw [abs_le] at this; linarith [this.2]) (Eventually.of_forall fun z => by
        rw [hσq]
        refine (lintegral_bind_dirac_le _ _ _).trans ?_
        refine lintegral_map_le _ _ (measurable_rec_mk z _) (fun r => - F r) hFm.neg (2 * B')
          (fun r => by rw [abs_neg]; have := hFb r; linarith) (- G z) ?_
        rw [integral_neg, neg_le_neg_iff]
        by_cases hbz : (h, z) ∈ Bad n
        · have hβz : β n (h, z) = q := by simp [β, hd, hbz]
          rw [hβz]
          have hq : q ≠ z.2 := hbz.2.1
          have hdev : ∀ y : S × unitInterval, Deviated (h.append (z.1, z.2, q, y.1, y.2)) :=
            fun y => (deviated_append _ _).2 (Or.inr (by
              simp only [Rec.recAct, Rec.act]; exact Ne.symm hq))
          have hpaid : ∀ y : S × unitInterval,
              paidTransfer c n h (z.1, z.2, q, y.1, y.2) = 0 := by
            intro y
            have hne : z.2 ≠ q := Ne.symm hq
            simp [paidTransfer, Rec.recAct, Rec.act, hne]
          have hDi := integrable_of_abs_le
            ((E.signalKernel z.1).prod (volume : Measure unitInterval))
            (fun y : S × unitInterval => D (n + 1) (h.append (z.1, z.2, q, y.1, y.2)))
            ((hDm (n + 1)).comp ((measurable_append_const h).comp (measurable_rec_mk z q))) BD
            (fun y => hBD _ _)
          have : (fun y : S × unitInterval => F (z.1, z.2, q, y.1, y.2)) =
              fun y => (1 - E.δ) * E.expU z.1 q +
                E.δ * D (n + 1) (h.append (z.1, z.2, q, y.1, y.2)) := by
            funext y
            simp only [F, hpaid, Rec.post, Rec.act, add_zero, hvd (n + 1) _ (hdev y)]
          rw [this, integral_add (integrable_const _) (hDi.const_mul _), integral_const,
            integral_const_mul]
          simp only [probReal_univ, smul_eq_mul, one_mul, G, hbz, if_true, devVal, le_refl]
        · have hβz : β n (h, z) = z.2 := by simp [β, hd, hbz]
          rw [hβz]
          have hnd : ∀ y : S × unitInterval, ¬ Deviated (h.append (z.1, z.2, z.2, y.1, y.2)) :=
            fun y => by
              rw [deviated_append]
              exact fun h' => h'.elim hd (fun h'' => h'' rfl)
          have hpaid : ∀ y : S × unitInterval,
              paidTransfer c n h (z.1, z.2, z.2, y.1, y.2) = c.transfer n (h, z.1, z.2) := by
            intro y; simp [paidTransfer, hd, Rec.recAct, Rec.act, Rec.post]
          have hVm : Measurable fun y : S × unitInterval =>
              recValueAt c pen RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, y.1, y.2)) :=
            (measurable_recValueAt c pen RStrategy.obey (n + 1)).comp
              ((measurable_append_const h).comp (measurable_rec_mk z z.2))
          have hVi := integrable_of_abs_le
            ((E.signalKernel z.1).prod (volume : Measure unitInterval))
            _ hVm B (fun y => abs_recValueAt_le _ _ _ _ _)
          have : (fun y : S × unitInterval => F (z.1, z.2, z.2, y.1, y.2)) =
              fun y => (1 - E.δ) * (E.expU z.1 z.2 + c.transfer n (h, z.1, z.2)) +
                E.δ * recValueAt c pen RStrategy.obey (n + 1)
                  (h.append (z.1, z.2, z.2, y.1, y.2)) := by
            funext y
            simp only [F, hpaid, Rec.post, Rec.act, hve (n + 1) le_rfl _ (hnd y)]
          rw [this, integral_add (integrable_const _) (hVi.const_mul _), integral_const,
            integral_const_mul]
          simp only [probReal_univ, smul_eq_mul, one_mul, G, hbz, if_false, obeyValue, le_refl])
    rw [integral_neg, integral_neg, neg_le_neg_iff] at key
    exact key
  have hdiff : ∫ z, (G z - obeyValue c pen n h z.1 z.2) ∂(c.stage n h) = 0 := by
    have hnn : 0 ≤ fun z => G z - obeyValue c pen n h z.1 z.2 := by
      intro z
      simp only [Pi.zero_apply, G]
      split_ifs with hbz
      · linarith [hbz.2.2]
      · simp
    have h1 := integral_nonneg (μ := c.stage n h) hnn
    rw [integral_sub hGi hobi] at h1 ⊢
    linarith
  have hnn : 0 ≤ fun z => G z - obeyValue c pen n h z.1 z.2 := by
    intro z
    simp only [Pi.zero_apply, G]
    split_ifs with hbz
    · linarith [hbz.2.2]
    · simp
  have hz := (integral_eq_zero_iff_of_nonneg hnn (hGi.sub hobi)).1 hdiff
  filter_upwards [hz] with z hz0 hbad
  have hbz : (h, z) ∈ Bad n := ⟨rfl, hbad⟩
  simp only [Pi.zero_apply, G, hbz, if_true] at hz0
  linarith [hbad.2]
end Good
end OSD
section Main
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
variable {E : Env Θ A S} {μ₀ : Belief Θ}
theorem obedient_of_intIC (c : Contract E μ₀) (pen : PenalCode Θ A S)
    (D : (n : ℕ) → Hist Θ A S n → ℝ) (hDm : ∀ n, Measurable (D n))
    (hDb : ∃ B, ∀ n h, |D n h| ≤ B) (hpen : PenalBound E μ₀ pen D) (hic : IntIC c pen D) :
    Obedient c pen := by
  intro τ
  filter_upwards [OSD.good_ae c pen D hic τ] with h hg σR
  have hb : ∀ k : ℕ, recValueAt c pen σR τ h ≤
      recValueAt c pen RStrategy.obey τ h + 2 * (supNorm E.u + E.C) * E.δ ^ k :=
    fun k => OSD.main_bound c pen D hDm hDb hpen σR k τ h hg
  have ht : Tendsto (fun k : ℕ => recValueAt c pen RStrategy.obey τ h +
      2 * (supNorm E.u + E.C) * E.δ ^ k) atTop
      (𝓝 (recValueAt c pen RStrategy.obey τ h + 2 * (supNorm E.u + E.C) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one E.δ_pos.le E.δ_lt_one))
  simp only [mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht hb
theorem intIC_of_obedient (c : Contract E μ₀) (pen : PenalCode Θ A S)
    (D : (n : ℕ) → Hist Θ A S n → ℝ) (hDm : ∀ n, Measurable (D n))
    (hDb : ∃ B, ∀ n h, |D n h| ≤ B)
    (hDact : ∀ n (h : Hist Θ A S n) (μ : Belief Θ) (a b b' : A) (s : S) (ω : unitInterval),
      D (n + 1) (h.append (μ, a, b, s, ω)) = D (n + 1) (h.append (μ, a, b', s, ω)))
    (hatt : PenalAttain E μ₀ pen D) (hob : Obedient c pen) : IntIC c pen D := by
  obtain ⟨am, ham, -, hatt⟩ := hatt
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense A
  intro n
  have hq := fun q : A => OSD.no_bad c pen D hDm hDb am ham hatt hob n q
  have := hQc.to_subtype
  have hall : ∀ᵐ h ∂histLaw c pen n, ∀ᵐ z ∂(c.stage n h), ∀ q : Q,
      ¬ ((q : A) ≠ z.2 ∧ obeyValue c pen n h z.1 z.2 < devVal E D n h z.1 z.2 q) := by
    have := ae_all_iff.2 (fun q : Q => hq q)
    filter_upwards [this] with h hh
    exact ae_all_iff.2 hh
  filter_upwards [hall] with h hh
  filter_upwards [hh] with z hz
  intro b hb
  by_contra hlt
  push Not at hlt
  set J := ∫ y, D (n + 1) (h.append (z.1, z.2, z.2, y.1, y.2))
    ∂((E.signalKernel z.1).prod (volume : Measure unitInterval)) with hJ
  have hdv : ∀ b' : A, devVal E D n h z.1 z.2 b' = (1 - E.δ) * E.expU z.1 b' + E.δ * J := by
    intro b'
    unfold devVal
    congr 2
    apply integral_congr_ae
    exact Eventually.of_forall fun y => hDact n h z.1 z.2 b' z.2 y.1 y.2
  set U := {b' : A | obeyValue c pen n h z.1 z.2 < (1 - E.δ) * E.expU z.1 b' + E.δ * J} ∩
    {z.2}ᶜ with hUdef
  have hcont : Continuous fun b' : A => (1 - E.δ) * E.expU z.1 b' + E.δ * J :=
    (continuous_const.mul ((continuous_expU E).comp
      (continuous_const.prodMk continuous_id))).add continuous_const
  have hUo : IsOpen U := (isOpen_lt continuous_const hcont).inter isOpen_compl_singleton
  have hb1 : obeyValue c pen n h z.1 z.2 < (1 - E.δ) * E.expU z.1 b + E.δ * J := by
    rw [← hdv]; exact hlt
  have hbU : b ∈ U := ⟨hb1, hb⟩
  obtain ⟨q, hqQ, hqU⟩ := hQd.exists_mem_open hUo ⟨b, hbU⟩
  exact hz ⟨q, hqQ⟩ ⟨fun he => hqU.2 he, by rw [hdv]; exact hqU.1⟩
end Main
end PPA
end PayPersuade


