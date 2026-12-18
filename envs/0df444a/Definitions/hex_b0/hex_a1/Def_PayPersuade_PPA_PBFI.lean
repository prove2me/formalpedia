-- Prove2me | Definitions.hex_b0.hex_a1.Def_PayPersuade_PPA_PBFI
-- name    : PayPersuade_PPA_PBFI
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:52:26.320332+00:00
-- url     : https://prove2.me/theorems/b0a1b133-078b-5185-90ca-46065a40233e
-- title:
--   Paying and Persuading: full-information pullback (Lemma 2)
-- statement:
--   The full-information pullback (Lemma 2 of *Paying and Persuading*, Appendix A), general Markov environment.
--
--   Given an obedient-or-not contract $\sigma$ and a date-$m$ history $g$, the *pullback* continuation from $g$ reveals the state fully in every later period and recommends an action whose conditional law given the state $\theta$ equals the conditional law of the action given $\theta$ under $\sigma$ from $g$ at the same date; it pays the transfer
--   $$
--   t^*(\mu,a)=\mathbb E_\mu\big[\max_b u(b,\theta)\big]-\mathbb E_\mu u(a,\theta)
--   $$
--   (plus optionally an extra transfer $q\,(C-t^*)$, $q\in[0,1]$).
--
--   The proved result (`exists_PB_FI`) packages this construction as `PBData` for the no-information penal code: the stage kernels are Bayes plausible and fully revealing; the pullback has the same state-action distribution as $\sigma$, so the Receiver's obedient value equals the full-information value $u^{RFI}$ of the current prior (plus $q(C-\tilde T)$) and the Sender's value drops by exactly $k$ times the Receiver's gain; and obeying is interim incentive compatible against the no-information punishment.
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Definitions.hex_8c.hex_d9.Def_PayPersuade_PPA_Defs
import Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
import Definitions.hex_9d.hex_f1.Def_PayPersuade_PPA_BelB
import Definitions.hex_c4.hex_31.Def_PayPersuade_PPA_SL
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
namespace PBFI
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
lemma integral_bind_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → Measure β} (hf : Measurable f) {g : β → ℝ}
    (hg : Integrable g (μ.bind f)) :
    ∫ y, g y ∂(μ.bind f) = ∫ x, ∫ y, g y ∂(f x) ∂μ := by
  have := ProbabilityTheory.Kernel.integral_comp (η := Kernel.mk f hf)
    (κ := Kernel.const Unit μ) (a := ()) (f := g) (by simpa [Kernel.comp_apply] using hg)
  simpa [Kernel.comp_apply] using this
lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hb x)
lemma measurable_integral_belief {α : Type*} [MeasurableSpace α] {F : α × Θ → ℝ}
    (hF : Measurable F) {p : α → Belief Θ} (hp : Measurable p) :
    Measurable fun x => ∫ θ, F (x, θ) ∂(p x : Measure Θ) := by
  have := (hF.stronglyMeasurable).integral_kernel_prod_right'
    (κ := (beliefKernel Θ).comap p hp)
  exact this.measurable
section Laws
variable {E : Env Θ A S} {μ₀ : Belief Θ}
lemma restrict_append (t : ℕ) (ht : Hist Θ A S t) (r : Rec Θ A S) :
    Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) (Nat.le_succ t) (ht.append r) = ht := by
  funext i
  have hi : (i : ℕ) ≤ t := Finset.mem_Iic.1 i.2
  simp [Preorder.frestrictLe₂_apply, Hist.append, hi]
lemma measurable_hist (t : ℕ) : Measurable fun x : Path Θ A S => x.hist t :=
  Preorder.measurable_frestrictLe t
lemma measurable_rec (t : ℕ) : Measurable fun x : Path Θ A S => x.rec t :=
  measurable_pi_apply _
lemma integral_rec_step (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (t : ℕ) (ht : Hist Θ A S t) (F : Hist Θ A S t × Rec Θ A S → ℝ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ p, |F p| ≤ B) :
    ∫ x, F (x.hist t, x.rec t) ∂contLaw c pen σR t ht = ∫ r, F (ht, r) ∂stepKernel c pen σR t ht := by
  have hm : Measurable fun r : Rec Θ A S => contLaw c pen σR (t + 1) (ht.append r) :=
    (measurable_contLaw c pen σR (t + 1)).comp
      ((measurable_append t).comp (measurable_const.prodMk measurable_id))
  have hFx : Measurable fun x : Path Θ A S => F (x.hist t, x.rec t) :=
    hF.comp ((measurable_hist t).prodMk (measurable_rec t))
  have := isProbabilityMeasure_contLaw c pen σR t ht
  have hint : Integrable (fun x : Path Θ A S => F (x.hist t, x.rec t)) (contLaw c pen σR t ht) :=
    integrable_of_bdd hFx B (fun x => hB _)
  rw [contLaw_eq_bind c pen σR t ht] at hint ⊢
  rw [integral_bind_meas hm hint]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only
  let Φ : Hist Θ A S (t + 1) → Hist Θ A S t × Rec Θ A S := fun y =>
    (Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) (Nat.le_succ t) y, y.last)
  have hl : Measurable fun y : Hist Θ A S (t + 1) => y.last := measurable_pi_apply _
  have hΦ : Measurable Φ :=
    (Preorder.measurable_frestrictLe₂ (X := fun _ => Rec Θ A S) (Nat.le_succ t)).prodMk hl
  have h1 : (fun x : Path Θ A S => F (x.hist t, x.rec t)) = fun x => (F ∘ Φ) (x.hist (t + 1)) := by
    funext x; rfl
  rw [h1, ← integral_map (measurable_hist (t + 1)).aemeasurable
    (hF.comp hΦ).aestronglyMeasurable, contLaw_hist,
    integral_dirac' _ _ (hF.comp hΦ).stronglyMeasurable]
  simp [Φ, restrict_append, append_last]
lemma contLaw_split (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n t : ℕ) (hnt : n ≤ t) (h : Hist Θ A S n) :
    contLaw c pen σR n h =
      ((contLaw c pen σR n h).map (fun x => x.hist t)).bind (contLaw c pen σR t) := by
  have h1 := Kernel.traj_comp_partialTraj (X := fun _ => Rec Θ A S) (κ := stepKernel c pen σR) hnt
  have h2 : Kernel.traj (X := fun _ => Rec Θ A S) (stepKernel c pen σR) n h =
      ((Kernel.traj (X := fun _ => Rec Θ A S) (stepKernel c pen σR) n h).map
        (Preorder.frestrictLe t)).bind
        (Kernel.traj (X := fun _ => Rec Θ A S) (stepKernel c pen σR) t) := by
    conv_lhs => rw [← h1]
    rw [Kernel.comp_apply, ← Kernel.traj_map_frestrictLe, Kernel.map_apply _
      (Preorder.measurable_frestrictLe t)]
  unfold contLaw
  exact h2
lemma integral_hist_rec (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n t : ℕ) (hnt : n ≤ t) (h : Hist Θ A S n) (F : Hist Θ A S t × Rec Θ A S → ℝ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ p, |F p| ≤ B) :
    ∫ x, F (x.hist t, x.rec t) ∂contLaw c pen σR n h =
      ∫ x, (∫ r, F (x.hist t, r) ∂stepKernel c pen σR t (x.hist t)) ∂contLaw c pen σR n h := by
  have hFx : Measurable fun x : Path Θ A S => F (x.hist t, x.rec t) :=
    hF.comp ((measurable_hist t).prodMk (measurable_rec t))
  have := isProbabilityMeasure_contLaw c pen σR n h
  have hint : Integrable (fun x : Path Θ A S => F (x.hist t, x.rec t)) (contLaw c pen σR n h) :=
    integrable_of_bdd hFx B (fun x => hB _)
  have hG : Measurable fun ht : Hist Θ A S t => ∫ r, F (ht, r) ∂stepKernel c pen σR t ht :=
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := stepKernel c pen σR t)).measurable
  rw [contLaw_split c pen σR n t hnt h] at hint
  conv_lhs => rw [contLaw_split c pen σR n t hnt h]
  rw [integral_bind_meas (measurable_contLaw c pen σR t) hint]
  simp_rw [integral_rec_step c pen σR t _ F hF B hB]
  rw [integral_map (measurable_hist t).aemeasurable hG.aestronglyMeasurable]
end Laws
section Bary
variable {E : Env Θ A S} {μ₀ : Belief Θ}
lemma integral_comp_belief (L : Measure (Belief Θ)) [IsProbabilityMeasure L] (φ : Θ → ℝ)
    (hφ : Measurable φ) (B : ℝ) (hB : ∀ θ, |φ θ| ≤ B) :
    ∫ θ, φ θ ∂((beliefKernel Θ) ∘ₘ L) = ∫ μ, ∫ θ, φ θ ∂(μ : Measure Θ) ∂L := by
  have : IsProbabilityMeasure ((beliefKernel Θ) ∘ₘ L) := inferInstance
  rw [integral_bind_meas (beliefKernel Θ).measurable (integrable_of_bdd hφ B hB)]
  rfl
lemma measurable_integral_post {φ : Θ → ℝ} (hφ : Measurable φ) :
    Measurable fun μ : Belief Θ => ∫ θ, φ θ ∂(μ : Measure Θ) :=
  measurable_integral_belief (F := fun p : Belief Θ × Θ => φ p.2) (hφ.comp measurable_snd)
    measurable_id
lemma abs_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (B : ℝ) (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B) (Eventually.of_forall fun x => ?_)).trans ?_
    · simpa [Real.norm_eq_abs] using hB x
    · simp
lemma integral_post_rec (c : Contract E μ₀) (pen : PenalCode Θ A S) (hpen : PenalBP E μ₀ pen)
    (σR : RStrategy Θ A S) (n j : ℕ) (h : Hist Θ A S n) (φ : Θ → ℝ) (hφ : Measurable φ)
    (B : ℝ) (hB : ∀ θ, |φ θ| ≤ B) :
    ∫ x, ∫ θ, φ θ ∂((x.rec (n + j)).post : Measure Θ) ∂contLaw c pen σR n h =
      ∫ θ, φ θ ∂((E.nextPrior^[j] (E.priorAt μ₀ n h) : Belief Θ) : Measure Θ) := by
  have := isProbabilityMeasure_contLaw c pen σR n h
  have hpm : Measurable fun x : Path Θ A S => (x.rec (n + j)).post := (measurable_rec (n + j)).fst
  have := Measure.isProbabilityMeasure_map (μ := contLaw c pen σR n h) hpm.aemeasurable
  rw [← stateLaw c pen hpen σR n j h, integral_comp_belief _ φ hφ B hB,
    integral_map hpm.aemeasurable (measurable_integral_post hφ).aestronglyMeasurable]
lemma integral_prior_hist (c : Contract E μ₀) (pen : PenalCode Θ A S) (hpen : PenalBP E μ₀ pen)
    (σR : RStrategy Θ A S) (n j : ℕ) (h : Hist Θ A S n) (φ : Θ → ℝ) (hφ : Measurable φ)
    (B : ℝ) (hB : ∀ θ, |φ θ| ≤ B) :
    ∫ x, ∫ θ, φ θ ∂(E.priorAt μ₀ (n + j) (x.hist (n + j)) : Measure Θ) ∂contLaw c pen σR n h =
      ∫ θ, φ θ ∂((E.nextPrior^[j] (E.priorAt μ₀ n h) : Belief Θ) : Measure Θ) := by
  have := isProbabilityMeasure_contLaw c pen σR n h
  have hpm : Measurable fun x : Path Θ A S => E.priorAt μ₀ (n + j) (x.hist (n + j)) :=
    (E.measurable_priorAt μ₀ (n + j)).comp (measurable_hist (n + j))
  have := Measure.isProbabilityMeasure_map (μ := contLaw c pen σR n h) hpm.aemeasurable
  rw [← priorLaw c pen hpen σR n j h, integral_comp_belief _ φ hφ B hB,
    integral_map hpm.aemeasurable (measurable_integral_post hφ).aestronglyMeasurable]
lemma integral_stage_post (c : Contract E μ₀) (t : ℕ) (ht : Hist Θ A S t) (φ : Θ → ℝ)
    (hφ : Measurable φ) (B : ℝ) (hB : ∀ θ, |φ θ| ≤ B) :
    ∫ z, ∫ θ, φ θ ∂(z.1 : Measure Θ) ∂c.stage t ht =
      ∫ θ, φ θ ∂(E.priorAt μ₀ t ht : Measure Θ) := by
  rw [← c.bayesPlausible t ht]
  have : IsProbabilityMeasure ((c.stage t ht).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  rw [integral_comp_belief _ φ hφ B hB, integral_map measurable_fst.aemeasurable
    (measurable_integral_post hφ).aestronglyMeasurable]
end Bary
section Outcome
noncomputable def outK : Kernel (Rec Θ A S) (Θ × A) :=
  ((beliefKernel Θ).comap (fun r : Rec Θ A S => r.1) measurable_fst) ×ₖ
    Kernel.deterministic (fun r : Rec Θ A S => r.2.2.1) (by fun_prop)
instance instMarkovOutK : IsMarkovKernel (outK (Θ := Θ) (A := A) (S := S)) := by
  unfold outK; infer_instance
variable (E : Env Θ A S) (μ₀ : Belief Θ)
noncomputable def Kσ (σ : Contract E μ₀) (m t : ℕ) : Kernel (Hist Θ A S m) (Θ × A) :=
  outK ∘ₖ ((Kernel.traj (X := fun _ => Rec Θ A S)
    (stepKernel σ (E.noInfoPenal μ₀) RStrategy.obey) m).map (fun x : Path Θ A S => x.rec t))
instance (σ : Contract E μ₀) (m t : ℕ) : IsMarkovKernel (Kσ E μ₀ σ m t) := by
  unfold Kσ
  have : IsMarkovKernel ((Kernel.traj (X := fun _ => Rec Θ A S)
    (stepKernel σ (E.noInfoPenal μ₀) RStrategy.obey) m).map (fun x : Path Θ A S => x.rec t)) :=
    Kernel.IsMarkovKernel.map _ (measurable_rec t)
  infer_instance
noncomputable def κσ (σ : Contract E μ₀) (m t : ℕ) : Kernel (Hist Θ A S m × Θ) A :=
  Kernel.condKernel (Kσ E μ₀ σ m t)
instance (σ : Contract E μ₀) (m t : ℕ) : IsMarkovKernel (κσ E μ₀ σ m t) := by
  unfold κσ; infer_instance
variable {E μ₀}
lemma integral_Kσ (σ : Contract E μ₀) (m t : ℕ) (g : Hist Θ A S m) (f : Θ × A → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ p, |f p| ≤ B) :
    ∫ p, f p ∂(Kσ E μ₀ σ m t g) =
      ∫ x, ∫ θ, f (θ, (x.rec t).act) ∂((x.rec t).post : Measure Θ)
        ∂contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g := by
  have hint : Integrable f (Kσ E μ₀ σ m t g) := integrable_of_bdd hf B hB
  unfold Kσ at hint ⊢
  rw [Kernel.comp_apply] at hint ⊢
  rw [integral_bind_meas (outK (Θ := Θ) (A := A) (S := S)).measurable hint,
    Kernel.map_apply _ (measurable_rec t)]
  have hF : Measurable fun r : Rec Θ A S => ∫ p, f p ∂(outK r) :=
    (hf.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
      (κ := (outK (Θ := Θ) (A := A) (S := S))) |>.measurable
  rw [integral_map (measurable_rec t).aemeasurable hF.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [outK]
  rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.deterministic_apply, Measure.prod_dirac, integral_map (by fun_prop) hf.aestronglyMeasurable]
  rfl
lemma integral_Kσ_disint (σ : Contract E μ₀) (m t : ℕ) (g : Hist Θ A S m) (f : Θ × A → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ p, |f p| ≤ B) :
    ∫ p, f p ∂(Kσ E μ₀ σ m t g) =
      ∫ θ, ∫ a, f (θ, a) ∂(κσ E μ₀ σ m t (g, θ)) ∂((Kσ E μ₀ σ m t g).map Prod.fst) := by
  have hd : (Kσ E μ₀ σ m t).fst ⊗ₖ (κσ E μ₀ σ m t) = Kσ E μ₀ σ m t := by
    unfold κσ; exact Kernel.disintegrate _ _
  have hint : Integrable f (Kσ E μ₀ σ m t g) := integrable_of_bdd hf B hB
  rw [← hd] at hint
  conv_lhs => rw [← hd]
  rw [ProbabilityTheory.integral_compProd hint, Kernel.fst_apply]
lemma measurable_inner_κσ (σ : Contract E μ₀) (m t : ℕ) (g : Hist Θ A S m) (f : Θ × A → ℝ)
    (hf : Measurable f) :
    Measurable fun θ => ∫ a, f (θ, a) ∂(κσ E μ₀ σ m t (g, θ)) := by
  have := ((hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := κσ E μ₀ σ m t)).measurable
  exact this.comp (measurable_const.prodMk measurable_id)
lemma abs_inner_le {α : Type*} [MeasurableSpace α] (κ : Kernel α A) [IsMarkovKernel κ]
    (f : A → ℝ) (B : ℝ) (hB : ∀ a, |f a| ≤ B) (x : α) : |∫ a, f a ∂(κ x)| ≤ B :=
  abs_integral_le _ B hB
lemma sigma_side (σ : Contract E μ₀) (m j : ℕ) (g : Hist Θ A S m) (f : Θ × A → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ p, |f p| ≤ B) :
    ∫ x, ∫ θ, f (θ, (x.rec (m + j)).act) ∂((x.rec (m + j)).post : Measure Θ)
        ∂contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g =
      ∫ θ, ∫ a, f (θ, a) ∂(κσ E μ₀ σ m (m + j) (g, θ))
        ∂((E.nextPrior^[j] (E.priorAt μ₀ m g) : Belief Θ) : Measure Θ) := by
  rw [← integral_Kσ σ m (m + j) g f hf B hB, integral_Kσ_disint σ m (m + j) g f hf B hB]
  have hΦ := measurable_inner_κσ σ m (m + j) g f hf
  have hΦB : ∀ θ, |∫ a, f (θ, a) ∂(κσ E μ₀ σ m (m + j) (g, θ))| ≤ B := fun θ =>
    abs_inner_le (κσ E μ₀ σ m (m + j)) (fun a => f (θ, a)) B (fun a => hB _) (g, θ)
  rw [integral_map measurable_fst.aemeasurable hΦ.aestronglyMeasurable,
    integral_Kσ σ m (m + j) g (fun p => ∫ a, f (p.1, a) ∂(κσ E μ₀ σ m (m + j) (g, p.1)))
      (hΦ.comp measurable_fst) B (fun p => hΦB p.1)]
  exact integral_post_rec σ _ (penalBP_noInfo E μ₀) _ m j g _ hΦ B hΦB
end Outcome
section Step
variable {E : Env Θ A S} {μ₀ : Belief Θ}
noncomputable def obeyK (E : Env Θ A S) : Kernel (Belief Θ × A) (Rec Θ A S) :=
  ((Kernel.deterministic (fun z : Belief Θ × A => z) measurable_id) ×ₖ
    ((E.signalKernel.comap (fun z : Belief Θ × A => z.1) measurable_fst) ×ₖ
      Kernel.const (Belief Θ × A) (volume : Measure unitInterval))).map
    (fun p => (p.1.1, p.1.2, p.1.2, p.2.1, p.2.2))
lemma obeyK_apply (z : Belief Θ × A) :
    obeyK E z = ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
      (fun y => (z.1, z.2, z.2, y.1, y.2)) := by
  unfold obeyK
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
instance : IsMarkovKernel (obeyK E) := by
  unfold obeyK
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)
lemma step_obey_integral (c : Contract E μ₀) (pen : PenalCode Θ A S) (t : ℕ)
    (ht : Hist Θ A S t) (hd : ¬ Deviated ht) (F : Rec Θ A S → ℝ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ r, |F r| ≤ B) :
    ∫ r, F r ∂stepKernel c pen RStrategy.obey t ht =
      ∫ z, ∫ y, F (z.1, z.2, z.2, y.1, y.2) ∂((E.signalKernel z.1).prod
        (volume : Measure unitInterval)) ∂c.stage t ht := by
  have hint : Integrable F (stepKernel c pen RStrategy.obey t ht) := integrable_of_bdd hF B hB
  have hK : (fun z : Belief Θ × A => ((E.signalKernel z.1).prod
      (volume : Measure unitInterval)).map (fun y => (z.1, z.2, z.2, y.1, y.2))) = ⇑(obeyK E) :=
    funext fun z => (obeyK_apply z).symm
  have hm : Measurable (fun z : Belief Θ × A => ((E.signalKernel z.1).prod
      (volume : Measure unitInterval)).map (fun y => (z.1, z.2, z.2, y.1, y.2))) := by
    rw [hK]; exact (obeyK E).measurable
  rw [stepKernel_obey c pen t ht hd] at hint ⊢
  rw [integral_bind_meas hm hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_map (by fun_prop) (hF.aestronglyMeasurable)]
end Step
section Stg
variable (E : Env Θ A S) (μ₀ : Belief Θ)
noncomputable def K2 (σ : Contract E μ₀) (m s : ℕ) : Kernel (Hist Θ A S m × Θ) (Belief Θ × A) :=
  (Kernel.deterministic (fun p : Hist Θ A S m × Θ => diracB p.2)
    (measurable_diracB.comp measurable_snd)) ×ₖ κσ E μ₀ σ m s
noncomputable def K1 (m s : ℕ) : Kernel (Hist Θ A S m × Hist Θ A S s) (Hist Θ A S m × Θ) :=
  (Kernel.deterministic (fun p : Hist Θ A S m × Hist Θ A S s => p.1) measurable_fst) ×ₖ
    ((beliefKernel Θ).comap (fun p : Hist Θ A S m × Hist Θ A S s => E.priorAt μ₀ s p.2)
      ((E.measurable_priorAt μ₀ s).comp measurable_snd))
noncomputable def stg (σ : Contract E μ₀) (m s : ℕ) :
    Kernel (Hist Θ A S m × Hist Θ A S s) (Belief Θ × A) :=
  K2 E μ₀ σ m s ∘ₖ K1 E μ₀ m s
instance (σ : Contract E μ₀) (m s : ℕ) : IsMarkovKernel (K2 E μ₀ σ m s) := by
  unfold K2; infer_instance
instance (m s : ℕ) : IsMarkovKernel (K1 (A := A) E μ₀ m s) := by
  unfold K1; infer_instance
instance (σ : Contract E μ₀) (m s : ℕ) : IsMarkovKernel (stg E μ₀ σ m s) := by
  unfold stg; infer_instance
variable {E μ₀}
lemma K1_apply (m s : ℕ) (g : Hist Θ A S m) (h : Hist Θ A S s) :
    K1 E μ₀ m s (g, h) = (E.priorAt μ₀ s h : Measure Θ).map (Prod.mk g) := by
  unfold K1
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_prod]
  rfl
lemma K2_apply (σ : Contract E μ₀) (m s : ℕ) (p : Hist Θ A S m × Θ) :
    K2 E μ₀ σ m s p = (κσ E μ₀ σ m s p).map (Prod.mk (diracB p.2)) := by
  unfold K2
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
lemma lintegral_stg (σ : Contract E μ₀) (m s : ℕ) (g : Hist Θ A S m) (h : Hist Θ A S s)
    (G : Belief Θ × A → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂(stg E μ₀ σ m s (g, h)) =
      ∫⁻ θ, ∫⁻ a, G (diracB θ, a) ∂(κσ E μ₀ σ m s (g, θ)) ∂(E.priorAt μ₀ s h : Measure Θ) := by
  unfold stg
  rw [Kernel.lintegral_comp _ _ _ hG, K1_apply,
    lintegral_map (hG.lintegral_kernel (κ := K2 E μ₀ σ m s)) (by fun_prop)]
  refine lintegral_congr fun θ => ?_
  rw [K2_apply, lintegral_map hG (by fun_prop)]
lemma integral_stg (σ : Contract E μ₀) (m s : ℕ) (g : Hist Θ A S m) (h : Hist Θ A S s)
    (G : Belief Θ × A → ℝ) (hG : Measurable G) (B : ℝ) (hB : ∀ z, |G z| ≤ B) :
    ∫ z, G z ∂(stg E μ₀ σ m s (g, h)) =
      ∫ θ, ∫ a, G (diracB θ, a) ∂(κσ E μ₀ σ m s (g, θ)) ∂(E.priorAt μ₀ s h : Measure Θ) := by
  have hint : Integrable G (stg E μ₀ σ m s (g, h)) := integrable_of_bdd hG B hB
  unfold stg at hint ⊢
  have hm : Measurable fun p => ∫ z, G z ∂(K2 E μ₀ σ m s p) :=
    ((hG.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
      (κ := K2 E μ₀ σ m s)).measurable
  rw [Kernel.integral_comp hint, K1_apply, integral_map (by fun_prop) hm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only
  rw [K2_apply, integral_map (by fun_prop) hG.aestronglyMeasurable]
lemma stg_map_fst (σ : Contract E μ₀) (m s : ℕ) (g : Hist Θ A S m) (h : Hist Θ A S s) :
    (stg E μ₀ σ m s (g, h)).map Prod.fst = (E.priorAt μ₀ s h : Measure Θ).map diracB := by
  ext t ht
  rw [Measure.map_apply measurable_fst ht, Measure.map_apply measurable_diracB ht,
    ← lintegral_indicator_one (measurable_fst ht), lintegral_stg σ m s g h
      ((Prod.fst ⁻¹' t).indicator 1)
      ((measurable_indicator_const_iff 1).2 (measurable_fst ht)),
    ← lintegral_indicator_one (measurable_diracB ht)]
  refine lintegral_congr fun θ => ?_
  by_cases hθ : diracB θ ∈ t <;> simp [Set.indicator, hθ]
lemma stg_bp (σ : Contract E μ₀) (m s : ℕ) (g : Hist Θ A S m) (h : Hist Θ A S s) :
    (beliefKernel Θ) ∘ₘ ((stg E μ₀ σ m s (g, h)).map Prod.fst) = (E.priorAt μ₀ s h : Measure Θ) := by
  rw [stg_map_fst]
  ext t ht
  rw [Measure.bind_apply ht (beliefKernel Θ).aemeasurable,
    lintegral_map (f := fun μ => (beliefKernel Θ) μ t) (Kernel.measurable_coe _ ht)
      measurable_diracB]
  have : ∀ θ, (beliefKernel Θ) (diracB θ) t = t.indicator 1 θ := fun θ => by
    show (Measure.dirac θ) t = _
    rw [Measure.dirac_apply' _ ht]
  simp_rw [this]
  rw [lintegral_indicator_one ht]
lemma measurableSet_range_diracB : MeasurableSet (Set.range (diracB (Θ := Θ))) := by
  have hinj : Function.Injective (diracB (Θ := Θ)) := by
    intro θ θ' hθ
    have h1 : (Measure.dirac θ : Measure Θ) = Measure.dirac θ' := congrArg Subtype.val hθ
    have h2 := congrArg (fun μ : Measure Θ => μ {θ}) h1
    simp only [Measure.dirac_apply_of_mem (Set.mem_singleton θ)] at h2
    by_contra hne
    rw [Measure.dirac_apply' _ (measurableSet_singleton θ)] at h2
    simp [Set.indicator, Ne.symm hne] at h2
  exact (measurable_diracB.measurableEmbedding hinj).measurableSet_range
lemma stg_exp (σ : Contract E μ₀) (m s : ℕ) (g : Hist Θ A S m) (h : Hist Θ A S s) :
    FullyReveals ((stg E μ₀ σ m s (g, h)).map Prod.fst) := by
  rw [stg_map_fst]
  have : ∀ᵐ μ ∂((E.priorAt μ₀ s h : Measure Θ).map diracB), μ ∈ Set.range (diracB (Θ := Θ)) := by
    exact (ae_map_iff measurable_diracB.aemeasurable measurableSet_range_diracB).2
      (Eventually.of_forall fun θ => ⟨θ, rfl⟩)
  filter_upwards [this] with μ hμ
  obtain ⟨θ, rfl⟩ := hμ
  exact ⟨θ, rfl⟩
end Stg
section Follow
variable {E : Env Θ A S} {μ₀ : Belief Θ}
lemma extends_trans {m n s : ℕ} {hs : Hist Θ A S s} {hn : Hist Θ A S n} {h : Hist Θ A S m}
    (h1 : Extends hs hn) (h2 : Extends hn h) : Extends hs h := by
  obtain ⟨hns, e1⟩ := h1
  obtain ⟨hmn, e2⟩ := h2
  refine ⟨hmn.trans hns, ?_⟩
  rw [← e2, ← e1]
  rfl
lemma extends_append {m s : ℕ} {hs : Hist Θ A S s} {h : Hist Θ A S m} (h1 : Extends hs h)
    (r : Rec Θ A S) : Extends (hs.append r) h := by
  refine extends_trans ⟨Nat.le_succ s, restrict_append s hs r⟩ h1
lemma notDeviated_append {s : ℕ} {hs : Hist Θ A S s} (hd : ¬ Deviated hs) (μ : Belief Θ) (a : A)
    (y : S × unitInterval) : ¬ Deviated (hs.append (μ, a, a, y.1, y.2)) := by
  rw [deviated_append, not_or]
  exact ⟨hd, fun h => h rfl⟩
lemma int_supU_dirac (E : Env Θ A S) (θ : Θ) :
    ∫ θ', supU E θ' ∂((diracB θ : Belief Θ) : Measure Θ) = supU E θ :=
  integral_dirac' _ _ (continuous_supU E).measurable.stronglyMeasurable
lemma tStar_dirac (E : Env Θ A S) (θ : Θ) (a : A) :
    tStar E (diracB θ, a) = supU E θ - E.u a θ := by
  unfold tStar
  rw [int_supU_dirac, expU_diracB]
lemma measurable_int_supU (E : Env Θ A S) :
    Measurable fun μ : Belief Θ => ∫ θ, supU E θ ∂(μ : Measure Θ) :=
  measurable_integral_post (continuous_supU E).measurable
lemma abs_int_supU_le (E : Env Θ A S) (μ : Belief Θ) :
    |∫ θ, supU E θ ∂(μ : Measure Θ)| ≤ supNorm E.u :=
  abs_integral_le _ _ (abs_supU_le E)
lemma follow_int (σ c' : Contract E μ₀) (m j : ℕ) (g h : Hist Θ A S m) (q : ℝ)
    (hF : FollowsPB c' (stg E μ₀ σ) (tStar E) m g h q) (hh : ¬ Deviated h)
    (F : Hist Θ A S (m + j) × Rec Θ A S → ℝ) (hFm : Measurable F) (B : ℝ)
    (hB : ∀ p, |F p| ≤ B) (G : Belief Θ × A → ℝ) (hGm : Measurable G) (BG : ℝ)
    (hGB : ∀ z, |G z| ≤ BG)
    (hFG : ∀ (ht : Hist Θ A S (m + j)) (z : Belief Θ × A) (y : S × unitInterval),
      Extends ht h → ¬ Deviated ht → F (ht, (z.1, z.2, z.2, y.1, y.2)) = G z) :
    ∫ x, F (x.hist (m + j), x.rec (m + j)) ∂contLaw c' (E.noInfoPenal μ₀) RStrategy.obey m h =
      ∫ θ, ∫ a, G (diracB θ, a) ∂(κσ E μ₀ σ m (m + j) (g, θ))
        ∂((E.nextPrior^[j] (E.priorAt μ₀ m h) : Belief Θ) : Measure Θ) := by
  rw [integral_hist_rec c' _ _ m (m + j) (Nat.le_add_right m j) h F hFm B hB]
  have ae1 := ae_notDeviated_contLaw c' (E.noInfoPenal μ₀) m h hh (m + j)
  have ae2 := ae_extends_contLaw c' (E.noInfoPenal μ₀) RStrategy.obey m h (m + j) (Nat.le_add_right m j)
  let φ : Θ → ℝ := fun θ => ∫ a, G (diracB θ, a) ∂(κσ E μ₀ σ m (m + j) (g, θ))
  have hφm : Measurable φ :=
    measurable_inner_κσ σ m (m + j) g (fun p => G (diracB p.1, p.2))
      (hGm.comp ((measurable_diracB.comp measurable_fst).prodMk measurable_snd))
  have hφB : ∀ θ, |φ θ| ≤ BG := fun θ =>
    abs_inner_le (κσ E μ₀ σ m (m + j)) (fun a => G (diracB θ, a)) BG (fun a => hGB _) (g, θ)
  have key : ∀ᵐ x ∂contLaw c' (E.noInfoPenal μ₀) RStrategy.obey m h,
      ∫ r, F (x.hist (m + j), r) ∂stepKernel c' (E.noInfoPenal μ₀) RStrategy.obey (m + j) (x.hist (m + j)) =
        ∫ θ, φ θ ∂(E.priorAt μ₀ (m + j) (x.hist (m + j)) : Measure Θ) := by
    filter_upwards [ae1, ae2] with x hx1 hx2
    rw [step_obey_integral c' _ (m + j) (x.hist (m + j)) hx1 (fun r => F (x.hist (m + j), r))
      (hFm.comp (measurable_const.prodMk measurable_id)) B (fun r => hB _)]
    have h3 : ∀ z : Belief Θ × A, ∫ y, F (x.hist (m + j), (z.1, z.2, z.2, y.1, y.2))
        ∂((E.signalKernel z.1).prod (volume : Measure unitInterval)) = G z := by
      intro z
      simp_rw [hFG (x.hist (m + j)) z _ hx2 hx1]
      simp
    simp_rw [h3]
    rw [(hF (m + j) (x.hist (m + j)) hx2 hx1).1, integral_stg σ m (m + j) g (x.hist (m + j)) G hGm BG hGB]
  rw [integral_congr_ae key]
  exact integral_prior_hist c' _ (penalBP_noInfo E μ₀) _ m j h φ hφm BG hφB
end Follow
section Dsum
noncomputable def Dsum (δ : ℝ) (x : ℕ → ℝ) : ℝ := (1 - δ) * ∑' j : ℕ, δ ^ j * x j
lemma summable_D {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x : ℕ → ℝ) (B : ℝ)
    (hx : ∀ j, |x j| ≤ B) : Summable fun j => δ ^ j * x j := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hδ0 hδ1).mul_left B) ?_
  intro j
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg hδ0, mul_comm]
  exact mul_le_mul_of_nonneg_right (hx j) (pow_nonneg hδ0 j)
lemma Dsum_lin3 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x1 x2 x3 : ℕ → ℝ) (B1 B2 B3 : ℝ)
    (h1 : ∀ j, |x1 j| ≤ B1) (h2 : ∀ j, |x2 j| ≤ B2) (h3 : ∀ j, |x3 j| ≤ B3)
    (c0 c1 c2 c3 : ℝ) :
    Dsum δ (fun j => c0 + c1 * x1 j + c2 * x2 j + c3 * x3 j) =
      c0 + c1 * Dsum δ x1 + c2 * Dsum δ x2 + c3 * Dsum δ x3 := by
  unfold Dsum
  have s0 : Summable fun j : ℕ => δ ^ j := summable_geometric_of_lt_one hδ0 hδ1
  have s1 := summable_D hδ0 hδ1 x1 B1 h1
  have s2 := summable_D hδ0 hδ1 x2 B2 h2
  have s3 := summable_D hδ0 hδ1 x3 B3 h3
  have e : (fun j : ℕ => δ ^ j * (c0 + c1 * x1 j + c2 * x2 j + c3 * x3 j)) =
      fun j => ((c0 * δ ^ j + c1 * (δ ^ j * x1 j)) + c2 * (δ ^ j * x2 j)) + c3 * (δ ^ j * x3 j) := by
    funext j; ring
  rw [e, (((s0.mul_left c0).add (s1.mul_left c1)).add (s2.mul_left c2)).tsum_add (s3.mul_left c3),
    ((s0.mul_left c0).add (s1.mul_left c1)).tsum_add (s2.mul_left c2),
    (s0.mul_left c0).tsum_add (s1.mul_left c1), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1]
  have : (1 - δ) ≠ 0 := by linarith
  field_simp
lemma Dsum_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x y : ℕ → ℝ) (B : ℝ)
    (hx : ∀ j, |x j| ≤ B) (hy : ∀ j, |y j| ≤ B) (hxy : ∀ j, x j ≤ y j) :
    Dsum δ x ≤ Dsum δ y := by
  unfold Dsum
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (hxy j) (pow_nonneg hδ0 j))
    (summable_D hδ0 hδ1 x B hx) (summable_D hδ0 hδ1 y B hy)
lemma int_lin3 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f1 f2 f3 : X → ℝ) (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ)
    (c0 c1 c2 c3 : ℝ) :
    ∫ x, (c0 + c1 * f1 x + c2 * f2 x + c3 * f3 x) ∂μ =
      c0 + c1 * ∫ x, f1 x ∂μ + c2 * ∫ x, f2 x ∂μ + c3 * ∫ x, f3 x ∂μ := by
  have i01 : Integrable (fun x => c0 + c1 * f1 x) μ := (integrable_const c0).add (h1.const_mul c1)
  have i012 : Integrable (fun x => c0 + c1 * f1 x + c2 * f2 x) μ := i01.add (h2.const_mul c2)
  have i3 : Integrable (fun x => c3 * f3 x) μ := h3.const_mul c3
  have i2 : Integrable (fun x => c2 * f2 x) μ := h2.const_mul c2
  have i1 : Integrable (fun x => c1 * f1 x) μ := h1.const_mul c1
  rw [integral_add i012 i3, integral_add i01 i2, integral_add (integrable_const c0) i1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  simp
end Dsum
section Lower
variable {E : Env Θ A S} {μ₀ : Belief Θ}
lemma abs_receiverFlow_le (c : Contract E μ₀) (n : ℕ) (x : Path Θ A S) :
    |receiverFlow c n x| ≤ supNorm E.u + E.C := by
  unfold receiverFlow
  have h1 := abs_expU_le E (x.rec n).post (x.rec n).act
  have h2 := paidTransfer_nonneg c n (x.hist n) (x.rec n)
  have h3 := paidTransfer_le c n (x.hist n) (x.rec n)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]
lemma measurable_flowF (c : Contract E μ₀) (t : ℕ) :
    Measurable fun p : Hist Θ A S t × Rec Θ A S =>
      E.expU p.2.post p.2.act + paidTransfer c t p.1 p.2 :=
  ((measurable_expU E).comp ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).add
    (measurable_paidTransfer c t)
lemma abs_flowF_le (c : Contract E μ₀) (t : ℕ) (p : Hist Θ A S t × Rec Θ A S) :
    |E.expU p.2.post p.2.act + paidTransfer c t p.1 p.2| ≤ supNorm E.u + E.C := by
  have h1 := abs_expU_le E p.2.post p.2.act
  have h2 := paidTransfer_nonneg c t p.1 p.2
  have h3 := paidTransfer_le c t p.1 p.2
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]
lemma paid_follow (c' : Contract E μ₀) (stg' : (m s : ℕ) → Kernel (Hist Θ A S m × Hist Θ A S s) (Belief Θ × A))
    (m : ℕ) (g h : Hist Θ A S m) (q : ℝ) (hF : FollowsPB c' stg' (tStar E) m g h q)
    (t : ℕ) (ht : Hist Θ A S t) (hext : Extends ht h) (hnd : ¬ Deviated ht) (z : Belief Θ × A)
    (y : S × unitInterval) :
    paidTransfer c' t ht (z.1, z.2, z.2, y.1, y.2) = tStar E z + q * (E.C - tStar E z) := by
  unfold paidTransfer
  rw [if_neg]
  · exact (hF t ht hext hnd).2 z
  · simp only [not_or, not_not]
    exact ⟨hnd, rfl⟩
lemma rec_lower (σ c' : Contract E μ₀) (m : ℕ) (g h : Hist Θ A S m) (q : ℝ) (hq : 0 ≤ q)
    (hq1 : q ≤ 1)
    (hF : FollowsPB c' (stg E μ₀ σ) (tStar E) m g h q) (n : ℕ) (hn : Hist Θ A S n)
    (hext : Extends hn h) (hnd : ¬ Deviated hn) :
    E.uRFI (E.priorAt μ₀ n hn) ≤ recValueAt c' (E.noInfoPenal μ₀) RStrategy.obey n hn := by
  have hδ0 : 0 ≤ E.δ := E.δ_pos.le
  have hu0 : 0 ≤ supNorm E.u := supNorm_nonneg' E.u
  have hC0 := C_nonneg E
  rw [uRFI_eq]
  change Dsum E.δ _ ≤ Dsum E.δ _
  refine Dsum_le hδ0 E.δ_lt_one _ _ (supNorm E.u + E.C) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · have := isProbabilityMeasure_contLaw c' (E.noInfoPenal μ₀) RStrategy.obey n hn
    exact (abs_integral_le _ _ (abs_supU_le E)).trans (by linarith)
  · have := isProbabilityMeasure_contLaw c' (E.noInfoPenal μ₀) RStrategy.obey n hn
    exact abs_integral_le _ _ (abs_receiverFlow_le c' (n + j))
  · have := isProbabilityMeasure_contLaw c' (E.noInfoPenal μ₀) RStrategy.obey n hn
    rw [← integral_prior_hist c' _ (penalBP_noInfo E μ₀) _ n j hn (supU E)
      (continuous_supU E).measurable _ (abs_supU_le E)]
    change _ ≤ ∫ x : Path Θ A S, E.expU (x.rec (n + j)).post (x.rec (n + j)).act +
      paidTransfer c' (n + j) (x.hist (n + j)) (x.rec (n + j)) ∂_
    rw [integral_hist_rec c' _ _ n (n + j) (Nat.le_add_right n j) hn _ (measurable_flowF c' (n + j))
      _ (abs_flowF_le c' (n + j))]
    have hm2 : Measurable fun x : Path Θ A S => ∫ r, E.expU r.post r.act +
        paidTransfer c' (n + j) (x.hist (n + j)) r
          ∂stepKernel c' (E.noInfoPenal μ₀) RStrategy.obey (n + j) (x.hist (n + j)) :=
      ((measurable_flowF c' (n + j)).stronglyMeasurable.integral_kernel_prod_right'
        (κ := stepKernel c' (E.noInfoPenal μ₀) RStrategy.obey (n + j))).measurable.comp
        (measurable_hist (n + j))
    have hm1 : Measurable fun x : Path Θ A S =>
        ∫ θ, supU E θ ∂(E.priorAt μ₀ (n + j) (x.hist (n + j)) : Measure Θ) :=
      (measurable_int_supU E).comp ((E.measurable_priorAt μ₀ (n + j)).comp (measurable_hist (n + j)))
    refine integral_mono_ae (integrable_of_bdd hm1 _ (fun x => abs_int_supU_le E _))
      (integrable_of_bdd hm2 (supNorm E.u + E.C) (fun x => abs_integral_le _ _
        (fun r => abs_flowF_le c' (n + j) (_, r)))) ?_
    have ae1 := ae_notDeviated_contLaw c' (E.noInfoPenal μ₀) n hn hnd (n + j)
    have ae2 := ae_extends_contLaw c' (E.noInfoPenal μ₀) RStrategy.obey n hn (n + j)
      (Nat.le_add_right n j)
    filter_upwards [ae1, ae2] with x hx1 hx2
    have hx3 := extends_trans hx2 hext
    rw [step_obey_integral c' _ (n + j) (x.hist (n + j)) hx1
      (fun r => E.expU r.post r.act + paidTransfer c' (n + j) (x.hist (n + j)) r)
      ((measurable_flowF c' (n + j)).comp (measurable_const.prodMk measurable_id)) _
      (fun r => abs_flowF_le c' (n + j) (_, r))]
    rw [← integral_stage_post c' (n + j) (x.hist (n + j)) (supU E) (continuous_supU E).measurable _
      (abs_supU_le E)]
    have hin : ∀ z : Belief Θ × A, ∫ y, (fun r : Rec Θ A S => E.expU r.post r.act +
        paidTransfer c' (n + j) (x.hist (n + j)) r) (z.1, z.2, z.2, y.1, y.2)
          ∂((E.signalKernel z.1).prod (volume : Measure unitInterval)) =
        E.expU z.1 z.2 + (tStar E z + q * (E.C - tStar E z)) := by
      intro z
      show ∫ y, (E.expU z.1 z.2 + paidTransfer c' (n + j) (x.hist (n + j))
        (z.1, z.2, z.2, y.1, y.2)) ∂_ = _
      simp_rw [paid_follow c' (stg E μ₀ σ) m g h q hF (n + j) (x.hist (n + j)) hx3 hx1 z]
      simp
    refine le_trans ?_ (le_of_eq (integral_congr_ae (Eventually.of_forall hin)).symm)
    refine integral_mono (integrable_of_bdd (measurable_int_supU E |>.comp measurable_fst) _
      (fun z => abs_int_supU_le E z.1)) (integrable_of_bdd (f := fun z : Belief Θ × A =>
        E.expU z.1 z.2 + (tStar E z + q * (E.C - tStar E z))) ?_ (supNorm E.u + 2 * E.C) ?_) ?_
    · exact (measurable_expU E).add ((measurable_tStar E).add (measurable_const.mul
        (measurable_const.sub (measurable_tStar E))))
    · intro z
      have h1 := abs_expU_le E z.1 z.2
      have h2 := tStar_nonneg E z
      have h3 := tStar_le E z
      have h4 := two_supNorm_le_C E
      have h5 : q * (E.C - tStar E z) ≤ E.C - tStar E z := mul_le_of_le_one_left (by linarith) hq1
      have h6 : 0 ≤ q * (E.C - tStar E z) := mul_nonneg hq (by linarith)
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    · intro z
      have h2 := tStar_le E z
      have h4 := two_supNorm_le_C E
      have : 0 ≤ q * (E.C - tStar E z) := mul_nonneg hq (by linarith)
      simp only [tStar] at this ⊢
      linarith
end Lower
section Val
variable {E : Env Θ A S} {μ₀ : Belief Θ}
lemma int_lin2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f1 f2 : X → ℝ) (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (c0 c1 c2 : ℝ) :
    ∫ x, (c0 + c1 * f1 x + c2 * f2 x) ∂μ = c0 + c1 * ∫ x, f1 x ∂μ + c2 * ∫ x, f2 x ∂μ := by
  have := int_lin3 μ f1 f2 (fun _ => 0) h1 h2 (integrable_const 0) c0 c1 c2 0
  simpa using this
lemma measurable_uf (E : Env Θ A S) : Measurable fun p : Θ × A => E.u p.2 p.1 :=
  (E.u_continuous.comp continuous_swap).measurable
lemma measurable_vf (E : Env Θ A S) : Measurable fun p : Θ × A => E.v p.2 p.1 :=
  (E.v_continuous.comp continuous_swap).measurable
noncomputable def nu (E : Env Θ A S) (μ₀ : Belief Θ) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) :
    Measure Θ := ((E.nextPrior^[j] (E.priorAt μ₀ m g) : Belief Θ) : Measure Θ)
instance (m : ℕ) (g : Hist Θ A S m) (j : ℕ) : IsProbabilityMeasure (nu E μ₀ m g j) := by
  unfold nu; infer_instance
noncomputable def sSeq (E : Env Θ A S) (μ₀ : Belief Θ) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) : ℝ :=
  ∫ θ, supU E θ ∂(nu E μ₀ m g j)
noncomputable def eSeq (σ : Contract E μ₀) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) : ℝ :=
  ∫ θ, ∫ a, E.u a θ ∂(κσ E μ₀ σ m (m + j) (g, θ)) ∂(nu E μ₀ m g j)
noncomputable def wSeq (σ : Contract E μ₀) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) : ℝ :=
  ∫ θ, ∫ a, E.v a θ ∂(κσ E μ₀ σ m (m + j) (g, θ)) ∂(nu E μ₀ m g j)
noncomputable def τSeq (σ : Contract E μ₀) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) : ℝ :=
  ∫ x, transferFlow σ (m + j) x ∂contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g
lemma abs_sSeq (m : ℕ) (g : Hist Θ A S m) (j : ℕ) : |sSeq E μ₀ m g j| ≤ supNorm E.u :=
  abs_integral_le _ _ (abs_supU_le E)
lemma abs_eSeq (σ : Contract E μ₀) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) :
    |eSeq σ m g j| ≤ supNorm E.u :=
  abs_integral_le _ _ (fun θ => abs_integral_le _ _ (fun a => abs_u_le E a θ))
lemma abs_wSeq (σ : Contract E μ₀) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) :
    |wSeq σ m g j| ≤ supNorm E.v :=
  abs_integral_le _ _ (fun θ => abs_integral_le _ _ (fun a => abs_v_le E a θ))
lemma abs_τSeq (σ : Contract E μ₀) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) :
    |τSeq σ m g j| ≤ E.C := by
  have := isProbabilityMeasure_contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g
  refine abs_integral_le _ _ (fun x => ?_)
  have h1 := paidTransfer_nonneg σ (m + j) (x.hist (m + j)) (x.rec (m + j))
  have h2 := paidTransfer_le σ (m + j) (x.hist (m + j)) (x.rec (m + j))
  unfold transferFlow
  rw [abs_le]; constructor <;> linarith
lemma integrable_u_θ (κ : Measure A) [IsProbabilityMeasure κ] (θ : Θ) :
    Integrable (fun a => E.u a θ) κ :=
  integrable_of_bdd ((measurable_uf E).comp (measurable_const.prodMk measurable_id)) _
    (fun a => abs_u_le E a θ)
lemma integrable_v_θ (κ : Measure A) [IsProbabilityMeasure κ] (θ : Θ) :
    Integrable (fun a => E.v a θ) κ :=
  integrable_of_bdd ((measurable_vf E).comp (measurable_const.prodMk measurable_id)) _
    (fun a => abs_v_le E a θ)
lemma integrable_eθ (σ : Contract E μ₀) (m t : ℕ) (g : Hist Θ A S m) (ν : Measure Θ)
    [IsProbabilityMeasure ν] :
    Integrable (fun θ => ∫ a, E.u a θ ∂(κσ E μ₀ σ m t (g, θ))) ν :=
  integrable_of_bdd (measurable_inner_κσ σ m t g _ (measurable_uf E)) _
    (fun θ => abs_integral_le _ _ (fun a => abs_u_le E a θ))
lemma integrable_wθ (σ : Contract E μ₀) (m t : ℕ) (g : Hist Θ A S m) (ν : Measure Θ)
    [IsProbabilityMeasure ν] :
    Integrable (fun θ => ∫ a, E.v a θ ∂(κσ E μ₀ σ m t (g, θ))) ν :=
  integrable_of_bdd (measurable_inner_κσ σ m t g _ (measurable_vf E)) _
    (fun θ => abs_integral_le _ _ (fun a => abs_v_le E a θ))
lemma integrable_supU (ν : Measure Θ) [IsProbabilityMeasure ν] : Integrable (supU E) ν :=
  integrable_of_bdd (continuous_supU E).measurable _ (abs_supU_le E)
lemma sig_rec (σ : Contract E μ₀) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) :
    ∫ x, receiverFlow σ (m + j) x ∂contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g =
      eSeq σ m g j + τSeq σ m g j := by
  have := isProbabilityMeasure_contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g
  have hm1 : Measurable fun x : Path Θ A S => E.expU (x.rec (m + j)).post (x.rec (m + j)).act :=
    (measurable_expU E).comp ((measurable_rec (m + j)).fst.prodMk
      (measurable_rec (m + j)).snd.snd.fst)
  have i1 : Integrable (fun x : Path Θ A S => E.expU (x.rec (m + j)).post (x.rec (m + j)).act)
      (contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g) :=
    integrable_of_bdd hm1 _ (fun x => abs_expU_le E _ _)
  have i2 : Integrable (transferFlow σ (m + j)) (contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g) :=
    integrable_of_bdd (measurable_transferFlow σ (m + j)) E.C (fun x => by
      have h1 := paidTransfer_nonneg σ (m + j) (x.hist (m + j)) (x.rec (m + j))
      have h2 := paidTransfer_le σ (m + j) (x.hist (m + j)) (x.rec (m + j))
      unfold transferFlow; rw [abs_le]; constructor <;> linarith)
  have e : (fun x : Path Θ A S => receiverFlow σ (m + j) x) =
      fun x => E.expU (x.rec (m + j)).post (x.rec (m + j)).act + transferFlow σ (m + j) x := rfl
  rw [e, integral_add i1 i2]
  congr 1
  exact sigma_side σ m j g _ (measurable_uf E) _ (fun p => abs_u_le E p.2 p.1)
lemma sig_sen (σ : Contract E μ₀) (m : ℕ) (g : Hist Θ A S m) (j : ℕ) :
    ∫ x, senderFlow σ (m + j) x ∂contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g =
      wSeq σ m g j - E.k * τSeq σ m g j := by
  have := isProbabilityMeasure_contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g
  have hm1 : Measurable fun x : Path Θ A S => E.expV (x.rec (m + j)).post (x.rec (m + j)).act :=
    (measurable_expV E).comp ((measurable_rec (m + j)).fst.prodMk
      (measurable_rec (m + j)).snd.snd.fst)
  have i1 : Integrable (fun x : Path Θ A S => E.expV (x.rec (m + j)).post (x.rec (m + j)).act)
      (contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g) :=
    integrable_of_bdd hm1 _ (fun x => abs_expV_le E _ _)
  have i2 : Integrable (fun x => E.k * transferFlow σ (m + j) x)
      (contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g) :=
    (integrable_of_bdd (measurable_transferFlow σ (m + j)) E.C (fun x => by
      have h1 := paidTransfer_nonneg σ (m + j) (x.hist (m + j)) (x.rec (m + j))
      have h2 := paidTransfer_le σ (m + j) (x.hist (m + j)) (x.rec (m + j))
      unfold transferFlow; rw [abs_le]; constructor <;> linarith)).const_mul E.k
  have e : (fun x : Path Θ A S => senderFlow σ (m + j) x) =
      fun x => E.expV (x.rec (m + j)).post (x.rec (m + j)).act - E.k * transferFlow σ (m + j) x :=
    rfl
  rw [e, integral_sub i1 i2, integral_const_mul]
  congr 1
  exact sigma_side σ m j g _ (measurable_vf E) _ (fun p => abs_v_le E p.2 p.1)
lemma tq_bounds (E : Env Θ A S) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : Belief Θ × A) :
    0 ≤ tStar E z + q * (E.C - tStar E z) ∧ tStar E z + q * (E.C - tStar E z) ≤ E.C := by
  have h2 := tStar_nonneg E z
  have h3 := tStar_le E z
  have h4 := two_supNorm_le_C E
  have h5 : q * (E.C - tStar E z) ≤ E.C - tStar E z := mul_le_of_le_one_left (by linarith) hq1
  have h6 : 0 ≤ q * (E.C - tStar E z) := mul_nonneg hq0 (by linarith)
  constructor <;> linarith
lemma measurable_tq (E : Env Θ A S) (q : ℝ) :
    Measurable fun z : Belief Θ × A => tStar E z + q * (E.C - tStar E z) :=
  (measurable_tStar E).add (measurable_const.mul (measurable_const.sub (measurable_tStar E)))
lemma measurable_senF (c : Contract E μ₀) (t : ℕ) :
    Measurable fun p : Hist Θ A S t × Rec Θ A S =>
      E.expV p.2.post p.2.act - E.k * paidTransfer c t p.1 p.2 :=
  ((measurable_expV E).comp ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).sub
    (measurable_const.mul (measurable_paidTransfer c t))
lemma abs_senF_le (c : Contract E μ₀) (t : ℕ) (p : Hist Θ A S t × Rec Θ A S) :
    |E.expV p.2.post p.2.act - E.k * paidTransfer c t p.1 p.2| ≤ supNorm E.v + E.k * E.C := by
  have h1 := abs_expV_le E p.2.post p.2.act
  have h2 := paidTransfer_nonneg c t p.1 p.2
  have h3 := paidTransfer_le c t p.1 p.2
  have hk := E.k_pos
  have h4 : 0 ≤ E.k * paidTransfer c t p.1 p.2 := mul_nonneg hk.le h2
  have h5 : E.k * paidTransfer c t p.1 p.2 ≤ E.k * E.C := mul_le_mul_of_nonneg_left h3 hk.le
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]
lemma c_rec (σ c' : Contract E μ₀) (m j : ℕ) (g h : Hist Θ A S m) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hh : ¬ Deviated h) (hpr : E.priorAt μ₀ m h = E.priorAt μ₀ m g)
    (hF : FollowsPB c' (stg E μ₀ σ) (tStar E) m g h q) :
    ∫ x, receiverFlow c' (m + j) x ∂contLaw c' (E.noInfoPenal μ₀) RStrategy.obey m h =
      q * E.C + (1 - q) * sSeq E μ₀ m g j + q * eSeq σ m g j := by
  change ∫ x : Path Θ A S, (fun p : Hist Θ A S (m + j) × Rec Θ A S =>
    E.expU p.2.post p.2.act + paidTransfer c' (m + j) p.1 p.2) (x.hist (m + j), x.rec (m + j))
      ∂_ = _
  rw [follow_int σ c' m j g h q hF hh _ (measurable_flowF c' (m + j)) _ (abs_flowF_le c' (m + j))
    (fun z => E.expU z.1 z.2 + (tStar E z + q * (E.C - tStar E z)))
    ((measurable_expU E).add (measurable_tq E q)) (supNorm E.u + E.C)
    (fun z => by
      have h1 := abs_expU_le E z.1 z.2
      have h2 := tq_bounds E q hq0 hq1 z
      rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2])
    (fun ht z y hext hnd => by
      show E.expU z.1 z.2 + paidTransfer c' (m + j) ht (z.1, z.2, z.2, y.1, y.2) = _
      rw [paid_follow c' (stg E μ₀ σ) m g h q hF (m + j) ht hext hnd z y])]
  rw [hpr]
  change ∫ θ, _ ∂(nu E μ₀ m g j) = _
  have inner : ∀ θ, ∫ a, (fun z : Belief Θ × A => E.expU z.1 z.2 +
      (tStar E z + q * (E.C - tStar E z))) (diracB θ, a) ∂(κσ E μ₀ σ m (m + j) (g, θ)) =
      q * E.C + (1 - q) * supU E θ + q * ∫ a, E.u a θ ∂(κσ E μ₀ σ m (m + j) (g, θ)) := by
    intro θ
    have e : (fun a => (fun z : Belief Θ × A => E.expU z.1 z.2 +
        (tStar E z + q * (E.C - tStar E z))) (diracB θ, a)) =
        fun a => (q * E.C + (1 - q) * supU E θ) + q * E.u a θ := by
      funext a; simp only; rw [expU_diracB, tStar_dirac]; ring
    rw [e, integral_add (integrable_const _) ((integrable_u_θ _ θ).const_mul q), integral_const,
      integral_const_mul]
    simp
  simp_rw [inner]
  rw [int_lin2 _ (supU E) _ (integrable_supU _) (integrable_eθ σ m (m + j) g _)]
  rfl
lemma c_sen (σ c' : Contract E μ₀) (m j : ℕ) (g h : Hist Θ A S m) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hh : ¬ Deviated h) (hpr : E.priorAt μ₀ m h = E.priorAt μ₀ m g)
    (hF : FollowsPB c' (stg E μ₀ σ) (tStar E) m g h q) :
    ∫ x, senderFlow c' (m + j) x ∂contLaw c' (E.noInfoPenal μ₀) RStrategy.obey m h =
      -(E.k * q * E.C) + (-(E.k * (1 - q))) * sSeq E μ₀ m g j + (E.k * (1 - q)) * eSeq σ m g j +
        1 * wSeq σ m g j := by
  change ∫ x : Path Θ A S, (fun p : Hist Θ A S (m + j) × Rec Θ A S =>
    E.expV p.2.post p.2.act - E.k * paidTransfer c' (m + j) p.1 p.2) (x.hist (m + j), x.rec (m + j))
      ∂_ = _
  rw [follow_int σ c' m j g h q hF hh _ (measurable_senF c' (m + j)) _ (abs_senF_le c' (m + j))
    (fun z => E.expV z.1 z.2 - E.k * (tStar E z + q * (E.C - tStar E z)))
    ((measurable_expV E).sub (measurable_const.mul (measurable_tq E q))) (supNorm E.v + E.k * E.C)
    (fun z => by
      have h1 := abs_expV_le E z.1 z.2
      have h2 := tq_bounds E q hq0 hq1 z
      have hk := E.k_pos
      have h4 : 0 ≤ E.k * (tStar E z + q * (E.C - tStar E z)) := mul_nonneg hk.le h2.1
      have h5 : E.k * (tStar E z + q * (E.C - tStar E z)) ≤ E.k * E.C :=
        mul_le_mul_of_nonneg_left h2.2 hk.le
      rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2])
    (fun ht z y hext hnd => by
      show E.expV z.1 z.2 - E.k * paidTransfer c' (m + j) ht (z.1, z.2, z.2, y.1, y.2) = _
      rw [paid_follow c' (stg E μ₀ σ) m g h q hF (m + j) ht hext hnd z y])]
  rw [hpr]
  change ∫ θ, _ ∂(nu E μ₀ m g j) = _
  have inner : ∀ θ, ∫ a, (fun z : Belief Θ × A => E.expV z.1 z.2 -
      E.k * (tStar E z + q * (E.C - tStar E z))) (diracB θ, a) ∂(κσ E μ₀ σ m (m + j) (g, θ)) =
      (-(E.k * q * E.C) + (-(E.k * (1 - q))) * supU E θ) +
        (E.k * (1 - q)) * ∫ a, E.u a θ ∂(κσ E μ₀ σ m (m + j) (g, θ)) +
        1 * ∫ a, E.v a θ ∂(κσ E μ₀ σ m (m + j) (g, θ)) := by
    intro θ
    have e : (fun a => (fun z : Belief Θ × A => E.expV z.1 z.2 -
        E.k * (tStar E z + q * (E.C - tStar E z))) (diracB θ, a)) =
        fun a => (-(E.k * q * E.C) + (-(E.k * (1 - q))) * supU E θ) +
          (E.k * (1 - q)) * E.u a θ + 1 * E.v a θ := by
      funext a; simp only; rw [expV_diracB, tStar_dirac]; ring
    rw [e, int_lin2 _ _ _ (integrable_u_θ _ θ) (integrable_v_θ _ θ)]
  simp_rw [inner]
  rw [int_lin3 _ (supU E) _ _ (integrable_supU _) (integrable_eθ σ m (m + j) g _)
    (integrable_wθ σ m (m + j) g _)]
  rfl
lemma pb_val (σ c' : Contract E μ₀) (m : ℕ) (g h : Hist Θ A S m) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hh : ¬ Deviated h) (hpr : E.priorAt μ₀ m h = E.priorAt μ₀ m g)
    (hF : FollowsPB c' (stg E μ₀ σ) (tStar E) m g h q) :
    recValueAt c' (E.noInfoPenal μ₀) RStrategy.obey m h =
        E.uRFI (E.priorAt μ₀ m g) + q * (E.C - (E.uRFI (E.priorAt μ₀ m g) -
          recValueAt σ (E.noInfoPenal μ₀) RStrategy.obey m g +
          transferValueAt σ (E.noInfoPenal μ₀) m g)) ∧
      senValueAt c' (E.noInfoPenal μ₀) m h = senValueAt σ (E.noInfoPenal μ₀) m g -
        E.k * (E.uRFI (E.priorAt μ₀ m g) - recValueAt σ (E.noInfoPenal μ₀) RStrategy.obey m g) -
        E.k * q * (E.C - (E.uRFI (E.priorAt μ₀ m g) -
          recValueAt σ (E.noInfoPenal μ₀) RStrategy.obey m g +
          transferValueAt σ (E.noInfoPenal μ₀) m g)) := by
  have hδ0 : 0 ≤ E.δ := E.δ_pos.le
  have hδ1 := E.δ_lt_one
  have hz : ∀ j : ℕ, |(fun _ : ℕ => (0 : ℝ)) j| ≤ 0 := fun j => by simp
  have bs := abs_sSeq (E := E) (μ₀ := μ₀) m g
  have be := abs_eSeq σ m g
  have bw := abs_wSeq σ m g
  have bτ := abs_τSeq σ m g
  have hRc : recValueAt c' (E.noInfoPenal μ₀) RStrategy.obey m h =
      q * E.C + (1 - q) * Dsum E.δ (sSeq E μ₀ m g) + q * Dsum E.δ (eSeq σ m g) +
        0 * Dsum E.δ (fun _ => 0) := by
    change Dsum E.δ (fun j => ∫ x, receiverFlow c' (m + j) x
      ∂contLaw c' (E.noInfoPenal μ₀) RStrategy.obey m h) = _
    rw [← Dsum_lin3 hδ0 hδ1 _ _ _ _ _ _ bs be hz]
    congr 1; funext j
    rw [c_rec σ c' m j g h q hq0 hq1 hh hpr hF]; ring
  have hSc : senValueAt c' (E.noInfoPenal μ₀) m h =
      -(E.k * q * E.C) + (-(E.k * (1 - q))) * Dsum E.δ (sSeq E μ₀ m g) +
        (E.k * (1 - q)) * Dsum E.δ (eSeq σ m g) + 1 * Dsum E.δ (wSeq σ m g) := by
    change Dsum E.δ (fun j => ∫ x, senderFlow c' (m + j) x
      ∂contLaw c' (E.noInfoPenal μ₀) RStrategy.obey m h) = _
    rw [← Dsum_lin3 hδ0 hδ1 _ _ _ _ _ _ bs be bw]
    congr 1; funext j
    rw [c_sen σ c' m j g h q hq0 hq1 hh hpr hF]
  have hR : E.uRFI (E.priorAt μ₀ m g) = Dsum E.δ (sSeq E μ₀ m g) := rfl
  have hV : recValueAt σ (E.noInfoPenal μ₀) RStrategy.obey m g =
      0 + 1 * Dsum E.δ (eSeq σ m g) + 1 * Dsum E.δ (τSeq σ m g) + 0 * Dsum E.δ (fun _ => 0) := by
    change Dsum E.δ (fun j => ∫ x, receiverFlow σ (m + j) x
      ∂contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g) = _
    rw [← Dsum_lin3 hδ0 hδ1 _ _ _ _ _ _ be bτ hz]
    congr 1; funext j
    rw [sig_rec σ m g j]; ring
  have hT : transferValueAt σ (E.noInfoPenal μ₀) m g = Dsum E.δ (τSeq σ m g) := rfl
  have hS : senValueAt σ (E.noInfoPenal μ₀) m g =
      0 + 1 * Dsum E.δ (wSeq σ m g) + (-E.k) * Dsum E.δ (τSeq σ m g) +
        0 * Dsum E.δ (fun _ => 0) := by
    change Dsum E.δ (fun j => ∫ x, senderFlow σ (m + j) x
      ∂contLaw σ (E.noInfoPenal μ₀) RStrategy.obey m g) = _
    rw [← Dsum_lin3 hδ0 hδ1 _ _ _ _ _ _ bw bτ hz]
    congr 1; funext j
    rw [sig_sen σ m g j]; ring
  rw [hRc, hSc, hR, hV, hT, hS]
  constructor <;> ring
lemma pb_ic (σ c' : Contract E μ₀) (m : ℕ) (g h : Hist Θ A S m) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hF : FollowsPB c' (stg E μ₀ σ) (tStar E) m g h q) (s : ℕ)
    (hs : Hist Θ A S s) (hext : Extends hs h) (hnd : ¬ Deviated hs) (z : Belief Θ × A) (b : A) :
    devVal E (fun n h => E.noInfoValue (E.priorAt μ₀ n h)) s hs z.1 z.2 b ≤
      obeyValue c' (E.noInfoPenal μ₀) s hs z.1 z.2 := by
  obtain ⟨μ, a⟩ := z
  unfold devVal obeyValue
  simp only
  have hδ0 : 0 ≤ E.δ := E.δ_pos.le
  have hδ1 : 0 ≤ 1 - E.δ := by linarith [E.δ_lt_one]
  have t1 : E.expU μ b ≤ E.expU μ a + c'.transfer s (hs, μ, a) := by
    rw [(hF s hs hext hnd).2 (μ, a)]
    have h2 := tq_bounds E q hq0 hq1 (μ, a)
    have hsup : E.expU μ b ≤ ∫ θ, supU E θ ∂(μ : Measure Θ) :=
      integral_mono (integrable_of_bdd (f := fun θ => E.u b θ)
        ((E.u_continuous.comp (continuous_const.prodMk continuous_id)).measurable) _
        (abs_u_le E b)) (integrable_supU _) (fun θ => u_le_supU E b θ)
    have : ∫ θ, supU E θ ∂(μ : Measure Θ) = E.expU μ a + tStar E (μ, a) := by
      unfold tStar; ring
    have h6 : 0 ≤ q * (E.C - tStar E (μ, a)) :=
      mul_nonneg hq0 (by linarith [tStar_le E (μ, a), two_supNorm_le_C E])
    linarith [h2.1]
  have hy : Measurable fun y : S × unitInterval => ((μ, a, b, y.1, y.2) : Rec Θ A S) := by
    fun_prop
  have hy' : Measurable fun y : S × unitInterval => ((μ, a, a, y.1, y.2) : Rec Θ A S) := by
    fun_prop
  have t2 : ∫ y, E.noInfoValue (E.priorAt μ₀ (s + 1) (hs.append (μ, a, b, y.1, y.2)))
        ∂((E.signalKernel μ).prod (volume : Measure unitInterval)) ≤
      ∫ y, recValueAt c' (E.noInfoPenal μ₀) RStrategy.obey (s + 1) (hs.append (μ, a, a, y.1, y.2))
        ∂((E.signalKernel μ).prod (volume : Measure unitInterval)) := by
    refine integral_mono (integrable_of_bdd ((measurable_noInfoValue E).comp
      ((E.measurable_priorAt μ₀ (s + 1)).comp ((measurable_append s).comp
        (measurable_const.prodMk hy)))) _ (fun y => abs_noInfoValue_le E _))
      (integrable_of_bdd ((measurable_recValueAt c' _ _ (s + 1)).comp ((measurable_append s).comp
        (measurable_const.prodMk hy'))) _ (fun y => abs_recValueAt_le c' _ _ (s + 1) _)) ?_
    intro y
    have e1 : E.priorAt μ₀ (s + 1) (hs.append (μ, a, b, y.1, y.2)) =
        E.priorAt μ₀ (s + 1) (hs.append (μ, a, a, y.1, y.2)) := by
      rw [priorAt_append, priorAt_append]; rfl
    simp only
    rw [e1]
    exact (noInfoValue_le_uRFI E _).trans (rec_lower σ c' m g h q hq0 hq1 hF (s + 1) _
      (extends_append hext _) (notDeviated_append hnd μ a y))
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hδ1)
    (mul_le_mul_of_nonneg_left t2 hδ0)
end Val
end PBFI
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
open PBFI in
theorem exists_PB_FI (E : Env Θ A S) (μ₀ : Belief Θ) (σ : Contract E μ₀) :
    ∃ P : PBData E μ₀ σ (E.noInfoPenal μ₀) (fun n h => E.noInfoValue (E.priorAt μ₀ n h)),
      P.expP = FullyReveals :=
  ⟨{ stg := stg E μ₀ σ
     stg_markov := fun m s => inferInstance
     tr := tStar E
     tr_meas := measurable_tStar E
     tr_nonneg := tStar_nonneg E
     tr_le := fun z => (tStar_le E z).trans (two_supNorm_le_C E)
     R := fun m g => E.uRFI (E.priorAt μ₀ m g)
     R_meas := fun m => (measurable_uRFI E).comp (E.measurable_priorAt μ₀ m)
     bp := fun m s g h => stg_bp σ m s g h
     val := fun c' m g h q hq0 hq1 hg hh hpr hF => pb_val σ c' m g h q hq0 hq1 hh hpr hF
     ic := fun c' m g h q hq0 hq1 hg hh hF s hs hext hnd =>
       Eventually.of_forall fun z b _ => pb_ic σ c' m g h q hq0 hq1 hF s hs hext hnd z b
     expP := FullyReveals
     exp := fun m s g h => stg_exp σ m s g h }, rfl⟩
end PPA
end PayPersuade


