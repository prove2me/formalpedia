-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.execution_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:50:42.802053+00:00
-- url     : https://prove2.me/submissions/f613ec38-5023-4238-9324-2ab24939d011

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local
open MeasureTheory AutomaticSelfReduction.Lifting
namespace GLUEmeas
instance (d : ℕ) : DiscreteMeasurableSpace (PortOrder d) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
theorem eval_idx {α ι X : Type*} [MeasurableSpace α] [MeasurableSpace X] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {h : α → ι → X} (hh : Measurable h)
    {idx : α → ι} (hi : Measurable idx) : Measurable (fun a => h a (idx a)) := by
  have : Measurable (fun p : α × ι => h p.1 p.2) :=
    measurable_from_prod_countable_left (fun y => (measurable_pi_apply y).comp hh)
  exact this.comp (measurable_id.prodMk hi)
variable {S : Type} [MeasurableSpace S] {n Δ δ : ℕ} (G : Instance n Δ δ)
theorem permW : Measurable (fun ω : Rand S G => fun w => (ω.2.1 w).1) :=
  measurable_pi_lambda _ fun w => measurable_fst.comp ((measurable_pi_apply w).comp
    (measurable_fst.comp measurable_snd))
theorem permB : Measurable (fun ω : Rand S G => fun b => (ω.2.2 b).1) :=
  measurable_pi_lambda _ fun b => measurable_fst.comp ((measurable_pi_apply b).comp
    (measurable_snd.comp measurable_snd))
theorem disc {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    {Y : Type*} [MeasurableSpace Y] (g : X → Y) {f : Rand S G → X} (hf : Measurable f) :
    Measurable (fun ω => g (f ω)) := (measurable_of_countable g).comp hf
theorem st_mk {α : Type*} [MeasurableSpace α] {a p t : ℕ} {f : α → State a p t}
    {g : α → Fin a → Fin p × State p a t} (hf : Measurable f) (hg : Measurable g) :
    Measurable (β := State a p (t + 1)) (fun x => ((f x, g x) : State a p (t + 1))) :=
  Measurable.prodMk (β := State a p t) (γ := Fin a → Fin p × State p a t) hf hg
theorem states_meas (t : ℕ) : Measurable (fun ω : Rand S G => states G ω t) := by
  induction t with
  | zero =>
    exact (measurable_pi_lambda _ fun w => measurable_snd.comp ((measurable_pi_apply w).comp
      (measurable_fst.comp measurable_snd))).prodMk
      (measurable_pi_lambda _ fun b => measurable_snd.comp ((measurable_pi_apply b).comp
      (measurable_snd.comp measurable_snd)))
  | succ t ih =>
    have h1 : Measurable (fun ω : Rand S G => (states G ω t).1) := measurable_fst.comp ih
    have h2 : Measurable (fun ω : Rand S G => (states G ω t).2) := measurable_snd.comp ih
    have hP := (permW G (S := S)).prodMk (permB G (S := S))
    refine Measurable.prodMk (f := fun ω => (states G ω (t+1)).1) (g := fun ω => (states G ω (t+1)).2) ?_ ?_
    · refine measurable_pi_lambda (fun ω => (states G ω (t+1)).1) fun w => ?_
      have hq : ∀ i : Fin Δ, Measurable (fun ω : Rand S G =>
          (((ω.2.2 (whitePortEnd G ω w i).1).1.perm.symm (whitePortEnd G ω w i).2 : Fin δ),
            ((states G ω t).2 (whitePortEnd G ω w i).1 : State δ Δ t))) := fun i =>
        Measurable.prodMk
          (disc G (fun P : (Fin G.nW → PortOrder Δ) × (Fin G.nB → PortOrder δ) =>
            (P.2 (G.edge (w, (P.1 w).perm i)).1).perm.symm (G.edge (w, (P.1 w).perm i)).2) hP)
          (eval_idx h2 (disc G (fun P : (Fin G.nW → PortOrder Δ) => (G.edge (w, (P w).perm i)).1)
            (permW G)))
      exact st_mk ((measurable_pi_apply w).comp h1) (measurable_pi_lambda (X := fun _ : Fin Δ => Fin δ × State δ Δ t) _ hq)
    · refine measurable_pi_lambda (fun ω => (states G ω (t+1)).2) fun b => ?_
      have hq : ∀ j : Fin δ, Measurable (fun ω : Rand S G =>
          (((ω.2.1 (blackPortEnd G ω b j).1).1.perm.symm (blackPortEnd G ω b j).2 : Fin Δ),
            ((states G ω t).1 (blackPortEnd G ω b j).1 : State Δ δ t))) := fun j =>
        Measurable.prodMk
          (disc G (fun P : (Fin G.nW → PortOrder Δ) × (Fin G.nB → PortOrder δ) =>
            (P.1 (G.edge.symm (b, (P.2 b).perm j)).1).perm.symm (G.edge.symm (b, (P.2 b).perm j)).2) hP)
          (eval_idx h1 (disc G (fun P : (Fin G.nB → PortOrder δ) => (G.edge.symm (b, (P b).perm j)).1)
            (permB G)))
      exact st_mk ((measurable_pi_apply b).comp h2) (measurable_pi_lambda (X := fun _ : Fin δ => Fin Δ × State Δ δ t) _ hq)
end GLUEmeas
theorem solution {S : Type} [MeasurableSpace S] {L : Type} {n Δ δ T : ℕ}
    (G : Instance n Δ δ) :
    (∀ t : ℕ, Measurable (fun ω : Rand S G => states G ω t)) ∧
    ∀ (A : Algorithm S L Δ δ T) (e : Fin G.nW × Fin Δ) (ℓ : L),
      MeasurableSet {ω : Rand S G | output A G ω e = ℓ} := by
  refine ⟨fun t => GLUEmeas.states_meas G t, fun A e ℓ => ?_⟩
  have hst : Measurable (fun ω : Rand S G => (ω.1, (states G ω T).1 e.1)) :=
    measurable_fst.prodMk ((measurable_pi_apply e.1).comp
      (measurable_fst.comp (GLUEmeas.states_meas G T)))
  have hport : Measurable (fun ω : Rand S G => (ω.2.1 e.1).1.perm.symm e.2) :=
    GLUEmeas.disc G (fun P : Fin G.nW → PortOrder Δ => (P e.1).perm.symm e.2) (GLUEmeas.permW G)
  have : {ω : Rand S G | output A G ω e = ℓ} =
      ⋃ i : Fin Δ, {ω | (ω.2.1 e.1).1.perm.symm e.2 = i} ∩
        (fun ω : Rand S G => (ω.1, (states G ω T).1 e.1)) ⁻¹'
          {z : S × State Δ δ T | A.rule z.1 z.2 i = ℓ} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, output]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨i, hi, h⟩ => by rw [← hi] at h; exact h⟩
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    (hport (measurableSet_singleton i)).inter (hst (A.measurable_rule i ℓ))
