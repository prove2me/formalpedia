-- Prove2me | solution 1 for Mata2024.Bridges.rawHeadTailObservation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:56.169906+00:00
-- url     : https://prove2.me/submissions/752dba35-5525-495b-8bb4-ba3d9e747d80

import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {E U : Type} [MeasurableSpace E] [MeasurableSpace U] (i : E)
    (V : ℝ≥0×U → ℝ×E) (hV : Measurable V) :
    let A := ℝ≥0×(ℝ≥0→ℝ)×ℝ
    ∃ W : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable W ∧
      (∀ X : ℝ≥0→ℝ, (∀ t, ContinuousWithinAt X (Ici t) t) → ∀ t, W (t,X) = X t) ∧
      ∃ G : ℝ≥0×(A×U) → ℝ×E, Measurable G ∧
      ∀ (T : ℝ≥0) (X : ℝ≥0→ℝ) (m : ℝ) (u : U) (t : ℝ≥0),
        G (t,(T,X,m),u) = if t < T then (W (t,X),i) else
          (W (T,X)+m+(V (t-T,u)).1,(V (t-T,u)).2) := by
  dsimp only
  let A := ℝ≥0×(ℝ≥0→ℝ)×ℝ
  obtain ⟨W,hmW,hW⟩ := Mata2024.Bridges.rawPathEvaluation
  let t (p : ℝ≥0×(A×U)) := p.1
  let T (p : ℝ≥0×(A×U)) := p.2.1.1
  let X (p : ℝ≥0×(A×U)) := p.2.1.2.1
  let m (p : ℝ≥0×(A×U)) := p.2.1.2.2
  let u (p : ℝ≥0×(A×U)) := p.2.2
  let Tobs (p : ℝ≥0×(A×U)) := V (t p-T p,u p)
  let G (p : ℝ≥0×(A×U)) := if t p < T p then (W (t p,X p),i) else
    (W (T p,X p)+m p+(Tobs p).1,(Tobs p).2)
  have ht : Measurable t := measurable_fst
  have hT : Measurable T := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hX : Measurable X := measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hm : Measurable m := measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hu : Measurable u := measurable_snd.comp measurable_snd
  have hTail : Measurable Tobs := hV.comp ((ht.sub hT).prodMk hu)
  have hG : Measurable G := Measurable.ite (measurableSet_lt ht hT)
    ((hmW.comp (ht.prodMk hX)).prodMk measurable_const)
    ((((hmW.comp (hT.prodMk hX)).add hm).add (measurable_fst.comp hTail)).prodMk (measurable_snd.comp hTail))
  exact ⟨W,hmW,hW,G,hG,fun _ _ _ _ _ => rfl⟩
