-- Prove2me | Definitions.hex_77.hex_f6.Def_Kyprianou_Ch10_Round18Align
-- name    : Kyprianou_Ch10_Round18Align
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T09:09:41.160204+00:00
-- url     : https://prove2.me/theorems/77f6df8a-f268-5176-afe0-b48ef2f0eed3
-- title:
--   Round eighteen alignment of the repaired chapter main theorem with the second repair of Exercise 10.2
-- statement:
--   T h e   f i f t h   r e v i s i o n   o f   t h e   r e p a i r e d   c h a p t e r   m a i n   t h e o r e m .   T h e   f o u r t h   r e v i s i o n   c a r r i e d   t h e   E x e r c i s e   1 0 . 2   o b l i g a t i o n   a s   t h e   f i r s t   r e p a i r ,   w h o s e   t h r e e   l e a v e s   n o   P r o v e d   c a r d   s t a t e s :   l e a f   i i   o m i t s   C o n t i n u o u s   W   a n d   0   <   W   a ,   l e a f   i i i   a s k s   f o r   a   t i l t e d - l a w   t w o - p o i n t   e x i t   f o r m u l a   a n d   a n   e s c a p e   s t a t e m e n t   w i t h   n o   P r o v e d   c o n t e n t ,   a n d   l e a f   i   s t a t e s   t h e   f u l l   W i e n e r - H o p f   f a c t o r i z a t i o n .   T h i s   r e v i s i o n   c a r r i e s   t h e   s e c o n d   r e p a i r ,   t h e   c o n j u n c t i o n   o f   t h r e e   s e c o n d - r e p a i r   c a r d s   e a c h   p r o v e d   a g a i n s t   i t s   P r o v e d   d o n o r .   T h e   o t h e r   f i f t e e n   o b l i g a t i o n s   a r e   u n c h a n g e d .
-- source:
--   Kyprianou (2006), Chapter 10; round eighteen alignment of the repaired goal

import Definitions.hex_30.hex_66.Def_Kyprianou_Ch10_Round15Align
import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
-- Round eighteen alignment module: the third revision of the repaired chapter
-- main theorem is false as stated, because its Exercise 10.2 obligation is the
-- card the platform refutes with a Proved counterexample
-- (Kyprianou.Ch10.Draft.exercise_10_2, Disproved). This fourth revision
-- replaces that single conjunct with the published repair
-- (Kyprianou.Ch10.Draft.exercise_10_2_repaired), whose statement is copied in
-- verbatim below, so the imported card and the interface are the same term.
-- The other fifteen obligations are unchanged and are still carried by the
-- published repairs of Corollaries 10.8 and 10.9 and of Theorem 10.7.
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction firstAbove firstBelow)

namespace Kyprianou.Ch10.Round18

/-- Copy-in interface for the second repair of Exercise 10.2, the card
    `Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2` (published and Proved in round
    eighteen). The body below is the published card statement, copied in verbatim: the
    conjunction of the three second-repair cards, each of which carries the Proved
    content of its part. -/
def certExercise10_2_repaired_v2 : Prop :=
    (

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω),
      Levy.HasLevyLaw X →
      Measurable (fun p : Time × Ω => X.path p.1 p.2) →
      ∀ (x : Time) (q : ℝ), 0 < x → 0 < q →
      ∀ (C : Conditioning.CandidateLaw Ω) (f : ℝ → Mass),
        IsLevyConditioning X x C →
        Measurable f →
        let S : Set (Ω × ℝ) :=
          {p | (Real.toNNReal p.2 : Mass) < Levy.firstStrictNegative X.path p.1}
        let g : Ω × ℝ → Mass := fun p =>
          ENNReal.ofReal (X.path (Real.toNNReal p.2) p.1 / (x : ℝ)) *
            f (X.path (Real.toNNReal p.2) p.1)
        (∫⁻ p, S.indicator g p ∂ (X.law (x : ℝ)).prod (ProbabilityTheory.expMeasure q)) =
        ∫⁻ t in Set.Ici (0 : ℝ),
          (ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-(q * t)))) *
            (∫⁻ w, f (X.path (Real.toNNReal t) w) ∂ C.tilted) ∂
              (volume : Measure ℝ)
  ) ∧ (

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ) →
      (∀ x : Time, 0 < x →
      ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
        IsLevyConditioning X x C →
        IsZeroScaleFunction T W →
        Continuous W →
        (∀ a : Time, 0 < a → 0 < W a) →
        ∀ B : Set ℝ, MeasurableSet B →
          (∫⁻ t in Set.Ici (0 : ℝ),
            C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
              (volume : Measure ℝ)) =
          (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
            ENNReal.ofReal ((y / (x : ℝ)) *
              (W (Real.toNNReal y) -
                (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
              (volume : Measure ℝ)))
  ) ∧ (

    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X →
      HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
      ∀ (x : Time) (y z : ℝ), 0 < x → y < (x : ℝ) → (x : ℝ) < z →
      ∀ (W : Time → ℝ),
        IsZeroScaleFunction T W →
        Continuous W →
        MeasurableSet {w | firstBelow X y w < firstAbove X z w} →
        X.law (x : ℝ) {w | firstBelow X y w < firstAbove X z w} =
          ENNReal.ofReal
            (W (Real.toNNReal (z - (x : ℝ))) / W (Real.toNNReal (z - y)))
  )

/-- The sixteen obligations of the repaired chapter main theorem, fifth
    revision. The fourth revision carried the Exercise 10.2 obligation as the first
    repair, whose three leaves no Proved card states; this revision carries the
    second repair, which is the conjunction of three Proved cards. The other fifteen
    obligations are unchanged. -/
def chapterTenMainResultsRepairedV5 : Prop :=
    Kyprianou.Ch10.certTheorem10_1_conservative ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
  Kyprianou.Ch10.Round6.certCorollary10_6_v2 ∧
  Kyprianou.Ch10.Round8.certTheorem10_7_v3 ∧
  Kyprianou.Ch10.Round8.certCorollary10_8_v2 ∧
  Kyprianou.Ch10.Round8.certCorollary10_9_v2 ∧
  Kyprianou.Ch10.Round6.certTheorem10_10_v2 ∧
  Kyprianou.Ch10.Round6.certLemma10_11_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certTheorem10_12 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_13 ∧
  Kyprianou.Ch10.StageD1Certificates.certLemma10_14 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
  Kyprianou.Ch10.Round18.certExercise10_2_repaired_v2 ∧
  Kyprianou.Ch10.StageD1Certificates.certExercise10_3

end Kyprianou.Ch10.Round18


