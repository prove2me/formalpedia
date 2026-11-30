-- Prove2me | Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:16:02.996116+00:00
-- url     : https://prove2.me/theorems/8f6791af-3c66-5b09-92cc-5fb758250177
-- title:
--   Quot Integral Zero
-- statement:
--   Definitions and structural lemmas for Quot Integral Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/QuotIntegralZero.lean

import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
namespace PositivityTheory.Rg.BcB.D4
open PositivityTheory.Rg.BcB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
structure IsTest2J (φ : GA E a × GA E b → ℂ) (r : ℝ) : Prop extends IsTest2 φ r where
  level : ∃ (U₁ : Subgroup (GL (Fin a) (Af E))) (U₂ : Subgroup (GL (Fin b) (Af E))), IsOpen (U₁ : Set (GL (Fin a) (Af E))) ∧
    IsOpen (U₂ : Set (GL (Fin b) (Af E))) ∧ ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ∀ g,
      φ (finGL E a u₁ * g.1, finGL E b u₂ * g.2) = φ g ∧ φ (g.1 * finGL E a u₁, g.2 * finGL E b u₂) = φ g
def cutTerm2 [MeasurableSpace (GA E a)] [MeasurableSpace (GA E b)] (μ₁ : Measure (GA E a)) (μ₂ : Measure (GA E b)) (τ : ℝ)
    (φ : GA E a × GA E b → ℂ) (d₁ : GL (Fin a) E) (d₂ : GL (Fin b) E) : ℂ :=
  quotIntegral (μ₁.prod μ₂) ((ratCent d₁).prod (ratCent d₂)) Measure.count fun x =>
    chiT τ x.1 * chiT τ x.2 * φ (twConj (thetaA E a) x.1 (ratGL E a d₁), twConj (thetaA E b) x.2 (ratGL E b d₂))
def Unfold2 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) [MeasurableSpace (GA E a)]
  [BorelSpace (GA E a)] [MeasurableSpace (GA E b)] [BorelSpace (GA E b)] (μ₁ : Measure (GA E a)) [μ₁.IsHaarMeasure]
  (μ₂ : Measure (GA E b)) [μ₂.IsHaarMeasure] (F₁ : Set (GA E a)) (F₂ : Set (GA E b)) (τ r : ℝ) (φ : GA E a × GA E b → ℂ),
    IsFundamentalDomain (ratGL E a).range F₁ μ₁ → IsFundamentalDomain (ratGL E b).range F₂ μ₂ → IsTest2J φ r →
    (Function.support fun c : TwClass E a × TwClass E b => cutTerm2 μ₁ μ₂ τ φ (Quot.out c.1) (Quot.out c.2)).Finite ∧
      cutTr2 μ₁ μ₂ F₁ F₂ τ φ = ∑ᶠ c : TwClass E a × TwClass E b, cutTerm2 μ₁ μ₂ τ φ (Quot.out c.1) (Quot.out c.2)
def SliceTerm : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) [MeasurableSpace (GA E a)]
  [BorelSpace (GA E a)] [MeasurableSpace (GA E b)] [BorelSpace (GA E b)] (μ₁ : Measure (GA E a)) [μ₁.IsHaarMeasure]
  (μ₂ : Measure (GA E b)) [μ₂.IsHaarMeasure] (τ r : ℝ) (φ : GA E a × GA E b → ℂ) (d₁ : GL (Fin a) E) (d₂ : GL (Fin b) E),
    IsTest2J φ r →
    cutTerm2 μ₁ μ₂ τ φ d₁ d₂ = quotIntegral μ₂ (ratCent d₂) Measure.count (fun y =>
        chiT τ y * cutTerm μ₁ τ (fun g => φ (g, twConj (thetaA E b) y (ratGL E b d₂))) d₁) ∧
      cutTerm2 μ₁ μ₂ τ φ d₁ d₂ = quotIntegral μ₁ (ratCent d₁) Measure.count (fun x =>
        chiT τ x * cutTerm μ₂ τ (fun g => φ (twConj (thetaA E a) x (ratGL E a d₁), g)) d₂)
def ClassVanish2 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [Nontrivial (InfinitePlace E)] (a b : ℕ),
  ∃ C : ℝ, ∀ [MeasurableSpace (GA E a)] [BorelSpace (GA E a)] [MeasurableSpace (GA E b)] [BorelSpace (GA E b)]
    (μ₁ : Measure (GA E a)) [μ₁.IsHaarMeasure] (μ₂ : Measure (GA E b)) [μ₂.IsHaarMeasure] (τ r : ℝ) (φ : GA E a × GA E b → ℂ)
    (d₁ : GL (Fin a) E) (d₂ : GL (Fin b) E), IsTest2J φ r → C * (1 + r) ≤ τ → IsRegD d₁ → IsRegD d₂ →
    ¬ (IsRegEll d₁ ∧ IsRegEll d₂) → cutTerm2 μ₁ μ₂ τ φ d₁ d₂ = 0
def EllFormula2J : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [Nontrivial (InfinitePlace E)] (a b : ℕ),
  ∃ C : ℝ, 0 ≤ C ∧ ∀ [MeasurableSpace (GA E a)] [BorelSpace (GA E a)] [MeasurableSpace (GA E b)] [BorelSpace (GA E b)]
    (μ₁ : Measure (GA E a)) [μ₁.IsHaarMeasure] (μ₂ : Measure (GA E b)) [μ₂.IsHaarMeasure] (F₁ : Set (GA E a))
    (F₂ : Set (GA E b)) (τ r : ℝ) (φ : GA E a × GA E b → ℂ), IsFundamentalDomain (ratGL E a).range F₁ μ₁ →
    IsFundamentalDomain (ratGL E b).range F₂ μ₂ → IsTest2J φ r → 0 ≤ r → C * (1 + r) ≤ τ →
    cutTr2 μ₁ μ₂ F₁ F₂ τ φ = ellSum2 μ₁ μ₂ φ
end PositivityTheory.Rg.BcB.D4
end


