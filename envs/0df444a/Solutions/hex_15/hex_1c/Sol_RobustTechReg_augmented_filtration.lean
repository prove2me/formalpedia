-- Prove2me | solution 1 for RobustTechReg.augmented_filtration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:12:32.299612+00:00
-- url     : https://prove2.me/submissions/193895ec-8087-48e2-a9f0-8186132fe595

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Theorems.hex_63.hex_a3.Thm_RobustTechReg_ae_event_rightCont

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option warn.classDefReducibility false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace Augm

variable {L : TechSpace}

/-- The σ-algebra of sets that agree `P`-a.s. with an `m`-measurable set, as a σ-algebra on the
completion type `NullMeasurableSpace Ω P`. -/
def augSpace {Ω : Type*} {m0 : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω m0) :
    MeasurableSpace (@NullMeasurableSpace Ω m0 P) where
  MeasurableSet' A := ∃ B : Set Ω, MeasurableSet[m] B ∧ A =ᵐ[P] B
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, EventuallyEq.rfl⟩
  measurableSet_compl A := fun ⟨B, hB, hAB⟩ => ⟨Bᶜ, hB.compl, hAB.compl⟩
  measurableSet_iUnion f hf := by
    choose B hB hfB using hf
    exact ⟨⋃ n, B n, MeasurableSet.iUnion hB, Filter.EventuallyEq.countable_iUnion hfB⟩

/-- The usual augmentation `F_l ∨ 𝒩_P` of a filtration, on the completed space. -/
def augFiltration {Ω : Type*} [m0 : MeasurableSpace Ω] (F : Filtration L.Lvl m0)
    (P : Measure Ω) :
    Filtration L.Lvl (NullMeasurableSpace.instMeasurableSpace (μ := P)) where
  seq l := augSpace (F l) P
  mono' l l' h A := by
    rintro ⟨B, hB, hAB⟩
    exact ⟨B, F.mono h B hB, hAB⟩
  le' l A := by
    rintro ⟨B, hB, hAB⟩
    exact (MeasurableSet.nullMeasurableSet (μ := P) (F.le l B hB)).congr hAB.symm

theorem augFiltration_iff {Ω : Type*} [m0 : MeasurableSpace Ω] (F : Filtration L.Lvl m0)
    (P : Measure Ω) (l : L.Lvl) (A : Set Ω) :
    MeasurableSet[augFiltration F P l] A ↔ ∃ B : Set Ω, MeasurableSet[F l] B ∧ A =ᵐ[P] B :=
  Iff.rfl

end Augm
end RobustTechReg

open RobustTechReg

theorem solution {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (hF : IsRightContinuous F) (P : Measure Ω) :
    ∃ G : Filtration L.Lvl (NullMeasurableSpace.instMeasurableSpace (μ := P)),
      (∀ (l : L.Lvl) (A : Set Ω),
        MeasurableSet[G l] A ↔ ∃ B : Set Ω, MeasurableSet[F l] B ∧ A =ᵐ[P] B) ∧
      (∀ (l : L.Lvl) (A : Set Ω), P A = 0 → MeasurableSet[G l] A) ∧
      IsRightContinuous G := by
  refine ⟨Augm.augFiltration F P, fun l A => Iff.rfl, fun l A hA =>
    ⟨∅, @MeasurableSet.empty Ω (F l), ae_eq_empty.2 hA⟩, ?_⟩
  intro l A hA
  set G := Augm.augFiltration F P with hGdef
  have key : ∀ ε : ℝ, 0 < ε → ∀ j : L.Lvl,
      (∀ l' : L.Lvl, l ≤ l' → (l' : ℝ) < l + ε → l' ≤ j) → MeasurableSet[G j] A := by
    intro ε hε j hj
    have h1 := (iInf₂_le ε hε : (⨅ ε : ℝ, ⨅ (_ : 0 < ε), ⨆ l' : L.Lvl,
      ⨆ (_ : l ≤ l' ∧ (l' : ℝ) < (l : ℝ) + ε), G l') ≤ _) A hA
    have h2 : (⨆ l' : L.Lvl, ⨆ (_ : l ≤ l' ∧ (l' : ℝ) < (l : ℝ) + ε), G l') ≤ G j :=
      iSup₂_le fun l' hl' => G.mono (hj l' hl'.1 hl'.2)
    exact h2 A h1
  by_cases hacc : ∀ ε : ℝ, 0 < ε → ∃ j : L.Lvl, l < j ∧ (j : ℝ) < l + ε
  · obtain ⟨B, hB, hAB⟩ := ae_event_rightCont F hF P l hacc A (fun j hj => by
      have := key ((j : ℝ) - l) (by have : (l : ℝ) < j := hj; linarith) j (fun l' _ hl' =>
        le_of_lt (show (l' : ℝ) < j by linarith))
      exact this)
    exact ⟨B, hB, hAB⟩
  · push_neg at hacc
    obtain ⟨ε, hε, hfar⟩ := hacc
    refine key ε hε l (fun l' hll' hl' => ?_)
    rcases eq_or_lt_of_le hll' with h | h
    · exact h.symm.le
    · exact absurd (hfar l' h) (not_le.2 hl')

