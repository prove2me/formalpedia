-- Prove2me | solution 1 for movingPrefixConvergesV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:02:11.224705+00:00
-- url     : https://prove2.me/submissions/1dc0f205-5bbc-4c75-8379-aab4b41a64ae

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {W E : Type} [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure W) (L : W → WithTop NNReal) (N : W → Measure (NNReal × E))
    (r : Nat → WithTop NNReal → NNReal)
    (hMon : ∀ l, Monotone (fun n => r n l))
    (hBelow : ∀ n l, 0 < l → (r n l : WithTop NNReal) < l)
    (hExh : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l → ∃ n, a ≤ r n l)
    (hPos : ∀ᵐ w ∂P, 0 < L w)
    (hSupport : ∀ᵐ w ∂P, (N w).restrict {a | (a.1 : WithTop NNReal) < L w} = N w) :
    ∀ᵐ w ∂P, ∀ A, MeasurableSet A →
      N w A = ⨆ n, (N w).restrict {a | a.1 ≤ r n (L w)} A := by
  classical
  let I (s : NNReal) : Set (NNReal × E) := {a | a.1 ≤ s}
  have hI (s : NNReal) : MeasurableSet (I s) := measurableSet_le measurable_fst measurable_const
  let E' := NNReal × E
  let cut {W : Type} (f : W → WithTop NNReal) (M : W → Measure E') (n : Nat) (w : W) :=
    (M w).restrict (I (r n (f w)))
  have hSupCut {W : Type} [MeasurableSpace W] (μ : Measure W)
      (f : W → WithTop NNReal) (M : W → Measure E')
      (hpos : ∀ᵐ w ∂μ, 0 < f w)
      (hSupport : ∀ᵐ w ∂μ, (M w).restrict {a | (a.1 : WithTop NNReal) < f w} = M w) :
      ∀ᵐ w ∂μ, ∀ A, MeasurableSet A → M w A = ⨆ n, cut f M n w A := by
    filter_upwards [hpos,hSupport] with w hp hs
    intro A hA
    have he : ⋃ n, A ∩ I (r n (f w)) = A ∩ {a : E' | (a.1 : WithTop NNReal) < f w} := by
      ext a
      constructor
      · intro ha
        obtain ⟨n,ha,hn⟩ := Set.mem_iUnion.mp ha
        exact ⟨ha,(WithTop.coe_le_coe.mpr hn).trans_lt (hBelow n _ hp)⟩
      · rintro ⟨ha,hn⟩
        obtain ⟨n,hn⟩ := hExh a.1 _ hn
        exact Set.mem_iUnion.mpr ⟨n,ha,hn⟩
    have hm : Monotone (fun n => A ∩ I (r n (f w))) :=
      fun i j hij a ha => ⟨ha.1,(show a.1 ≤ r i (f w) from ha.2).trans (hMon _ hij)⟩
    change M w A = ⨆ n, ((M w).restrict (I (r n (f w)))) A
    simp_rw [Measure.restrict_apply hA]
    rw [← hm.measure_iUnion,he,← Measure.restrict_apply hA,hs]
  exact hSupCut P L N hPos hSupport
