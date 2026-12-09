-- Prove2me | solution 1 for Noba2021.Bridges.finiteSimplePoissonMarkedCounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:39:14.748614+00:00
-- url     : https://prove2.me/submissions/094ac0a4-0f04-4518-a3d3-cbe969b585c0

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_13.hex_cd.Thm_Noba2021_Bridges_locallyFiniteAtomicCounts
import Theorems.hex_75.hex_96.Thm_Noba2021_Bridges_finiteAtomicRectangularIncrements
import Theorems.hex_ac.hex_87.Thm_Noba2021_Bridges_finitePoissonStripNatLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (N : Ω → Measure (ℝ≥0 × ℝ))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) N)
    (hA : ∀ᵐ ω ∂P, ∃ A : Set (ℝ≥0 × ℝ), (∀ t : ℝ≥0, Set.Finite {p : ℝ≥0 × ℝ | p ∈ A ∧ p.1 ≤ t}) ∧
       N ω = Measure.sum (fun a : A => Measure.dirac a.val)) :
    Kyprianou.Ch06.IsMarkedPoissonPointProcess P ν
      (fun ω t B => ⌊(N ω (Ioc 0 t ×ˢ B)).toReal⌋₊) := by
  let C (ω : Ω) (s t : ℝ≥0) (B : Set ℝ) := ⌊(N ω (Ioc s t ×ˢ B)).toReal⌋₊
  have hC : ∀ᵐ ω ∂P,
      (∀ B : Set ℝ, C ω 0 0 B=0) ∧
      (∀ (t : ℝ≥0) (A B : Set ℝ), Disjoint A B → C ω 0 t (A∪B)=C ω 0 t A+C ω 0 t B) ∧
      (∀ B : Set ℝ, Monotone (fun t => C ω 0 t B)) ∧
      (∀ (s t : ℝ≥0) (B : Set ℝ), s≤t → C ω 0 t B-C ω 0 s B=C ω s t B) := by
    filter_upwards [hA] with ω ho
    obtain ⟨A,hLocal,hAtom⟩ := ho
    have H := Noba2021.Bridges.locallyFiniteAtomicCounts A hLocal
    dsimp only at H
    exact Noba2021.Bridges.finiteAtomicRectangularIncrements (N ω)
      (hAtom ▸ H.1) (hAtom ▸ H.2)
  refine ⟨?_,hC.mono (fun _ ho => ⟨ho.1,ho.2.1,ho.2.2.1⟩),?_⟩
  · intro t B hB
    exact (Noba2021.Bridges.finitePoissonStripNatLaw P ν N hN 0 t B hB).1
  · intro k s t B count hData hDisj
    let R (i : Fin k) := Ioc (s i) (t i) ×ˢ B i
    have hR (i : Fin k) : MeasurableSet (R i) := measurableSet_Ioc.prod (hData i).2.1
    have hD : Pairwise (fun i j => Disjoint (R i) (R j)) := by
      intro i j hij
      apply disjoint_left.mpr
      intro a hi hj
      rcases hDisj i j hij with h|h|h
      · exact hj.1.1.not_ge (hi.1.2.trans h)
      · exact hi.1.1.not_ge (hj.1.2.trans h)
      · exact Set.disjoint_left.mp h hi.2 hj.2
    have hI : iIndepFun (fun (i : Fin k) ω => C ω (s i) (t i) (B i)) P :=
      (hN.1.2.2.2.2 R hR hD).comp (fun (_ : Fin k) (a : ℝ≥0∞) => ⌊a.toReal⌋₊)
        (fun _ => ENNReal.measurable_toReal.nat_floor)
    have hMeas (i : Fin k) := Noba2021.Bridges.finitePoissonStripNatLaw P ν N hN (s i) (t i) (B i) (hData i).2.1
    have H := hI.measure_inter_preimage_eq_mul Finset.univ
      (sets:=fun i => {count i}) (fun i _ => measurableSet_singleton _)
    have hEq : {ω | ∀ i, C ω 0 (t i) (B i)-C ω 0 (s i) (B i)=count i}
      =ᵐ[P] {ω | ∀ i, C ω (s i) (t i) (B i)=count i} := by
      filter_upwards [hC] with ω ho
      apply propext
      change (∀ i, C ω 0 (t i) (B i)-C ω 0 (s i) (B i)=count i) ↔
        (∀ i, C ω (s i) (t i) (B i)=count i)
      simp_rw [fun i => ho.2.2.2 (s i) (t i) (B i) (hData i).1]
    change P {ω | ∀ i, C ω 0 (t i) (B i)-C ω 0 (s i) (B i)=count i}=_
    rw [measure_congr hEq]
    have hSet : {ω | ∀ i, C ω (s i) (t i) (B i)=count i} =
      ⋂ i ∈ (Finset.univ : Finset (Fin k)), (fun ω => C ω (s i) (t i) (B i)) ⁻¹' {count i} := by ext ω; simp
    rw [hSet]
    change P (⋂ i ∈ (Finset.univ : Finset (Fin k)), (fun ω => C ω (s i) (t i) (B i)) ⁻¹' {count i}) = _
    rw [show P (⋂ i ∈ (Finset.univ : Finset (Fin k)), (fun ω => C ω (s i) (t i) (B i)) ⁻¹' {count i}) =
      ∏ i : Fin k, P ((fun ω => C ω (s i) (t i) (B i)) ⁻¹' {count i}) from H]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Measure.map_apply (hMeas i).1 (measurableSet_singleton _),(hMeas i).2]
