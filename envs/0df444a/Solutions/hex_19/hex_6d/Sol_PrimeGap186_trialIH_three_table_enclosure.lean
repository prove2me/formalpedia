-- Prove2me | solution 1 for PrimeGap186.trialIH_three_table_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:09:10.554188+00:00
-- url     : https://prove2.me/submissions/b19c0553-df8f-4291-84a0-185df7503842

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace PrimeGap186
namespace CapGrid

private theorem finiteProductLaw (μ : ℤ → Measure (FiniteMeasure ℝ)) :
    IsFiniteMeasure (Measure.infinitePi μ) := by
  by_cases h : ∀ i, IsProbabilityMeasure (μ i)
  · let : ∀ i, IsProbabilityMeasure (μ i) := h
    infer_instance
  · rw [Measure.infinitePi, dif_neg h]
    infer_instance

theorem finiteLaw : IsFiniteMeasure trialPhysicalMeasure := by
  let := finiteProductLaw (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity (trialLargestCap : ℝ) k))
  unfold trialPhysicalMeasure fragmentLaw
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

attribute [local instance] finiteLaw

abbrev Atom := FiniteMeasure ℝ


def amplitude (j : Fin 40 → ℕ) : ℝ :=
  (∏ i : Fin 40, (trialProfileValue (j i) : ℝ)) *
    ∑ s : Fin 11,
      (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
        ((((∑ i, j i : ℕ) : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
      angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i) : ℝ))

end CapGrid
end PrimeGap186
end
open MeasureTheory
noncomputable section
namespace PrimeGap186.CapGrid
attribute [local instance] finiteLaw

abbrev Idx := Fin 98264
abbrev Point := Fin 40 → Idx
def threshold (r : ℕ) : ℕ := if r ≤ 89196 then 68225 else if r ≤ 95598 then 49152 else 46580
def slab (k : ℕ) (j : Idx) : Set Atom :=
  {x | trialCellIndex x = j.val ∧ (x : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0}
theorem slab_meas (k : ℕ) (j : Idx) : MeasurableSet (slab k j) := by
  have mass : Measurable (fun x : Atom => (x.mass : ℝ)) := by
    have e : (fun x : Atom => (x.mass : ℝ)) =
        fun x : Atom => ((x : Measure ℝ) Set.univ).toReal := by
      funext x
      rw [← FiniteMeasure.ennreal_mass]
      rfl
    rw [e]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toReal
  have hidx : Measurable trialCellIndex := (mass.div_const (trialMesh : ℝ)).nat_floor
  exact (measurableSet_eq_fun hidx measurable_const).inter
    (measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp
      measurable_subtype_coe) measurable_const)

def radius (j : Point) := ∑ i, (j i).val
def region (j : Point) : Set (Fin 40 → Atom) :=
  Set.univ.pi (fun i => slab (threshold (radius j)) (j i))
theorem region_meas (j : Point) : MeasurableSet (region j) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => slab_meas _ _)

def square (j : Point) := amplitude (fun i => (j i).val) ^ 2
@[irreducible] def support : Finset Point := Finset.univ.filter (fun j => radius j ≤ 98263)

theorem memSupport (j : Point) : j ∈ support ↔ radius j ≤ 98263 := by
  unfold support
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
theorem supported (x : Fin 40 → Atom) :
    trialStepFunction x ^ 2 =
    ∑ j ∈ support, (region j).indicator (fun _ => square j) x := by
  classical
  let r := ∑ i, trialCellIndex (x i)
  let ok := fun k : ℕ => ∀ i, (x i : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0
  have detail (j : Point) (h : x ∈ region j) :
      (∀ i, trialCellIndex (x i) = (j i).val) ∧ ok (threshold (radius j)) := by
    exact ⟨fun i => (h i (Set.mem_univ _)).1, fun i => (h i (Set.mem_univ _)).2⟩
  have he : trialStepFunction x = trialOuterMask x * amplitude (trialCellIndex ∘ x) := by
    rw [trialStepFunction_eq_cellExpression, mul_assoc]
    rfl
  rw [he]
  change ((if r ≤ 98263 ∧ ok (threshold r) then (1:ℝ) else 0) * _) ^ 2 = _
  split_ifs with h
  · have hh (i : Fin 40) : trialCellIndex (x i) < 98264 :=
      Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun i => trialCellIndex (x i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.1)
    let j : Point := fun i => ⟨trialCellIndex (x i), hh i⟩
    have hj : j ∈ support := (memSupport j).mpr h.1
    have hr : x ∈ region j := fun i _ => ⟨rfl, h.2 i⟩
    rw [Finset.sum_eq_single_of_mem j hj, Set.indicator_of_mem hr, one_mul]
    · rfl
    · intro k _ hne
      apply Set.indicator_of_notMem
      intro hk
      exact hne (funext fun i => Fin.ext ((detail k hk).1 i).symm)
  · rw [zero_mul, zero_pow (by decide : 2 ≠ 0)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    apply Set.indicator_of_notMem
    intro hx
    have eq : r = radius j := Finset.sum_congr rfl fun i _ => (detail j hx).1 i
    apply h
    rw [eq]
    exact ⟨(memSupport j).mp hj, (detail j hx).2⟩

def cellMass (k : ℕ) (j : Idx) : ℝ := (trialPhysicalMeasure (slab k j)).toReal
def energy (w : ℕ → Idx → ℝ) : ℝ :=
  (∑ j ∈ support, (∏ i, w (threshold (radius j)) (j i)) * square j) / trialPhysicalNormalizer

theorem massExact : trialIH = energy cellMass := by
  unfold trialIH energy
  simp_rw [supported]
  rw [integral_finsetSum]
  · apply congrArg (fun z : ℝ => z / trialPhysicalNormalizer)
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator (region_meas j), setIntegral_const, smul_eq_mul]
    unfold Measure.real region
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  · exact fun j _ => (integrable_const _).indicator (region_meas j)

theorem massMono (v w : ℕ → Idx → ℝ)
    (h : ∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ j, 0 ≤ v k j ∧ v k j ≤ w k j) :
    energy v ≤ energy w := by
  unfold energy
  apply div_le_div_of_nonneg_right _ (by unfold trialPhysicalNormalizer; exact Even.pow_nonneg (by decide : Even 40) _)
  apply Finset.sum_le_sum
  intro j _
  have ht : threshold (radius j) ∈ ({68225,49152,46580} : Finset ℕ) := by
    unfold threshold
    split_ifs <;> decide
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact Finset.prod_le_prod (fun i _ => (h _ ht (j i)).1) (fun i _ => (h _ ht (j i)).2)
end PrimeGap186.CapGrid
end
open PrimeGap186 PrimeGap186.CapGrid
theorem solution :
    let W := fun (k : ℕ) (j : Fin 98264) =>
      (trialPhysicalMeasure {x : FiniteMeasure ℝ | trialCellIndex x = j.val ∧
        (x : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0}).toReal
    let r := fun j : Fin 40 → Fin 98264 => ∑ i, (j i).val
    let K := fun t : ℕ => if t ≤ 89196 then 68225 else if t ≤ 95598 then 49152 else 46580
    let H := fun j : Fin 40 → Fin 98264 =>
      (∏ i : Fin 40, (trialProfileValue (j i).val : ℝ)) *
        ∑ s : Fin 11,
          (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
            (((r j : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
          angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i).val : ℝ))
    let F := fun w : ℕ → Fin 98264 → ℝ =>
      (∑ j : Fin 40 → Fin 98264 with r j ≤ 98263,
        (∏ i, w (K (r j)) (j i)) * (H j)^2) / trialPhysicalNormalizer
    trialIH = F W ∧
    ∀ L U : ℕ → Fin 98264 → ℝ,
      (∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ j,
         0 ≤ L k j ∧ L k j ≤ W k j ∧ W k j ≤ U k j) →
      F L ≤ trialIH ∧ trialIH ≤ F U := by
  let W := cellMass
  have E : trialIH = energy W := massExact
  have bounds : ∀ L U : ℕ → Idx → ℝ,
      (∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ j,
         0 ≤ L k j ∧ L k j ≤ W k j ∧ W k j ≤ U k j) →
      energy L ≤ trialIH ∧ trialIH ≤ energy U := by
    intro L U h
    rw [E]
    exact ⟨massMono L W (fun k hk j => ⟨(h k hk j).1, (h k hk j).2.1⟩),
      massMono W U (fun k hk j => ⟨ENNReal.toReal_nonneg, (h k hk j).2.2⟩)⟩
  unfold energy support at E bounds
  exact ⟨E, bounds⟩
