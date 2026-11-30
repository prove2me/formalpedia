-- Prove2me | solution 1 for Kyprianou.Ch06.geometricIIDMarkProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:12:58.452763+00:00
-- url     : https://prove2.me/submissions/a158b584-7aed-478d-ad94-008fb194de00

import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Independent geometric count and infinite iid mark sequence on a product space. -/
theorem solution {E : Type} [MeasurableSpace E]
    (mu : Measure E) [IsProbabilityMeasure mu] (r : ENNReal)
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ Q : Measure (Nat × (Nat → E)), IsProbabilityMeasure Q ∧
      (∀ k : Nat, Q {z | z.1 = k} = r * (1-r)^k) ∧
      (∀ (i : Nat) (A : Set E), MeasurableSet A →
        Q {z | z.2 i ∈ A} = mu A) ∧
      (∀ (k : Nat) (A : Fin k → Set E), (∀ i, MeasurableSet (A i)) →
        Q {z | ∀ i : Fin k, z.2 i ∈ A i} =
          ∏ i : Fin k, Q {z | z.2 i ∈ A i}) ∧
      (∀ (k m : Nat) (A : Fin m → Set E), (∀ i, MeasurableSet (A i)) →
        Q {z | z.1 = k ∧ (∀ i : Fin m, z.2 i ∈ A i)} =
          Q {z | z.1 = k} * Q {z | ∀ i : Fin m, z.2 i ∈ A i}) := by
  classical
  have hrTop : r ≠ ⊤ := ne_top_of_lt (hr1.trans ENNReal.one_lt_top)
  have hrR : 0 < r.toReal := ENNReal.toReal_pos (ne_of_gt hr) hrTop
  have hrR1 : r.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hrTop ENNReal.one_ne_top).2 hr1
  let t : unitInterval := ⟨r.toReal, hrR.le, hrR1.le⟩
  have ht : t ≠ 0 := by
    intro h
    have he := congrArg Subtype.val h
    exact (ne_of_gt hrR) he
  let g := geometricMeasure t
  let m := Measure.infinitePi (fun _ : Nat => mu)
  let Q := g.prod m
  have hg (k : Nat) : g {k} = r*(1-r)^k := by
    rw [geometricMeasure_singleton ht]
    change ENNReal.ofReal ((1-r.toReal)^k*r.toReal) = _
    rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hrR1.le) _),
      ENNReal.ofReal_pow (sub_nonneg.mpr hrR1.le), ENNReal.ofReal_toReal hrTop,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hrTop, mul_comm]
  have hcount (k : Nat) : Q {z | z.1 = k} = r*(1-r)^k := by
    rw [show {z : Nat × (Nat → E) | z.1 = k} = {k} ×ˢ univ by ext z; simp]
    rw [Measure.prod_prod, measure_univ, mul_one, hg]
  have hmark (i : Nat) (A : Set E) (hA : MeasurableSet A) :
      Q {z | z.2 i ∈ A} = mu A := by
    rw [show {z : Nat × (Nat → E) | z.2 i ∈ A} = (univ : Set Nat) ×ˢ ((fun f : Nat → E => f i) ⁻¹' A) by ext z; simp]
    rw [Measure.prod_prod, measure_univ, one_mul,
      ← Measure.map_apply (measurable_pi_apply i) hA, Measure.infinitePi_map_eval]
  have hpref (k : Nat) (A : Fin k → Set E) (hA : ∀ i, MeasurableSet (A i)) :
      m {f | ∀ i : Fin k, f i ∈ A i} = ∏ i : Fin k, mu (A i) := by
    let B (n : Nat) : Set E := if h : n<k then A ⟨n,h⟩ else univ
    have hset : {f : Nat → E | ∀ i : Fin k, f i ∈ A i} =
        Set.pi (↑(Finset.range k) : Set Nat) B := by
      ext f
      constructor
      · intro hf n hn
        have hn' : n<k := Finset.mem_range.mp hn
        simpa [B,hn'] using hf ⟨n,hn'⟩
      · intro hf i
        simpa [B,i.isLt] using hf i (Finset.mem_range.mpr i.isLt)
    rw [hset, Measure.infinitePi_pi _ (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      simpa [B,hi'] using hA ⟨i,hi'⟩)]
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    simp [B,i.isLt]
  refine ⟨Q,inferInstance,hcount,hmark,?_,?_⟩
  · intro k A hA
    rw [show {z : Nat × (Nat → E) | ∀ i : Fin k, z.2 i ∈ A i} = (univ : Set Nat) ×ˢ {f : Nat → E | ∀ i : Fin k, f i ∈ A i} by ext z; simp]
    rw [Measure.prod_prod,measure_univ,one_mul,hpref k A hA]
    simp_rw [hmark _ _ (hA _)]
  · intro k n A hA
    rw [show {z : Nat × (Nat → E) | z.1 = k ∧ ∀ i : Fin n, z.2 i ∈ A i} = {k} ×ˢ {f : Nat → E | ∀ i : Fin n, f i ∈ A i} by ext z; simp,
      show {z : Nat × (Nat → E) | z.1 = k} = {k} ×ˢ univ by ext z; simp,
      show {z : Nat × (Nat → E) | ∀ i : Fin n, z.2 i ∈ A i} = (univ : Set Nat) ×ˢ {f : Nat → E | ∀ i : Fin n, f i ∈ A i} by ext z; simp]
    dsimp [Q]; simp [Measure.prod_prod]
