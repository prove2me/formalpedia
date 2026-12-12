-- Prove2me | Definitions.hex_16.hex_65.Def_HeilGiraudinTripleCount
-- name    : HeilGiraudinTripleCount
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:33:21.032784+00:00
-- url     : https://prove2.me/theorems/166586f0-4596-57fb-b582-f9d283ec61fb
-- title:
--   Heilbronn Giraudin module GiraudinTripleCount
-- statement:
--   Module `GiraudinTripleCount` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinTripleCount.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_2b.hex_8d.Def_HeilGiraudinFiveOne
import Definitions.hex_7c.hex_94.Def_HeilGiraudinPairCount

/-! Applying the fixed-fibre bound to the conditional law of the actual box lifts. -/
namespace Heilbronn.Giraudin

noncomputable section

open Matrix OAI.Problem355 OrbitSampling IntegerSampling LiftingProbability
open scoped BigOperators Matrix

set_option exponentiation.threshold 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

abbrev SampleBox (N : ℕ) := Box N 3 (samplingShift N)

/-- Determinant threshold, rounded down. -/
def sampleCutoff (r B₂ : ℕ) : ℤ := ((r : ℤ) * B₂)^1259 / 2

theorem sampleCutoff_iff {r B₂ : ℕ} {d : ℤ} :
    |d| ≤ sampleCutoff r B₂ ↔ 2 * |d| ≤ ((r : ℤ) * B₂)^1259 := by
  unfold sampleCutoff
  rw [Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 2), mul_comm]

def distinctProjection (N : ℕ) (x : Fin 3 → SampleBox N) : Prop :=
  ∀ i j : Fin 3, i ≠ j → project (x i) ≠ project (x j)

def distinctTriples (N : ℕ) : Finset (Fin 3 → SampleBox N) := by
  classical
  exact Finset.univ.filter (distinctProjection N)

lemma mem_distinctTriples {N : ℕ} {x : Fin 3 → SampleBox N} :
    x ∈ distinctTriples N ↔ distinctProjection N x := by
  classical
  simp [distinctTriples]

lemma integralMatrix_injective (N : ℕ) :
    Function.Injective (@integralMatrix N (samplingShift N)) := by
  intro x y h
  funext j i
  exact Subtype.ext (congrFun (congrFun h i) j)

lemma box_bounds {N : ℕ} (x : SampleBox N) :
    0 ≤ (x 0).val ∧ (x 0).val < N ∧ 0 ≤ (x 1).val ∧ (x 1).val < N ∧
    (N : ℤ) ≤ (x 2).val ∧ (x 2).val < 2 * (N : ℤ) :=
  OAI.Problem355.IntegerSamplingPairs.boxColumn_inBox x

lemma matrix_abs_bound {N : ℕ} (x : Fin 3 → SampleBox N) (i j : Fin 3) :
    |integralMatrix x i j| ≤ ((2 * N : ℕ) : ℤ) := by
  have hb := box_bounds (x j)
  change |(x j i).val| ≤ _
  fin_cases i <;> simp [abs_le] <;> omega

/-- The weighted fibre inequality in the probability space of triples of lifted columns. -/
theorem boxed_slab_fibre {r B₂ q L M : ℕ} [Fact r.Prime] [Fact B₂.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r B₂)] (hrB : r < B₂) (hL : 0 < L)
    (hparam : giraudinMainModulus r B₂ ^ 6 < q)
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 1260 → Fin M)
    (a : PrimePowerData r 1260 (Matrix.transpose (matrixColumnResidues (r ^ 1260)
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u))))
    (b : PrimePowerData B₂ 1259 (Matrix.transpose (matrixColumnResidues (B₂ ^ 1259)
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u))))
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r B₂))
    (t : ℤ) (ht : |t| < (q : ℤ)) :
    let h := giraudinMainModulus r B₂
    let N := L * (h * q)
    let O := orbitFinset (MainGroup h) (giraudinSampleResidues B₂ x u)
    (∑ z ∈ ((distinctTriples N).filter (fun z => (fun i => residue h (z i)) ∈ O)).filter
      (fun z => (integralMatrix z).det = t),
      auxiliaryWeight q aux.size aux.weight aux.sets (fun i => residue q (z i))) ≤
      slabCountConstant * (Real.log (2 * (N : ℝ)))^2 * (N : ℝ)^6 /
        (((r ^ a.b * B₂ ^ b.b : ℕ) : ℝ)^2 * ((r ^ a.e * B₂ ^ b.e : ℕ) : ℝ)^2) := by
  classical
  dsimp only
  let h := giraudinMainModulus r B₂
  let N := L * (h * q)
  let O := orbitFinset (MainGroup h) (giraudinSampleResidues B₂ x u)
  let T := ((distinctTriples N).filter (fun z => (fun i => residue h (z i)) ∈ O)).filter
    (fun z => (integralMatrix z).det = t)
  let e : (Fin 3 → SampleBox N) ↪ Matrix (Fin 3) (Fin 3) ℤ :=
    ⟨integralMatrix, integralMatrix_injective N⟩
  have hN : 0 < N := Nat.mul_pos hL (Nat.mul_pos (NeZero.pos h) (Fact.out : q.Prime).pos)
  let A₀ := giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u
  have hcount := slab_fixed_det_count (r := r) (B₂ := B₂) (N := N) Fact.out Fact.out hrB.ne hN
    hparam A₀ a b aux (T.map e) t ht
    (fun A hA => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hA
      exact (Finset.mem_filter.mp hz).2)
    (fun A hA i => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hA
      exact giraudin_lift_rows_mem ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2) i)
    (fun A hA i => by
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hA
      have hb := (box_bounds (z i)).2.2.2.2.1
      change (z i 2).val ≠ 0
      omega)
    (fun A hA i j hij => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hA
      exact (mem_distinctTriples.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1) i j hij)
    (fun A hA i j => by
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hA
      exact matrix_abs_bound z i j)
  rw [Finset.sum_map] at hcount
  change (∑ z ∈ T, slabMatrixWeight aux (e z)) ≤
    slabCountConstant * (Real.log (2 * (N : ℝ)))^2 * (N : ℝ)^6 /
      (((r ^ a.b * B₂ ^ b.b : ℕ) : ℝ)^2 * ((r ^ a.e * B₂ ^ b.e : ℕ) : ℝ)^2)
  have hprod : (((r ^ a.b * B₂ ^ b.b) * (r ^ a.e * B₂ ^ b.e) : ℕ) : ℝ)^2 =
      ((r ^ a.b * B₂ ^ b.b : ℕ) : ℝ)^2 * ((r ^ a.e * B₂ ^ b.e : ℕ) : ℝ)^2 := by
    rw [Nat.cast_mul, mul_pow]
  rwa [hprod] at hcount

/-- The Corollary 3.4 majorant on the sampled integer matrix, without the event indicator. -/
def sampleDivisorWeight {r B₂ M : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 1260 → Fin M) : ℝ := by
  classical
  let A := giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u
  exact (∑ i ∈ Finset.range 1261, if i ≤ integerMatrixMinorDepth r 1260 A then (r : ℝ)^i else 0) *
    ∑ j ∈ Finset.range 1260, if j ≤ integerMatrixMinorDepth B₂ 1260 A then (B₂ : ℝ)^j else 0

/-- Conditional bad-triple mass, with exactly the short-residue indicator. -/
theorem conditional_sample_triple {r B₂ q L M : ℕ} [Fact r.Prime] [Fact B₂.Prime]
    [Fact q.Prime] [NeZero (giraudinMainModulus r B₂)] (hrB : r < B₂)
    (hL : 0 < L) (hM : 0 < M) (hparam : giraudinMainModulus r B₂ ^ 6 < q)
    (hwidth : 2 * sampleCutoff r B₂ < (giraudinMainModulus r B₂ : ℤ))
    (hτq : sampleCutoff r B₂ < (q : ℤ))
    (x : Fin 3 → GaloisField r 3) (hx : x 0 ≠ 0) (u : Fin 3 → Fin 1260 → Fin M)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r B₂)) :
    let h := giraudinMainModulus r B₂
    let O := orbitFinset (MainGroup h) (giraudinSampleResidues B₂ x u)
    let N := L * (h * q)
    (∑ z ∈ (distinctTriples N).filter (fun z => |(integralMatrix z).det| ≤ sampleCutoff r B₂),
      liftedMass (fun z i => residue h (z i)) (fun z i => residue q (z i)) O aux.weight
        aux.sets aux.size (L^9) z) ≤
        (slabCountConstant / (21 / 64 : ℝ)^2) * (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) /
          (N : ℝ)^3 * (if giraudinShortDetEvent B₂ x u then sampleDivisorWeight (B₂ := B₂) x u else 0) := by
  classical
  dsimp only
  let h := giraudinMainModulus r B₂
  let N := L * (h * q)
  let O := orbitFinset (MainGroup h) (giraudinSampleResidues B₂ x u)
  let A := giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u
  let c₀ : ℝ := (21 / 64)^2
  have hh : 0 < h := NeZero.pos h
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hN : 0 < N := Nat.mul_pos hL (Nat.mul_pos hh hq)
  by_cases hJ : giraudinShortDetEvent B₂ x u
  · obtain ⟨⟨a⟩, ⟨b⟩⟩ := giraudin_prime_power_sample_data hrB hM x hx u
    let D : ℝ := ((r ^ a.b * B₂ ^ b.b : ℕ) : ℝ)
    let E : ℝ := ((r ^ a.e * B₂ ^ b.e : ℕ) : ℝ)
    have hr : 0 < r := (Fact.out : r.Prime).pos
    have hB : 0 < B₂ := (Fact.out : B₂.Prime).pos
    have hD : 0 < D := by dsimp [D]; positivity
    have hE : 0 < E := by dsimp [E]; positivity
    have horb := giraudin_sample_orbit_lower_bound hrB x u a b
    have hm := Sampling.lifted_small_event_le
      (fun z : Fin 3 → SampleBox N => fun i => residue h (z i))
      (fun z i => residue q (z i)) (fun z => (integralMatrix z).det) O
      (orbitFinset_nonempty _) aux.weight aux.sets aux.size h q L aux.size_pos hh hq hL
      aux.weight_nonneg (distinctTriples N) hwidth (Matrix.transpose (giraudinSampleResidues B₂ x u)).det
      (fun _ _ hz => det_residue_of_lift hz) hD hE (show 0 < c₀ by norm_num [c₀])
      slabCountConstant_nonneg horb
      (fun t ht => boxed_slab_fibre hrB hL hparam x u a b aux t (ht.trans_lt hτq))
    have hmajor : D ≤ sampleDivisorWeight (B₂ := B₂) x u :=
      giraudin_smith_divisor_le_moment_weight Fact.out Fact.out A a b
    rw [if_pos hJ]
    apply hm.trans
    -- Put the orbit's Smith divisor in the position of the moment weight.
    calc
      _ = (slabCountConstant / c₀) * (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) /
          (N : ℝ)^3 * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmajor
        (div_nonneg (mul_nonneg (mul_nonneg (div_nonneg slabCountConstant_nonneg (sq_nonneg _))
          (sq_nonneg _)) (Nat.cast_nonneg _)) (by positivity))
  · rw [if_neg hJ, mul_zero]
    apply Finset.sum_nonpos
    intro z hz
    have hno : (fun i => residue h (z i)) ∉ O := by
      intro hzO
      exact hJ (giraudin_short_det_of_lift hzO (sampleCutoff_iff.mp (Finset.mem_filter.mp hz).2))
    change liftedMass (fun z i => residue h (z i)) (fun z i => residue q (z i)) O
      aux.weight aux.sets aux.size (L^9) z ≤ 0
    simp [liftedMass, residueMass, mainMass, hno]

#print axioms boxed_slab_fibre
#print axioms conditional_sample_triple

end
end Heilbronn.Giraudin


