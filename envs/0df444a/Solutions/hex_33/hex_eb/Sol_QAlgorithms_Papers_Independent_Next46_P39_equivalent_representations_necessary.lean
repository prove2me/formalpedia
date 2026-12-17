-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P39.equivalent_representations_necessary
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T11:38:18.82315+00:00
-- url     : https://prove2.me/submissions/35718b06-b206-4778-8ec2-f233c5988980
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ab.hex_5b.Thm_QAlgorithms_Papers_Independent_Next46_P39_orbit_span_dimension
import Theorems.hex_2e.hex_2b.Thm_QAlgorithms_Papers_Independent_Next46_P39_likelihood_dimension
import Definitions.hex_fc.hex_a1.Def_QAlgorithms_Papers_Independent_Next46_P39
noncomputable section

open QAlgorithms.Papers.Independent.Next46.P39

open MeasureTheory

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator Manifold ContDiff

open QAlgorithms.Measurements (DensityPOVM)

open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

attribute [local instance] Classical.propDecidable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixMeasurable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixBorel

variable {G I S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Nonempty S]

variable (R : FiniteModel G I S)

variable {R}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G]


theorem solution (_finite : FiniteDimensional ℝ E) (_lie : LieGroup 𝓘(ℝ, E) ∞ G)
    (R : FiniteModel G I S) (D : SchmidtInput R) (Xi : Matrix I I ℂ)
    (hXi : IsSeed R Xi)
    (hopt : likelihood Xi (QAlgorithms.pureDensity D.vector) = ceilingLikelihood R) :
    ∀ s, D.c s ≠ 0 ∧ D.r s = min (R.d s) (R.m s) ∧
      ∀ t, D.lam s t = (min (R.d s) (R.m s) : ℝ)⁻¹ := by
  obtain ⟨_,hd⟩ := orbit_span_dimension _finite _lie R D
  obtain ⟨hupper,heq⟩ := likelihood_dimension _finite _lie R D
  have hbound : orbitDimension (R := R) D.vector ≤ ceilingLikelihood R := by
    rw [hd,ceilingLikelihood]
    exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (D.rank_bound s)
  have hrev : ceilingLikelihood R ≤ orbitDimension (R := R) D.vector := by
    have h := hupper Xi hXi
    rw [hopt] at h
    exact_mod_cast h
  have eq := le_antisymm hbound hrev
  have hbal := heq.mp ⟨Xi,hXi,by rw [eq]; exact hopt⟩
  intro s
  have hr : D.r s = min (R.d s) (R.m s) := by
    by_contra h
    have lt : orbitDimension (R := R) D.vector < ceilingLikelihood R := by
      rw [hd,ceilingLikelihood]
      exact Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (D.rank_bound i))
        ⟨s,Finset.mem_univ s,Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (D.rank_bound s) h) (R.d_pos s)⟩
    exact lt.ne eq
  refine ⟨fun h => ?_,hr,fun t => ?_⟩
  · have hz := (D.absent s).mpr h
    rw [hr] at hz
    exact (lt_min (R.d_pos s) (R.m_pos s)).ne' hz
  · exact (hbal.2 s t).trans (by rw [hr,Nat.cast_min])
