-- Prove2me | solution 1 for RMT.matrixOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_bilinear_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:09.125243+00:00
-- url     : https://prove2.me/submissions/19ad4c17-89fa-446d-8251-fa17819506ac

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_60.hex_b2.Thm_RMT_matrixOperatorNorm_le_two_mul_of_quarter_centered_bilinear_net
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN : N.pairs.Nonempty) :
    matrixOperatorNorm A ≤
      2 * (N.signedPairs.sup'
        (hN.product ⟨true, Finset.mem_univ true⟩)
        (signedBilinearValue A)) := by
  let s : Finset (MatrixBilinearPair m n) := N.pairs
  let signed : Finset (MatrixBilinearPair m n × Bool) := N.signedPairs
  let signedValue : MatrixBilinearPair m n × Bool → ℝ := signedBilinearValue A
  have hsigned : signed.Nonempty := by
    exact hN.product ⟨true, Finset.mem_univ true⟩
  let absMax : ℝ := s.sup' hN fun p => |inner ℝ (A.toEuclideanLin p.1) p.2|
  have habsMax_nonneg : 0 ≤ absMax := by
    obtain ⟨p, hp⟩ := hN
    have hp_le : |inner ℝ (A.toEuclideanLin p.1) p.2| ≤ absMax :=
      Finset.le_sup' (s := s) (f := fun p => |inner ℝ (A.toEuclideanLin p.1) p.2|) hp
    exact (abs_nonneg _).trans hp_le
  have hnorm_abs : matrixOperatorNorm A ≤ 2 * absMax := by
    refine matrixOperatorNorm_le_two_mul_of_quarter_centered_bilinear_net
      (A := A) (N := N) habsMax_nonneg ?_
    intro x hx y hy
    have hp : ((x, y) : MatrixBilinearPair m n) ∈ s := by
      change (x, y) ∈ N.domainNet ×ˢ N.codomainNet
      exact Finset.mem_product.mpr ⟨hx, hy⟩
    exact Finset.le_sup' (s := s) (f := fun p => |inner ℝ (A.toEuclideanLin p.1) p.2|) hp
  have habs_le_signed : absMax ≤ signed.sup' hsigned signedValue := by
    refine Finset.sup'_le (s := s) (H := hN)
      (f := fun p => |inner ℝ (A.toEuclideanLin p.1) p.2|)
      (a := signed.sup' hsigned signedValue) ?_
    intro p hp
    let z : ℝ := inner ℝ (A.toEuclideanLin p.1) p.2
    by_cases hz : 0 ≤ z
    · have hp_signed : (p, true) ∈ signed := by
        change (p, true) ∈ s ×ˢ (Finset.univ : Finset Bool)
        exact Finset.mem_product.mpr ⟨hp, Finset.mem_univ true⟩
      calc
        |inner ℝ (A.toEuclideanLin p.1) p.2| = inner ℝ (A.toEuclideanLin p.1) p.2 :=
          abs_of_nonneg hz
        _ = signedValue (p, true) := by
          simp [signedValue, signedBilinearValue]
        _ ≤ signed.sup' hsigned signedValue := Finset.le_sup' signedValue hp_signed
    · have hzneg : z < 0 := lt_of_not_ge hz
      have hp_signed : (p, false) ∈ signed := by
        change (p, false) ∈ s ×ˢ (Finset.univ : Finset Bool)
        exact Finset.mem_product.mpr ⟨hp, Finset.mem_univ false⟩
      calc
        |inner ℝ (A.toEuclideanLin p.1) p.2| = -inner ℝ (A.toEuclideanLin p.1) p.2 :=
          abs_of_neg hzneg
        _ = signedValue (p, false) := by
          simp [signedValue, signedBilinearValue]
        _ ≤ signed.sup' hsigned signedValue := Finset.le_sup' signedValue hp_signed
  calc
    matrixOperatorNorm A ≤ 2 * absMax := hnorm_abs
    _ ≤ 2 * signed.sup' hsigned signedValue :=
      mul_le_mul_of_nonneg_left habs_le_signed (by norm_num : (0 : ℝ) ≤ 2)
end RMT
