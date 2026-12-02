-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cubicPowDerivative_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:02.982631+00:00
-- url     : https://prove2.me/submissions/843ce0eb-bcdd-44b6-ad57-b16df39d06c6

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A : Type*} [NormedRing A] (a b : A) (n : ℕ) :
    cubicPowDerivative a (a * b - b * a) n = a ^ n * b - b * a ^ n := by
  let f : ℕ → A := fun j ↦ a ^ (n - j) * b * a ^ j
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      a ^ (n - 1 - j) * (a * b - b * a) * a ^ j = f j - f (j + 1) := by
    have hjn := Finset.mem_range.mp hj
    have hleft : n - j = (n - 1 - j) + 1 := by omega
    have hright : n - (j + 1) = n - 1 - j := by omega
    dsimp only [f]
    rw [hleft, hright, pow_succ a (n - 1 - j), pow_succ' a j]
    noncomm_ring
  rw [cubicPowDerivative, Finset.sum_congr rfl hterm, Finset.sum_range_sub']
  simp [f]
end UnitaryProducts.PaperProof
