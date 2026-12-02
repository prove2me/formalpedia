-- Prove2me | solution 1 for UnitaryProducts.Paper.piecewise_regulated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:19:21.980133+00:00
-- url     : https://prove2.me/submissions/84947029-7554-4fc8-9663-c63d89d0a9e9

module
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Mathlib
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_96.hex_6a.Def_UnitaryProducts_Spectral_ProjectorDistance
public import Definitions.hex_c3.hex_49.Def_UnitaryProducts_Evolution_EnergyRescale
public import Definitions.hex_6f.hex_69.Def_UnitaryProducts_Evolution_UnitaryGenerators
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
noncomputable section
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄) (a : ℕ → ℝ) (G : ℕ → 𝕄) (n : ℕ)
    (hc : ∀ j < n, ∀ x ∈ Ioo (a j) (a (j + 1)), H x = G j) :
    IsRegulated H (a 0) (a n) := by
  -- A predicate true at `0` and false at `m` fails for the first time at some `j + 1 ≤ m`.
  have piece : ∀ (P : ℕ → Prop) (m : ℕ), P 0 → ¬ P m → ∃ j < m, P j ∧ ¬ P (j+1) := by
    intro P m h0 hm
    induction m with
    | zero => exact absurd h0 hm
    | succ m ih =>
      by_cases h : P m
      · exact ⟨m, m.lt_succ_self, h, hm⟩
      · obtain ⟨j, hj, hp⟩ := ih h
        exact ⟨j, hj.trans m.lt_succ_self, hp⟩
  constructor
  · intro t ht
    obtain ⟨j, hj, hlo, hhi⟩ := piece (fun j ↦ a j ≤ t) n ht.1 (not_le.mpr ht.2)
    refine ⟨G j, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (not_le.mp hhi)).filter_mono nhdsWithin_le_nhds] with x hx hxb
    exact (hc j hj x ⟨hlo.trans_lt hx,hxb⟩).symm
  · intro t ht
    obtain ⟨j, hj, hlo, hhi⟩ := piece (fun j ↦ a j < t) n ht.1 (not_lt.mpr ht.2)
    refine ⟨G j, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hlo).filter_mono nhdsWithin_le_nhds] with x hx hxa
    exact (hc j hj x ⟨hxa,hx.trans_le (not_lt.mp hhi)⟩).symm
end UnitaryProducts.Paper
