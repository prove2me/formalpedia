-- Prove2me | Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:56:14.767897+00:00
-- url     : https://prove2.me/theorems/c2f42bb1-e2f9-45af-9b5e-9b5cd83f1f94
-- title:
--   PAn Res To Analytic Res
-- statement:
--   Definitions and structural lemmas for PAn Res To Analytic Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
section Atlas
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end Atlas
section Datum
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMDatum D Ω κ)
@[reducible] def cs : ChartedSpace (Fin D → ℂ) d.R.X := chartedSpaceOfAtlas d.R.A
attribute [local instance] cs
theorem nonempty_X : Nonempty d.R.X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : d.dV Set.univ = 1 := d.vol.1.measure_univ
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
  exact zero_ne_one h1
theorem exists_seq_cover : ∃ q : ℕ → d.R.X, ∀ y, ∃ n, y ∈ d.R.U (q n) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover d.R.U d.R.isOpen_U
    (fun y _ => Set.mem_iUnion.2 ⟨y, d.R.mem_U y⟩)
  have hne : (t : Set d.R.X).Nonempty := by
    obtain ⟨y⟩ := nonempty_X d
    obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact ⟨x, hx⟩
  obtain ⟨q, hq⟩ := t.countable_toSet.exists_eq_range hne
  refine ⟨q, fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  have hx' : x ∈ Set.range q := hq ▸ hx
  obtain ⟨n, rfl⟩ := hx'
  exact ⟨n, hy⟩
def seq : ℕ → d.R.X := (exists_seq_cover d).choose
theorem seq_cover (y : d.R.X) : ∃ n, y ∈ d.R.U (seq d n) := (exists_seq_cover d).choose_spec y
open Classical in

def idx (y : d.R.X) : ℕ := Nat.find (seq_cover d y)
def liftF (y : d.R.X) : Ix κ → ℂ := d.R.lift (seq d (idx d y)) y
end Datum
section Res
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMDatum D Ω κ)
attribute [local instance] cs
end Res
section Integrals
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMDatum D Ω κ)
end Integrals
end AnResToAnalyticRes
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


