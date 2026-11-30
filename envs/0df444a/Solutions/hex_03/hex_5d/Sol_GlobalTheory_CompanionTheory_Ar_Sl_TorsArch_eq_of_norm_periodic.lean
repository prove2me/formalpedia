-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.eq_of_norm_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:13:28.411193+00:00
-- url     : https://prove2.me/submissions/32883980-77a6-4e2f-9a8a-9ca14621e33c

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ))
    (hf : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) {W : (Fin g → ℂ) → ℂ} (hW : Differentiable ℂ W)
    (hp : ∀ l ∈ Λ, ∀ z, ‖W (z + l)‖ = ‖W z‖) (z w : Fin g → ℂ) : W z = W w := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ (Λ : Set (Fin g → ℂ))
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : b → Fin g → ℂ)) := by
    rw [Subtype.range_coe, hspan, hf]
  let B : Module.Basis b ℝ (Fin g → ℂ) := Module.Basis.mk hli hsp
  haveI : Finite b := Module.Finite.finite_basis B
  haveI : Fintype b := Fintype.ofFinite b
  have hmem : ∀ x ∈ Submodule.span ℤ (Set.range B), x ∈ Λ := by
    intro x hx
    refine (Submodule.span_le (p := Λ)).2 ?_ hx
    rintro _ ⟨i, rfl⟩
    rw [Module.Basis.mk_apply]
    exact hb i.2
  obtain ⟨C, hC⟩ := (ZSpan.fundamentalDomain_isBounded B).isCompact_closure.exists_bound_of_continuousOn
    (f := W) hW.continuous.continuousOn
  refine hW.apply_eq_apply_of_bounded ?_ z w
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : x = ZSpan.fract B x + (ZSpan.floor B x : Fin g → ℂ) := by
    rw [ZSpan.fract_apply]; abel
  rw [hx, hp _ (hmem _ (ZSpan.floor B x).2)]
  exact hC _ (subset_closure (ZSpan.fract_mem_fundamentalDomain B x))
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
