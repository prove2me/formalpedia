-- Prove2me | Definitions.hex_10.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_HasTraceDistrOfAdmissible
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_HasTraceDistrOfAdmissible
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T05:42:44.016489+00:00
-- url     : https://prove2.me/theorems/10cb4cd9-6ba0-56c1-9dbf-ab8c03694e25
-- title:
--   Has Trace Distr Of Admissible
-- statement:
--   Definitions and structural lemmas for Has Trace Distr Of Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/UnitaryKirillovModel/HasTraceDistrOfAdmissible.lean

import Mathlib
import Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
import Definitions.hex_95.hex_8f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_LevelSmulSmul
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose GroundTheory.Automorphic.Whittaker MeasureTheory
namespace PositivityTheory.PfBern.Unit
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V]
theorem fd_range_heckeLin_comp (μ : Measure G) [μ.IsHaarMeasure] {ρ : Representation ℂ G V}
    (hρ : IsAdmissible ρ) (f : locallyConstantCompactSupport G ℂ ℂ) (S : Module.End ℂ V) :
    FiniteDimensional ℂ (LinearMap.range (heckeLin μ hρ.1 f ∘ₗ S)) := by
  have := finiteDimensional_range_heckeLin μ hρ f
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
def traceD (μ : Measure G) [μ.IsHaarMeasure] {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ)
    (Pr : (G → ℂ) →ₗ[ℂ] testFn G) : Module.End ℂ V →ₗ[ℂ] (G → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun S f => finTrace (heckeLin μ hρ.1 (Pr f) ∘ₗ S))
    (fun S₁ S₂ f => by
      have := fd_range_heckeLin_comp μ hρ (Pr f) S₁
      have := fd_range_heckeLin_comp μ hρ (Pr f) S₂
      rw [LinearMap.comp_add]
      exact finTrace_add _ _)
    (fun c S f => by
      have := fd_range_heckeLin_comp μ hρ (Pr f) S
      rw [LinearMap.comp_smul, smul_eq_mul]
      exact finTrace_smul _ _)
    (fun S f₁ f₂ => by
      have := fd_range_heckeLin_comp μ hρ (Pr f₁) S
      have := fd_range_heckeLin_comp μ hρ (Pr f₂) S
      rw [map_add, heckeLin_add μ hρ.1, LinearMap.add_comp]
      exact finTrace_add _ _)
    (fun c S f => by
      have := fd_range_heckeLin_comp μ hρ (Pr f) S
      rw [map_smul, heckeLin_smul μ hρ.1, LinearMap.smul_comp, smul_eq_mul]
      exact finTrace_smul _ _)
end Gen
end PositivityTheory.PfBern.Unit


