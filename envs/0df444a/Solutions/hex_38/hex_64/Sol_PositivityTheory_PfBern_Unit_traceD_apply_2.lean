-- Prove2me | solution 2 for PositivityTheory.PfBern.Unit.traceD_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:05.720649+00:00
-- url     : https://prove2.me/submissions/5c429592-ab82-4273-be2f-d4c8d27237de

import Mathlib
import Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
import Definitions.hex_95.hex_8f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_LevelSmulSmul
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_10.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_HasTraceDistrOfAdmissible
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
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Unit
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (μ : Measure G) [μ.IsHaarMeasure] {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ)
    (Pr : (G → ℂ) →ₗ[ℂ] testFn G) (S : Module.End ℂ V) (f : G → ℂ) :
    traceD μ hρ Pr S f = finTrace (heckeLin μ hρ.1 (Pr f) ∘ₗ S) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
