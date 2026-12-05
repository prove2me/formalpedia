-- Prove2me | solution 1 for GlobalTheory.SameInner.of_mem_Lsub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:47:24.643794+00:00
-- url     : https://prove2.me/submissions/0707caf4-90ea-4bf8-b225-7ec63c8b61e3

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
import Theorems.hex_c2.hex_bc.Thm_GlobalTheory_SameInner_perp_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SameInner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T : E} (F0 : FlagG S r T)
theorem solution {Λ : Submodule (𝓞 E) S.V} {v : S.V} (hv : v ∈ Lsub Λ (⟨F0, F0.z⟩ : LFlag S r T)) :
    ∃ m ∈ Λ, (∀ a, S.hT (F0.e a) m = 0) ∧ v - m ∈ Submodule.span E (Set.range F0.e) := by
  obtain ⟨h1, -⟩ := hv
  obtain ⟨m, ⟨hm, hmp⟩, x, hx, rfl⟩ := Submodule.mem_sup.1 h1
  refine ⟨m, hm, (perp_iff F0).1 hmp, ?_⟩
  simpa [Xsp, FlagG.X] using hx
