-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.mem_Wb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:24:12.823241+00:00
-- url     : https://prove2.me/submissions/a6993983-ae1b-4242-b6ad-6b9ded2c97e5

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace GlobalTheory.LoopC.RowGlue
theorem _root_.solution (v : (hS D).V) : v ∈ Wb D ↔ Mid (hS D).hT D.sp.hypE D.sp.hypF v := by
  rw [Wb, Formalism.MainNotions.mem_orth_iff]
  refine ⟨fun H a => ⟨H _ (Submodule.subset_span (Or.inl ⟨a, rfl⟩)), H _ (Submodule.subset_span (Or.inr ⟨a, rfl⟩))⟩,
    fun H x hx => ?_⟩
  have : Submodule.span D.host.E (Set.range D.sp.hypE ∪ Set.range D.sp.hypF) ≤ LinearMap.ker ((hS D).hT.flip v) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (H a).1
    · exact (H a).2
  exact this hx
end GlobalTheory.LoopC.RowGlue
