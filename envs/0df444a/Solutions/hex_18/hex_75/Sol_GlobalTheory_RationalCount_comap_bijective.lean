-- Prove2me | solution 1 for GlobalTheory.RationalCount.comap_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:44:03.383519+00:00
-- url     : https://prove2.me/submissions/ebd60905-e57b-49a8-ba2e-d73952bfaaaf

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_93.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FgOfHtNeZero
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSeparated
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizePos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6f.hex_1e.Thm_GlobalTheory_Count_Test_embedding_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.RationalCount
variable (I : AutInst)
namespace GlobalTheory.RationalCount
theorem _root_.solution :
    Function.Bijective (fun w : InfinitePlace I.E => w.comap (algebraMap I.F I.E)) := by
  have key : ∀ w : InfinitePlace I.E, w = InfinitePlace.mk (I.φ (w.comap (algebraMap I.F I.E))) := by
    intro w
    rcases GlobalTheory.Count.Test.embedding_cases I w with h | h
    · rw [← h, InfinitePlace.mk_embedding]
    · rw [← InfinitePlace.mk_conjugate_eq, ← h, InfinitePlace.mk_embedding]
  refine ⟨fun w w' h => ?_, InfinitePlace.comap_surjective⟩
  rw [key w, key w']
  exact congrArg (fun v => InfinitePlace.mk (I.φ v)) h
end GlobalTheory.RationalCount
