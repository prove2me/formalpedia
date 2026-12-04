-- Prove2me | solution 1 for GlobalTheory.T.herr_cocycle_of_witt_tensor_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:07:25.143291+00:00
-- url     : https://prove2.me/submissions/c36619b0-933d-45a8-992a-b9b617390178

import Mathlib
import Definitions.hex_bf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocycleOfWittTensorRelations
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocycleOfWittTensorRelationsStatement
import Theorems.hex_80.hex_06.Thm_GlobalTheory_NL_HerrCocycleCriterion_cocyc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (T : Lt K LL) (c : ↥(latticeCocycles (resLat T ((HW l).W K s LL h).GKs))) (b : TW (RW LL) T) (y z : ((HW l).W K s LL h).DD T) (g₀ : ↥((HW l).W K s LL h).GKs), ((HW l).W K s LL h).resΓ (g₀ : ↥(GK K)) = ((HW l).W K s LL h).gam → TWmap (φRW LL) T b - b = ((F l).E K s LL h).tie.jD T y → Zf (D.locA l) T ((HW l).W K s LL h).GKs c b g₀ = ((F l).E K s LL h).tie.jD T z → (y, z) ∈ ((HW l).W K s LL h).divisibleCocycles T := by
  first | exact @GlobalTheory.NL.HerrCocycleCriterion.cocyc | exact GlobalTheory.NL.HerrCocycleCriterion.cocyc | (intros; apply GlobalTheory.NL.HerrCocycleCriterion.cocyc <;> assumption)
end _root_.GlobalTheory.T
