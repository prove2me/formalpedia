-- Prove2me | solution 1 for GlobalTheory.FrobDescent.meet_RW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:27:51.800814+00:00
-- url     : https://prove2.me/submissions/9d79b30b-594e-4e7b-9fbe-b9aa94646210

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_33.hex_73.Thm_GlobalTheory_FrobDescent_eq_zero_of_dvd
import Theorems.hex_a5.hex_cd.Thm_GlobalTheory_Decompl_dvd_iff_crd
import Theorems.hex_08.hex_3c.Thm_GlobalTheory_Decompl_nearPi_iff_crd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.FrobDescent
theorem _root_.solution (LL : FinExt l) (s : ℕ) (x : RW LL) (hx : ∀ m, NearPi AI LL s m x) :
    ∃ r, x = (l : RW LL) * r := by
  refine (dvd_iff_crd LL x).2 fun i => ?_
  choose c hc using fun m => (nearPi_iff_crd AI LL s m x).1 (hx m) i
  have : (AI.εroot s - 1) ^ 0 * c 0 = 0 := eq_zero_of_dvd AI s _ fun m =>
    ⟨c m, IsFractionRing.injective (OCb l) (Cb l) ((hc 0).symm.trans (hc m))⟩
  rw [hc 0, this, map_zero]
end GlobalTheory.FrobDescent
