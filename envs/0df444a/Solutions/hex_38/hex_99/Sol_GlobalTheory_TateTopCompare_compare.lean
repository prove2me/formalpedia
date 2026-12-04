-- Prove2me | solution 1 for GlobalTheory.TateTopCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:22.75148+00:00
-- url     : https://prove2.me/submissions/ede5ae89-7289-414f-932d-e5352fbcb942

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Theorems.hex_75.hex_9f.Thm_GlobalTheory_TateTopCompare_coreClause_iff
import Theorems.hex_da.hex_70.Thm_GlobalTheory_TateTopCompare_tate_h2_iff_all_finite_extensions
import Theorems.hex_d6.hex_a6.Thm_GlobalTheory_TateTopCompare_tateLocalDualityGood_iff_forall_coreClause
import Theorems.hex_50.hex_3b.Thm_GlobalTheory_TateTopCompare_tateLocalDualityGood_of_adm3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
namespace GlobalTheory.TateTopCompare
theorem _root_.solution (D : D7) :
    (Formalism.MainNotions.LocalSituation.adm3 D ↔ TateLocalDualityDegreeTwoAll D) ∧
    (∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l),
      CoreClause (D.loc l) K LL ↔ TateLocalDualityDegreeTwoAt (D.loc l) K LL) ∧
    (TateLocalDualityDegreeTwoGood D ↔ ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL →
      CoreClause (D.loc l) K LL) ∧
    (Formalism.MainNotions.LocalSituation.adm3 D → TateLocalDualityDegreeTwoGood D) :=
  ⟨tate_h2_iff_all_finite_extensions D, fun l _ K LL => coreClause_iff (D.loc l) K LL, tateLocalDualityGood_iff_forall_coreClause D,
    tateLocalDualityGood_of_adm3⟩
end GlobalTheory.TateTopCompare
