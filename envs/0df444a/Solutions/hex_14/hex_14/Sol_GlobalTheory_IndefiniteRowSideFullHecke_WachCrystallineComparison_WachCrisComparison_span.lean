-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.WachCrystallineComparison.WachCrisComparison.span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:05:00.46655+00:00
-- url     : https://prove2.me/submissions/6b9852e8-7412-49bc-bf9d-433703c226e2

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_b8.hex_6b.Def_Formalism_CoboundaryTransfers_Statement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachCrystallineComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WachCrystallineComparison
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.WachCrystallineComparison
namespace WachCrisComparison
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
    {H : LocHW l P} {F : LocFon l P AI H} {C : LocCmpT l P AI H F}
    (hc : WachCrisComparison l P AI H F C) : WachCrisComparisonSpan l P AI H F C :=
  fun K s LL h T hT => ⟨(hc K s LL h T hT).1, fun i ζ j hj hζ => ((hc K s LL h T hT).2 i ζ j hj hζ).1⟩
end WachCrisComparison
end GlobalTheory.IndefiniteRowSideFullHecke.WachCrystallineComparison
