-- Prove2me | solution 1 for PositivityTheory.Exh.lSegExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:54:50.496165+00:00
-- url     : https://prove2.me/submissions/e07d8af3-9b29-438e-85e4-460254408149

import Definitions.hex_6b.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSegmentRepresentation
import Definitions.hex_6d.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IrreducibleAdmissibleGL
import Definitions.hex_c0.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ProbeL
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_CompanionTheory_SegExists_exists_isLSeg
import Theorems.hex_ad.hex_52.Thm_PositivityTheory_Exh_irreducibleAdmissibleGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL
namespace PositivityTheory.Exh
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    Zc.LSegExists k := fun Δ => GlobalTheory.CompanionTheory.SegExists.exists_isLSeg PositivityTheory.Exh.irreducibleAdmissibleGL Δ
end PositivityTheory.Exh
