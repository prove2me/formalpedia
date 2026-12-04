-- Prove2me | solution 1 for GlobalTheory.LowerIntegralMul.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:40:35.958851+00:00
-- url     : https://prove2.me/submissions/160d0ecb-dc64-4cd7-978a-382df81ca138

import Definitions.hex_09.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolCut
import Definitions.hex_34.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntLowMul
import Theorems.hex_6d.hex_b5.Thm_GlobalTheory_LowerIntegralMul_intLow_mul
import Theorems.hex_a7.hex_4b.Thm_Formalism_L2_SG_Pf_PCount_intLow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LowerIntegralMul
namespace GlobalTheory.LowerIntegralMul
theorem _root_.solution : ∀ {F E : Type} [inst : Field F] [inst_1 : ValuativeRel F] [inst_2 : TopologicalSpace F] [inst_3 : CommRing E]
    [inst_4 : Algebra F E] [inst_5 : TopologicalSpace E] [inst_6 : MeasurableSpace E] (Mp : Formalism.MainNotions.S.Loc.Model F E)
    {n : ℕ} {l l' : Matrix (Fin n) (Fin n) E},
    Formalism.MainNotions.S.TieN.IntLow Mp l → Formalism.MainNotions.S.TieN.IntLow Mp l' → Formalism.MainNotions.S.TieN.IntLow Mp (l * l') := by
  intro F E _ _ _ _ _ _ _ Mp n l l' hl hl'
  exact intLow_mul Mp hl hl'
end GlobalTheory.LowerIntegralMul
