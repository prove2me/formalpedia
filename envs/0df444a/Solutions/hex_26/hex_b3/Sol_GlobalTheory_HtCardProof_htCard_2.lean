-- Prove2me | solution 2 for GlobalTheory.HtCardProof.htCard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:34.873707+00:00
-- url     : https://prove2.me/submissions/03710742-9d36-4e7c-b308-4415d676ceef

import Mathlib
import Definitions.hex_d1.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HtCard_dc8d0288cd3c1f6b
import Definitions.hex_a0.hex_40.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_PhtCmp
import Definitions.hex_fe.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVOfNotJump
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHost
import Definitions.hex_3a.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocA
import Definitions.hex_eb.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCount
import Theorems.hex_f2.hex_29.Thm_GlobalTheory_PhtCompare_phtCmp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtCardProof
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.L2 Module
namespace GlobalTheory.HtCardProof
theorem _root_.solution : GlobalTheory.HeightCounting.HtCard := GlobalTheory.PhtCompare.phtCmp
end GlobalTheory.HtCardProof
