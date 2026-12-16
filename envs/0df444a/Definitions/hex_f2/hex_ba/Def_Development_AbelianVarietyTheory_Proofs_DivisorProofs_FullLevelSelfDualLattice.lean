-- Prove2me | Definitions.hex_f2.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLevelSelfDualLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLevelSelfDualLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:57:18.096488+00:00
-- url     : https://prove2.me/theorems/f2ba9aab-463e-5f83-bc6f-e18b26f4ad9b
-- title:
--   Full Level Self Dual Lattice
-- statement:
--   Definitions and structural lemmas for Full Level Self Dual Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullLevelSelfDualLattice.lean

import Mathlib
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_52.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataLink
import Definitions.hex_cf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
namespace GlobalTheory.CovTop.MassBridge
end GlobalTheory.CovTop.MassBridge


