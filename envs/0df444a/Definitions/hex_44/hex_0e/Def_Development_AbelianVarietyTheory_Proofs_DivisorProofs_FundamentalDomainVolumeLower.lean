-- Prove2me | Definitions.hex_44.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainVolumeLower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainVolumeLower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:58:39.476499+00:00
-- url     : https://prove2.me/theorems/440e42ee-6d18-5992-ab6f-e71d94fd983f
-- title:
--   Fundamental Domain Volume Lower
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Volume Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainVolumeLower.lean

import Mathlib
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_e1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFullLevelMeasureStatement
import Definitions.hex_1b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryVolumeFamilyStatement
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLevelSelfDualLatticeStatement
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
namespace GlobalTheory.MassLower
end GlobalTheory.MassLower


