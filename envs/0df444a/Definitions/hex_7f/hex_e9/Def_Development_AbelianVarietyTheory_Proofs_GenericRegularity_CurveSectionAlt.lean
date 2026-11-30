-- Prove2me | Definitions.hex_7f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionAlt
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:28:58.023109+00:00
-- url     : https://prove2.me/theorems/7fe94cce-0ae6-5c9e-ae14-8fa4af6afbfe
-- title:
--   Curve Section Alt
-- statement:
--   Definitions and structural lemmas for Curve Section Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CurveSectionAlt.lean

import Mathlib
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor


