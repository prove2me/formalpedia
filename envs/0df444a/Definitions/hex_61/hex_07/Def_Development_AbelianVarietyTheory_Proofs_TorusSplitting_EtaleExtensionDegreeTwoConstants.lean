-- Prove2me | Definitions.hex_61.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaleExtensionDegreeTwoConstants
-- name    : Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaleExtensionDegreeTwoConstants
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:21:30.062588+00:00
-- url     : https://prove2.me/theorems/6107b476-cd4a-582f-a4fc-0b870a91c588
-- title:
--   Etale Extension Degree Two Constants
-- statement:
--   Definitions and structural lemmas for Etale Extension Degree Two Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/EtaleExtensionDegreeTwoConstants.lean

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsCuspFormFourClausesExplicitConstantStatement
import Definitions.hex_dc.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_LogCardComponentsLeOfRowsBoundStatement
import Definitions.hex_e5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ArchimedeanBoundTotalConstantSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
namespace GlobalTheory.EtaAn
end GlobalTheory.EtaAn


