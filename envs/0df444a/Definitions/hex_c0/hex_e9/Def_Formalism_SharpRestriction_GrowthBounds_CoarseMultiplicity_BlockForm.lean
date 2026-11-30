-- Prove2me | Definitions.hex_c0.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BlockForm
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BlockForm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T18:36:32.252712+00:00
-- url     : https://prove2.me/theorems/c0e9a145-bac5-52e1-ad26-076bf4f22619
-- title:
--   Block Form
-- statement:
--   Definitions and structural lemmas for Block Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BlockForm.lean

import Definitions.hex_8e.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MemIntPolOfCoeff
import Definitions.hex_b0.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockMonomial
import Definitions.hex_bf.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SatBlock
import Definitions.hex_7b.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CharZeroOfW
import Definitions.hex_87.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymVarInlFst
import Definitions.hex_2a.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LeadingExponentHomogeneous
import Definitions.hex_fe.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_GTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
def RestKapNum : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => KapNumAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
end Formalism.MainNotions.ColumnSystems.Pf


