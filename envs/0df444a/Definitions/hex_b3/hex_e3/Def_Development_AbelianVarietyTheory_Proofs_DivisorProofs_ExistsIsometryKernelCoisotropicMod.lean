-- Prove2me | Definitions.hex_b3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryKernelCoisotropicMod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryKernelCoisotropicMod
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:50:22.483833+00:00
-- url     : https://prove2.me/theorems/b3e37a95-8ea1-5e3a-ae56-a5df2b70404f
-- title:
--   Exists Isometry Kernel Coisotropic Mod
-- statement:
--   Definitions and structural lemmas for Exists Isometry Kernel Coisotropic Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsometryKernelCoisotropicMod.lean

import Mathlib
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOppositeStatement
import Definitions.hex_e1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSectionOppositeCongrModStatement
import Definitions.hex_77.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicShearOfAdjointStatement
import Definitions.hex_22.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerModEqOrthogonalRangeShearAddNsmulStatement
import Definitions.hex_c9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryExtendingIsotropicShearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt


