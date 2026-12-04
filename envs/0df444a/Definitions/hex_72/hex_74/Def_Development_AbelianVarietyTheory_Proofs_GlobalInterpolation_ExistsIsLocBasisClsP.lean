-- Prove2me | Definitions.hex_72.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsLocBasisClsP
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsLocBasisClsP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:30:41.406862+00:00
-- url     : https://prove2.me/theorems/7274a8c6-a7e1-5d67-8611-dd7e981f49ea
-- title:
--   Exists Is Loc Basis Cls P
-- statement:
--   Definitions and structural lemmas for Exists Is Loc Basis Cls P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIsLocBasisClsP.lean

import Mathlib
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_49.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLat
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ClsPLocBasis
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
end GlobalTheory.ClsPLocBasis


