-- Prove2me | Definitions.hex_bd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoMTSOfGaInv
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoMTSOfGaInv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:32:10.197808+00:00
-- url     : https://prove2.me/theorems/bd72434d-b253-590c-abd5-2a3eab0abf55
-- title:
--   Co MTSOf Ga Inv
-- statement:
--   Definitions and structural lemmas for Co MTSOf Ga Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoMTSOfGaInv.lean

import Mathlib
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
noncomputable section
namespace GlobalTheory
open Matrix MvPolynomial Formalism.L2.GlobalTheoryTheory.Br
end GlobalTheory


