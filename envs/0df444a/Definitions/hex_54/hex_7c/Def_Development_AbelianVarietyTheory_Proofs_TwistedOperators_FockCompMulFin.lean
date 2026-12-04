-- Prove2me | Definitions.hex_54.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCompMulFin
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCompMulFin
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:50:39.156263+00:00
-- url     : https://prove2.me/theorems/547c1c33-a610-5bc3-bcaa-7743686e2a6e
-- title:
--   Fock Comp Mul Fin
-- statement:
--   Definitions and structural lemmas for Fock Comp Mul Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCompMulFin.lean

import Mathlib
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEq
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_16.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerMovedVec
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.TopZeroInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
namespace GlobalTheory.KerTrans
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
end GlobalTheory.KerTrans
end


