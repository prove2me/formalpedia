-- Prove2me | Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPlNeOfIsSplit
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPlNeOfIsSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:48:06.602992+00:00
-- url     : https://prove2.me/theorems/2438c016-5347-5718-8a0b-7e87382190d6
-- title:
--   Conj Pl Ne Of Is Split
-- statement:
--   Definitions and structural lemmas for Conj Pl Ne Of Is Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjPlNeOfIsSplit.lean

import Mathlib
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_6a.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UpNeNSOfUpNe
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_b8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOverBoth
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_15.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberParameterInvOfChainParameterInvStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ChainTw.ParInv
variable {D : D7}
end GlobalTheory.ChainTw.ParInv
end


