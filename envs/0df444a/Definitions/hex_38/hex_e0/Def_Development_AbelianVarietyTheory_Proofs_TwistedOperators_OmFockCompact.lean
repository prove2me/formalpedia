-- Prove2me | Definitions.hex_38.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmFockCompact
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmFockCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:17:41.604478+00:00
-- url     : https://prove2.me/theorems/38e0339b-0f8a-5f73-a6d2-b06cf0de9b37
-- title:
--   Om Fock Compact
-- statement:
--   Definitions and structural lemmas for Om Fock Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OmFockCompact.lean

import Mathlib
import Definitions.hex_ca.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqConjOfInFrame
import Definitions.hex_bd.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilCompactRealPointFockVectorSubstitutionStatement
import Definitions.hex_58.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactChainTopPairMovedVectorRowCharacterStatement
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactChainChiPairMovedVectorColumnCharacterStatement
import Definitions.hex_36.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSubstitutionRowStepRenameUnitaryStatement
import Definitions.hex_84.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSubstitutionColumnStepRenameConjStatement
import Definitions.hex_c1.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovedVectorDefinitePairThetaFockVacuumStatement
import Definitions.hex_ba.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteNodeCartanOrthonormalBasisAllPlacesStatement
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactChainTopRowRealPointInOrthonormalBasisStatement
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowReal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
end GlobalTheory.RowReal


