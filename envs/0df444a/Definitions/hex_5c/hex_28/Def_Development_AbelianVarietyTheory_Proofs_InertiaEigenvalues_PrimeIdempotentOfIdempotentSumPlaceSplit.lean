-- Prove2me | Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeIdempotentOfIdempotentSumPlaceSplit
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeIdempotentOfIdempotentSumPlaceSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:59.798925+00:00
-- url     : https://prove2.me/theorems/5c28a834-f29e-5010-9c70-1088aa44b1ec
-- title:
--   Prime Idempotent Of Idempotent Sum Place Split
-- statement:
--   Definitions and structural lemmas for Prime Idempotent Of Idempotent Sum Place Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeIdempotentOfIdempotentSumPlaceSplit.lean

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatP
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.BadPlace
open Classical
namespace GlobalTheory.IdemSumBranch
open GlobalTheory.StdFrames GlobalTheory.IdemSupport
variable {D : D7}
end GlobalTheory.IdemSumBranch


