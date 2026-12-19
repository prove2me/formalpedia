-- Prove2me | Definitions.hex_83.hex_0b.Def_Development_AutomorphicArithmetic_WhittakerHecke_CentralCharGaloisInvariantOfConjInv
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_CentralCharGaloisInvariantOfConjInv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:56:08.800211+00:00
-- url     : https://prove2.me/theorems/830bb60f-ec25-5202-bf51-43d5a0029be4
-- title:
--   Central Char Galois Invariant Of Conj Inv
-- statement:
--   Definitions and structural lemmas for Central Char Galois Invariant Of Conj Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/CentralCharGaloisInvariantOfConjInv.lean

import Definitions.hex_9c.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_d6.hex_09.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SameSatTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1
open UpperTheory.ConvolutionTheory.RankTwoDescent
namespace UpperTheory.LocalScalarValues
open GroundTheory.Global.AdeleBaseChange GlobalTheory.Mem.LocTriv
variable {E : Type} [Field E] [NumberField E]
end UpperTheory.LocalScalarValues


