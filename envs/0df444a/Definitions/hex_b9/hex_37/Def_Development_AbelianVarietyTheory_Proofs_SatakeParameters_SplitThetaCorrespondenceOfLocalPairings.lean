-- Prove2me | Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitThetaCorrespondenceOfLocalPairings
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitThetaCorrespondenceOfLocalPairings
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:18:46.312049+00:00
-- url     : https://prove2.me/theorems/b93706be-a1c3-5f81-ac08-e1584d6b6a7f
-- title:
--   Split Theta Correspondence Of Local Pairings
-- statement:
--   Definitions and structural lemmas for Split Theta Correspondence Of Local Pairings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitThetaCorrespondenceOfLocalPairings.lean

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_7b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitLiftOfPairLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
namespace GlobalTheory.RowTie
end GlobalTheory.RowTie


