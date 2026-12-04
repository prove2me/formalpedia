-- Prove2me | Definitions.hex_6a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdicIntegersCharacterDualIndexEqResidueCardZpow
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdicIntegersCharacterDualIndexEqResidueCardZpow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:43:21.017847+00:00
-- url     : https://prove2.me/theorems/6a077f3f-2bd4-5e3b-abbe-f727abca7bef
-- title:
--   Adic Integers Character Dual Index Eq Residue Card Zpow
-- statement:
--   Definitions and structural lemmas for Adic Integers Character Dual Index Eq Residue Card Zpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdicIntegersCharacterDualIndexEqResidueCardZpow.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ProductLocalDensitiesAdeleCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal TensorProduct
namespace GlobalTheory.DualIndexPow
end GlobalTheory.DualIndexPow


