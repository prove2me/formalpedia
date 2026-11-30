-- Prove2me | Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueIsTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueIsTransfer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:46:33.335426+00:00
-- url     : https://prove2.me/theorems/bec89230-db82-5d13-87a0-dce757f6ea12
-- title:
--   Exists Unique Is Transfer
-- statement:
--   Definitions and structural lemmas for Exists Unique Is Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUniqueIsTransfer.lean

import Mathlib
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCoveringStatement
import Definitions.hex_5f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingSieveMemEtaleTopologyStatement
import Definitions.hex_81.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChangeStatement
import Definitions.hex_17.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomGlueOfCoveringStatement
import Definitions.hex_e7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeSheafSumSectionsEqOfTwoSplittingsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace GlobalTheory.EtC.Tr
variable (R : Type) [CommRing R]
def splitSum {Z X V : Scheme.{0}} (f : Z ⟶ X) (y : V ⟶ X) (h : Splits f y) : freeSch R V ⟶ freeSch R Z :=
  ∑ j, (free R).map (yoneda.map (h.choose_spec.choose j))
end GlobalTheory.EtC.Tr
end


