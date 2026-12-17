-- Prove2me | Definitions.hex_a8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltOfKltRestrict
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltOfKltRestrict
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:32.361165+00:00
-- url     : https://prove2.me/theorems/a82c37f8-1aa2-5d38-855a-3387c9b9af20
-- title:
--   Klt Of Klt Restrict
-- statement:
--   Definitions and structural lemmas for Klt Of Klt Restrict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KltOfKltRestrict.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_67.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPlaceOfPrimeElementOfNormalLocalModelStatement
import Definitions.hex_3f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBasisUniformiserConsResidualLiftsStatement
import Definitions.hex_36.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjunctionKltOfKltAlongResidueSubringStatement
import Definitions.hex_f6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltOfAdjunctionKltLocalModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct


