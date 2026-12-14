-- Prove2me | Definitions.hex_95.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueHomogOfFibres
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueHomogOfFibres
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:39:22.199676+00:00
-- url     : https://prove2.me/theorems/95d27d57-42d5-593c-ae01-7112e14e7a55
-- title:
--   Key Value Homog Of Fibres
-- statement:
--   Definitions and structural lemmas for Key Value Homog Of Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueHomogOfFibres.lean

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyDatumFibreOfComposableBaseChangeStatement
import Definitions.hex_cf.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyDatumFalseOfModelSectionZeroStatement
import Definitions.hex_c0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyDatumScaleSectionsByConstantStatement
import Definitions.hex_a8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieBasisLiftModelVectorsStatement
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.KeyEven
end GlobalTheory.KeyEven


