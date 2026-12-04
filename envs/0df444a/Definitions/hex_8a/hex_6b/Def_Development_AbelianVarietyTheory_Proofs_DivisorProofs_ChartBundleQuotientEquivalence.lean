-- Prove2me | Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBundleQuotientEquivalence
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBundleQuotientEquivalence
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T05:51:37.032386+00:00
-- url     : https://prove2.me/theorems/8a6bf9f1-9ee7-568b-970a-96617fcadbda
-- title:
--   Chart Bundle Quotient Equivalence
-- statement:
--   Definitions and structural lemmas for Chart Bundle Quotient Equivalence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartBundleQuotientEquivalence.lean

import Mathlib
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_2f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatBCKsProj
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperEighthFibrePowerOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtC GlobalTheory.UPel.HT GlobalTheory.PELU GlobalTheory.KS
open scoped TensorProduct Matrix
namespace GlobalTheory.KS.Leray
end GlobalTheory.KS.Leray


