-- Prove2me | Definitions.hex_cf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionNormalBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionNormalBaseStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T03:52:41.077226+00:00
-- url     : https://prove2.me/theorems/cf333bbd-df7c-5756-b831-291795d16651
-- title:
--   PDivisible Extension Normal Base Statement
-- statement:
--   Definitions and structural lemmas for PDivisible Extension Normal Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleExtensionNormalBaseStatement.lean

import Mathlib
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionNormalBase
import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus


