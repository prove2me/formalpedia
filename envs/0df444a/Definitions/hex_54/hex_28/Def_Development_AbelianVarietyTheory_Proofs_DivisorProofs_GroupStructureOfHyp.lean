-- Prove2me | Definitions.hex_54.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupStructureOfHyp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupStructureOfHyp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:59:39.438004+00:00
-- url     : https://prove2.me/theorems/542871bb-f57e-54ca-b87e-714b4b8f5411
-- title:
--   Group Structure Of Hyp
-- statement:
--   Definitions and structural lemmas for Group Structure Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupStructureOfHyp.lean

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianTypePropagationStatement
import Definitions.hex_cf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionNormalBaseStatement
import Definitions.hex_f0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniquenessStatement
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
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat
namespace GlobalTheory.GroupBplus
end GlobalTheory.GroupBplus


