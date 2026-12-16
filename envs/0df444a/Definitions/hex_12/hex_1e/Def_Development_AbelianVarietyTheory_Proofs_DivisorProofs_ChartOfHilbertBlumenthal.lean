-- Prove2me | Definitions.hex_12.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartOfHilbertBlumenthal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartOfHilbertBlumenthal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:14:18.213716+00:00
-- url     : https://prove2.me/theorems/121e5ffa-4686-5c00-986d-4173a4a69eeb
-- title:
--   Chart Of Hilbert Blumenthal
-- statement:
--   Definitions and structural lemmas for Chart Of Hilbert Blumenthal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartOfHilbertBlumenthal.lean

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_25.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelStructureComplexStatement
import Definitions.hex_d0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLiftNilpotentStatement
import Definitions.hex_c4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLocalFactorizationStatement
import Definitions.hex_e8.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothDetGeneratedCoverStatement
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LatJet.An
end GlobalTheory.LatJet.An


