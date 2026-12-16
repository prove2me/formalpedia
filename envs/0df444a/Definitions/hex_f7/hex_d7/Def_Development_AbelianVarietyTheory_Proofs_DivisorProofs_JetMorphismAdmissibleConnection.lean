-- Prove2me | Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismAdmissibleConnection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismAdmissibleConnection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:15:35.435284+00:00
-- url     : https://prove2.me/theorems/f7d77431-737e-59f7-9cf9-e1b8cc06067b
-- title:
--   Jet Morphism Admissible Connection
-- statement:
--   Definitions and structural lemmas for Jet Morphism Admissible Connection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetMorphismAdmissibleConnection.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChange
import Definitions.hex_e3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeLiftAlongNilpotentStatement
import Definitions.hex_d7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingGroupMorphismDeRhamLiftStatement
import Definitions.hex_31.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingMorphismCompatibleNilpotentStatement
import Definitions.hex_c3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingMorphismUniquenessStatement
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowersStatement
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.JetLiftMain
end GlobalTheory.JetLiftMain


