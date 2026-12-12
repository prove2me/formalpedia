-- Prove2me | Definitions.hex_25.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleLiftOfNilpotentDividedPowersThickeningStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleLiftOfNilpotentDividedPowersThickeningStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:14:28.147911+00:00
-- url     : https://prove2.me/theorems/25506fbc-0556-5992-8732-18000fe9178f
-- title:
--   Rel Ample Lift Of Nilpotent Divided Powers Thickening Statement
-- statement:
--   Definitions and structural lemmas for Rel Ample Lift Of Nilpotent Divided Powers Thickening Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleLiftOfNilpotentDividedPowersThickeningStatement.lean

import Mathlib
import Definitions.hex_5b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleLiftOfNilpotentDividedPowersThickening
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChange
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory


