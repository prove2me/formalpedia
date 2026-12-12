-- Prove2me | Definitions.hex_69.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianThetaFactorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianThetaFactorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:35:53.728214+00:00
-- url     : https://prove2.me/theorems/690e5ff5-0d38-5624-8164-515748cfa996
-- title:
--   Exists Hermitian Theta Factor Statement
-- statement:
--   Definitions and structural lemmas for Exists Hermitian Theta Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianThetaFactorStatement.lean

import Mathlib
import Definitions.hex_98.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianThetaFactor
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory


