-- Prove2me | Definitions.hex_d8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarizationDeRhamPairingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarizationDeRhamPairingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:23:33.218485+00:00
-- url     : https://prove2.me/theorems/d8e5b1ab-4f15-5906-a69a-31890ed358e9
-- title:
--   Principal Polarization De Rham Pairing Statement
-- statement:
--   Definitions and structural lemmas for Principal Polarization De Rham Pairing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalPolarizationDeRhamPairingStatement.lean

import Mathlib
import Definitions.hex_11.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarizationDeRhamPairing
import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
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
open CategoryTheory AlgebraicGeometry MonoidalCategory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.DeRham GlobalTheory.DeRhamSheaf
attribute [local instance] Over.cartesianMonoidalCategory


