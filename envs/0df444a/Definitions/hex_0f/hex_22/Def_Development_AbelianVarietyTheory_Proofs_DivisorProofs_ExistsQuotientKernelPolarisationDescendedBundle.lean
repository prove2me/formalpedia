-- Prove2me | Definitions.hex_0f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientKernelPolarisationDescendedBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientKernelPolarisationDescendedBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:05:02.11324+00:00
-- url     : https://prove2.me/theorems/0f22e66f-9ffb-5d16-9e7d-a97959abeca1
-- title:
--   Exists Quotient Kernel Polarisation Descended Bundle
-- statement:
--   Definitions and structural lemmas for Exists Quotient Kernel Polarisation Descended Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientKernelPolarisationDescendedBundle.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_66.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdditiveSwapOfTrivAxes
import Definitions.hex_86.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleFiniteFlatSubgroupSchemeStatement
import Definitions.hex_47.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientAbelianSchemeFiniteFlatSubgroupStatement
import Definitions.hex_ae.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetsInAffineOpenAbelianSchemeRelAmpleStatement
import Definitions.hex_8b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionDescendsFiniteFlatSurjeStatement
import Definitions.hex_ac.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentMumfordBundleQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DualQuot
end GlobalTheory.DualQuot


