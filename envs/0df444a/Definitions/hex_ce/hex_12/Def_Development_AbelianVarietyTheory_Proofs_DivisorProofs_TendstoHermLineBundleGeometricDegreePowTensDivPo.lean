-- Prove2me | Definitions.hex_ce.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoHermLineBundleGeometricDegreePowTensDivPo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoHermLineBundleGeometricDegreePowTensDivPo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T18:50:07.386477+00:00
-- url     : https://prove2.me/theorems/ce12d28e-b2a2-51f6-bf6b-c1e5b152195c
-- title:
--   Tendsto Herm Line Bundle Geometric Degree Pow Tens Div Po
-- statement:
--   Definitions and structural lemmas for Tendsto Herm Line Bundle Geometric Degree Pow Tens Div Po, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoHermLineBundleGeometricDegreePowTensDivPo.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_63.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoSelfIntersectionPowTensorDivPow
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
noncomputable section
namespace GlobalTheory.DegGrowth
open MvPolynomial
end GlobalTheory.DegGrowth


