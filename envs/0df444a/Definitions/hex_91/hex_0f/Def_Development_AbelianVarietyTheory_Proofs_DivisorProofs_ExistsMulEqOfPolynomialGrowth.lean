-- Prove2me | Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqOfPolynomialGrowth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqOfPolynomialGrowth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:58.743514+00:00
-- url     : https://prove2.me/theorems/910f8dbe-bdbd-5493-afea-2c2162e545c2
-- title:
--   Exists Mul Eq Of Polynomial Growth
-- statement:
--   Definitions and structural lemmas for Exists Mul Eq Of Polynomial Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulEqOfPolynomialGrowth.lean

import Mathlib
import Definitions.hex_a5.hex_7d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SerreHolomorphicSections_4138b238f6add6c7
import Definitions.hex_bb.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsConnectedAndDenseComplHypersurface
import Definitions.hex_bd.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMvPolynomialOfPolyBoundOffHypersurface
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsPrimitiveElementDiscriminantMultiple
import Definitions.hex_1e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IntegralAndRationalOfPolynomialGrowth
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CxPts
namespace GlobalTheory.SerreSections
section Along
variable {Y : Scheme.{0}} {p : Y ⟶ Sp ℂ} {σ : ℂ →+* ℂ} {D : ℕ} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {U : Y.Opens} {Z : Set E} {z : E} {s : E → CxPts p σ}
end Along
end GlobalTheory.SerreSections


