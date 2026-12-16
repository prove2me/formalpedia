-- Prove2me | Definitions.hex_d5.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleEndoFactorPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleEndoFactorPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:13:46.417012+00:00
-- url     : https://prove2.me/theorems/d5bf5c3d-ed2a-57bb-8ca0-2b5de8143d86
-- title:
--   Line Bundle Endo Factor Pullback
-- statement:
--   Definitions and structural lemmas for Line Bundle Endo Factor Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleEndoFactorPullback.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_1f.hex_d6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsRapoportOfBasis_2953127d8fedddfd
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_2d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianIsogenyExistsStatement
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyTorsionGeneratorPowerStatement
import Definitions.hex_c6.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionGeneratorCharTrivialStatement
import Definitions.hex_08.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierTrivializationStatement
import Definitions.hex_fb.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierIntegralImaginaryStatement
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorusRM
open GlobalTheory.CechPic GlobalTheory.RealMult.Elliptic
end GlobalTheory.TorusRM


