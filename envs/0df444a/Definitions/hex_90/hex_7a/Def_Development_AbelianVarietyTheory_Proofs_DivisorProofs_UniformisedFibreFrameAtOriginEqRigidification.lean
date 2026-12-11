-- Prove2me | Definitions.hex_90.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedFibreFrameAtOriginEqRigidification
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedFibreFrameAtOriginEqRigidification
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T22:02:27.016193+00:00
-- url     : https://prove2.me/theorems/907a5bd4-8b41-5761-9bc9-ab8aff0b6b1b
-- title:
--   Uniformised Fibre Frame At Origin Eq Rigidification
-- statement:
--   Definitions and structural lemmas for Uniformised Fibre Frame At Origin Eq Rigidification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedFibreFrameAtOriginEqRigidification.lean

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_68.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaConstantUniformisedChartFibreEqFamilyConsta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
namespace GlobalTheory.RigAtOrigin
end GlobalTheory.RigAtOrigin


