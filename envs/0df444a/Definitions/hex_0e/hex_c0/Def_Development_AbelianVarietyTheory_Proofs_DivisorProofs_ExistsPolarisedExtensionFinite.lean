-- Prove2me | Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisedExtensionFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisedExtensionFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:57:16.102898+00:00
-- url     : https://prove2.me/theorems/0ec0beec-daab-5e4f-a789-4a47beb9cc83
-- title:
--   Exists Polarised Extension Finite
-- statement:
--   Definitions and structural lemmas for Exists Polarised Extension Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarisedExtensionFinite.lean

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_d7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPartOfPulledActionStatement
import Definitions.hex_00.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiPolarizationFiniteExtensionStatement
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
namespace GlobalTheory.TorusPart
end GlobalTheory.TorusPart


