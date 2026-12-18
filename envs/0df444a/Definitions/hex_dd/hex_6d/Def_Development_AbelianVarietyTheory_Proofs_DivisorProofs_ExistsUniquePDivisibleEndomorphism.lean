-- Prove2me | Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePDivisibleEndomorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePDivisibleEndomorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:50:24.472708+00:00
-- url     : https://prove2.me/theorems/dd6db32a-100e-5841-86d9-16908fc6499e
-- title:
--   Exists Unique PDivisible Endomorphism
-- statement:
--   Definitions and structural lemmas for Exists Unique PDivisible Endomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePDivisibleEndomorphism.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_af.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureDivisibilityMapStatement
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GroupBplus.Aff
end GlobalTheory.GroupBplus.Aff


