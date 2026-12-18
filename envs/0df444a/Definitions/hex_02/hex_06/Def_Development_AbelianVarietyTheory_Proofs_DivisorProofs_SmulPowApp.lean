-- Prove2me | Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulPowApp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulPowApp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:06:30.679719+00:00
-- url     : https://prove2.me/theorems/0206fa22-70df-502a-bcb0-94f3dd1c8648
-- title:
--   Smul Pow App
-- statement:
--   Definitions and structural lemmas for Smul Pow App, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulPowApp.lean

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB mulN)
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.SerreTate
open GlobalTheory.DeRham (spOver)
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
namespace GlobalTheory.RedQuot
open WithConv Coalgebra Bialgebra
end GlobalTheory.RedQuot


