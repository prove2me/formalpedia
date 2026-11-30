-- Prove2me | Definitions.hex_3f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCechDeRhamPeriodsOfAffineBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCechDeRhamPeriodsOfAffineBasisStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:02:28.291186+00:00
-- url     : https://prove2.me/theorems/3fcb8f80-4b21-5d69-985e-f5fc9f3b6e81
-- title:
--   Has Cech De Rham Periods Of Affine Basis Statement
-- statement:
--   Definitions and structural lemmas for Has Cech De Rham Periods Of Affine Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCechDeRhamPeriodsOfAffineBasisStatement.lean

import Mathlib
import Definitions.hex_e4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCechDeRhamPeriodsOfAffineBasis
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


