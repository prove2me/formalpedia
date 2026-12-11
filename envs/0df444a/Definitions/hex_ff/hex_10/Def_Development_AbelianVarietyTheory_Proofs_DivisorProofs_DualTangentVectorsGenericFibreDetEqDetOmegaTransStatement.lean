-- Prove2me | Definitions.hex_ff.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualTangentVectorsGenericFibreDetEqDetOmegaTransStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualTangentVectorsGenericFibreDetEqDetOmegaTransStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:31:13.636479+00:00
-- url     : https://prove2.me/theorems/ff10ac7a-e21c-56c7-bb32-abea8e164536
-- title:
--   Dual Tangent Vectors Generic Fibre Det Eq Det Omega Trans Statement
-- statement:
--   Definitions and structural lemmas for Dual Tangent Vectors Generic Fibre Det Eq Det Omega Trans Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualTangentVectorsGenericFibreDetEqDetOmegaTransStatement.lean

import Mathlib
import Definitions.hex_28.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualTangentVectorsGenericFibreDetEqDetOmegaTrans
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_2c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapGermFromSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


