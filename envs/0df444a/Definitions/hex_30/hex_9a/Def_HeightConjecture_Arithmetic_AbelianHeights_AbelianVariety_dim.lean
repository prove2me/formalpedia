-- Prove2me | Definitions.hex_30.hex_9a.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_dim
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_dim
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:49.513683+00:00
-- url     : https://prove2.me/theorems/309a5a7b-4114-5552-b757-42655eb1f91c
-- title:
--   Dimension of an abelian variety
-- statement:
--   The dimension of an abelian variety, taken as the topological Krull dimension of its underlying scheme as a natural number.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:92

import Mathlib
import Definitions.hex_90.hex_b1.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

def dim (A : AbelianVariety F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat


