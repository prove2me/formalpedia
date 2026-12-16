-- Prove2me | Definitions.hex_04.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamLatticeTangentCombination
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamLatticeTangentCombination
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:40:46.212415+00:00
-- url     : https://prove2.me/theorems/04737c68-9bed-5b3a-92fe-716ff91bc49f
-- title:
--   De Rham Lattice Tangent Combination
-- statement:
--   Definitions and structural lemmas for De Rham Lattice Tangent Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamLatticeTangentCombination.lean

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ShFam.Pad
open MonObj
noncomputable section
namespace GlobalTheory.ShFam.Pad
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.ShFam.Pad


