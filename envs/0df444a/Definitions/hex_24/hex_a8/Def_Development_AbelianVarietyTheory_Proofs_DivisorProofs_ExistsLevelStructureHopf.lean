-- Prove2me | Definitions.hex_24.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureHopf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureHopf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T03:21:51.057066+00:00
-- url     : https://prove2.me/theorems/24a82884-63ef-55b8-9ed9-5e41e8824943
-- title:
--   Exists Level Structure Hopf
-- statement:
--   Definitions and structural lemmas for Exists Level Structure Hopf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelStructureHopf.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTorsionPrechartCoverStatement
import Definitions.hex_bb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderHopfComultiplicationStatement
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderFiniteProjectiveStatement
import Definitions.hex_cd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderComultiplicationStatement
import Definitions.hex_0c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderHopfIsoStatement
import Definitions.hex_26.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfHopfOrderStatement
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


