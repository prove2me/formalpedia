-- Prove2me | Definitions.hex_eb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleModelUniqueIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleModelUniqueIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:42:44.977654+00:00
-- url     : https://prove2.me/theorems/eb1ac245-a50e-5bca-876c-ca507c16aa9a
-- title:
--   PDivisible Model Unique Iso
-- statement:
--   Definitions and structural lemmas for PDivisible Model Unique Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleModelUniqueIso.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationWeilPairingEq
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionIsoOfGroupPullbackGenericStatement
import Definitions.hex_00.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureTorsionPointsBijectiveStatement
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
namespace GlobalTheory.GroupBplus.Aff.GenIso
end GlobalTheory.GroupBplus.Aff.GenIso


