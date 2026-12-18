-- Prove2me | Definitions.hex_4c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairingFunctorial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairingFunctorial
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:23:09.539266+00:00
-- url     : https://prove2.me/theorems/4ca91e70-b526-5ad0-a396-c7c11f97070a
-- title:
--   Torsion Pairing Functorial
-- statement:
--   Definitions and structural lemmas for Torsion Pairing Functorial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPairingFunctorial.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTorsionPrechartCoverStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_35.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPointsSeparateStatement
import Definitions.hex_a1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartLiftLocalPointsStatement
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


