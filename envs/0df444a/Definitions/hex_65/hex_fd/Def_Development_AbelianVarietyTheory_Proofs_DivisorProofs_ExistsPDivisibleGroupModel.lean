-- Prove2me | Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivisibleGroupModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivisibleGroupModel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T03:32:19.978069+00:00
-- url     : https://prove2.me/theorems/65fd48da-9d22-5d9e-9e37-9b068bcabd36
-- title:
--   Exists PDivisible Group Model
-- statement:
--   Definitions and structural lemmas for Exists PDivisible Group Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivisibleGroupModel.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_3b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureHopfStatement
import Definitions.hex_af.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureDivisibilityMapStatement
import Definitions.hex_07.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureDivisibilityCompatStatement
import Definitions.hex_f3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureMultiplicationMapStatement
import Definitions.hex_82.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparateStatement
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


