-- Prove2me | Definitions.hex_d9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartDependsOnLabelMod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartDependsOnLabelMod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:22:55.930535+00:00
-- url     : https://prove2.me/theorems/d95c1b53-dc8c-5334-a141-a38f0bc8c34c
-- title:
--   Weight Part Depends On Label Mod
-- statement:
--   Definitions and structural lemmas for Weight Part Depends On Label Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartDependsOnLabelMod.lean

import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtChar
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLab
import Definitions.hex_8a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabOntoAndKer
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.GSum
end GlobalTheory.Poinc.GSum


