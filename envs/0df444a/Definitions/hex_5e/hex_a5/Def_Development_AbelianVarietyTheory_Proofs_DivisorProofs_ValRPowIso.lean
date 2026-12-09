-- Prove2me | Definitions.hex_5e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRPowIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRPowIso
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T18:50:30.935418+00:00
-- url     : https://prove2.me/theorems/5ea5cd3c-b36c-526c-82f3-4466f3bd3d5b
-- title:
--   Val RPow Iso
-- statement:
--   Definitions and structural lemmas for Val RPow Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValRPowIso.lean

import Mathlib
import Definitions.hex_3d.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtAlong
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackPrj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.MBLow.BaseChRig
end GlobalTheory.MBLow.BaseChRig


