-- Prove2me | Definitions.hex_d4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapCochainFrameIndependence
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapCochainFrameIndependence
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:42:06.730659+00:00
-- url     : https://prove2.me/theorems/d4544733-718c-528a-aa77-9a42b1ba9b6c
-- title:
--   Abelian Map Cochain Frame Independence
-- statement:
--   Definitions and structural lemmas for Abelian Map Cochain Frame Independence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianMapCochainFrameIndependence.lean

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainFrameLinearIndependentStatement
import Definitions.hex_92.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapKillsCochainFrameStatement
import Definitions.hex_f7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapKernelSpannedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.BdFib
end GlobalTheory.BdFib


