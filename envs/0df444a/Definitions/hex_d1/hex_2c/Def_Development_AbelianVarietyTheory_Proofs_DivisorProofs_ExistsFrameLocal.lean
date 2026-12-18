-- Prove2me | Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameLocal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:16:42.652834+00:00
-- url     : https://prove2.me/theorems/d12cd472-6496-5e66-9e20-c89e37733102
-- title:
--   Exists Frame Local
-- statement:
--   Definitions and structural lemmas for Exists Frame Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameLocal.lean

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionOfFrameIsFrameStatement
import Definitions.hex_d9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprMapOfBasis
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelRight
import Definitions.hex_32.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombAtGSubIff
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentOfChartFrameStatement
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.ChainPts.SummandLat
end GlobalTheory.ChainPts.SummandLat
end


