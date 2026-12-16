-- Prove2me | Definitions.hex_ab.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorLbPowMonoOfGeneratedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorLbPowMonoOfGeneratedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:18:05.33154+00:00
-- url     : https://prove2.me/theorems/ab8d4fd9-be86-5abb-943b-c0ff603964ab
-- title:
--   Is Ample Tensor Lb Pow Mono Of Generated Statement
-- statement:
--   Definitions and structural lemmas for Is Ample Tensor Lb Pow Mono Of Generated Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAmpleTensorLbPowMonoOfGeneratedStatement.lean

import Mathlib
import Definitions.hex_f1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorLbPowMonoOfGenerated
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


