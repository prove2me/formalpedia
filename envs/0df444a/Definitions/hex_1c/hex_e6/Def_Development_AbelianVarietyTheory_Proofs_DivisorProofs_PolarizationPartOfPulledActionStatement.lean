-- Prove2me | Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartOfPulledActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartOfPulledActionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:58:31.471525+00:00
-- url     : https://prove2.me/theorems/1ce6f3d7-b70a-5eb8-a166-7e38186fd679
-- title:
--   Polarization Part Of Pulled Action Statement
-- statement:
--   Definitions and structural lemmas for Polarization Part Of Pulled Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationPartOfPulledActionStatement.lean

import Mathlib
import Definitions.hex_f8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPartOfPulledAction
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory


