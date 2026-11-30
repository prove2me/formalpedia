-- Prove2me | Definitions.hex_03.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydisc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydisc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:29:14.892717+00:00
-- url     : https://prove2.me/theorems/032c8d5e-07ea-4aec-ade3-99e075bb8a9f
-- title:
--   Normal Section Smooth Polydisc
-- statement:
--   Definitions and structural lemmas for Normal Section Smooth Polydisc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalSectionSmoothPolydisc.lean

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoordStatement
import Definitions.hex_7f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZeroStatement
import Definitions.hex_9e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
namespace GlobalTheory.SecFactor
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end GlobalTheory.SecFactor


