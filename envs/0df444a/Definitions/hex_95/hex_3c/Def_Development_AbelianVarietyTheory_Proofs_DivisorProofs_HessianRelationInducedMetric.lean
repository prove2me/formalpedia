-- Prove2me | Definitions.hex_95.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationInducedMetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationInducedMetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:13:47.205693+00:00
-- url     : https://prove2.me/theorems/953c7357-f849-5b72-af94-d3b084646d1e
-- title:
--   Hessian Relation Induced Metric
-- statement:
--   Definitions and structural lemmas for Hessian Relation Induced Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HessianRelationInducedMetric.lean

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_aa.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjective
import Definitions.hex_52.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralMultipleExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.ChartGlue
namespace GlobalTheory.Mean4O.HessInd
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {V : Cover Y}
end GlobalTheory.Mean4O.HessInd


