-- Prove2me | Definitions.hex_85.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatSymbolRegularOnSectionNonvanishingLocus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatSymbolRegularOnSectionNonvanishingLocus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:29:40.161291+00:00
-- url     : https://prove2.me/theorems/855445fe-4b8a-50ef-aa17-fb55339b2e35
-- title:
--   Heat Symbol Regular On Section Nonvanishing Locus
-- statement:
--   Definitions and structural lemmas for Heat Symbol Regular On Section Nonvanishing Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatSymbolRegularOnSectionNonvanishingLocus.lean

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueEqQuotientSectionByPowerAtFieldStatement
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeatLoc
variable {F : Type} [Field F]
def derivationBracketSum {n : ℕ} (δ : Fin n → Derivation ℤ F F) (Λ : Matrix (Fin n) (Fin n) F) (x y : F) : F :=
  ∑ a, ∑ e, Λ a e * δ a x * (x * δ e y - y * δ e x)
end GlobalTheory.HeatLoc
namespace GlobalTheory.HeatLoc
end GlobalTheory.HeatLoc


