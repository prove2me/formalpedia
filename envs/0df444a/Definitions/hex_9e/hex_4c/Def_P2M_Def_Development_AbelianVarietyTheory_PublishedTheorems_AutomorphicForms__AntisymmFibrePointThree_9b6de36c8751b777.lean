-- Prove2me | Definitions.hex_9e.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointThree_9b6de36c8751b777
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointThree_9b6de36c8751b777
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:04:56.410002+00:00
-- url     : https://prove2.me/theorems/9e4cb558-cbc7-53cd-a996-d55f5ad5addb
-- title:
--   Antisymm Fibre Point Three
-- statement:
--   Definitions and structural lemmas for Antisymm Fibre Point Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AntisymmFibrePointThree.lean

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Definitions.hex_8f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGradedLineDivisorsFullFlag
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open scoped Matrix ComplexOrder
namespace GlobalTheory.GoodMetric.Model
def fsGram (v : V 1) : Mat (fun _ : Unit => 1) ℂ := fun _ => Matrix.of fun _ _ => (((1 + ‖v‖ ^ 2)⁻¹ : ℝ) : ℂ)
end GlobalTheory.GoodMetric.Model


