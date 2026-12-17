-- Prove2me | Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernDensityFrameIndepChartJacobianFactor
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernDensityFrameIndepChartJacobianFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:23:21.138356+00:00
-- url     : https://prove2.me/theorems/55db2023-21a4-5931-9eb1-40213a300023
-- title:
--   Chern Density Frame Indep Chart Jacobian Factor
-- statement:
--   Definitions and structural lemmas for Chern Density Frame Indep Chart Jacobian Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernDensityFrameIndepChartJacobianFactor.lean

import Mathlib
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopChernDensityInvariantHolomorphicFrameChange
import Definitions.hex_76.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopChartIndependent
import Definitions.hex_ff.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicInvertibleFrameCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped Matrix
open scoped ComplexOrder
namespace GlobalTheory.GoodMetric
variable {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {ι : Type} {m : ι → ℕ} {E : Fr (ratOf X) m 0}
  {O : X.X.Opens} {H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ}
end GlobalTheory.GoodMetric


