-- Prove2me | solution 1 for GlobalTheory.T.norm_uniformizer_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:28.146184+00:00
-- url     : https://prove2.me/submissions/8fd5983e-4ae1-49c2-b3d1-be874f264e2c

import Mathlib
import Definitions.hex_c7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUniformizerConstant
import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUniformizerConstantStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_ee.hex_57.Thm_GlobalTheory_unif_norm_indep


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (V : ValuationSubring F) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime], (p : F) ∈ V.nonunits → ∀ ϖ : V, Irreducible ϖ → ∃ r : ℝ, ∀ φ : V →+* 𝓞_ℂ_[p], ‖((φ ϖ : 𝓞_ℂ_[p]) : ℂ_[p])‖ = r := by
  first | exact @GlobalTheory.unif_norm_indep | exact GlobalTheory.unif_norm_indep | (intros; apply GlobalTheory.unif_norm_indep <;> assumption)
end _root_.GlobalTheory.T
