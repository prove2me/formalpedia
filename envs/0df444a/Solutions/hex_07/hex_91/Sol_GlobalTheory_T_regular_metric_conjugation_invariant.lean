-- Prove2me | solution 1 for GlobalTheory.T.regular_metric_conjugation_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:55:35.793436+00:00
-- url     : https://prove2.me/submissions/81e31d92-85f4-4144-89c6-25f1f54e8d9b

import Mathlib
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariant
import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_71.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariantStatement
import Theorems.hex_d1.hex_d0.Thm_GlobalTheory_Mean4O_Setup_reg_conj
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Setup D), O.Core → ∀ (c : O.s.Comp) (σ σ' : D.what₂.LL →+* ℂ) (u : D.what₂.Tau → Fin O.N → ℝ) (t : ℝ) (y : Pts (O.var c) σ) (y' : Pts (O.var c) σ'), y'.1 = spMap (starRingEnd ℂ) ≫ y.1 → O.met.reg c σ' u t y' = O.met.reg c σ u t y := by
  first | exact @GlobalTheory.Mean4O.Setup.reg_conj | exact GlobalTheory.Mean4O.Setup.reg_conj | (intros; apply GlobalTheory.Mean4O.Setup.reg_conj <;> assumption)
end _root_.GlobalTheory.T
