-- Prove2me | solution 1 for GlobalTheory.T.norms_unit_rescaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:55:40.185612+00:00
-- url     : https://prove2.me/submissions/b9bba195-823c-41ee-bea9-46455ca0c487

import Mathlib
import Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsUnitRescaling
import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_92.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsUnitRescalingStatement
import Theorems.hex_f3.hex_e5.Thm_GlobalTheory_CoverNorm_norms_mul_unit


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
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (L : HermLB V.p) (f : Y.X → Y.Fn) (a : ∀ σ : F →+* ℂ, Pts Y σ → ℝ) (l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ) (c : Y.X → Y.Fn), (∀ x, UnitAt x (c x)) → Norms V L f a l → Norms V L (fun x => c x * f x) (fun σ y => Real.log ‖ratVal (c (under y)) y‖ + a σ y) (fun v e y => Real.log (e.w (valAt y.1 (c (below y.1)))) + l v e y) := by
  first | exact @GlobalTheory.CoverNorm.norms_mul_unit | exact GlobalTheory.CoverNorm.norms_mul_unit | (intros; apply GlobalTheory.CoverNorm.norms_mul_unit <;> assumption)
end _root_.GlobalTheory.T
