-- Prove2me | solution 1 for GlobalTheory.UnApprox.tendsto_abv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:00:54.950048+00:00
-- url     : https://prove2.me/submissions/25d1330b-ffe7-45a6-bd4f-479c2cdb49c2

import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
variable {E : Type} [Field E] [NumberField E]
theorem _root_.solution {v : HeightOneSpectrum (𝓞 E)} {a : 𝓞 E} (ha : a ∈ v.asIdeal) (x : ℕ → 𝓞 E) :
    Tendsto (fun k => NumberField.HeightOneSpectrum.adicAbv E v ((x k * a ^ k : 𝓞 E) : E)) atTop (𝓝 0)  := by
  have hb := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have h1 : ∀ y : 𝓞 E, NumberField.HeightOneSpectrum.adicAbv E v (y : E) ≤ 1 := fun y =>
    IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_le_one (K := E) (v := v) (hb := hb) (r := y)
  have h2 : NumberField.HeightOneSpectrum.adicAbv E v (a : E) < 1 :=
    (IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) (v := v) (hb := hb) (r := a)).2 ha
  refine squeeze_zero (fun k => AbsoluteValue.nonneg _ _) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (AbsoluteValue.nonneg _ _) h2)
  push_cast
  rw [map_mul, map_pow]
  exact mul_le_of_le_one_left (pow_nonneg (AbsoluteValue.nonneg _ _) _) (h1 _)

