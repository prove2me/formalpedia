-- Prove2me | solution 2 for GlobalTheory.UnApprox.tendsto_abv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:11:18.177823+00:00
-- url     : https://prove2.me/submissions/3a584f61-dc20-448a-b32e-2b9793dc38f1

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence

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
namespace GlobalTheory.UnApprox
theorem _root_.solution {v : HeightOneSpectrum (𝓞 E)} {a : 𝓞 E} (ha : a ∈ v.asIdeal) (x : ℕ → 𝓞 E) :
    Tendsto (fun k => NumberField.HeightOneSpectrum.adicAbv E v ((x k * a ^ k : 𝓞 E) : E)) atTop (𝓝 0) := by
  have hb := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hle : ∀ c : 𝓞 E, NumberField.HeightOneSpectrum.adicAbv E v (c : E) ≤ 1 := fun c =>
    IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_le_one (K := E) v hb c
  have hq1 : NumberField.HeightOneSpectrum.adicAbv E v (a : E) < 1 :=
    (IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v hb a).2 ha
  have hq0 : 0 ≤ NumberField.HeightOneSpectrum.adicAbv E v (a : E) := AbsoluteValue.nonneg _ _
  refine squeeze_zero (fun k => AbsoluteValue.nonneg _ _) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  push_cast
  rw [map_mul, map_pow]
  calc _ ≤ 1 * NumberField.HeightOneSpectrum.adicAbv E v (a : E) ^ k :=
        mul_le_mul_of_nonneg_right (hle _) (pow_nonneg hq0 k)
    _ = _ := _root_.one_mul _
end GlobalTheory.UnApprox
