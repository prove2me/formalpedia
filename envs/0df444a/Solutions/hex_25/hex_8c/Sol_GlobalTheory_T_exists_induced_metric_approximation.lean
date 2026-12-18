-- Prove2me | solution 1 for GlobalTheory.T.exists_induced_metric_approximation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T07:09:19.604518+00:00
-- url     : https://prove2.me/submissions/6d9a0baf-46e0-4153-90c0-202bbe53e552

import Mathlib
import Definitions.hex_90.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInducedMetricApproximation
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInducedMetricApproximationStatement
import Theorems.hex_ec.hex_5c.Thm_GlobalTheory_ApproxModel_approx_induced
import Theorems.hex_fb.hex_9e.Thm_GlobalTheory_ClassSumCompare_approx
import Theorems.hex_a4.hex_08.Thm_GlobalTheory_CoverComb_approx
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.TrueGeo GlobalTheory.ArInt ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ProjVar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → 2 < D.R.f * (O.N - 1) →
    ∀ (A : SlopeTestRemainingChoices O.Y) (T : Real0 O.Y) (H : Ht O.Y), O.Reads A T H → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ L ∈ approx A s₀, ∀ c : O.s.Comp,
      ∃ (M : TrueGeo.Model (O.var c)) (L' : HermLB M.p) (k : ℕ+) (cf : HeightOneSpectrum (𝓞 D.what₂.LL) → ℝ),
        (L c).Induced M L' k cf := by
  first | exact @GlobalTheory.ApproxModel.approx_induced | exact GlobalTheory.ApproxModel.approx_induced | (intros; apply GlobalTheory.ApproxModel.approx_induced <;> assumption)
end _root_.GlobalTheory.T
