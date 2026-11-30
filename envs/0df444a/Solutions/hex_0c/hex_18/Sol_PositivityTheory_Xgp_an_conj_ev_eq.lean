-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.ev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:13:29.015334+00:00
-- url     : https://prove2.me/submissions/52be5a95-9da6-4dc9-bf19-f09c866ded28

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_22.hex_b5.Thm_PositivityTheory_Xgp_an_conj_cj_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.an_conj
theorem _root_.solution {A : FinHolAtlas e X} {c : X → X} (hc : Continuous c) (g : X → ℝ) (j k : Fin A.n)
    {t : Fin e → ℂ} (ht : t ∈ (A.chart j).target) (hk : c ((A.chart j).symm t) ∈ (A.chart k).source) :
    (g ∘ c ∘ (A.chart j).symm) =ᶠ[𝓝 t]
      ((g ∘ (A.chart k).symm) ∘ cj e) ∘ fun z => star (A.chart k (c ((A.chart j).symm z))) := by
  have hm : (A.chart j).target ∩ (A.chart j).symm ⁻¹' (c ⁻¹' (A.chart k).source) ∈ 𝓝 t :=
    ((A.chart j).isOpen_inter_preimage_symm ((A.chart k).open_source.preimage hc)).mem_nhds ⟨ht, hk⟩
  filter_upwards [hm] with t' ht'
  simp only [Function.comp_apply, cj_apply, star_star, (A.chart k).left_inv ht'.2]
end PositivityTheory.Xgp.an_conj
