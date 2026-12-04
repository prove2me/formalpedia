-- Prove2me | solution 2 for PositivityTheory.Xgp.per_diag.levi_diagonal_of_isPeriodChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:32:08.350364+00:00
-- url     : https://prove2.me/submissions/96d9d7b3-2454-4883-aca9-7d1a605cebcd

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCellStatement
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_congr
import Theorems.hex_53.hex_37.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_add
import Theorems.hex_57.hex_ae.Thm_PositivityTheory_Xgp_per_diag_PerDiag_exists_cell_coords
import Theorems.hex_c2.hex_d5.Thm_PositivityTheory_Xgp_per_diag_PerDiag_levi_of_cell
import Theorems.hex_5c.hex_4e.Thm_PositivityTheory_Xgp_per_diag_PerDiag_pairEquiv_fst_le
import Theorems.hex_93.hex_46.Thm_PositivityTheory_Xgp_per_diag_PerDiag_pairEquiv_lt_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_diag
open PerDiag
namespace PositivityTheory.Xgp.per_diag
theorem _root_.solution :
    ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ), j ≤ N → ∀ (pot : Ψ × Fin N → LocPot X) (x : X) (V : Set X) (g : Ψ → X → Matrix (Fin N) (Fin N) ℂ), IsPeriodChart A j pot x V g → ∀ k, x ∈ (A.chart k).source → ∃ Lm : (Fin e → ℂ) →ₗ[ℂ] (Ψ × Pairs N → ℂ), (∀ p, ContDiffAt ℝ 2 ((pot p).φ x ∘ (A.chart k).symm) (A.chart k x)) ∧ (∀ (p : Ψ × Fin N) v, levi ((pot p).φ x ∘ (A.chart k).symm) (A.chart k x) v = ∑ q : Pairs N, if q.1.1 ≤ p.2 ∧ p.2 < q.1.2 then (1 / 2 : ℝ) * ‖Lm v (p.1, q)‖ ^ 2 else 0) ∧ (IsFlagImmersionAt A g x → Function.Injective Lm) := by
  intro e X _ A Ψ _ _ N j hj pot x V g hP k hx
  obtain ⟨hVo, hxV, hhol, hdom, hpot⟩ := hP
  have hz0t : A.chart k x ∈ (A.chart k).target := (A.chart k).map_source hx
  have hsx : (A.chart k).symm (A.chart k x) = x := (A.chart k).left_inv hx
  have hmem : A.chart k x ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' V :=
    ⟨hz0t, by simp only [Set.mem_preimage, hsx]; exact hxV⟩
  have hev : ∀ᶠ w in 𝓝 (A.chart k x), (A.chart k).symm w ∈ V := by
    have hc : ContinuousAt (A.chart k).symm (A.chart k x) := (A.chart k).continuousAt_symm hz0t
    exact hc.preimage_mem_nhds (by rw [hsx]; exact hVo.mem_nhds hxV)
  have hcell : ∀ τ : Ψ, ∃ z : (Fin e → ℂ) → Pairs N → ℂ, AnalyticAt ℂ z (A.chart k x) ∧
      z (A.chart k x) = 0 ∧
      (∀ i, PlurRe (A.chart k x) fun w =>
        stepPot N j i (g τ ((A.chart k).symm w)) - stepPot N j i (cellMat N (z w))) ∧
      ∀ v, fderiv ℂ z (A.chart k x) v = 0 ↔
        ((g τ ((A.chart k).symm (A.chart k x)))⁻¹ * Matrix.of fun a b =>
          fderiv ℂ (fun w => g τ ((A.chart k).symm w) a b) (A.chart k x) v).BlockTriangular id := by
    intro τ
    refine exists_cell_coords hj (fun w => g τ ((A.chart k).symm w)) (A.chart k x) (fun a b => ?_) ?_
    · exact hhol τ a b k (A.chart k x) hmem
    · filter_upwards [hev] with w hw
      exact hdom τ _ hw
  choose zc hzan hz0' hzpl hzker using hcell
  let Lm : (Fin e → ℂ) →ₗ[ℂ] (Ψ × Pairs N → ℂ) :=
    { toFun := fun v tq => fderiv ℂ (zc tq.1) (A.chart k x) v ((pairEquiv hj).symm tq.2)
      map_add' := by
        intro v w
        ext tq
        simp
      map_smul' := by
        intro c v
        ext tq
        simp }
  have hf : ∀ p : Ψ × Fin N, PlurRe (A.chart k x) fun w =>
      ((pot p).φ x ∘ (A.chart k).symm) w - stepPot N j p.2 (cellMat N (zc p.1 w)) := by
    intro p
    obtain ⟨G, hG, hGe⟩ := hpot p
    have h1 : PlurRe (A.chart k x) fun w => (G ((A.chart k).symm w)).re :=
      ⟨fun w => G ((A.chart k).symm w), hG k (A.chart k x) hmem, Filter.Eventually.of_forall fun _ => rfl⟩
    refine (h1.add (hzpl p.1 p.2)).congr ?_
    filter_upwards [hev] with w hw
    simp only [Function.comp_apply, hGe _ hw]
    ring
  refine ⟨Lm, fun p => (levi_of_cell hj p.2 (hzan p.1) (hz0' p.1) (hf p)).1, ?_, ?_⟩
  · intro p v
    rw [(levi_of_cell hj p.2 (hzan p.1) (hz0' p.1) (hf p)).2 v]
    refine Eq.trans ?_ ((pairEquiv hj).sum_comp _)
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, pairEquiv_fst_le,
      pairEquiv_lt_snd]
  · intro himm
    refine (injective_iff_map_eq_zero Lm).2 fun v hv => ?_
    refine himm k hx v fun τ => ?_
    have hz : fderiv ℂ (zc τ) (A.chart k x) v = 0 := by
      ext q
      have := congrFun hv (τ, pairEquiv hj q)
      simpa [Lm] using this
    have := (hzker τ v).1 hz
    rwa [hsx] at this
end PositivityTheory.Xgp.per_diag
