-- Prove2me | solution 1 for PositivityTheory.Xgp.per_diag.levi_diagonal_of_isPeriodChart
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:22:57.648429+00:00
-- url     : https://prove2.me/submissions/1c433e78-df74-4c19-b598-65d23b4102b8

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
import Theorems.hex_57.hex_ae.Thm_PositivityTheory_Xgp_per_diag_PerDiag_exists_cell_coords
import Theorems.hex_c2.hex_d5.Thm_PositivityTheory_Xgp_per_diag_PerDiag_levi_of_cell
import Theorems.hex_5c.hex_4e.Thm_PositivityTheory_Xgp_per_diag_PerDiag_pairEquiv_fst_le
import Theorems.hex_93.hex_46.Thm_PositivityTheory_Xgp_per_diag_PerDiag_pairEquiv_lt_snd
import Theorems.hex_53.hex_37.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_add
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_congr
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

open Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory.Xgp.per_diag.PerDiag

set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

theorem solution :
    ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X)
      (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ), j ≤ N →
      ∀ (pot : Ψ × Fin N → LocPot X) (x : X) (V : Set X)
        (g : Ψ → X → Matrix (Fin N) (Fin N) ℂ),
      IsPeriodChart A j pot x V g → ∀ k, x ∈ (A.chart k).source →
      ∃ Lm : (Fin e → ℂ) →ₗ[ℂ] (Ψ × Pairs N → ℂ),
        (∀ p, ContDiffAt ℝ 2 ((pot p).φ x ∘ (A.chart k).symm) (A.chart k x)) ∧
        (∀ (p : Ψ × Fin N) v,
          levi ((pot p).φ x ∘ (A.chart k).symm) (A.chart k x) v =
            ∑ q : Pairs N, if q.1.1 ≤ p.2 ∧ p.2 < q.1.2
              then (1 / 2 : ℝ) * ‖Lm v (p.1, q)‖ ^ 2 else 0) ∧
        (IsFlagImmersionAt A g x → Function.Injective Lm) := by
  intro e X _ A Ψ _ _ N j hj pot x V g hP k hx
  classical
  rcases hP with ⟨hV, hxV, hHolo, hDom, hPot⟩
  let x0 : Fin e → ℂ := A.chart k x
  let gc : Ψ → (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ :=
    fun τ w => g τ ((A.chart k).symm w)
  have hxback : (A.chart k).symm x0 = x := (A.chart k).left_inv hx
  have hbase : x0 ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' V := by
    refine ⟨(A.chart k).map_source hx, ?_⟩
    simpa only [Set.mem_preimage, hxback] using hxV
  have hnear : ∀ᶠ w in 𝓝 x0, (A.chart k).symm w ∈ V :=
    ((A.chart k).tendsto_symm hx).eventually (hV.eventually_mem hxV)
  have hcoords (τ : Ψ) := PositivityTheory.Xgp.per_diag.PerDiag.exists_cell_coords hj (gc τ) x0
    (fun a b => hHolo τ a b k x0 hbase)
    (hnear.mono fun w hw => hDom τ ((A.chart k).symm w) hw)
  choose z hz hz0 hcorr hder using hcoords
  have hcorrPot (p : Ψ × Fin N) :
      PlurRe x0 (fun w => ((pot p).φ x ∘ (A.chart k).symm) w -
        stepPot N j p.2 (cellMat N (z p.1 w))) := by
    obtain ⟨G, hG, hEq⟩ := hPot p
    have hreal : PlurRe x0 (fun w => (G ((A.chart k).symm w)).re) := by
      exact ⟨fun w => G ((A.chart k).symm w), hG k x0 hbase, Filter.EventuallyEq.rfl⟩
    apply ((hcorr p.1 p.2).add hreal).congr
    filter_upwards [hnear] with w hw
    change (pot p).φ x ((A.chart k).symm w) -
        stepPot N j p.2 (cellMat N (z p.1 w)) =
      (stepPot N j p.2 (g p.1 ((A.chart k).symm w)) -
        stepPot N j p.2 (cellMat N (z p.1 w))) + (G ((A.chart k).symm w)).re
    rw [hEq _ hw]
    ring
  have hLev (p : Ψ × Fin N) :=
    PositivityTheory.Xgp.per_diag.PerDiag.levi_of_cell hj p.2 (hz p.1) (hz0 p.1) (hcorrPot p)
  let Lm : (Fin e → ℂ) →ₗ[ℂ] (Ψ × Pairs N → ℂ) :=
    { toFun := fun v p => fderiv ℂ (z p.1) x0 v ((PositivityTheory.Xgp.per_diag.PerDiag.pairEquiv hj).symm p.2)
      map_add' := by
        intro v w
        funext p
        simp
      map_smul' := by
        intro c v
        funext p
        simp }
  refine ⟨Lm, ?_, ?_, ?_⟩
  · intro p
    exact (hLev p).1
  · intro p v
    rw [(hLev p).2 v]
    refine Fintype.sum_equiv (PositivityTheory.Xgp.per_diag.PerDiag.pairEquiv hj) _ _ ?_
    intro q
    simp [Lm, PositivityTheory.Xgp.per_diag.PerDiag.pairEquiv_fst_le, PositivityTheory.Xgp.per_diag.PerDiag.pairEquiv_lt_snd]
  · intro himm
    apply (injective_iff_map_eq_zero Lm).2
    intro v hv
    apply himm k hx v
    intro τ
    have hzero : fderiv ℂ (z τ) x0 v = 0 := by
      funext p
      have hh := congrFun hv (τ, PositivityTheory.Xgp.per_diag.PerDiag.pairEquiv hj p)
      simpa [Lm] using hh
    have htri := (hder τ v).mp hzero
    simpa only [gc, x0, (A.chart k).left_inv hx] using htri

