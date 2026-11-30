-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.exact_points_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:37:28.478003+00:00
-- url     : https://prove2.me/submissions/82fc1d15-d2c8-49f6-9028-f2cb4be70cfa

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_73.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationBijectiveDegreeOne
import Definitions.hex_c0.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFunctionAnalyticOnChart
import Definitions.hex_0a.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticAtHolomorphicComposition
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6b.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFirst
import Theorems.hex_14.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_finTail
import Theorems.hex_32.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_minorIJ_of_entries
import Theorems.hex_a2.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_flagAt_entry
import Theorems.hex_d1.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_sameOrbit_basePart
import Theorems.hex_e2.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_coord_ne_zero_of_X_notMem
import Theorems.hex_95.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_exists_normalised_exact
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_comp_of_holo_in_charts
import Theorems.hex_2d.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_analyticAt_valAt_lift_family
import Theorems.hex_de.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_realis_bijective_of_degree_one
import Theorems.hex_e7.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_valAt_eq_of_sameOrbit
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a ca cb : Fin N) (X : Type) (q : Fin 2 → X → FA.S.X) (Un : Set (Fin d → ℂ)) (Gn : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (ΦYn : (Fin (d + 1) → ℂ) → FA.S.X) (ΦWn : (Fin (d + 2) → ℂ) → X) (l : Fin BM.q) (H : Ψ → (Fin d → ℂ) → Matrix (Fin N) (Fin N) ℂ) (bp : (Fin d → ℂ) → BM.Rb.X), IsOpen Un → IsFibreData FA τ a ca cb q Un Gn ΦYn ΦWn l H bp → ∃ zex : (Fin (d + 1) → ℂ) → (Σ k, ι k) → ℂ, (∀ q', AnalyticOnNhd ℂ (fun u => zex u q') {u : Fin (d + 1) → ℂ | Fin.tail u ∈ Un}) ∧ ∀ u : Fin (d + 1) → ℂ, Fin.tail u ∈ Un → zex u ∈ mcPts (mCoordIdeal y) ∧ ∀ x₀, FA.Re.π x₀ = ΦYn u → SameOrbit (FA.Re.R.lift x₀ x₀) (zex u) ∧ SameOrbit (basePart M.blk (zex u)) (BM.Rb.lift (bp (Fin.tail u)) (bp (Fin.tail u))) ∧ ∀ τ' i, M.ExactAt (BM.F l) (τ', i) (zex u) (flagAt H τ ca cb (u 0) (Fin.tail u) τ') := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA τ a ca cb X q Un Gn ΦYn ΦWn l H bp hUn hD
  obtain ⟨hH, hbc, hba, hbp, -, hex, -⟩ := hD
  have hbij := realis_bijective_of_degree_one K ι (d + 1) _ FA.S _ FA.Re FA.deg_one FA.br_empty
  have hyh : IsMultiHomogIdeal (mCoordIdeal y) :=
    GroundTheory.Heights₂.Heights.CoordinateConeArithVar.isMultiHomogIdeal y
  have key : ∀ u : Fin (d + 1) → ℂ, Fin.tail u ∈ Un → ∃ z : (Σ k, ι k) → ℂ,
      z ∈ mcPts (mCoordIdeal y) ∧ (∀ x₀, FA.Re.π x₀ = ΦYn u → SameOrbit (FA.Re.R.lift x₀ x₀) z) ∧
      SameOrbit (basePart M.blk z) (BM.Rb.lift (bp (Fin.tail u)) (bp (Fin.tail u))) ∧
      (∀ τ' i, M.ExactAt (BM.F l) (τ', i) z (flagAt H τ ca cb (u 0) (Fin.tail u) τ')) ∧
      ∀ k, basePart M.blk z ⟨k, (BM.F l).c k⟩ = 1 := by
    intro u hu
    obtain ⟨x₀, hx₀⟩ := hbij.2 (ΦYn u)
    obtain ⟨z₀, ho, hb, he⟩ := hex u hu x₀ hx₀
    have hgood := BM.good l _ (hbp _ hu).1.1
    have hne : ∀ k : NonPluckerBlocks M.blk, z₀ ⟨k.1, (BM.F l).c k⟩ ≠ 0 := by
      intro k
      obtain ⟨c, hc, hcz⟩ := hb
      have h1 := congrFun hcz ⟨k, (BM.F l).c k⟩
      have h2 : basePart M.blk z₀ ⟨k, (BM.F l).c k⟩ = z₀ ⟨k.1, (BM.F l).c k⟩ := rfl
      rw [← h2, h1]
      exact mul_ne_zero (hc k) (coord_ne_zero_of_X_notMem (hgood.1 k))
    obtain ⟨z, hz, hn, hz'⟩ := exists_normalised_exact (BM.F l) z₀ _ hne he
    refine ⟨z, ?_, ?_, ?_, hz', hn⟩
    · exact mem_mcPts_of_sameOrbit hyh (orbit_symm (orbit_trans ho hz))
        (FA.Re.R.mem x₀ x₀ (FA.Re.R.mem_U x₀))
    · intro x₁ hx₁
      obtain rfl := hbij.1 (hx₁.trans hx₀.symm)
      exact orbit_trans ho hz
    · exact orbit_trans (orbit_symm (sameOrbit_basePart M.blk hz)) hb
  choose! zex hz using key
  refine ⟨zex, ?_, fun u hu => ⟨(hz u hu).1, fun x₀ hx =>
    ⟨(hz u hu).2.1 x₀ hx, (hz u hu).2.2.1, (hz u hu).2.2.2.1⟩⟩⟩
  rintro ⟨k, m⟩ u₀ hu₀
  have hu₀' : (Fin.tail u₀ : Fin d → ℂ) ∈ Un := hu₀
  have htail : Tendsto (fun u : Fin (d + 1) → ℂ => (Fin.tail u : Fin d → ℂ)) (𝓝 u₀) (𝓝 (Fin.tail u₀)) :=
    (analyticAt_finTail u₀).continuousAt
  have hevU : ∀ᶠ u : Fin (d + 1) → ℂ in 𝓝 u₀, (Fin.tail u : Fin d → ℂ) ∈ Un := htail (hUn.mem_nhds hu₀')
  have hgood₀ := BM.good l _ (hbp _ hu₀').1.1
  by_cases hk : ∃ p, M.blk p = some k
  · obtain ⟨p, hp⟩ := hk
    have hval : ∀ s, RegAt M.x (mCoordIdeal (BM.Rb.lift (bp (Fin.tail u₀)) (bp (Fin.tail u₀)))) s →
        AnalyticAt ℂ (fun u : Fin (d + 1) → ℂ => valAt M.x s (BM.Rb.lift (bp (Fin.tail u)) (bp (Fin.tail u)))) u₀ :=
      fun s hs => (analyticAt_valAt_lift_family (NonPluckerBlocks M.blk) (baseIdx ι M.blk) M.Ω M.x s d n BM.Rb Un bp (Fin.tail u₀)
        hUn hu₀' hbc hba hs).comp (analyticAt_finTail u₀)
    have hsum : AnalyticAt ℂ (fun u : Fin (d + 1) → ℂ => ∑ I,
        valAt M.x ((BM.F l).u ⟨k, m⟩ I) (BM.Rb.lift (bp (Fin.tail u)) (bp (Fin.tail u))) *
          minorIJ (flagAt H τ ca cb (u 0) (Fin.tail u) p.1) I (stepCols N j p.2)) u₀ :=
      Finset.analyticAt_fun_sum _ fun I _ => (hval _ ((hgood₀.2.1 _ I).1)).mul
        (analyticAt_minorIJ_of_entries _ _ (analyticAt_flagAt_entry H τ ca cb p.1 u₀
          (fun τ'' r s => hH τ'' r s _ hu₀')) _ _)
    refine hsum.congr ?_
    filter_upwards [hevU] with u hu
    obtain ⟨-, -, hb, he, -⟩ := hz u hu
    rw [(he p.1 p.2).2 k hp m]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [valAt_eq_of_sameOrbit (NonPluckerBlocks M.blk) (baseIdx ι M.blk) M.Ω M.x _ _ _ (BM.Rb.mem _ _ (BM.Rb.mem_U _))
      (orbit_symm hb)]
  · have hkb : ∀ p, M.blk p ≠ some k := fun p hp => hk ⟨p, hp⟩
    set kb : NonPluckerBlocks M.blk := ⟨k, hkb⟩ with hkb'
    set b₀ := bp (Fin.tail u₀) with hb₀
    have hlift : ∀ q : Σ k, baseIdx ι M.blk k,
        AnalyticAt ℂ (fun u : Fin (d + 1) → ℂ => BM.Rb.lift b₀ (bp (Fin.tail u)) q) u₀ :=
      fun q => (analyticAt_comp_of_holo_in_charts d n BM.Rb.X BM.Rb.A Un bp (Fin.tail u₀) (BM.Rb.U b₀)
        (fun x => BM.Rb.lift b₀ x q) hUn hu₀' hbc hba (BM.Rb.isOpen_U _) (BM.Rb.mem_U _)
        (BM.Rb.holo b₀ q)).comp (analyticAt_finTail u₀)
    have hden : BM.Rb.lift b₀ (bp (Fin.tail u₀)) ⟨kb, (BM.F l).c kb⟩ ≠ 0 :=
      coord_ne_zero_of_X_notMem (hgood₀.1 kb)
    refine ((hlift ⟨kb, m⟩).div (hlift ⟨kb, (BM.F l).c kb⟩) hden).congr ?_
    have hca : ContinuousAt bp (Fin.tail u₀) := hbc.continuousAt (hUn.mem_nhds hu₀')
    filter_upwards [hevU, htail (hca ((BM.Rb.isOpen_U b₀).mem_nhds (BM.Rb.mem_U b₀)))] with u hu hbu
    obtain ⟨-, -, hb, -, hn⟩ := hz u hu
    obtain ⟨c, hc, hcz⟩ := orbit_trans hb (BM.Rb.compat (bp (Fin.tail u)) b₀ (bp (Fin.tail u)) ⟨BM.Rb.mem_U _, hbu⟩)
    have h1 : c kb * BM.Rb.lift b₀ (bp (Fin.tail u)) ⟨kb, (BM.F l).c kb⟩ = 1 := by
      rw [← hn kb, hcz]
    have h2 : zex u ⟨k, m⟩ = c kb * BM.Rb.lift b₀ (bp (Fin.tail u)) ⟨kb, m⟩ := congrFun hcz ⟨kb, m⟩
    have h3 : BM.Rb.lift b₀ (bp (Fin.tail u)) ⟨kb, (BM.F l).c kb⟩ ≠ 0 := right_ne_zero_of_mul_eq_one h1
    show BM.Rb.lift b₀ (bp (Fin.tail u)) ⟨kb, m⟩ / BM.Rb.lift b₀ (bp (Fin.tail u)) ⟨kb, (BM.F l).c kb⟩ = zex u ⟨k, m⟩
    rw [h2, div_eq_iff h3]
    linear_combination (-(BM.Rb.lift b₀ (bp (Fin.tail u)) ⟨kb, m⟩)) * h1
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
