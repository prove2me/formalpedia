-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.RootNum.exists_lim_arMono
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:40:54.514624+00:00
-- url     : https://prove2.me/submissions/93b81691-49c9-41d1-8a6e-d0bc9be69c8e

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FunctionalProductLinearFormsStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreement
import Theorems.hex_44.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_exists_word
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Top_RootNum_word_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.RootNum
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
variable (M : RootModel Ψ N) (II : IntersectionSystem)
variable {M II} {S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))} {n : ℕ}
theorem solution (hL : ReciprocityTheory.ChartRestriction.G.AI.I2.MetricLocalStatement)
    (hII : IsFullIntersectionSystem II) (R : RealTie M S n)
    (hconv : ∀ w, Tendsto (fun t => R.Re.num II t w) (𝓝[>] 0) (𝓝 (R.Re.limNum II w)))
    (h0 : 0 < S.t₀) (m : Option (Ψ × Fin N) →₀ ℕ) :
    ∃ L, Tendsto (fun t => M.arMono II t m) (𝓝[>] 0) (𝓝 L) := by
  by_cases hm : m.degree = dimFl Ψ N + 1
  · obtain ⟨w, hw⟩ := exists_word (ι := M.ι) m hm
    have hdeg : (R.Re.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.Re.deg_pos.ne'
    have h1 : Tendsto (fun t => PB.polar (dimFl Ψ N + 1) (fun v => (R.Re.deg : ℝ) * R.Re.num II t v)
          (fun r a => (rootC (w r) a : ℝ)) / ((M.δ : ℝ) * (M.kA : ℝ) ^ m none)) (𝓝[>] 0)
        (𝓝 (PB.polar (dimFl Ψ N + 1) (fun v => (R.Re.deg : ℝ) * R.Re.limNum II v)
          (fun r a => (rootC (w r) a : ℝ)) / ((M.δ : ℝ) * (M.kA : ℝ) ^ m none))) := by
      refine Tendsto.div_const ?_ _
      simp only [PB.polar]
      exact tendsto_finset_sum _ fun v _ => ((hconv v).const_mul _).const_mul _
    refine ⟨_, h1.congr' ?_⟩
    filter_upwards [Ioc_mem_nhdsGT h0] with t ht
    have e : (fun v => (R.Re.deg : ℝ) * R.Re.num II t v) =
        fun v => II M.K M.ι M.P (dimFl Ψ N + 1) fun r => R.Re.line (v r) t := by
      funext v
      rw [PB.Realis.num]
      field_simp
    rw [RootModel.arMono, if_pos hm, hw, word_eq hL II hII R t ht.1 ht.2, e]
  · refine ⟨0, ?_⟩
    simp only [RootModel.arMono, if_neg hm]
    exact tendsto_const_nhds
