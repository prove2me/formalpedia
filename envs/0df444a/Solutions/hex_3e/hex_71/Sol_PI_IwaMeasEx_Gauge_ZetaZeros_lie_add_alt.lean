-- Prove2me | solution 1 for PI.IwaMeasEx.Gauge.ZetaZeros.lie_add_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:43:09.544907+00:00
-- url     : https://prove2.me/submissions/9feb4dc4-7ec7-4925-a170-f5ce3b7f55e7

import Definitions.hex_7e.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfSteps
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Theorems.hex_a8.hex_35.Thm_PI_IwaMeasEx_Gauge_ZetaZeros_trotter_mat
import Theorems.hex_cf.hex_22.Thm_PI_IwaMeasEx_Gauge_ZetaZeros_uMat_powA
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Gauge PI.IwaMeasEx.Gauge.ZetaZeros
open Filter Topology Formalism.MainNotions.S
namespace PI.IwaMeasEx.Gauge.ZetaZeros
theorem _root_.solution : LieAdd := by
  intro n ε K hK X hX Y hY t
  have hX' : ∀ s : ℝ, ∃ h ∈ K, uMat h = NormedSpace.exp ((s : ℂ) • X) := hX
  have hY' : ∀ s : ℝ, ∃ h ∈ K, uMat h = NormedSpace.exp ((s : ℂ) • Y) := hY
  choose h1 hh1 e1 using fun k : ℕ => hX' (t / k)
  choose h2 hh2 e2 using fun k : ℕ => hY' (t / k)
  have hs : ∀ (k : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ), ((t / k : ℝ) : ℂ) • Z = (k : ℝ)⁻¹ • ((t : ℂ) • Z) := by
    intro k Z
    rw [← smul_assoc, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_eq_div]
  set g : ℕ → Formalism.REAL.UJ ε := fun k => (h1 k * h2 k) ^ k with hg
  have hgK : ∀ k, g k ∈ K := fun k => K.pow_mem (K.mul_mem (hh1 k) (hh2 k)) k
  have hu : ∀ k : ℕ, (NormedSpace.exp ((k : ℝ)⁻¹ • ((t : ℂ) • X)) *
      NormedSpace.exp ((k : ℝ)⁻¹ • ((t : ℂ) • Y))) ^ k = uMat (g k) := by
    intro k
    rw [hg, uMat_powA, ← hs, ← hs, ← e1, ← e2]
    rfl
  have hT := (trotter_mat ((t : ℂ) • X) ((t : ℂ) • Y)).congr hu
  have hemb := (Formalism.REAL.isClosedEmbeddingMatrix n ε).1
  have hmem : NormedSpace.exp ((t : ℂ) • X + (t : ℂ) • Y) ∈
      Set.range (fun g : Formalism.REAL.UJ ε => ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) :=
    hemb.isClosed_range.mem_of_tendsto hT (Eventually.of_forall fun k => ⟨g k, rfl⟩)
  obtain ⟨g0, hg0⟩ := hmem
  have hlim : Tendsto g atTop (𝓝 g0) := by
    rw [hemb.toIsEmbedding.toIsInducing.tendsto_nhds_iff]
    have hg0' : uMat g0 = NormedSpace.exp ((t : ℂ) • X + (t : ℂ) • Y) := hg0
    show Tendsto (fun k => uMat (g k)) atTop (𝓝 (uMat g0))
    rw [hg0']
    exact hT
  refine ⟨g0, hK.mem_of_tendsto hlim (Eventually.of_forall hgK), ?_⟩
  rw [smul_add]
  exact hg0
end PI.IwaMeasEx.Gauge.ZetaZeros
