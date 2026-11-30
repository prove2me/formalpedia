-- Prove2me | solution 1 for WlocSk.AQ.wcoef_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:29:29.351716+00:00
-- url     : https://prove2.me/submissions/023b240b-cdef-452d-a0d6-9385eba6351b

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_42.hex_09.Thm_WlocSk_AQ_opn_continuous
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_91.hex_0f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_of
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_8b.hex_76.Thm_WlocSk_Grp_continuous_of
import Theorems.hex_b9.hex_92.Thm_WlocSk_Grp_measurableSet_Gr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
namespace WlocSk.AQ
theorem _root_.solution (hσ : IsURepOn (Gr k r) σ) (w' w : H) {e : ℝ} (he : 0 ≤ e) :
    Measurable (wcoef σ w' w e) := by
  have h1 : ContinuousOn (fun y : Formalism.QuantumDeterminants.Mt k r => σ (Matrix.of y) w) {y | Matrix.of y ∈ Gr k r} :=
    (hσ.2.2 w).comp Grp.continuous_of.continuousOn (fun y hy => hy)
  have h2 := ContinuousOn.inner (𝕜 := ℂ) (continuousOn_const (c := w')) h1
  have h3 : ContinuousOn (fun y : Formalism.QuantumDeterminants.Mt k r => opn (Matrix.of y) ^ e) {y | Matrix.of y ∈ Gr k r} :=
    ((opn_continuous.comp Grp.continuous_of).continuousOn).rpow_const (fun _ _ => Or.inr he)
  have hc := ENNReal.continuous_ofReal.comp_continuousOn (h2.norm.mul h3)
  have hm := ContinuousOn.measurable_piecewise hc (continuous_const (y := (0 : ℝ≥0∞))).continuousOn
    Grp.measurableSet_Gr
  have heq : wcoef σ w' w e = {y : Formalism.QuantumDeterminants.Mt k r | Matrix.of y ∈ Gr k r}.piecewise
      (ENNReal.ofReal ∘ ((fun x => ‖⟪w', σ (Matrix.of x) w⟫_ℂ‖) * fun y => opn (Matrix.of y) ^ e))
      (fun _ => 0) := by
    funext y
    by_cases hy : y ∈ {y : Formalism.QuantumDeterminants.Mt k r | Matrix.of y ∈ Gr k r}
    · rw [Set.piecewise_eq_of_mem _ _ _ hy]; unfold wcoef; rw [Set.indicator_of_mem hy]; rfl
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy]; unfold wcoef; rw [Set.indicator_of_notMem hy]
  rw [heq]
  exact hm
end WlocSk.AQ
