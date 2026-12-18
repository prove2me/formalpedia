-- Prove2me | solution 1 for PersuasionStopping.weak_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:03:26.86858+00:00
-- url     : https://prove2.me/submissions/befb61aa-bc02-4958-a108-dbc7f7d0c329

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.Model
variable {Θ : Type} [Fintype Θ] (M : Model Θ)

lemma lagrangian_ge_of_OCC {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.OCC f) {Λ : Measure ℝ}
    (hΛ : M.IsMultiplier Λ) : ∫ p, M.V p.1 p.2 ∂f ≤ M.lagrangian f Λ := by
  unfold lagrangian
  have : 0 ≤ ∫ t, M.slack f t ∂Λ := by
    apply integral_nonneg_of_ae
    have h0 : ∀ᵐ t ∂Λ, t ∈ M.Tint := by
      rw [ae_iff]; simpa [Set.compl_def] using hΛ.2
    filter_upwards [h0] with t ht using hf t ht
  linarith

lemma isMultiplier_zero : M.IsMultiplier 0 := ⟨inferInstance, by simp⟩

lemma lagrangian_zero (f : Measure ((Θ → ℝ) × ℝ)) : M.lagrangian f 0 = ∫ p, M.V p.1 p.2 ∂f := by
  simp [lagrangian]

lemma innerInf_eq_of_OCC {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.OCC f) :
    M.innerInf f = ((∫ p, M.V p.1 p.2 ∂f : ℝ) : EReal) := by
  apply le_antisymm
  · unfold innerInf
    exact (iInf₂_le (0 : Measure ℝ) M.isMultiplier_zero).trans (by rw [lagrangian_zero])
  · unfold innerInf
    exact le_iInf₂ fun Λ hΛ => EReal.coe_le_coe_iff.2 (M.lagrangian_ge_of_OCC hf hΛ)

lemma innerInf_bot_of_not_OCC {f : Measure ((Θ → ℝ) × ℝ)} (hf : ¬ M.OCC f) :
    M.innerInf f = ⊥ := by
  unfold OCC at hf; push Not at hf
  obtain ⟨t, ht, hneg⟩ := hf
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  set E := ∫ p, M.V p.1 p.2 ∂f
  set c : ℝ := (|E - y| + 1) / (- M.slack f t) with hc
  have hcpos : 0 < c := div_pos (by positivity) (by linarith)
  have hΛ : M.IsMultiplier (ENNReal.ofReal c • Measure.dirac t) := by
    refine ⟨⟨by simp [Measure.smul_apply, ENNReal.ofReal_lt_top]⟩, ?_⟩
    simp [Measure.smul_apply, ht]
  have hlag : M.lagrangian f (ENNReal.ofReal c • Measure.dirac t) = E + c * M.slack f t := by
    simp [lagrangian, integral_smul_measure, ENNReal.toReal_ofReal hcpos.le, E]
  have hcs : c * M.slack f t = -(|E - y| + 1) := by
    rw [hc]; field_simp [hneg.ne]
  calc M.innerInf f ≤ ((M.lagrangian f (ENNReal.ofReal c • Measure.dirac t) : ℝ) : EReal) :=
        iInf₂_le _ hΛ
    _ < (y : EReal) := by
        rw [EReal.coe_lt_coe_iff, hlag, hcs]
        have := le_abs_self (E - y); linarith

/-- Weak duality: a feasible `f` gives a lower bound for the dual function at every multiplier. -/
lemma le_outerSup {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.FeasibleR f) {Λ : Measure ℝ}
    (hΛ : M.IsMultiplier Λ) : ((∫ p, M.V p.1 p.2 ∂f : ℝ) : EReal) ≤ M.outerSup Λ :=
  (EReal.coe_le_coe_iff.2 (M.lagrangian_ge_of_OCC hf.2 hΛ)).trans (le_iSup₂ (f := fun f (_ : M.InDeltaMu0 f) =>
    ((M.lagrangian f Λ : ℝ) : EReal)) f hf.1)

/-- If some `f` is feasible in (R), then a primal optimum of (D) solves (R). -/
lemma solvesR_of_primalOptD {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.PrimalOptD f)
    (hex : ∃ f', M.FeasibleR f') : M.SolvesR f := by
  obtain ⟨f', hf'⟩ := hex
  have hval : ∀ g, M.FeasibleR g → ((∫ p, M.V p.1 p.2 ∂g : ℝ) : EReal) ≤ M.innerInf f := by
    intro g hg
    rw [hf.2, ← M.innerInf_eq_of_OCC hg.2]
    exact le_iSup₂ (f := fun g (_ : M.InDeltaMu0 g) => M.innerInf g) g hg.1
  have hocc : M.OCC f := by
    by_contra h
    have := hval f' hf'
    rw [M.innerInf_bot_of_not_OCC h] at this
    exact EReal.coe_ne_bot _ (le_bot_iff.1 this)
  refine ⟨⟨hf.1, hocc⟩, fun g hg => ?_⟩
  have := hval g hg
  rwa [M.innerInf_eq_of_OCC hocc, EReal.coe_le_coe_iff] at this


/-- Stopping at time `0` without information is feasible in (R). -/
lemma feasibleR_dirac_zero (hM : M.Standing) : M.FeasibleR (Measure.dirac (M.μ0, (0 : ℝ))) := by
  have hD : (M.μ0, (0:ℝ)) ∈ M.D := ⟨hM.prior_mem, ⟨le_rfl, hM.Tbar_pos.le⟩⟩
  refine ⟨⟨inferInstance, ?_, fun θ => ?_⟩, fun t ht => ?_⟩
  · have hmD : MeasurableSet M.D :=
      (isClosed_stdSimplex ℝ Θ).measurableSet.prod measurableSet_Icc
    rw [Measure.dirac_apply' _ hmD.compl]
    simp [hD]
  · rw [integral_dirac]
  · have hs : (Measure.dirac (M.μ0, (0:ℝ))) {p : (Θ → ℝ) × ℝ | t < p.2} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_snd)]
      simp [not_lt.2 ht.1]
    have hr : (Measure.dirac (M.μ0, (0:ℝ))).restrict {p : (Θ → ℝ) × ℝ | t < p.2} = 0 :=
      Measure.restrict_eq_zero.2 hs
    simp [slack, contValue, contBelief, hr, Uhom]

lemma solvesR_of_solvesD (hM : M.Standing) {f : Measure ((Θ → ℝ) × ℝ)} {Λ : Measure ℝ}
    (h : M.SolvesD f Λ) : M.SolvesR f :=
  M.solvesR_of_primalOptD h.1 ⟨_, M.feasibleR_dirac_zero hM⟩

end PersuasionStopping.Model

theorem solution {Θ : Type} [Fintype Θ] (M : PersuasionStopping.Model Θ) (f : Measure ((Θ → ℝ) × ℝ))
    (Λ : Measure ℝ) (hf : M.FeasibleR f) (hΛ : M.IsMultiplier Λ) :
    ((∫ p, M.V p.1 p.2 ∂f : ℝ) : EReal) ≤ M.outerSup Λ :=
  M.le_outerSup hf hΛ
