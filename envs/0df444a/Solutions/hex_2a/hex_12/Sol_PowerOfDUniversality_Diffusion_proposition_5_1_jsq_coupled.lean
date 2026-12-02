-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_jsq_coupled
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:49:54.349527+00:00
-- url     : https://prove2.me/submissions/fbc5726a-d508-4564-a107-d36a4e54ee79

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.JsqCoupledAux

open PowerOfDUniversality.Diffusion

/-- Replace the sample of an arrival mark by the full set `{1, …, N}`. -/
def jsqMark (N : ℕ) (m : Mark) : Mark :=
  if m.arrival then ⟨true, Finset.Icc 1 N, 1⟩ else m

lemma jsqdPosition_full (N : ℕ) (hN : 1 ≤ N) :
    jsqdPosition (⟨true, Finset.Icc 1 N, 1⟩ : Mark) = 1 := by
  unfold jsqdPosition
  apply le_antisymm
  · apply Nat.sInf_le; simp; omega
  · apply le_csInf
    · exact ⟨1, by simp; omega⟩
    · intro x hx; simp at hx; exact hx.1

lemma stateAfter_jsq (b : ℕ∞) (N : ℕ) (hN : 1 ≤ N) (Q₀ : ℕ → ℕ) (M : ℕ → Mark) (k : ℕ) :
    stateAfter b N Q₀ (fun r => jsqMark N (M r)) k = stateAfterRule b N jsqPosition Q₀ M k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show stateAfter b N Q₀ (fun r => jsqMark N (M r)) (k + 1) =
      step b N (stateAfter b N Q₀ (fun r => jsqMark N (M r)) k) (jsqMark N (M (k + 1))) from rfl, ih]
    show _ = stepRule b N jsqPosition _ (M (k + 1))
    unfold step stepRule jsqMark
    by_cases h : (M (k + 1)).arrival = true
    · simp [h, jsqdPosition_full N hN, jsqPosition]
    · simp [h]

lemma markLaw_map (N d : ℕ) (lam : ℝ) (hN : 1 ≤ N) (hdN : d ≤ N) :
    (markLaw N d lam).map (jsqMark N) = markLaw N N lam := by
  have hF : Measurable (jsqMark N) := measurable_from_top
  ext s hs
  rw [Measure.map_apply hF hs]
  have hpre : MeasurableSet (jsqMark N ⁻¹' s) := MeasurableSpace.measurableSet_top
  unfold markLaw
  simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hs,
    smul_eq_mul]
  congr 1
  · have h1 : ∀ S : Finset ℕ, (jsqMark N ⁻¹' s).indicator (1 : Mark → ℝ≥0∞) ⟨true, S, 1⟩ =
        s.indicator 1 (⟨true, Finset.Icc 1 N, 1⟩ : Mark) := by
      intro S
      have : jsqMark N ⟨true, S, 1⟩ = ⟨true, Finset.Icc 1 N, 1⟩ := by simp [jsqMark]
      have h2 : ((⟨true, S, 1⟩ : Mark) ∈ jsqMark N ⁻¹' s) ↔ (⟨true, Finset.Icc 1 N, 1⟩ : Mark) ∈ s := by
        rw [Set.mem_preimage, this]
      simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> tauto
    have hps : Finset.powersetCard N (Finset.Icc 1 N) = {Finset.Icc 1 N} := by
      have := Finset.powersetCard_self (Finset.Icc 1 N)
      simpa using this
    simp only [h1, Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc,
      add_tsub_cancel_right, nsmul_eq_mul, hps, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, div_one]
    rw [← mul_assoc]
    congr 1
    have hc : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

end PowerOfDUniversality.Diffusion.JsqCoupledAux

namespace PowerOfDUniversality.Diffusion.JsqCoupledAux
open PowerOfDUniversality.Diffusion

lemma markLaw_prob (N d : ℕ) (lam : ℝ) (hN : 1 ≤ N) (hdN : d ≤ N) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (markLaw N d lam) := by
  constructor
  unfold markLaw
  rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum,
    Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_powersetCard, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show ((N.choose d : ℕ) : ℝ) * (lam / (lam + N) / (N.choose d)) + (N : ℝ) * (1 / (lam + N)) = 1
    by field_simp]
  simp

lemma system_jsq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N d : ℕ} {lam : ℝ} {b : ℕ∞}
    {Q₀ : Ω → ℕ → ℕ} {E : Ω → ℕ → ℝ} {M : Ω → ℕ → Mark}
    (h : IsJSQdSystem P N d lam b Q₀ E M) :
    IsJSQdSystem P N N lam b Q₀ E (fun ω r => jsqMark N (M ω r)) := by
  have hN : 1 ≤ N := h.one_le_d.trans h.d_le_N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have := h.isProb
  have h1 := markLaw_prob N d lam hN h.d_le_N h.lam_nonneg
  have h2 : IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam + N)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by linarith [h.lam_nonneg])
  have hF : Measurable (fun (m : ℕ → Mark) r => jsqMark N (m r)) :=
    measurable_pi_lambda _ fun r =>
      (measurable_from_top (f := jsqMark N)).comp (measurable_pi_apply r)
  refine ⟨h.isProb, hN, le_rfl, h.lam_nonneg, h.meas_init, h.meas_clock,
    hF.comp h.meas_marks, h.init_occ, ?_⟩
  have hm : Measurable (fun ω => (Q₀ ω, E ω, M ω)) :=
    h.meas_init.prodMk (h.meas_clock.prodMk h.meas_marks)
  have e1 : (fun ω => (Q₀ ω, E ω, fun r => jsqMark N (M ω r))) =
      Prod.map id (Prod.map id (fun (m : ℕ → Mark) r => jsqMark N (m r))) ∘
        (fun ω => (Q₀ ω, E ω, M ω)) := rfl
  rw [e1, ← Measure.map_map (measurable_id.prodMap (measurable_id.prodMap hF)) hm, h.law,
    ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hF),
    ← Measure.map_prod_map _ _ measurable_id hF, Measure.map_id, Measure.map_id,
    Measure.infinitePi_map_pi _ (fun _ => measurable_from_top)]
  congr 3
  funext r
  exact markLaw_map N d lam hN h.d_le_N

end PowerOfDUniversality.Diffusion.JsqCoupledAux

open PowerOfDUniversality.Diffusion PowerOfDUniversality.Diffusion.JsqCoupledAux

theorem solution (β : ℝ) (b : ℕ∞) (k : ℕ) (ν : Measure (Fin k → ℝ)) (Ns d : ℕ → ℕ)
    (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (Q₀ : ∀ j, Ω j → ℕ → ℕ) (E : ∀ j, Ω j → ℕ → ℝ) (M : ∀ j, Ω j → ℕ → Mark)
    (hseq : IsHWSequence β b k ν Ns d lam P Q₀ E M) :
    ∃ M' : ∀ j, Ω j → ℕ → Mark, IsHWSequence β b k ν Ns Ns lam P Q₀ E M' ∧
      ∀ᶠ j in atTop, ∀ ω t, diffusionProcess b (Ns j) (Q₀ j ω) (E j ω) (M' j ω) t =
        diffusionProcessRule b (Ns j) jsqPosition (Q₀ j ω) (E j ω) (M j ω) t := by
  refine ⟨fun j ω r => jsqMark (Ns j) (M j ω r), ⟨hseq.servers_tendsto, ?_, hseq.halfinWhitt,
    hseq.init_top, hseq.init_law, hseq.init_conv⟩, ?_⟩
  · filter_upwards [hseq.system] with j hj
    exact system_jsq hj
  · filter_upwards [hseq.servers_tendsto.eventually_ge_atTop 1] with j hj ω t
    simp only [diffusionProcess, diffusionProcessRule, occupancyProcess, occupancyProcessRule]
    rw [stateAfter_jsq b (Ns j) hj]
