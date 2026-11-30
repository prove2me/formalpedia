-- Prove2me | solution 1 for EthierKurtz.stationary_mixing_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:26:25.463819+00:00
-- url     : https://prove2.me/submissions/ebd4a102-9bc7-41e9-afe9-9421aab30e92

import Definitions.hex_78.hex_30.Def_EthierKurtz_ConvergesToContinuousGaussian
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing
import Definitions.hex_02.hex_67.Def_EthierKurtz_stationaryPartialSums
import Theorems.hex_94.hex_78.Thm_EthierKurtz_SMI_condExp_comp_comap
import Theorems.hex_5b.hex_b7.Thm_EthierKurtz_SMI_canonical_invariance

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.MainAux

lemma comap_iSup_eval {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ) (S : Set ℤ) :
    (⨆ k : S, MeasurableSpace.comap (fun x : ℤ → ℝ => x k.val) inferInstance).comap
        (fun ω k => Y k ω) =
      ⨆ k : S, MeasurableSpace.comap (Y k.val) inferInstance := by
  rw [MeasurableSpace.comap_iSup]
  congr 1
  ext k : 1
  rw [MeasurableSpace.comap_comp]
  rfl

def pastSA {Ω : Type*} (Y : ℤ → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ k : {k : ℤ // k ≤ 0}, MeasurableSpace.comap (Y k.val) inferInstance

def futSA {Ω : Type*} (Y : ℤ → Ω → ℝ) (m : ℕ) : MeasurableSpace Ω :=
  ⨆ k : {k : ℤ // (m : ℤ) ≤ k}, MeasurableSpace.comap (Y k.val) inferInstance

lemma mixing_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℤ → Ω → ℝ) (p : ℝ) (m : ℕ) :
    stationaryLpMixing P Y p m = ⨆ A : {A : Set Ω // MeasurableSet[futSA Y m] A},
      eLpNorm (fun ω => (P[A.val.indicator (fun _ => (1 : ℝ)) | pastSA Y]) ω - (P A.val).toReal)
        (ENNReal.ofReal p) P := rfl

lemma pastSA_le {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ) (hY : ∀ k, Measurable (Y k)) :
    pastSA Y ≤ ‹MeasurableSpace Ω› := iSup_le fun k => (hY k.val).comap_le

lemma futSA_le {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ) (hY : ∀ k, Measurable (Y k))
    (m : ℕ) : futSA Y m ≤ ‹MeasurableSpace Ω› := iSup_le fun k => (hY k.val).comap_le

lemma mixing_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℤ → Ω → ℝ) (hY : ∀ k, Measurable (Y k)) (p : ℝ) (m : ℕ) :
    stationaryLpMixing (P.map (fun ω k => Y k ω)) (fun k (x : ℤ → ℝ) => x k) p m =
      stationaryLpMixing P Y p m := by
  have hΦ : Measurable (fun ω k => Y k ω) := measurable_pi_lambda _ hY
  have : IsProbabilityMeasure (P.map (fun ω k => Y k ω)) :=
    Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have hev : ∀ k : ℤ, Measurable (fun x : ℤ → ℝ => x k) := fun k => measurable_pi_apply k
  have hpast : (pastSA (fun k (x : ℤ → ℝ) => x k)).comap (fun ω k => Y k ω) = pastSA Y :=
    comap_iSup_eval Y {k : ℤ | k ≤ 0}
  have hfut : (futSA (fun k (x : ℤ → ℝ) => x k) m).comap (fun ω k => Y k ω) = futSA Y m :=
    comap_iSup_eval Y {k : ℤ | (m : ℤ) ≤ k}
  have key : ∀ A' : Set (ℤ → ℝ), MeasurableSet[futSA (fun k (x : ℤ → ℝ) => x k) m] A' →
      eLpNorm (fun ω => (P[((fun ω k => Y k ω) ⁻¹' A').indicator (fun _ => (1 : ℝ)) | pastSA Y]) ω -
          (P ((fun ω k => Y k ω) ⁻¹' A')).toReal) (ENNReal.ofReal p) P =
        eLpNorm (fun x => ((P.map (fun ω k => Y k ω))[A'.indicator (fun _ => (1 : ℝ)) |
            pastSA (fun k (x : ℤ → ℝ) => x k)]) x - ((P.map (fun ω k => Y k ω)) A').toReal)
          (ENNReal.ofReal p) (P.map (fun ω k => Y k ω)) := by
    intro A' hA'
    have hA'm : MeasurableSet A' := futSA_le _ hev m _ hA'
    have hce := EthierKurtz.SMI.condExp_comp_comap P (fun ω k => Y k ω) hΦ _ rfl
      (pastSA (fun k (x : ℤ → ℝ) => x k)) (pastSA_le _ hev)
      (A'.indicator (fun _ => (1 : ℝ)))
      ((integrable_const (1 : ℝ)).indicator hA'm)
    rw [hpast] at hce
    have hind : (A'.indicator (fun _ => (1 : ℝ))) ∘ (fun ω k => Y k ω) =
        ((fun ω k => Y k ω) ⁻¹' A').indicator (fun _ => (1 : ℝ)) := by
      ext ω; rfl
    rw [hind] at hce
    have hPA : P ((fun ω k => Y k ω) ⁻¹' A') = (P.map (fun ω k => Y k ω)) A' :=
      (Measure.map_apply hΦ hA'm).symm
    rw [hPA]
    have hsm : AEStronglyMeasurable
        (fun x => ((P.map (fun ω k => Y k ω))[A'.indicator (fun _ => (1 : ℝ)) |
            pastSA (fun k (x : ℤ → ℝ) => x k)]) x - ((P.map (fun ω k => Y k ω)) A').toReal)
        (P.map (fun ω k => Y k ω)) :=
      ((stronglyMeasurable_condExp.mono (pastSA_le _ hev)).aestronglyMeasurable).sub
        aestronglyMeasurable_const
    rw [eLpNorm_map_measure hsm hΦ.aemeasurable]
    apply eLpNorm_congr_ae
    filter_upwards [hce] with ω hω
    simp only [Function.comp_apply] at hω ⊢
    rw [hω]
  rw [mixing_def, mixing_def]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨A', hA'⟩
    have hA : MeasurableSet[futSA Y m] ((fun ω k => Y k ω) ⁻¹' A') := by
      rw [← hfut]; exact ⟨A', hA', rfl⟩
    rw [← key A' hA']
    exact le_iSup (fun A : {A : Set Ω // MeasurableSet[futSA Y m] A} =>
      eLpNorm (fun ω => (P[A.val.indicator (fun _ => (1 : ℝ)) | pastSA Y]) ω - (P A.val).toReal)
        (ENNReal.ofReal p) P) ⟨_, hA⟩
  · apply iSup_le
    rintro ⟨A, hA⟩
    rw [← hfut] at hA
    obtain ⟨A', hA', rfl⟩ := hA
    rw [key A' hA']
    exact le_iSup (fun A : {A : Set (ℤ → ℝ) // MeasurableSet[futSA (fun k (x : ℤ → ℝ) => x k) m] A} =>
      eLpNorm (fun x => ((P.map (fun ω k => Y k ω))[A.val.indicator (fun _ => (1 : ℝ)) |
          pastSA (fun k (x : ℤ → ℝ) => x k)]) x - ((P.map (fun ω k => Y k ω)) A.val).toReal)
        (ENNReal.ofReal p) (P.map (fun ω k => Y k ω))) ⟨A', hA'⟩

end EthierKurtz.SMI.MainAux

open EthierKurtz EthierKurtz.SMI.MainAux in
theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℤ → Ω → ℝ)
    (hYmeas : ∀ k, Measurable (Y k))
    (hstationary : ∀ l : ℤ,
      Measure.map (fun ω k => Y (k + l) ω) P =
        Measure.map (fun ω k => Y k ω) P)
    (hcentered : ∀ k, ∫ ω, Y k ω ∂P = 0)
    (δ : ℝ) (hδ : 0 < δ)
    (hmoment : ∀ k, MemLp (Y k) (ENNReal.ofReal (2 + δ)) P)
    (hmixing :
      (∑' m : ℕ, (stationaryLpMixing P Y ((2 + δ) / (1 + δ)) m) ^
        (δ / (1 + δ))) < ∞) :
    ∃ c : ℝ,
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
        ∫ ω, Y 1 ω * Y ((k : ℤ) + 2) ω ∂P) atTop (𝓝 c) ∧
      0 ≤ (∫ ω, (Y 1 ω) ^ 2 ∂P) + 2 * c ∧
      ConvergesToContinuousGaussian (fun _ : ℕ => P) (stationaryPartialSums Y)
        (fun t _ _ => (t : ℝ) * ((∫ ω, (Y 1 ω) ^ 2 ∂P) + 2 * c)) := by
  set Φ : Ω → (ℤ → ℝ) := fun ω k => Y k ω with hΦdef
  have hΦ : Measurable Φ := measurable_pi_lambda _ hYmeas
  set μ := P.map Φ with hμ
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have hshiftm : Measurable (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ := by
    rw [hμ, Measure.map_map hshiftm hΦ]
    exact hstationary 1
  have hint : ∀ g : (ℤ → ℝ) → ℝ, Measurable g → ∫ x, g x ∂μ = ∫ ω, g (Φ ω) ∂P := fun g hg =>
    integral_map hΦ.aemeasurable hg.aestronglyMeasurable
  have hcent : ∀ k, ∫ x, x k ∂μ = 0 := fun k => by
    rw [hint _ (measurable_pi_apply k)]; exact hcentered k
  have hmom : ∀ k, MemLp (fun x : ℤ → ℝ => x k) (ENNReal.ofReal (2 + δ)) μ := fun k =>
    (memLp_map_measure_iff (measurable_pi_apply k).aestronglyMeasurable hΦ.aemeasurable).2
      (hmoment k)
  have hmix : (∑' m : ℕ, (stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k)
      ((2 + δ) / (1 + δ)) m) ^ (δ / (1 + δ))) < ∞ := by
    have h := fun m => mixing_eq P Y hYmeas ((2 + δ) / (1 + δ)) m
    calc (∑' m : ℕ, (stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k)
          ((2 + δ) / (1 + δ)) m) ^ (δ / (1 + δ)))
        = ∑' m : ℕ, (stationaryLpMixing P Y ((2 + δ) / (1 + δ)) m) ^ (δ / (1 + δ)) := by
          congr 1; ext m; rw [← h m]
      _ < ∞ := hmixing
  obtain ⟨c, hc1, hc2, hc3⟩ :=
    EthierKurtz.SMI.canonical_invariance μ hshift hcent δ hδ hmom hmix
  have hsq : ∫ x, (x 1) ^ 2 ∂μ = ∫ ω, (Y 1 ω) ^ 2 ∂P :=
    hint _ ((measurable_pi_apply 1).pow_const 2)
  have hprod : ∀ k : ℕ, ∫ x, x 1 * x ((k : ℤ) + 2) ∂μ = ∫ ω, Y 1 ω * Y ((k : ℤ) + 2) ω ∂P :=
    fun k => hint _ ((measurable_pi_apply 1).mul (measurable_pi_apply _))
  refine ⟨c, ?_, ?_, ?_⟩
  · simpa only [hprod] using hc1
  · rw [← hsq]; exact hc2
  · rw [← hsq]
    obtain ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ := hc3
    refine ⟨Q, hQ1, fun n => ?_, hQ3, hQ4⟩
    rw [hQ2 n, hμ]
    have hm : Measurable (fun (x : ℤ → ℝ) (t : ℝ≥0) =>
        stationaryPartialSums (fun k (x : ℤ → ℝ) => x k) n t x) := by
      refine measurable_pi_lambda _ fun t => ?_
      unfold stationaryPartialSums
      refine (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp ?_
      refine measurable_pi_lambda _ fun _ => ?_
      exact measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_pi_apply _)
    rw [Measure.map_map hm hΦ]
    rfl
