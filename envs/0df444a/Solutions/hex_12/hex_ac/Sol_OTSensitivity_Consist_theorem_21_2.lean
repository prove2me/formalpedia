-- Prove2me | solution 1 for OTSensitivity.Consist.theorem_21_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:46:04.979458+00:00
-- url     : https://prove2.me/submissions/37520e96-f2c5-4616-9bbe-0a7627923613

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_37.hex_34.Def_OTSensitivity_Consist_Setting
import Definitions.hex_c6.hex_3a.Def_OTSensitivity_Consist_Estimation
import Theorems.hex_7e.hex_e2.Thm_OTSensitivity_Consist_eq_82
import Theorems.hex_d5.hex_ad.Thm_OTSensitivity_Info_theorem_9

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSCMain

open OTSensitivity.Consist

lemma dich {𝒳 : Type*} {n : ℕ} (C : Fin n → Set 𝒳)
    (hd : Pairwise (fun h h' => Disjoint (C h) (C h'))) (S : Set 𝒳)
    (hS : MeasurableSet[cellSigma C] S) (h : Fin n) : C h ⊆ S ∨ Disjoint (C h) S := by
  induction S, hS using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    obtain ⟨h', rfl⟩ := ht
    by_cases hh : h = h'
    · left; rw [hh]
    · right; exact hd hh
  | empty => right; exact Set.disjoint_empty _
  | compl t _ ih =>
    rcases ih with h1 | h1
    · right; exact Set.disjoint_of_subset_left h1 disjoint_compl_right
    · left; exact Set.subset_compl_iff_disjoint_right.mpr h1
  | iUnion s _ ih =>
    by_cases hex : ∃ i, C h ⊆ s i
    · obtain ⟨i, hi⟩ := hex
      left; exact hi.trans (Set.subset_iUnion _ i)
    · push Not at hex
      right
      exact Set.disjoint_iUnion_right.mpr (fun i => (ih i).resolve_left (hex i))

/-- The value of a piecewise-constant function on a partition at a point of a cell. -/
lemma sum_indicator_of_mem {𝒳 : Type*} {n : ℕ} (C : Fin n → Set 𝒳)
    (hd : Pairwise (fun h h' => Disjoint (C h) (C h'))) (f : Fin n → ℝ≥0∞) {x : 𝒳} {h : Fin n}
    (hx : x ∈ C h) : ∑ h', (C h').indicator (fun _ => f h') x = f h := by
  rw [Finset.sum_eq_single h]
  · simp [Set.indicator_of_mem hx]
  · intro b _ hb
    have : x ∉ C b := fun hb' => Set.disjoint_left.mp (hd hb) hb' hx
    simp [Set.indicator_of_notMem this]
  · simp

lemma exists_mem_cell {𝒳 : Type*} {n : ℕ} (C : Fin n → Set 𝒳) (hU : (⋃ h, C h) = Set.univ)
    (x : 𝒳) : ∃ h, x ∈ C h := by
  have : x ∈ ⋃ h, C h := by rw [hU]; trivial
  simpa using this

/-- Existence of a version of the conditional distribution of the second coordinate given
the first coordinate and the σ-algebra of a finite measurable partition. -/
lemma exists_condDistrib_cell {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π] {n : ℕ} (C : Fin n → Set 𝒳)
    (hC : IsFinitePartition C) :
    ∃ κ : Kernel 𝒳 𝒴, IsCondDistrib π Prod.fst Prod.snd (cellSigma C) κ := by
  classical
  obtain ⟨hmeas, hdisj, hU⟩ := hC
  let ρ : Fin n → Measure 𝒴 := fun h => if π.fst (C h) ≠ 0 then cellLaw π (C h) else π.snd
  have hρprob : ∀ h, IsProbabilityMeasure (ρ h) := by
    intro h
    by_cases hh : π.fst (C h) ≠ 0
    · simp only [ρ, if_pos hh]
      constructor
      unfold cellLaw
      rw [Measure.smul_apply, Measure.snd_apply MeasurableSet.univ,
        Measure.restrict_apply (MeasurableSet.univ.preimage measurable_snd), Set.preimage_univ,
        Set.univ_inter, Set.prod_univ, ← Measure.fst_apply (hmeas h), smul_eq_mul,
        ENNReal.inv_mul_cancel hh (measure_ne_top _ _)]
    · simp only [ρ, if_neg hh]; infer_instance
  let f : 𝒳 → Measure 𝒴 := fun x => ∑ h, (C h).indicator (fun _ => ρ h) x
  have hfB : ∀ B, MeasurableSet B → ∀ x, f x B = ∑ h, (C h).indicator (fun _ => ρ h B) x := by
    intro B _ x
    simp only [f, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hx : x ∈ C h
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hfm : Measurable f := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp_rw [hfB B hB]
    exact Finset.measurable_sum _ fun h _ => measurable_const.indicator (hmeas h)
  let κ : Kernel 𝒳 𝒴 := ⟨f, hfm⟩
  have hκx : ∀ h x, x ∈ C h → κ x = ρ h := by
    intro h x hx
    ext B hB
    show f x B = ρ h B
    rw [hfB B hB x]
    exact sum_indicator_of_mem C hdisj (fun h => ρ h B) hx
  refine ⟨κ, ⟨fun x => ?_⟩, fun B hB => ?_, fun A hA B hB => ?_⟩
  · obtain ⟨h, hx⟩ := exists_mem_cell C hU x
    rw [hκx h x hx]; exact hρprob h
  · show Measurable[cellSigma C] (fun x => f x B)
    simp_rw [hfB B hB]
    exact Finset.measurable_sum _ fun h _ =>
      measurable_const.indicator (MeasurableSpace.measurableSet_generateFrom ⟨h, rfl⟩)
  · -- decompose `A` along the cells
    have hAm : MeasurableSet A :=
      (MeasurableSpace.generateFrom_le (by rintro _ ⟨h, rfl⟩; exact hmeas h)) A hA
    have hAU : A = ⋃ h, A ∩ C h := by
      rw [← Set.inter_iUnion, hU, Set.inter_univ]
    have hdisjA : Pairwise (fun h h' => Disjoint (A ∩ C h) (A ∩ C h')) := fun h h' hh =>
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hdisj hh)
    have hmA : ∀ h, MeasurableSet (A ∩ C h) := fun h => hAm.inter (hmeas h)
    have lhs : π (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B) =
        ∑ h, π (Prod.fst ⁻¹' (A ∩ C h) ∩ Prod.snd ⁻¹' B) := by
      conv_lhs => rw [hAU]
      rw [Set.preimage_iUnion, Set.iUnion_inter, measure_iUnion, tsum_fintype]
      · intro h h' hh
        exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left
          ((hdisjA hh).preimage _)
      · intro h
        exact ((hmA h).preimage measurable_fst).inter (hB.preimage measurable_snd)
    have rhs : ∫⁻ x in A, κ x B ∂(π.map Prod.fst) =
        ∑ h, ∫⁻ x in A ∩ C h, κ x B ∂(π.map Prod.fst) := by
      conv_lhs => rw [hAU]
      rw [lintegral_iUnion hmA hdisjA, tsum_fintype]
    show _ = ∫⁻ x in A, κ x B ∂(π.map Prod.fst)
    rw [lhs, rhs]
    refine Finset.sum_congr rfl fun h _ => ?_
    rcases dich C hdisj A hA h with hsub | hdis
    · have hAC : A ∩ C h = C h := Set.inter_eq_right.mpr hsub
      rw [hAC, setLIntegral_congr_fun (hmeas h) (fun x hx => by rw [hκx h x hx]),
        setLIntegral_const]
      have hfst : π.map Prod.fst = π.fst := rfl
      rw [hfst]
      by_cases hh : π.fst (C h) ≠ 0
      · simp only [ρ, if_pos hh]
        unfold cellLaw
        rw [Measure.smul_apply, Measure.snd_apply hB,
          Measure.restrict_apply (hB.preimage measurable_snd), Set.prod_univ, smul_eq_mul,
          Set.inter_comm, mul_comm, ← mul_assoc,
          ENNReal.mul_inv_cancel hh (measure_ne_top _ _), one_mul]
      · push Not at hh
        rw [hh, mul_zero]
        refine le_antisymm ?_ zero_le
        calc π (Prod.fst ⁻¹' C h ∩ Prod.snd ⁻¹' B) ≤ π (Prod.fst ⁻¹' C h) :=
              measure_mono Set.inter_subset_left
          _ = π.fst (C h) := (Measure.fst_apply (hmeas h)).symm
          _ = 0 := hh
    · have hAC : A ∩ C h = ∅ := by
        rw [Set.inter_comm]; exact Set.disjoint_iff_inter_eq_empty.mp hdis
      simp [hAC]

end OTSCMain

open OTSensitivity.Consist OTSCMain in
theorem solution {𝒳 𝒴 : Type*}
    [TopologicalSpace 𝒳] [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : IsCost k)
    (a₁ a₂ : 𝒴 → ℝ≥0) (ha : IsSeparateCostBound k a₁ a₂)
    (πs : ℕ → ProbabilityMeasure (𝒳 × 𝒴)) (π : ProbabilityMeasure (𝒳 × 𝒴))
    (hπ : Tendsto πs atTop (𝓝 π))
    (h73 : MomentConvergence a₁ a₂ (fun N => (πs N : Measure (𝒳 × 𝒴))) (π : Measure (𝒳 × 𝒴)))
    (H : ℕ → ℕ) (C : (M : ℕ) → Fin (H M) → Set 𝒳)
    (hC : IsPartitionSeq (π : Measure (𝒳 × 𝒴)).fst H C)
    (κs : ℕ → ℕ → Kernel 𝒳 𝒴)
    (hκs : ∀ M N, IsCondDistrib (πs N : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (cellSigma (C M))
      (κs M N))
    (κ : Kernel 𝒳 𝒴)
    (hκ : IsCondDistrib (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (⨆ M, cellSigma (C M)) κ) :
    ∃ L : ℕ → ℝ≥0∞,
      (∀ M, Tendsto (fun N => xi k (πs N : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (κs M N)) atTop
        (𝓝 (L M))) ∧
      Tendsto L atTop (𝓝 (xi k (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd κ)) := by
  obtain ⟨hpart, hmono, hnull⟩ := hC
  have hex := fun M => exists_condDistrib_cell (π : Measure (𝒳 × 𝒴)) (C M) (hpart M)
  choose κM hκM using hex
  refine ⟨fun M => xi k (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd (κM M), fun M => ?_, ?_⟩
  · exact OTSensitivity.Consist.eq_82 k hk a₁ a₂ ha πs π hπ h73 (C M) (hpart M) (hnull M)
      (κs M) (hκs M) (κM M) (hκM M)
  · have hle : ∀ M, cellSigma (C M) ≤ ‹MeasurableSpace 𝒳› := fun M =>
      MeasurableSpace.generateFrom_le (by rintro _ ⟨h, rfl⟩; exact (hpart M).1 h)
    exact OTSensitivity.Info.theorem_9 (fun M => cellSigma (C M)) k hk
      (π : Measure (𝒳 × 𝒴)) Prod.fst Prod.snd measurable_fst measurable_snd hmono hle
      κM hκM κ hκ
