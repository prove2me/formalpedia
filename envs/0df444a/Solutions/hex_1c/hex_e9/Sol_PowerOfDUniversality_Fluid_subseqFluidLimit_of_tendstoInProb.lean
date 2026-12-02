-- Prove2me | solution 1 for PowerOfDUniversality.Fluid.subseqFluidLimit_of_tendstoInProb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:15:24.65185+00:00
-- url     : https://prove2.me/submissions/4064aeeb-67eb-42ff-9cf8-fcf0a9ad45bc

import Mathlib
import Definitions.hex_93.hex_bb.Def_PowerOfDUniversality_Fluid_FluidSpace

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Fluid.PackAux

open PowerOfDUniversality.Fluid

lemma l1dist_self (x : ℕ → ℝ) : l1dist x x = 0 := by
  simp [l1dist]

lemma isCadlagL1_const (x : ℕ → ℝ) : IsCadlagL1 (fun _ : ℝ => x) := by
  refine ⟨fun t _ => ?_, fun t _ => ⟨x, ?_⟩⟩
  · simp only [l1dist_self]; exact tendsto_const_nhds
  · simp only [l1dist_self]; exact tendsto_const_nhds

lemma supDistL1_mono (x y : ℝ → ℕ → ℝ) {t T : ℝ} (h : t ≤ T) :
    supDistL1 x y t ≤ supDistL1 x y T := by
  unfold supDistL1
  exact iSup_mono fun s => iSup_mono' fun hs => ⟨⟨hs.1, hs.2.trans h⟩, le_rfl⟩

/-- Choice of a fast subsequence. -/
lemma exists_fast_subseq (u : ℕ → ℕ → ℝ≥0∞) (hu : ∀ k, Tendsto (u k) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, u k (ψ k) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
  have hev : ∀ k, ∀ᶠ n in atTop, u k n ≤ (1 / 2 : ℝ≥0∞) ^ k := fun k =>
    (hu k).eventually (ge_mem_nhds (by simp [ENNReal.pow_pos]))
  choose Nk hNk using fun k => eventually_atTop.mp (hev k)
  let ψ : ℕ → ℕ := fun k => Nat.rec (Nk 0) (fun k ψk => max (ψk + 1) (Nk (k + 1))) k
  have hψs : ∀ k, ψ (k + 1) = max (ψ k + 1) (Nk (k + 1)) := fun k => rfl
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k => ?_, fun k => hNk k _ ?_⟩
  · rw [hψs]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  · cases k with
    | zero => exact le_rfl
    | succ k => rw [hψs]; exact le_max_right _ _

end PowerOfDUniversality.Fluid.PackAux

open PowerOfDUniversality.Fluid PowerOfDUniversality.Fluid.PackAux

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : ℕ∞) (lam : ℝ) (qinf : ℕ → ℝ) (Z : ℕ → Ω → ℝ → ℕ → ℝ) (q : ℝ → ℕ → ℝ)
    (hq : IsFluidSolution b lam qinf q)
    (hmeas : ∀ n, AEMeasurable (fun ω (t : ℝ≥0) => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, IsCadlagL1 (Z n ω))
    (hconv : ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ supDistL1 (Z n ω) q T}) atTop (𝓝 0)) :
    SubseqFluidLimit P b lam qinf Z := by
  classical
  intro φ hφ
  -- fast subsequence
  set B : ℕ → ℕ → Set Ω := fun k n =>
    {ω | ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ supDistL1 (Z n ω) q k} with hB
  have hu : ∀ k, Tendsto (fun n => P (B k (φ n))) atTop (𝓝 0) := fun k =>
    (hconv k (Nat.cast_nonneg k) _ (by positivity)).comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hψB⟩ := exists_fast_subseq (fun k n => P (B k (φ n))) hu
  refine ⟨ψ, hψ, Ω, inferInstance, P, fun _ => q, inferInstance, ae_of_all _ (fun _ => hq), ?_⟩
  -- Borel–Cantelli
  have hsum : ∑' k, P (B k (φ (ψ k))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hψB)
    rw [ENNReal.tsum_geometric]
    norm_num
  have hBC := ae_eventually_notMem hsum
  have hcadall : ∀ᵐ ω ∂P, ∀ n, IsCadlagL1 (Z n ω) := ae_all_iff.mpr hcad
  let Y : ℕ → Ω → ℝ → ℕ → ℝ := fun n ω =>
    if IsCadlagL1 (Z (φ (ψ n)) ω) then Z (φ (ψ n)) ω else fun _ => q 0
  have hYZ : ∀ n, (fun ω (t : ℝ≥0) => Y n ω t) =ᵐ[P] (fun ω (t : ℝ≥0) => Z (φ (ψ n)) ω t) := by
    intro n
    filter_upwards [hcadall] with ω hω
    simp only [Y, if_pos (hω _)]
  refine ⟨Ω, inferInstance, P, Y, fun _ => q, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun n => ?_
    exact IdentDistrib.of_ae_eq (((hmeas _).congr (hYZ n).symm)) (hYZ n)
  · exact IdentDistrib.refl aemeasurable_const
  · intro n ω
    by_cases h : IsCadlagL1 (Z (φ (ψ n)) ω)
    · simp only [Y, if_pos h]; exact h
    · simp only [Y, if_neg h]; exact isCadlagL1_const _
  · filter_upwards [hBC, hcadall] with ω hω hωc
    intro t ht
    obtain ⟨K0, hK0⟩ := eventually_atTop.mp hω
    have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop K0, eventually_ge_atTop ⌈t⌉₊] with n hn1 hn2
    have h1 := hK0 n hn1
    simp only [hB, Set.mem_setOf_eq, not_le] at h1
    simp only [Y, if_pos (hωc _)]
    refine le_trans (supDistL1_mono _ _ ?_) h1.le
    exact (Nat.le_ceil t).trans (by exact_mod_cast hn2)
