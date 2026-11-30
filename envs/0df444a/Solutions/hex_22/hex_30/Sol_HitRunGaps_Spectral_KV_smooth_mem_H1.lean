-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.smooth_mem_H1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:06:18.546764+00:00
-- url     : https://prove2.me/submissions/0706522e-3e10-42f2-8d95-3f4364dfd71e

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped ContDiff
noncomputable section

namespace KVAux_smooth_mem_H1
open HitRunGaps.Spectral

lemma flatMap_single_nil {n : ℕ} (i : Fin n) (l : List (Fin n)) (hi : i ∉ l) :
    l.flatMap (fun j => List.replicate ((Pi.single i 1 : Fin n → ℕ) j) j) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro x hx
  have hxi : x ≠ i := fun h => hi (h ▸ hx)
  simp [Pi.single_eq_of_ne hxi]

lemma flatMap_single {n : ℕ} (i : Fin n) (l : List (Fin n)) (hnd : l.Nodup) (hi : i ∈ l) :
    l.flatMap (fun j => List.replicate ((Pi.single i 1 : Fin n → ℕ) j) j) = [i] := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    rcases List.nodup_cons.1 hnd with ⟨ha, hnd'⟩
    by_cases hai : a = i
    · subst hai
      rw [flatMap_single_nil a l ha]
      simp
    · have hil : i ∈ l := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hai
        · exact h
      rw [ih hnd' hil, Pi.single_eq_of_ne hai]
      simp

lemma multiDeriv_single {n : ℕ} (φ : Space n → ℝ) (i : Fin n) :
    HunterPDE.Shared.multiDeriv φ (Pi.single i 1) = HunterPDE.Shared.partialDeriv φ i := by
  unfold HunterPDE.Shared.multiDeriv HunterPDE.Shared.multiIndexList
  rw [flatMap_single i _ (List.nodup_finRange n) (List.mem_finRange i)]
  rfl

lemma memLp_of_continuous {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K)
    (F : Space n → ℝ) (hF : Continuous F) : MemLp F 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hF.continuousOn
  refine MemLp.of_bound hF.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem hopen.measurableSet (fun x hx => hC x (subset_closure hx))

lemma weak {n : ℕ} {K : Set (Space n)}
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (i : Fin n) (φ : Space n → ℝ)
    (hφ : HunterPDE.Shared.IsTestFunction K φ) :
    ∫ x in K, HunterPDE.Shared.partialDeriv g i x * φ x =
      -∫ x in K, g x * HunterPDE.Shared.partialDeriv φ i x := by
  obtain ⟨hφs, hφc, hφK⟩ := hφ
  have hφ0 : ∀ x, x ∉ K → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφK h))
  have hdφ0 : ∀ x, x ∉ K → HunterPDE.Shared.partialDeriv φ i x = 0 := fun x hx => by
    simp [HunterPDE.Shared.partialDeriv, fderiv_of_notMem_tsupport ℝ (fun h => hx (hφK h))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφ0 x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hdφ0 x hx])]
  have hgc : Continuous (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ1 : ContDiff ℝ 1 φ := hφs.of_le (by exact_mod_cast le_top)
  have hφd : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := g) (g := φ) (v := EuclideanSpace.single i 1)
    ((hgc.mul hφs.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    ((hg.continuous.mul hφd).integrable_of_hasCompactSupport ((hφc.fderiv_apply (𝕜 := ℝ) _).mul_left))
    ((hg.continuous.mul hφs.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => hg.differentiable one_ne_zero x) (fun x _ => hφ1.differentiable one_ne_zero x)
  simp only [HunterPDE.Shared.partialDeriv]
  linarith

end KVAux_smooth_mem_H1

open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) :
    ∃ u : H1 K, (fun y => u.val y) =ᵐ[volume.restrict K] g ∧
      ∀ i, (fun y => u.grad i y) =ᵐ[volume.restrict K] HunterPDE.Shared.partialDeriv g i := by
  have hgc : ∀ i : Fin n, Continuous (HunterPDE.Shared.partialDeriv g i) := fun i =>
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hm := KVAux_smooth_mem_H1.memLp_of_continuous hopen hbdd g hg.continuous
  have hmi := fun i => KVAux_smooth_mem_H1.memLp_of_continuous hopen hbdd _ (hgc i)
  have hv := hm.coeFn_toLp
  have hgi := fun i => (hmi i).coeFn_toLp
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  refine ⟨⟨hm.toLp g, fun i => (hmi i).toLp _, fun i => ?_⟩, hv, hgi⟩
  refine ⟨?_, ?_, fun φ hφ => ?_⟩
  · exact IntegrableOn.locallyIntegrableOn ((Lp.memLp (hm.toLp g)).integrable one_le_two)
  · exact IntegrableOn.locallyIntegrableOn ((Lp.memLp ((hmi i).toLp _)).integrable one_le_two)
  · rw [KVAux_smooth_mem_H1.multiDeriv_single]
    have hsum : (∑ j, (Pi.single i 1 : Fin n → ℕ) j) = 1 := by simp
    rw [hsum, pow_one, neg_one_mul]
    have e1 : ∫ x in K, ((hmi i).toLp _ : Space n → ℝ) x * φ x =
        ∫ x in K, HunterPDE.Shared.partialDeriv g i x * φ x :=
      integral_congr_ae ((hgi i).mono fun x hx => by simp only [hx])
    have e2 : ∫ x in K, (hm.toLp g : Space n → ℝ) x * HunterPDE.Shared.partialDeriv φ i x =
        ∫ x in K, g x * HunterPDE.Shared.partialDeriv φ i x :=
      integral_congr_ae (hv.mono fun x hx => by simp only [hx])
    rw [e1, e2]
    exact KVAux_smooth_mem_H1.weak g hg i φ hφ
