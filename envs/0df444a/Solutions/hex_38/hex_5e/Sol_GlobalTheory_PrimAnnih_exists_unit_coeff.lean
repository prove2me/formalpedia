-- Prove2me | solution 1 for GlobalTheory.PrimAnnih.exists_unit_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:21:45.093242+00:00
-- url     : https://prove2.me/submissions/29773735-47f9-4813-a39b-584849a71533

import Mathlib
import Definitions.hex_16.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GlobalTheory GlobalTheory.PrimAnnih
namespace GlobalTheory.PrimAnnih
theorem _root_.solution {W V ι : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [AddCommGroup V] [Module W V] [NoZeroSMulDivisors W V] [Fintype ι] (u : ι → V) (w : ι → W)
    (hw : w ≠ 0) (h : ∑ i, w i • u i = 0) :
    ∃ v : ι → W, (∃ i, IsUnit (v i)) ∧ ∑ i, v i • u i = 0 := by
  classical
  let I : Ideal W := Ideal.span (Set.range w)
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal I).principal
  have hdvd : ∀ i, c ∣ w i := fun i => by
    have : w i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hc] at this
    exact Ideal.mem_span_singleton.1 this
  choose v hv using hdvd
  have hcI : c ∈ I := by rw [hc]; exact Submodule.mem_span_singleton_self c
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 hcI
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hw; funext i; rw [hv i, zero_mul]; rfl
  have hsum : ∑ i, a i * v i = 1 := by
    apply mul_left_cancel₀ hc0
    rw [mul_one, Finset.mul_sum]
    conv_rhs => rw [← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i]; ring
  refine ⟨v, ?_, ?_⟩
  · by_contra hnu
    push_neg at hnu
    have h1 : (1 : W) ∈ IsLocalRing.maximalIdeal W := by
      rw [← hsum]
      exact Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 (hnu i))
    exact (IsLocalRing.maximalIdeal.isMaximal W).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · have h2 : c • ∑ i, v i • u i = 0 := by
      rw [Finset.smul_sum, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← hv i]
    exact (smul_eq_zero.1 h2).resolve_left hc0
end GlobalTheory.PrimAnnih
