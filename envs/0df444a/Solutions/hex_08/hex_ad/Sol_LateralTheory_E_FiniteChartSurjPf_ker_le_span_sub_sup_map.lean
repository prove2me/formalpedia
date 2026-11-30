-- Prove2me | solution 1 for LateralTheory.E.FiniteChartSurjPf.ker_le_span_sub_sup_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:34:03.752131+00:00
-- url     : https://prove2.me/submissions/fd64ba36-83ae-4285-b5c8-b4c2101b96b2

import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Definitions.hex_bf.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_FiniteChartSurjPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.FiniteChartSurjPf
open LateralTheory.E.LSurjChartPf
namespace LateralTheory.E.FiniteChartSurjPf
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] (I : Ideal A) (φ : A' →ₐ[A] A ⧸ I)
    (S : Subalgebra A A') {n : ℕ} (t : Fin n → S) (ht : Submodule.span A (Set.range t) = ⊤) (a : Fin n → A)
    (ha : ∀ i, Ideal.Quotient.mk I (a i) = φ (t i).1) :
    RingHom.ker (φ.comp S.val) ≤ Ideal.span (Set.range fun i => t i - algebraMap A S (a i)) ⊔
      I.map (algebraMap A S) := by
  intro x hx
  have hxs : x ∈ Submodule.span A (Set.range t) := by rw [ht]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hxs
  have hsplit : x = ∑ i, algebraMap A S (c i) * (t i - algebraMap A S (a i)) +
      algebraMap A S (∑ i, c i * a i) := by
    rw [← hc, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul]; ring
  have hI : ∑ i, c i * a i ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    have h0 : (φ.comp S.val) x = 0 := hx
    rw [← hc, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ha, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    rfl
  rw [hsplit]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hI))
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
end LateralTheory.E.FiniteChartSurjPf
