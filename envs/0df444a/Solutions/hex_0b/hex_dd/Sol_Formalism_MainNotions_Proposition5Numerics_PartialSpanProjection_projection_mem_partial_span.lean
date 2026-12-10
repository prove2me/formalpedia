-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.projection_mem_partial_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:06:52.099068+00:00
-- url     : https://prove2.me/submissions/771619b2-3809-448e-bbc0-289c7a79b7ce

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan
import Theorems.hex_e2.hex_83.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_supp_of_mem
import Theorems.hex_c0.hex_eb.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_monomial_mem
import Theorems.hex_2e.hex_1e.Thm_Formalism_MainNotions_Proposition5Numerics_PartialSpanProjection_pj_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
variable {O : Type} [CommRing O] {σ : Type}
variable {ι : Type} (π : σ → ι)
namespace Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
theorem _root_.solution (X : ι → Submodule O (MvPolynomial σ O)) (hX : ∀ j, ∀ x ∈ X j, x ∈ supported O {v | π v = j})
    (S : Finset ι) (j : ι) (hj : j ∉ S) (q : MvPolynomial σ O →ₗ[O] MvPolynomial σ O) (hq : ∀ A, q A ∈ X j)
    {G : MvPolynomial σ O} (hG : G ∈ W π X S) : pj π j q G ∈ W π X (insert j S) := by
  have hle : W π X S ≤ (W π X (insert j S)).comap (pj π j q) := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨x, hx, M, hM, rfl⟩
    show pj π j q ((∏ i ∈ S, x i) * M) ∈ W π X (insert j S)
    have hP : (∏ i ∈ S, x i) ∈ supported O {v | π v ≠ j} := by
      refine Subalgebra.prod_mem _ fun i hi => ?_
      refine supported_mono ?_ (hX i _ (hx i))
      intro v hv
      have hv' : π v = i := hv
      show π v ≠ j
      rw [hv']
      rintro rfl
      exact hj hi
    have hsum : (∏ i ∈ S, x i) * M = ∑ b ∈ M.support,
        monomial (b.filter (fun v => π v = j)) (coeff b M) *
          ((∏ i ∈ S, x i) * monomial (b.filter (fun v => π v ≠ j)) 1) := by
      conv_lhs => rw [← support_sum_monomial_coeff M]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_left_comm, monomial_mul, mul_one, Finsupp.filter_add_filter_not]
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun b hb => ?_
    have hb1 : monomial (b.filter (fun v => π v = j)) (coeff b M) ∈ supported O {v | π v = j} := by
      refine monomial_mem _ fun v hv => ?_
      rw [Finsupp.support_filter, Finset.mem_filter] at hv
      exact hv.2
    have hb2 : ∀ v ∈ (b.filter (fun v => π v ≠ j)).support, π v ≠ j ∧ v ∈ b.support := by
      intro v hv
      rw [Finsupp.support_filter, Finset.mem_filter] at hv
      exact ⟨hv.2, hv.1⟩
    have hb3 : monomial (b.filter (fun v => π v ≠ j)) (1 : O) ∈ supported O {v | π v ≠ j} :=
      monomial_mem _ fun v hv => (hb2 v hv).1
    rw [pj_mul π j q hb1 (Subalgebra.mul_mem _ hP hb3)]
    refine Submodule.subset_span
      ⟨Function.update x j (q (monomial (b.filter (fun v => π v = j)) (coeff b M))), ?_,
        monomial (b.filter (fun v => π v ≠ j)) 1, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self]
        exact hq _
      · rw [Function.update_of_ne hi]
        exact hx i
    · refine monomial_mem _ fun v hv => ?_
      show π v ∉ insert j S
      rw [Finset.mem_insert, not_or]
      exact ⟨(hb2 v hv).1, supp_of_mem hM hb v (hb2 v hv).2⟩
    · rw [Finset.prod_insert hj, Function.update_self, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne]
      rintro rfl
      exact hj hi
  exact hle hG
end Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
