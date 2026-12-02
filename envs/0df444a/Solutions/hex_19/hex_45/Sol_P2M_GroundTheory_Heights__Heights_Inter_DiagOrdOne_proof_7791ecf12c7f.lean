-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagOrdOne_proof_7791ecf12c7f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:16:59.735506+00:00
-- url     : https://prove2.me/submissions/4010a95a-99e9-44b6-9c67-01a94fffc9f8

import Mathlib
import Definitions.hex_b0.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagFormDiv
import Definitions.hex_79.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreSum
import Definitions.hex_93.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrdOne
import Theorems.hex_44.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrderOne_length_eq_one_of_sat_49a382efb70e
import Theorems.hex_8c.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrderOne_component_mem_ker_08c85875dfc0
import Theorems.hex_e5.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFormDiv_mem_diag_of_quot_d965dd32f5f5
import Theorems.hex_4a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_not_mem_ker_iff_aeval_ne_69965e549228
import Theorems.hex_50.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrder_aeval_diag_eq_5d1249f546d0
import Theorems.hex_8b.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOrder_wwIdeal_le_diag_0ae825592b27
import Theorems.hex_e2.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_Inter_isMultiHomog_iff_weighted_ebc17bcac6a7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open DiagonalOrderOne
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagOrdOne
theorem _root_.solution (hF : DiagFormDiv.Statement) : DiagOrdOne.Statement := by
  intro Ω _ ι ν κ _ _ _ E _ _ Φ _ _ x B e φ δ hS hG hD hx a ha n g h hg hh hP hq
  set P := T.wwIdeal x δ e φ (a 0) (a 1) with hPdef
  set Δ := T.wwIdeal x δ e φ (a 0) (a 0) with hΔdef
  have hΔp : Δ.IsPrime := RingHom.ker_isPrime _
  have hPΔ : P ≤ Δ := DiagonalOrder.wwIdeal_le_diag x δ e φ a ha
  have hhΔ : h ∉ Δ := by
    refine (DiagRAux.not_mem_ker_iff_aeval_ne _ h _ hh).2 ?_
    rw [DiagonalOrder.aeval_diag_eq x δ e φ (a 0) (a 1) hh]
    exact (DiagRAux.not_mem_ker_iff_aeval_ne _ h _ hh).1 hP
  have hJ : P ⊔ Ideal.span {g} ≤ Δ := sup_le hPΔ
    ((Ideal.span_singleton_le_iff_mem _).2 (DiagFormDiv.mem_diag_of_quot x δ e φ a ha hg hh hq))
  have hhom : ∀ (α : T.WBlk → ℕ) (d : MRing (T.wwIdx ι ν κ)), IsMultiHomog d α → d ∈ Δ →
      ∃ u ∉ Δ, u * d ∈ P ⊔ Ideal.span {g} := by
    intro α d hd hdΔ
    obtain ⟨γ, β, s, r, hs, hr, hdeg, hsΔ, hv⟩ := hF Ω ι ν κ E Φ x B e φ δ hS hG hD hx a ha α d hd hdΔ
    refine ⟨s * h, fun hm => (hΔp.mem_or_mem hm).elim hsΔ hhΔ, ?_⟩
    have hdeg' : β + T.wwDeg n 1 = γ + T.wwDeg (n + 3) 0 + α := by
      funext k
      have := hdeg k
      cases k <;> simp only [T.wwDeg, Pi.add_apply] at this ⊢ <;> omega
    have hm : IsMultiHomog (s * h * d - r * g) (γ + T.wwDeg (n + 3) 0 + α) :=
      exHomog_sub (exHomog_mul (exHomog_mul hs hh) hd) (hdeg' ▸ exHomog_mul hr hg)
    have hmP : s * h * d - r * g ∈ P := by
      by_contra hn
      apply (DiagRAux.not_mem_ker_iff_aeval_ne _ _ _ hm).1 hn
      rw [map_sub, map_mul, map_mul, map_mul, hq]
      linear_combination (aeval (T.wwCoord x δ e φ (a 0) (a 1)) h) * hv
    have e' : s * h * d = (s * h * d - r * g) + r * g := by ring
    rw [e']
    exact Ideal.add_mem _ (Ideal.mem_sup_left hmP)
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)))
  have hsat : ∀ d ∈ Δ, ∃ u ∉ Δ, u * d ∈ P ⊔ Ideal.span {g} := by
    intro d hd
    rw [← sum_weightedHomogeneousComponent (fun q : Σ k, T.wwIdx ι ν κ k => (Pi.single q.1 1 : T.WBlk → ℕ)) d,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp d)]
    refine Finset.sum_induction _ (fun y => ∃ u ∉ Δ, u * y ∈ P ⊔ Ideal.span {g}) ?_ ⟨1, ?_, by simp⟩ ?_
    · rintro y z ⟨u, hu, huy⟩ ⟨v, hv, hvz⟩
      refine ⟨u * v, fun hm => (hΔp.mem_or_mem hm).elim hu hv, ?_⟩
      have e' : u * v * (y + z) = v * (u * y) + u * (v * z) := by ring
      rw [e']
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ huy) (Ideal.mul_mem_left _ _ hvz)
    · exact fun h1 => hΔp.ne_top ((Ideal.eq_top_iff_one Δ).2 h1)
    · intro m _
      exact hhom m _ ((isMultiHomog_iff_weighted _ m).2 (weightedHomogeneousComponent_isWeightedHomogeneous m d))
        (component_mem_ker _ hd m)
  unfold multAt
  rw [dif_pos hΔp, length_eq_one_of_sat _ Δ hJ hsat]
  rfl
end DiagOrdOne
end GroundTheory.Heights₂.Heights.Inter
