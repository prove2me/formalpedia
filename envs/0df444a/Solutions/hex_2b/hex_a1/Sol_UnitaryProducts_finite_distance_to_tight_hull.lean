-- Prove2me | solution 1 for UnitaryProducts.finite_distance_to_tight_hull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:19:38.217765+00:00
-- url     : https://prove2.me/submissions/22ac1fca-375e-4647-a77b-1f144b8285b9

module
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (ev : Fin d → ℝ)
    (S : Finset (Fin d)) (hS : S.Nonempty) {m r z : ℝ}
    (hin : ∀ i ∈ S, |ev i - m| ≤ r)
    (hleft : ∃ i ∈ S, ev i = m - r) (hright : ∃ i ∈ S, ev i = m + r)
    (hout : r ≤ |z - m|) :
    S.inf' hS (fun i ↦ |ev i-z|) = |z-m|-r := by
  apply le_antisymm
  · rcases le_total z m with hz | hz
    · obtain ⟨i, hi, he⟩ := hleft
      refine (Finset.inf'_le (fun i ↦ |ev i-z|) hi).trans_eq ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hz)] at hout ⊢
      rw [he, abs_of_nonneg (by linarith)]; ring
    · obtain ⟨i, hi, he⟩ := hright
      refine (Finset.inf'_le (fun i ↦ |ev i-z|) hi).trans_eq ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hout ⊢
      rw [he, abs_of_nonpos (by linarith)]; ring
  · exact Finset.le_inf' hS _ fun i hi ↦ by
      linarith [abs_sub_le z (ev i) m, abs_sub_comm z (ev i), hin i hi]
end UnitaryProducts
