-- Prove2me | solution 1 for Annulus.mem_cell_of_central
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:04.781675+00:00
-- url     : https://prove2.me/submissions/0ec53f79-da29-4894-8c3b-b3aefc3de1fa

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Theorems.hex_f6.hex_f9.Thm_Annulus_side_iff
public import Theorems.hex_fc.hex_58.Thm_Annulus_abs_inner_le_norm_of_unit
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}
variable [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w r : ℝ} (hw : EqualWidth P w)
    (hwρ : w ≤ kRho / 1000) (hrρ : r ≤ kRho / 2000) {S A : Finset ι} {p0 : Plane}
    (hp0 : p0 ∈ cell P S A) (hp0r : ‖p0‖ ≤ r) {x : Plane} (hx : ‖x‖ < 5 / 100 * kRho)
    (hxc : ∀ k ∈ S, IsCentral (P k) → inner ℝ x (outN P A k) < outC P A k) :
    x ∈ cell P S A := by
  have hρ := kRho_pos
  refine ⟨by have : kRho < 1 := by norm_num [kRho]
             linarith, fun k hk => (side_iff P A k x).2 ?_⟩
  by_cases hc : IsCentral (P k)
  · exact hxc k hk hc
  have hmid : 7 / 100 * kRho < |(P k).mid| := by unfold IsCentral at hc; push_neg at hc; exact hc
  have hp := (side_iff P A k p0).1 (hp0.2 k hk)
  have h1 : |inner ℝ p0 (P k).n| ≤ r := (abs_inner_le_norm_of_unit (P k).norm_n p0).trans hp0r
  have h2 : |inner ℝ x (P k).n| < 5 / 100 * kRho :=
    lt_of_le_of_lt (abs_inner_le_norm_of_unit (P k).norm_n x) hx
  have hwk := hw k
  unfold outN outC at hp ⊢
  simp only [Plank.mid, Plank.width] at hmid hwk
  rw [abs_lt] at h2
  rw [abs_le] at h1
  by_cases hkA : k ∈ A
  · simp only [hkA, if_true] at hp ⊢
    rcases lt_abs.1 hmid with h | h <;> linarith [(P k).a_le_b]
  · simp only [hkA, if_false, inner_neg_right] at hp ⊢
    rcases lt_abs.1 hmid with h | h <;> linarith [(P k).a_le_b]
end Annulus
