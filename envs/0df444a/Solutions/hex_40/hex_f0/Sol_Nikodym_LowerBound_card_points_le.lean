-- Prove2me | solution 1 for Nikodym.LowerBound.card_points_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:53:30.722136+00:00
-- url     : https://prove2.me/submissions/c92b5b62-be9c-47ab-9524-a766b5b2bd8a

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Theorems.hex_bc.hex_7a.Thm_Nikodym_LowerBound_card_points_mul_pow_le
import Theorems.hex_3b.hex_7b.Thm_Nikodym_LowerBound_LineIn_mono


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (H : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime)
variable [DecidablePred fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)]
include H hI
namespace Nikodym.LowerBound
theorem _root_.solution :
    #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)) ≤
      degree I * Fintype.card F ^ quotDim I := by
  set N := #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x))
  set k := quotDim I
  set q := Fintype.card F
  set c := d * q + k
  have key : ∀ r : ℕ, 1 ≤ r → (N : ℝ) ≤ degree I * ((q : ℝ) + (c : ℝ) / r) ^ k := by
    intro r hr
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have h : (N : ℝ) * (r : ℝ) ^ k ≤ degree I * ((q : ℝ) * r + c) ^ k := by
      exact_mod_cast card_points_mul_pow_le H hI hr
    have hq : (q : ℝ) + c / r = (q * r + c) / r := by
      field_simp
    rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hr' k)]
    exact h
  have hlim : Tendsto (fun r : ℕ ↦ (degree I : ℝ) * ((q : ℝ) + (c : ℝ) / r) ^ k) atTop
      (𝓝 (degree I * (q : ℝ) ^ k)) := by
    have := (((tendsto_const_nhds (x := (q : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))).pow k).const_mul (degree I : ℝ)
    rwa [add_zero] at this
  have hle : (N : ℝ) ≤ degree I * (q : ℝ) ^ k :=
    ge_of_tendsto hlim ((eventually_ge_atTop 1).mono key)
  exact_mod_cast hle
end Nikodym.LowerBound
