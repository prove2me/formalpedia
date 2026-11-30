-- Prove2me | solution 1 for PaperI.Split.NII_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:54:16.101371+00:00
-- url     : https://prove2.me/submissions/7671f6f1-f54b-4338-9c13-d82d6d96dc43

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution (p s q : ℝ) (hs : 2 ≤ s) (hsp : s ≤ p) (hq : 0 ≤ q)
    (H : (s-1)*(s-2) ≤ q*(p-2)) (hb : p = s ∨ s + 1 ≤ p) :
    0 ≤ 2*p^2*q + 4*p^2 + p*q^2 - 6*p*q*s - 4*p*q - 8*p - 2*q^2 + 12*q*s
          + 4*s^3 - 12*s^2 + 8*s := by
  cases hb;
  · subst_vars; nlinarith [ sq_nonneg ( q - 2 * s ) ] ;
  · by_contra h_neg;
    have h_nonneg : 0 ≤ (p - 2) * (2 * p ^ 2 * q + 4 * p ^ 2 + p * q ^ 2 - 6 * p * q * s - 4 * p * q - 8 * p - 2 * q ^ 2 + 12 * q * s + 4 * s ^ 3 - 12 * s ^ 2 + 8 * s) := by
      by_cases hq2 : q ≥ 2 * s - p;
      · have h_nonneg : 0 ≤ (p - 2) * (q - (3 * s - p)) ^ 2 := by
          exact mul_nonneg ( by linarith ) ( sq_nonneg _ );
        nlinarith [ mul_le_mul_of_nonneg_left hq2 ( sub_nonneg.mpr hsp ), mul_le_mul_of_nonneg_left hq2 ( sub_nonneg.mpr hs ), mul_le_mul_of_nonneg_left hq2 ( sub_nonneg.mpr ‹s + 1 ≤ p› ), mul_le_mul_of_nonneg_left ‹s + 1 ≤ p› ( sub_nonneg.mpr hs ), mul_le_mul_of_nonneg_left ‹s + 1 ≤ p› ( sub_nonneg.mpr ‹s + 1 ≤ p› ) ];
      · nlinarith [ sq_nonneg ( p - 2 ), sq_nonneg ( q - ( 3 * s - p ) ) ];
    exact h_neg ( by nlinarith )
end PaperI.Split
