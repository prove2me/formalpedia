-- Prove2me | solution 1 for PaperI.Split.dualcert_caseII
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:55:56.91852+00:00
-- url     : https://prove2.me/submissions/72976d2e-fd0e-4eb2-b73e-a8a544396115

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_2f.hex_ea.Thm_PaperI_Split_NII_nonneg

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
theorem _root_.solution (p s q : ℝ) (hs : 2 ≤ s) (hsp : s ≤ p) (hp : 3 ≤ p) (hq : 0 ≤ q)
    (H : (s-1)*(s-2) ≤ q*(p-2)) (hb : p = s ∨ s + 1 ≤ p) :
    ((2*p^2 - 2*p*q - q^2)/12) - p/2
      ≤ (1/(p-2)) * ((p*(p-1)*(p-2) - s*(s-1)*(s-2))/6)
          - ((p-s)/(p-2) - (1 - q/(s-1))) * (s*(s-1)/2) := by
  have hs1 : s - 1 ≠ 0 := by
    linarith
  have hp2 : p - 2 ≠ 0 := by
    linarith
  field_simp at *;
  rw [ le_div_iff₀ ] <;> nlinarith [ NII_nonneg p s q hs hsp hq H hb ]
end PaperI.Split
