-- Prove2me | solution 1 for PaperI.Split.wcom_sum_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:56:53.416284+00:00
-- url     : https://prove2.me/submissions/0da58b29-04f6-4624-bb41-8a445a4e9ccb

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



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
theorem _root_.solution (w2 : CliqueTri G → ℝ) :
    (∑ T, wcom G w2 T) = (∑ t, w2 t) + (∑ T, w1 G T) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [wcom, w1, Finset.sum_const_zero, zero_add]
end PaperI.Split
