-- Prove2me | solution 3 for ReciprocityTheory.DiscreteGroups.LocalClassField.mem_resK_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:45.64049+00:00
-- url     : https://prove2.me/submissions/7b23f84b-2332-48af-91b0-768dda8b2a80

import Definitions.hex_ef.hex_03.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PowPowSuccSub
import Definitions.hex_7a.hex_df.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtA
import Theorems.hex_35.hex_74.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_mem_resK_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
theorem solution (c : kbar p) :
    c ∈ resK p K ↔ ∃ x : Obar p, (x : PadicAlgCl p) ∈ K ∧ IsLocalRing.residue (Obar p) x = c := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold PadicAlgCl; try unfold IsLocalRing.residue; try unfold Obar; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
