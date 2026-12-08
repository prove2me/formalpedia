-- Prove2me | solution 3 for BKAR.Forest.firstRecursiveBoundaryRemainder_eq_localRecursiveBoundaryRemainder_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:06:47.686493+00:00
-- url     : https://prove2.me/submissions/5b1f7eb6-e834-424e-9e65-3fbee56715b3

import Definitions.hex_20.hex_d4.Def_BKAR_OrderedAssembly_AllBranchesRegrouping
import Definitions.hex_19.hex_4d.Def_BKAR_OrderedAssembly_AllBranchesTelescoping
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution
    (choices : ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ) :
    firstRecursiveBoundaryRemainder choices ρ =
      localRecursiveBoundaryRemainder choices (Forest.empty V) [] [] 1 ρ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold firstRecursiveBoundaryRemainder; try unfold choices; try unfold localRecursiveBoundaryRemainder; first | rfl | simp_all | ring | omega | grind | aesop)
