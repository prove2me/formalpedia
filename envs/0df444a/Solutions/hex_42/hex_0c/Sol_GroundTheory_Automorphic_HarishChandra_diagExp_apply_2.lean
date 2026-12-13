-- Prove2me | solution 2 for GroundTheory.Automorphic.HarishChandra.diagExp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:33.445469+00:00
-- url     : https://prove2.me/submissions/a49908f1-384e-4057-9023-f9ef71fb4a68

import Mathlib
import Definitions.hex_0f.hex_63.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_ConstantCoeffRhoOneCanonMonomial
import Definitions.hex_fd.hex_6f.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Triangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}
open scoped IsMulCommutative
theorem solution (m : Fin n × Fin n →₀ ℕ) (i : Fin n) : diagExp m i = m (i, i) := by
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
  | (try unfold diagExp; first | rfl | simp_all | ring | omega | grind | aesop)
