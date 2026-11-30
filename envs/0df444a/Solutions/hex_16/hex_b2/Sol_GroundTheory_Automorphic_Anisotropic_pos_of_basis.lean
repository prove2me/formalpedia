-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.pos_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:57:51.978219+00:00
-- url     : https://prove2.me/submissions/744ef847-7727-457e-9c4d-5795ce23d583

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable [NumberField K] {D : Type*} [DivisionRing D] [Algebra K D] {d : ℕ} (b : Basis (Fin d) K D)
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (b' : Basis (Fin d) K D) : 0 < d := by
  refine Nat.pos_of_ne_zero fun h => ?_
  subst h
  exact one_ne_zero (b'.ext_elem fun i => i.elim0 : (1 : D) = 0)
end GroundTheory.Automorphic.Anisotropic
