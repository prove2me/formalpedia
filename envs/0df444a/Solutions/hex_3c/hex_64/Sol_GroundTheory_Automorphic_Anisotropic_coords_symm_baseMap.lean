-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.coords_symm_baseMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:16:47.140646+00:00
-- url     : https://prove2.me/submissions/3d651d89-09a2-4656-90d8-1d74a0d3d78f

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
import Theorems.hex_eb.hex_e5.Thm_GroundTheory_Automorphic_Anisotropic_coords_baseMap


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
variable {A : Type*} [Ring A] [Algebra K A] (b : Basis κ K A)
variable (R : Type*) [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
variable {R}
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (f : R →ₐ[K] R') (y : κ → R) :
    (coords b R').symm (f ∘ y) = baseMap f ((coords b R).symm y) := by
  apply (coords b R').injective
  rw [LinearEquiv.apply_symm_apply, coords_baseMap, LinearEquiv.apply_symm_apply]
end GroundTheory.Automorphic.Anisotropic
