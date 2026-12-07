-- Prove2me | solution 2 for GroundTheory.Automorphic.Anisotropic.baseMap_eq_tensorMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:36:42.890815+00:00
-- url     : https://prove2.me/submissions/68df53e4-93a1-4f25-b4f1-9ce7dec4528c

import Mathlib
import Definitions.hex_d3.hex_48.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryRes
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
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
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
local notation "𝒩" => Fintype.card (ι × κ)
variable (R : Type*) [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
theorem solution (f : R →ₐ[K] R') :
    (baseMap f : R ⊗[K] E →ₐ[K] R' ⊗[K] E) = tensorMap E f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
