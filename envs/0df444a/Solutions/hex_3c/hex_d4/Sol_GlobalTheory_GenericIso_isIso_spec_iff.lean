-- Prove2me | solution 1 for GlobalTheory.GenericIso.isIso_spec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:31:22.207579+00:00
-- url     : https://prove2.me/submissions/91f79520-29b6-4cda-bad8-0569efb913e2

import Mathlib
import Definitions.hex_fb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowSmulKerEqZeroOfDense
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TensorProduct
open GlobalTheory
open GlobalTheory.GenericIso
variable {R A₀ A : Type} [CommRing R] [CommRing A₀] [CommRing A] [Algebra R A₀] [Algebra R A]
  (f : A₀ →ₐ[R] A) (B : Type) [CommRing B] [Algebra R B]
namespace GlobalTheory.GenericIso
theorem _root_.solution {C D : Type} [CommRing C] [CommRing D] (φ : C →+* D) :
    IsIso (Spec.map (CommRingCat.ofHom φ)) ↔ Function.Bijective φ := by
  rw [isIso_SpecMap_iff]
  rfl
end GlobalTheory.GenericIso
