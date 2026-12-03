-- Prove2me | Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:36:17.946182+00:00
-- url     : https://prove2.me/theorems/4810b918-f1b4-5fe1-90fe-dfd0c455a5a0
-- title:
--   Rees Natural
-- statement:
--   Definitions and structural lemmas for Rees Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V V' : X.Opens} (hle : V' ≤ V)
lemma algV_res (a : A) : resO hle (algV X V a) = algV X V' a := by
  have := Scheme.Hom.appLE_map (X ↘ Spec (.of A)) (U := ⊤) (le_top : V ≤ _) (homOfLE hle).op
  exact congrArg (fun f : Γ(Spec (.of A), ⊤) ⟶ Γ(X, V') => f.hom ((Scheme.ΓSpecIso (.of A)).inv a))
    this
variable (I) in

abbrev resS : Γ(reesScheme I X, reesPr I X ⁻¹ᵁ V) →+* Γ(reesScheme I X, reesPr I X ⁻¹ᵁ V') :=
  resO (Scheme.Hom.preimage_mono _ hle)
variable (F) in

def resFA : Γ(F, V) →ₗ[A] Γ(F, V') where
  toFun := resF F hle
  map_add' := map_add _
  map_smul' a m := by
    change resF F hle (algV X V a • m) = algV X V' a • resF F hle m
    rw [resF_smul, algV_res]
variable (hF : IsCoherent F) (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
end
section Base
variable {A : Type u} [CommRing A] (I : Ideal A) (X : Scheme.{u}) [X.Over (Spec (.of A))]
instance [LocallyOfFiniteType (X ↘ Spec (.of A))] :
    LocallyOfFiniteType (reesScheme I X ↘ Spec (.of (reesAlgebra I))) := by
  change LocallyOfFiniteType (pullback.snd (X ↘ Spec (.of A)) (reesStructure I))
  infer_instance
variable {I X}
end Base
end GroundTheory.Arith.SchemeCoh


