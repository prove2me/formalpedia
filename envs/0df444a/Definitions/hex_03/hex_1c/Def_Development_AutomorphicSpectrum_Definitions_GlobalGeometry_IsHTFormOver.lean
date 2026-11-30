-- Prove2me | Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:08:03.036148+00:00
-- url     : https://prove2.me/theorems/031c94fc-bbfe-5b46-9a37-5675a4fba9cb
-- title:
--   Is HTForm Over
-- statement:
--   Definitions and structural lemmas for Is HTForm Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsHTFormOver.lean

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
def LieModel.IsHTFormOver (M : LieModel G ξ E) (N : ℕ) {R : Type} [CommRing R] (x : Spec (CommRingCat.of R) ⟶ X)
    (k : R →+* Ω) (w : Module.Dual Ω E) : Prop :=
  ∃ (_ : IsDomain R) (T : Type) (_ : CommGroup T) (Γ : BT.QFGroup R T)
    (i : Γ.G.left ⟶ G.left) (L : Type) (_ : AddCommGroup L) (_ : Module R L)
    (M₀ : LieModel G x L) (j : L → E) (χ : T →* Rˣ) (w₀ : Module.Dual R L),
    Γ.IsTorsionAlong G x N i ∧ (∀ e, (M.pt (j e)).left = Spec.map (CommRingCat.ofHom (dualMap k)) ≫ (M₀.pt e).left) ∧
      Γ.IsHT i M₀ N χ w₀ ∧ ∀ e, w (j e) = k (w₀ e)
def LieModel.IsHTFormAt (M : LieModel G ξ E) (N : ℕ) (p : Cpt ξ) (w : Module.Dual Ω E) : Prop :=
  M.IsHTFormOver N (R := X.presheaf.stalk p.1) (X.fromSpecStalk p.1) (genMap ξ p) w
def LieModel.htLat (M : LieModel G ξ E) (N : ℕ) : Lat ξ (Module.Dual Ω E) := fun p =>
  Submodule.span (regAt ξ p) {w | M.IsHTFormAt N p w}
end GlobalTheory.CompanionTheory.Ar


