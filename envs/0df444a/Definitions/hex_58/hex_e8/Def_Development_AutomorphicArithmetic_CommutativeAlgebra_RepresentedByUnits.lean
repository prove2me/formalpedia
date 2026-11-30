-- Prove2me | Definitions.hex_58.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedByUnits
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedByUnits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:42.067844+00:00
-- url     : https://prove2.me/theorems/58e8ce07-b0bc-5bac-a656-f50acf0278c9
-- title:
--   Represented By Units
-- statement:
--   Definitions and structural lemmas for Represented By Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RepresentedByUnits.lean

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory
theorem specOf_prime {B : Type} [CommRing B] {T : Scheme.{0}} (ξ : B →+* Γ(T, ⊤)) (t : T) :
    (show PrimeSpectrum B from specOf ξ t).asIdeal =
      ((show PrimeSpectrum Γ(T, ⊤) from T.toSpecΓ t).asIdeal).comap ξ := by
  rfl
theorem specOf_mem {B : Type} [CommRing B] (J : Ideal B) (U : (Spec (CommRingCat.of B)).Opens)
    (hU : IsCompl' J U) {T : Scheme.{0}} (ξ : B →+* Γ(T, ⊤)) (hξ : J.map ξ = ⊤) (t : T) : specOf ξ t ∈ U := by
  rw [hU, specOf_prime]
  intro h
  have h1 : J.map ξ ≤ (show PrimeSpectrum Γ(T, ⊤) from T.toSpecΓ t).asIdeal := Ideal.map_le_iff_le_comap.2 h
  rw [hξ] at h1
  exact (show PrimeSpectrum Γ(T, ⊤) from T.toSpecΓ t).isPrime.ne_top (top_le_iff.1 h1)
noncomputable def pointsMap {B : Type} [CommRing B] (J : Ideal B) (U : (Spec (CommRingCat.of B)).Opens) (hU : IsCompl' J U)
    (P : PSh) (ψ : ∀ T : Scheme.{0}, P.obj (op T) → (B →+* Γ(T, ⊤)))
    (hnat : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (x : P.obj (op T)), ψ T' (P.map f.op x) = f.appTop.hom.comp (ψ T x))
    (htop : ∀ (T : Scheme.{0}) (x : P.obj (op T)), J.map (ψ T x) = ⊤) : P ⟶ yoneda.obj (U : Scheme.{0}) where
  app T := TypeCat.ofHom fun x => IsOpenImmersion.lift U.ι (specOf (ψ T.unop x)) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    exact specOf_mem J U hU _ (htop T.unop x) t)
  naturality T T' g := by
    ext x
    change IsOpenImmersion.lift U.ι _ _ = g.unop ≫ IsOpenImmersion.lift U.ι _ _
    apply (cancel_mono U.ι).1
    rw [Category.assoc, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, comp_specOf]
    exact congrArg specOf (hnat g.unop x)
end UpperTheory


