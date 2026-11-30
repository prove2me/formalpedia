-- Prove2me | Definitions.hex_01.hex_2e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NerveAffineRepresentable
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_NerveAffineRepresentable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:54.171212+00:00
-- url     : https://prove2.me/theorems/012e254e-4d5c-5199-a74c-838ba77e5f1c
-- title:
--   Nerve Affine Representable
-- statement:
--   Definitions and structural lemmas for Nerve Affine Representable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/NerveAffineRepresentable.lean

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_58.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedByUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory.LevelRep
noncomputable section
abbrev Smp (D : Type) [CommRing D] (d p : ℕ) (A : Type) [CommRing A] : Type :=
  {x : Fin (p + 1) → (Vec D d).obj A // ∀ i j, (Vec D d).rel (x i) (x j)}
variable {D : Type} [CommRing D] {d p : ℕ}
theorem rel_iff {A : Type} [CommRing A] {x y : (Vec D d).obj A} :
    (Vec D d).rel x y ↔ x.1.1 = y.1.1 ∧ ∃ u : Aˣ, x.1.2 = fun j => (u : A) * y.1.2 j := Iff.rfl
def smpMap {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (x : Smp D d p A) : Smp D d p A' :=
  ⟨fun i => (Vec D d).map f (x.1 i), fun i j => (Vec D d).map_rel f (x.2 i j)⟩
theorem exists_unit {A : Type} [CommRing A] (x : Smp D d p A) (k : Fin p) :
    ∃ u : Aˣ, (x.1 k.succ).1.2 = fun j => (u : A) * (x.1 0).1.2 j :=
  (rel_iff.1 (x.2 k.succ 0)).2
def uOf {A : Type} [CommRing A] (x : Smp D d p A) (k : Fin p) : Aˣ :=
  Classical.choose (exists_unit x k)
def toRing {A : Type} [CommRing A] (x : Smp D d p A) : MvPolynomial (Fin d ⊕ Fin p) D →+* A :=
  MvPolynomial.eval₂Hom (x.1 0).1.1 (Sum.elim (x.1 0).1.2 fun k => (uOf x k : A))
def Jd (D : Type) [CommRing D] (d p : ℕ) : Ideal (MvPolynomial (Fin d ⊕ Fin p) D) :=
  Ideal.span (Set.range fun j : Fin d => (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin d ⊕ Fin p) D)) *
    Ideal.span {∏ k : Fin p, (MvPolynomial.X (Sum.inr k) : MvPolynomial (Fin d ⊕ Fin p) D)}
def wOf {A : Type} [CommRing A] (w : Fin p → Aˣ) (i : Fin (p + 1)) : Aˣ :=
  Fin.cases 1 w i
def ofRing {A : Type} [CommRing A] (ξ : MvPolynomial (Fin d ⊕ Fin p) D →+* A)
    (h1 : Ideal.span (Set.range fun j : Fin d => ξ (MvPolynomial.X (Sum.inl j))) = ⊤) (w : Fin p → Aˣ) :
    Smp D d p A :=
  ⟨fun i => ⟨(ξ.comp MvPolynomial.C, fun j => ξ (MvPolynomial.X (Sum.inl j)) * (wOf w i : A)),
      span_mul_unit _ (wOf w i).isUnit h1⟩,
    fun i j => rel_iff.2 ⟨rfl, wOf w i * (wOf w j)⁻¹, funext fun l => by
      change ξ (MvPolynomial.X (Sum.inl l)) * (wOf w i : A) =
        ((wOf w i * (wOf w j)⁻¹ : Aˣ) : A) * (ξ (MvPolynomial.X (Sum.inl l)) * (wOf w j : A))
      rw [Units.val_mul, mul_comm (ξ _) (wOf w j : A), mul_assoc, ← mul_assoc _ (wOf w j : A), Units.inv_mul, one_mul,
        mul_comm]⟩⟩
end
end UpperTheory.LevelRep


