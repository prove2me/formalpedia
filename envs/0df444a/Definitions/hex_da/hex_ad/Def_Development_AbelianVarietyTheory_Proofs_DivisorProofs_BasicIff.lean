-- Prove2me | Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:34.710846+00:00
-- url     : https://prove2.me/theorems/daad6c34-ece9-4c89-90d3-7c35d7bdb2f9
-- title:
--   Basic Iff
-- statement:
--   Definitions and structural lemmas for Basic Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BasicIff.lean

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace GlobalTheory.HilbAff
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {r : ℕ} {T : Scheme.{0}}
abbrev subStr (y : (functor A B r).obj (op T)) : y.2.1.subscheme ⟶ T :=
  y.2.1.subschemeι ≫ pullback.snd _ y.1
def Sec (y : (functor A B r).obj (op T)) (U : T.Opens) : Type :=
  Γ(y.2.1.subscheme, subStr A B y ⁻¹ᵁ U)
instance (y : (functor A B r).obj (op T)) (U : T.Opens) : CommRing (Sec A B y U) :=
  inferInstanceAs (CommRing Γ(y.2.1.subscheme, subStr A B y ⁻¹ᵁ U))
instance (y : (functor A B r).obj (op T)) (U : T.Opens) : Algebra Γ(T, U) (Sec A B y U) :=
  ((subStr A B y).app U).hom.toAlgebra
def gen (y : (functor A B r).obj (op T)) (U : T.Opens) (b : B) : Sec A B y U :=
  ((y.2.1.subschemeι ≫ pullback.fst _ y.1).appLE ⊤ (subStr A B y ⁻¹ᵁ U) (by simp)).hom
    ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b)
def coord {N : ℕ} (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N)
    (y : (functor A B r).obj (op T)) (U : T.Opens) : (Fin r → Γ(T, U)) →ₗ[Γ(T, U)] Sec A B y U :=
  Fintype.linearCombination Γ(T, U) (fun k => gen A B y U (e (σ k)))
end GlobalTheory.HilbAff


