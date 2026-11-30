-- Prove2me | Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:46:47.064629+00:00
-- url     : https://prove2.me/theorems/204736b8-31c9-55da-970a-d07532059aa6
-- title:
--   Gl Operators Form Representation
-- statement:
--   Definitions and structural lemmas for Gl Operators Form Representation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/GlOperatorsFormRepresentation.lean

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
def GlOperatorsFormRepresentation : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N m k : ℕ) (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k),
    Function.Injective e → IsGLRep (glOpsE F LL S e)
def IsotypicZeroOfNonDominant : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N m k : ℕ) (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k),
    Function.Injective e → ∀ a : Fin m → ℤ, ¬ Dominant a → isoSub (glOpsE F LL S e) a = ⊥
def ProjectorsPreserveMultidegree : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N m k : ℕ) (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k),
    Function.Injective e → ∀ pr : (Fin m → ℤ) → Module.End F (MvPolynomial (Fin N × Fin k) F),
    DecSys (isoSub (glOpsE F LL S e)) pr → ∀ (B : Fin N → ℕ) (a : Fin m → ℤ), ∀ x ∈ Pol F k B, pr a x ∈ Pol F k B
def TypeSumsByEvaluation : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N m k : ℕ) (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)
    (dcd : Fin k → Option (Fin m)), (∀ a, dcd (e a) = some a) → (∀ c a, dcd c = some a → c = e a) →
    ∀ (pi : Set (Fin m → ℤ)) (x : MvPolynomial (Fin N × Fin k) F),
    (x ∈ ⨆ a ∈ pi, isoSub (glOpsE F LL S e) a) ↔ ∀ y, Tev dcd y x ∈ ⨆ a ∈ pi, isoSub (glOps F m LL S) a
def ProjectorsCommuteNested : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N m k : ℕ) (LL : Letters (Fin N)) (S S' : Set (Fin N)) (e : Fin m → Fin k),
    Function.Injective e → (S ⊆ S' ∨ S' ⊆ S) →
    ∀ pr pr' : (Fin m → ℤ) → Module.End F (MvPolynomial (Fin N × Fin k) F),
    DecSys (isoSub (glOpsE F LL S e)) pr → DecSys (isoSub (glOpsE F LL S' e)) pr' →
    ∀ a b, pr a * pr' b = pr' b * pr a
def ProjectorsCommuteDisjoint : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N m m' k : ℕ) (LL : Letters (Fin N)) (S S' : Set (Fin N))
    (e : Fin m → Fin k) (e' : Fin m' → Fin k), Function.Injective e → Function.Injective e' →
    (∀ a a', e a ≠ e' a') →
    ∀ (pr : (Fin m → ℤ) → Module.End F (MvPolynomial (Fin N × Fin k) F))
      (pr' : (Fin m' → ℤ) → Module.End F (MvPolynomial (Fin N × Fin k) F)),
    DecSys (isoSub (glOpsE F LL S e)) pr → DecSys (isoSub (glOpsE F LL S' e')) pr' →
    ∀ a b, pr a * pr' b = pr' b * pr a
def ExternalProductBasis : Prop :=
  ∀ (R : Type) [CommRing R] (N r K : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ),
    LinearIndependent R (pvec R r K LL B) ∧ Submodule.span R (Set.range (pvec R r K LL B)) = Pol R (r + K) B
def RestLowPl : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N r K : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) (i : Fin (N + 1))
    (pi : Set (Fin r → ℤ)), DomLowerSet pi →
    Pol F (r + K) B ⊓ (⨆ a ∈ pi, isoSub (glOpsE F LL {j | j.val < i.val} (Fin.castAdd K)) a) =
      Submodule.span F (pvec F r K LL B '' {x | x.1.1.1 i ∈ pi})
def RestLowTan : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N r K : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) (i : Fin (N + 1))
    (pi : Set (Fin K → ℤ)), DomLowerSet pi →
    Pol F (r + K) B ⊓ (⨆ a ∈ pi, isoSub (glOpsE F LL {j | j.val < i.val} (Fin.natAdd r)) a) =
      Submodule.span F (pvec F r K LL B '' {x | x.1.2.1 i ∈ pi})
end Formalism.MainNotions.G.ColumnFamilies


