-- Prove2me | Definitions.hex_c4.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_MultiplicationEtaleTorsion
-- name    : Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_MultiplicationEtaleTorsion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:09:51.678299+00:00
-- url     : https://prove2.me/theorems/c4984286-38d1-4ba3-bbb8-b65eca99eb7a
-- title:
--   Multiplication Etale Torsion
-- statement:
--   Definitions and structural lemmas for Multiplication Etale Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/AbelianSchemeLaw/MultiplicationEtaleTorsion.lean

import Mathlib
import Definitions.hex_45.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {S : Scheme.{0}}
def translDiffPow (A : Over S) [GrpObj A] (L : LB A.left) (N : ℕ) {T : Over S} (x : T ⟶ A) :
    LB (T ⊗ A).left :=
  LB.LinComb L (K := Fin 2) ![(translPt A x).left, (snd T A).left] ![(N : ℤ), -(N : ℤ)]
def MemK (A : Over S) [GrpObj A] (L : LB A.left) (N : ℕ) {T : Over S} (x : T ⟶ A) : Prop :=
  ∀ p : T.left, ∃ V : T.left.Opens, p ∈ V ∧
    ∃ c : LB.Gen ((translDiffPow A L N x).pull ((fst T A).left ⁻¹ᵁ V).ι), c.IsGen
def mulPullDiff (A : Over S) [GrpObj A] (L : LB A.left) (n : ℕ) : LB A.left :=
  LB.LinComb L (K := Fin 2) ![(mulN A n).left, 𝟙 A.left] ![1, -((n : ℤ) ^ 2)]
def KPowEqTorsion : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (N : ℕ), 1 ≤ N →
    ∀ (T : Over S) (x : T ⟶ P.A), MemK P.A P.L N x ↔ x ^ N = 1
def MulPullIso : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ),
    ∃ c : LB.Gen (mulPullDiff P.A P.L n), c.IsGen
def MulFiniteFlatOnto : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ), 1 ≤ n →
    IsFinite (mulN P.A n).left ∧ Flat (mulN P.A n).left ∧ Surjective (mulN P.A n).left
def MulEtale : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ), 1 ≤ n →
    IsUnit (n : Γ(S, ⊤)) →
    (IsFinite (mulN P.A n).left ∧ Etale (mulN P.A n).left ∧ Surjective (mulN P.A n).left ∧
      ∀ a : P.A.left, (mulN P.A n).left.finrank a = n ^ (2 * P.g)) ∧
    (IsFinite (torsion P.A n).hom ∧ Etale (torsion P.A n).hom ∧
      ∀ s : S, (torsion P.A n).hom.finrank s = n ^ (2 * P.g))
def TorsionCard : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ), 1 ≤ n →
    ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ S), (n : K) ≠ 0 →
      Nat.card {y : Over.mk s ⟶ P.A // y ^ n = 1} = n ^ (2 * P.g)
def MulMorphism : Prop := MulFiniteFlatOnto ∧ MulEtale ∧ TorsionCard
def Laws : Prop := KPowEqTorsion ∧ MulPullIso ∧ MulMorphism
example (A : Over S) [GrpObj A] (L : LB A.left) {T : Over S} (x : T ⟶ A) :
    translDiffPow A L 1 x = translDiff A L x := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationEtaleTorsion


