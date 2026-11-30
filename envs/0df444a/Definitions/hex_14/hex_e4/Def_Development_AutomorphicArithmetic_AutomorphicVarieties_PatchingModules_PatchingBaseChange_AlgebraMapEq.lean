-- Prove2me | Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:06.929672+00:00
-- url     : https://prove2.me/theorems/14e40876-ce7e-421c-8a0c-3fe944fc29f3
-- title:
--   Algebra Map Eq
-- statement:
--   Definitions and structural lemmas for Algebra Map Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/AlgebraMapEq.lean

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open scoped TensorProduct
namespace UpperTheory.V.Pa
def Til (O O' R : Type) [CommRing O] [CommRing O'] [Algebra O O'] [CommRing R] [Algebra O R] : Type :=
  PowerSeries (O' ⊗[O] R)
namespace Til
variable (O O' R : Type) [CommRing O] [CommRing O'] [Algebra O O'] [CommRing R] [Algebra O R]
instance : CommRing (Til O O' R) := inferInstanceAs (CommRing (PowerSeries (O' ⊗[O] R)))
instance : Algebra O' (Til O O' R) := inferInstanceAs (Algebra O' (PowerSeries (O' ⊗[O] R)))
def C : O' ⊗[O] R →+* Til O O' R := PowerSeries.C
def ι : R →+* Til O O' R := (C O O' R).comp (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R).toRingHom
instance algR : Algebra R (Til O O' R) := (ι O O' R).toAlgebra
def s : Til O O' R := PowerSeries.X
def coeff (k : ℕ) (a : Til O O' R) : O' ⊗[O] R := PowerSeries.coeff k (show PowerSeries (O' ⊗[O] R) from a)
variable {O R} {R' : Type} [CommRing R'] [Algebra O R']
def map (f : R →ₐ[O] R') : Til O O' R →ₐ[O'] Til O O' R' :=
  PowerSeries.mapAlgHom (Algebra.TensorProduct.map (AlgHom.id O' O') f)
def act {M : Type} [AddCommGroup M] [Module R M] [Module O M] [IsScalarTower O R M] (m : M) :
    O' ⊗[O] R →ₗ[O] O' ⊗[O] M :=
  TensorProduct.map LinearMap.id ((LinearMap.toSpanSingleton R M m).restrictScalars O)
end Til
def lamEmb (O O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] (D : ℕ) : abelian₂ O Empty D →+* abelian₂ O' Unit D :=
  (MvPowerSeries.rename (Sum.map Empty.elim id : Empty ⊕ Fin D → Unit ⊕ Fin D) : abelian₂ O' Empty D →ₐ[O'] abelian₂ O' Unit D).toRingHom.comp
    (MvPowerSeries.map (algebraMap O O'))
variable {l : ℕ} [Fact l.Prime]
def RBC {F : GFrame l} {O O' : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] [CommRing O'] [IsLocalRing O']
    [Algebra ℤ_[l] O'] [Algebra O O'] [IsLocalHom (algebraMap O O')] {n : ℕ} (r : Resid F O n) (r' : Resid F O' n) : Prop :=
  (∀ i, r'.chib i = pushCh (ResidueField.map (algebraMap O O')) (r.chib i)) ∧
    (∀ v i, r'.psib v i = pushCh (ResidueField.map (algebraMap O O')) (r.psib v i)) ∧
    ∀ v i, r'.th v i = pushCh (algebraMap O O') (r.th v i)
structure BaseRel {L : Loc} {G0 : Glob l L} {O O' : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] [CommRing O']
    [IsLocalRing O'] [Algebra ℤ_[l] O'] [Algebra O O'] {n : ℕ} {r : Resid G0.frame O n} {r' : Resid G0.frame O' n}
    {B : Type} [CommRing B] [Algebra O B] [IsCO O B] [IsCO O' (Til O O' B)] {u : Pair r B} {u' : Pair r' (Til O O' B)}
    {J : Ideal B} {J' : Ideal (Til O O' B)} {D : ℕ} (b : TWBase u J Empty D) (b' : TWBase u' J' Unit D)
    (τ : Til O O' (abelian₂ O Empty D) ≃ₐ[O'] abelian₂ O' Unit D) where
  wt : b'.wt = ⟨b.wt.v, b.wt.i, b.wt.γ, fun k => algebraMap O O' (b.wt.c k)⟩
  lam : ∀ a, b'.lam (τ a) = Til.map O' b.lam a
  μ : Til O O' B ⊗[B] b.M ≃ₗ[Til O O' B] b'.M
end UpperTheory.V.Pa


