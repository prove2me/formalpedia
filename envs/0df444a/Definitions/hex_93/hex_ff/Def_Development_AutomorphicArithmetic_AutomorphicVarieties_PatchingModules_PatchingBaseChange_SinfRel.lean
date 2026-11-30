-- Prove2me | Definitions.hex_93.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_SinfRel
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_SinfRel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:38:07.890385+00:00
-- url     : https://prove2.me/theorems/93ff97b7-6189-5a18-b4d7-a08bfae3509e
-- title:
--   Sinf Rel
-- statement:
--   Definitions and structural lemmas for Sinf Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/SinfRel.lean

import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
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
variable {l : ℕ} [Fact l.Prime]
structure SinfRel (l : ℕ) {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {D q n : ℕ}
    (τ : Til O O' (abelian₂ O Empty D) ≃ₐ[O'] abelian₂ O' Unit D) (τS : Til O O' (Sinf O Empty D q n) ≃ₐ[O'] Sinf O' Unit D q n) :
    Prop where
  X : ∀ p, τS (Til.ι O O' _ (MvPowerSeries.X p)) = MvPowerSeries.X p
  C : ∀ a : abelian₂ O Empty D, τS (Til.ι O O' _ (MvPowerSeries.C a)) = MvPowerSeries.C (lamEmb O O' D a)
  cc : ∀ c : Sinf O Empty D q n →ₐ[O] abelian₂ O Empty D, (∀ z, c z = MvPowerSeries.constantCoeff z) →
    ∀ z, MvPowerSeries.constantCoeff (τS z) = τ (Til.map O' c z)
  del : ∀ a : Fin q → ℕ, delIdeal l (abelian₂ O' Unit D) n a =
    (delIdeal l (abelian₂ O Empty D) n a).map ((τS.toRingEquiv : _ →+* Sinf O' Unit D q n).comp (Til.ι O O' _))
structure RingRel {L : Loc} {G0 G : Glob l L} {O O' : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] [CommRing O']
    [IsLocalRing O'] [Algebra ℤ_[l] O'] [Algebra O O'] {n : ℕ} {r : Resid G0.frame O n} {r' : Resid G0.frame O' n}
    {B : Type} [CommRing B] [Algebra O B] [IsCO O B] {B' : Type} [CommRing B'] [Algebra O' B'] [IsCO O' B']
    {u : Pair r B} {u' : Pair r' B'} {J : Ideal B} {J' : Ideal B'} {D : ℕ} {b : TWBase u J Empty D}
    {b' : TWBase u' J' Unit D} {h : G.Hom G0} {q : ℕ} {ut : Fin q → Fin n → O} {ut' : Fin q → Fin n → O'} {N : ℕ}
    (A : TWRing b h ut N) (A' : TWRing b' h ut' N)
    (τS : Til O O' (Sinf O Empty D q n) ≃ₐ[O'] Sinf O' Unit D q n) where
  ρ : Til O O' A.R ≃ₐ[O'] A'.R
  maps : A.p.Maps ((ρ.toRingEquiv : _ →+* A'.R).comp (Til.ι O O' A.R)) A'.p.D A'.p.ψ
  s : ∀ z, A'.s (τS z) = ρ (Til.map O' A.s z)
  U : ∀ j i, A'.U j i = ρ (Til.ι O O' A.R (A.U j i))
  ν : Til O O' A.R ⊗[A.R] A.M ≃+ A'.M
  ν_smul : ∀ t m, ν (t • m) = ρ t • ν m
end UpperTheory.V.Pa


