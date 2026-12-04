-- Prove2me | Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- name    : Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:23:11.613149+00:00
-- url     : https://prove2.me/theorems/aee3fe7e-5ff2-527d-8b54-394e18b31c50
-- title:
--   Cx Pass Met
-- statement:
--   Definitions and structural lemmas for Cx Pass Met, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.IndefR.CxPass.BlockMetrics
open Formalism.L2.DIV
end Formalism.IndefR.CxPass.BlockMetrics
namespace Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
def QuotThrough : Prop := ∀ (n m d d' : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.PosDef →
    ∀ (P : Matrix (Fin d) (Fin n) ℂ), Function.Surjective P.mulVec →
    ∀ (C : Matrix (Fin n) (Fin m) ℂ) (D : Matrix (Fin m) (Fin n) ℂ), D * C = 1 → (C * D)ᴴ * A = A * (C * D) →
    ∀ (N : Matrix (Fin d) (Fin d) ℂ), P * (C * D) = N * P →
    ∀ (P' : Matrix (Fin d') (Fin m) ℂ), Function.Surjective P'.mulVec →
    ∀ (J : Matrix (Fin d) (Fin d') ℂ), Function.Injective J.mulVec → P * C = J * P' →
    quotMetC P' (Cᴴ * A * C) = Jᴴ * quotMetC P A * J
def QuotUnitary : Prop := ∀ (n d : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.PosDef →
    ∀ (P : Matrix (Fin d) (Fin n) ℂ), Function.Surjective P.mulVec →
    ∀ (R : Matrix (Fin n) (Fin n) ℂ), Rᴴ * A * R = A → IsUnit R.det →
    ∀ (N : Matrix (Fin d) (Fin d) ℂ), P * R = N * P → Nᴴ * quotMetC P A * N = quotMetC P A
section Gen
variable {α : Type} [CommRing α] [StarRing α]
end Gen
section Abs
variable {K : Type} [Field K] [StarRing K]
end Abs
section GlobalTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end GlobalTheory
section BlkK
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end BlkK
section AtPlace
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end AtPlace
section Main
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end Main
end Formalism.IndefR.CxPass.BlockMetrics
namespace Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
namespace In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
def TransferS : Prop := ∀ (B : BlockDat K G Pl0) {v0 : InfinitePlace K}, IsConjAt v0 → ∀ {s : ℕ}, B.Ok s →
    ∀ (X : Finset (G → K)), (∀ χ ∈ X, IsAbsIrrChar χ) → ∀ (P : Subgroup G) (ψ : P →* Kˣ) (Z : Submodule K B.S.Forms),
    (∀ g, Z ≤ Z.comap (B.r g)) → ∀ (J : Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, P, ψ⟩ Z)) K),
    (∀ x, B.toF ⟨X, ⊥, 1⟩ Z (J *ᵥ x) = B.toF ⟨X, P, ψ⟩ Z x) → ∀ (v : InfinitePlace K) (x y : Fin (B.dZ ⟨X, P, ψ⟩ Z) → K),
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, P, ψ⟩ Z) v x y =
      (((Nat.card P : ℝ)⁻¹ : ℝ) : ℂ) * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v (J *ᵥ x) (J *ᵥ y)
def InvS : Prop := ∀ (B : BlockDat K G Pl0) {v0 : InfinitePlace K}, IsConjAt v0 → ∀ {s : ℕ}, B.Ok s →
    ∀ (X : Finset (G → K)), (∀ χ ∈ X, IsAbsIrrChar χ) → ∀ (Z : Submodule K B.S.Forms), (∀ g, Z ≤ Z.comap (B.r g)) →
    ∀ (g : G) (ρ : Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) K),
    (∀ x, B.toF ⟨X, ⊥, 1⟩ Z (ρ *ᵥ x) = B.r g (B.toF ⟨X, ⊥, 1⟩ Z x)) → ∀ (v : InfinitePlace K) (x y : Fin (B.dZ ⟨X, ⊥, 1⟩ Z) → K),
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v (ρ *ᵥ x) (ρ *ᵥ y) =
      Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v x y
end In
end Formalism.IndefR.CxPass


