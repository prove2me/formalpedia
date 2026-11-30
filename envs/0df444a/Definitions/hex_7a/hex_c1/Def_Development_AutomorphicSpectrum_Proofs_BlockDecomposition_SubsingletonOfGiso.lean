-- Prove2me | Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:52:06.791892+00:00
-- url     : https://prove2.me/theorems/7ac1d169-4c76-556c-91eb-9efb74e54c4c
-- title:
--   Subsingleton Of Giso
-- statement:
--   Definitions and structural lemmas for Subsingleton Of Giso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsingletonOfGiso.lean

import Mathlib
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
import Definitions.hex_f4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExactStatement
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.LeibOrd
def Ses {G V₁ V₂ V₃ : Type} [Group G] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃] (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂)
    (ρ₃ : Representation ℂ G V₃) : Prop :=
  ∃ (f : V₁ →ₗ[ℂ] V₂) (g : V₂ →ₗ[ℂ] V₃), (∀ x v, f (ρ₁ x v) = ρ₂ x (f v)) ∧ (∀ x v, g (ρ₂ x v) = ρ₃ x (g v)) ∧
    Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
noncomputable def iterN (ψ : AddChar k Circle) {n : ℕ} : (j : ℕ) → MRep k (n + j) → MRep k n
  | 0, τ => τ
  | j + 1, τ => iterN ψ j (phiN ψ τ)
def dN (ψ : AddChar k Circle) {n : ℕ} (j : ℕ) (τ : MRep k (n + j)) : GRep k n := psiN (iterN ψ j τ)
noncomputable def dG (ψ : AddChar k Circle) : (j : ℕ) → {n : ℕ} → GRep k (n + j) → GRep k n
  | 0, _, σ => σ
  | j + 1, _, σ => dN ψ j (gres σ)
inductive Chain {n : ℕ} (R : ℕ → GRep k n → Prop) (Z : ℕ → Prop) : ℕ → ℕ → GRep k n → Prop
  | nil (a : ℕ) (X : GRep k n) : Subsingleton X.V → Chain R Z a a X
  | step {a b : ℕ} {X Y A : GRep k n} : R a A → Ses Y.ρ X.ρ A.ρ → Chain R Z (a + 1) b Y → Chain R Z a b X
  | skip {a b : ℕ} {X Y : GRep k n} : Z a → GIso Y X → Chain R Z (a + 1) b Y → Chain R Z a b X
def RF (ψ : AddChar k Circle) {r t n : ℕ} (π₁ : GRep k r) (π₂ : GRep k t) (ℓ a : ℕ) (A : GRep k n) : Prop :=
  ∃ (c r' t' : ℕ) (_ : a + c = ℓ) (h₁ : r = r' + a) (h₂ : t = t' + c) (hs : r' + t' = n),
    GIso A (((dG ψ a (π₁.cast h₁)).prod (dG ψ c (π₂.cast h₂))).cast hs)
def RP (ψ : AddChar k Circle) {i t n : ℕ} (τ : MRep k i) (σ : GRep k t) (j a : ℕ) (A : GRep k n) : Prop :=
  ∃ (b c i' t' : ℕ) (_ : a = b + 1) (_ : b + c = j) (hi : i = i' + b) (ht : t = t' + c) (hs : i' + t' = n),
    GIso A (((dN ψ b (mcast hi τ)).prod (dG ψ c (σ.cast ht))).cast hs)
def ZP (i t j a : ℕ) : Prop := ¬ (a ≤ i + 1 ∧ j + 1 - a ≤ t)
def ZF (r t ℓ a : ℕ) : Prop := ¬ (a ≤ r ∧ ℓ - a ≤ t)
section basic
variable {G M V₁ V₂ V₃ : Type} [Group G] [Group M] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃]
end basic
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end
section iso
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ}
end iso
section ses
variable {G V₀ V₁ V₂ V₃ : Type} [Group G] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
  {ρ₀ : Representation ℂ G V₀} {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ₃ : Representation ℂ G V₃}
end ses
section chain
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {R R' : ℕ → GRep k n → Prop} {Z Z' : ℕ → Prop}
def zeroG (n : ℕ) : GRep k n := ⟨PUnit, Representation.trivial ℂ _ PUnit⟩
instance (n : ℕ) : Subsingleton (zeroG (k := k) n).V := inferInstanceAs (Subsingleton PUnit)
def Top (R : ℕ → GRep k n → Prop) (Z : ℕ → Prop) (a : ℕ) (C : GRep k n) : Prop :=
  (∃ A, R a A ∧ GIso C A) ∨ (Z a ∧ Subsingleton C.V)
end chain
end GlobalTheory.CompanionTheory.LeibOrd
end


