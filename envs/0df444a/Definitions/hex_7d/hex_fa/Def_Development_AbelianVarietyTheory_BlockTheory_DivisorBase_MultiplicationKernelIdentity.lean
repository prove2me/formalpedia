-- Prove2me | Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:18:46.861198+00:00
-- url     : https://prove2.me/theorems/7dfa5c53-cef2-473b-a0a3-9bb25a5fe972
-- title:
--   Multiplication Kernel Identity
-- statement:
--   Definitions and structural lemmas for Multiplication Kernel Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/MultiplicationKernelIdentity.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
variable {C : Type} [Field C]
abbrev Int0 (v : AddValuation C (WithTop ℝ)) : Subring C :=
  (AddValuation.toValuation v).integer
def RelLen (v : AddValuation C (WithTop ℝ)) {M : Type} [AddCommGroup M] [Module (Int0 v) M]
    (X' X : Submodule (Int0 v) M) (r : ℝ) : Prop :=
  ∃ (n : ℕ) (b : Basis (Fin n) (Int0 v) X) (b' : Basis (Fin n) (Int0 v) X')
    (A : Matrix (Fin n) (Fin n) (Int0 v)),
    (∀ k, (b' k : M) = ∑ i, A i k • (b i : M)) ∧ v (A.det : C) = (r : WithTop ℝ)
section Ring
variable {O : Type} [CommRing O] {S : Type} [Fintype S] [DecidableEq S]
abbrev RS (a : S → O) : Type := AdjoinRoot (∏ s, (X - Polynomial.C (a s)) : O[X])
def lin (a : S → O) (s : S) : RS a := AdjoinRoot.root _ - algebraMap O (RS a) (a s)
def cofac (a : S → O) (τ : S) : RS a := ∏ s ∈ Finset.univ.erase τ, lin a s
def ev (a : S → O) (s : S) : RS a →ₐ[O] O :=
  AdjoinRoot.liftAlgHom _ (AlgHom.id O O) (a s) (by
    rw [Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp))
def comp (a : S → O) (N : ℕ) (s : S) : (Fin N → RS a) →ₗ[O] (Fin N → O) :=
  (ev a s).toLinearMap.compLeft (Fin N)
def kerMul (a : S → O) (r : RS a) (M : Type) [AddCommGroup M] [Module (RS a) M] [Module O M]
    [IsScalarTower O (RS a) M] : Submodule O M :=
  (LinearMap.ker (LinearMap.lsmul (RS a) M r)).restrictScalars O
def imMul (a : S → O) (r : RS a) (M : Type) [AddCommGroup M] [Module (RS a) M] [Module O M]
    [IsScalarTower O (RS a) M] : Submodule O M :=
  (LinearMap.range (LinearMap.lsmul (RS a) M r)).restrictScalars O
def eigSub (a : S → O) (τ : S) (M : Type) [AddCommGroup M] [Module (RS a) M] [Module O M]
    [IsScalarTower O (RS a) M] : Submodule O M :=
  kerMul a (lin a τ) M
def eigQuot (a : S → O) {N : ℕ} (X : Submodule (RS a) (Fin N → RS a)) (s : S) :
    Submodule O (Fin N → O) :=
  (X.restrictScalars O).map (comp a N s)
def incl (a : S → O) {N : ℕ} (X : Submodule (RS a) (Fin N → RS a)) : X →ₗ[O] (Fin N → RS a) :=
  X.subtype.restrictScalars O
def proj (a : S → O) {N : ℕ} (X : Submodule (RS a) (Fin N → RS a)) :
    (Fin N → RS a) →ₗ[O] ((Fin N → RS a) ⧸ X) :=
  X.mkQ.restrictScalars O
end Ring
variable {S : Type} [Fintype S] [DecidableEq S]
def eigRank (v : AddValuation C (WithTop ℝ)) (a : S → Int0 v) {N : ℕ}
    (X : Submodule (RS a) (Fin N → RS a)) (s : S) : ℕ :=
  finrank C (Submodule.span C
    ((fun (x : Fin N → Int0 v) (i : Fin N) => (x i : C)) '' (eigQuot a X s : Set (Fin N → Int0 v))))
def vd (v : AddValuation C (WithTop ℝ)) (a : S → Int0 v) (τ : S) : WithTop ℝ :=
  v (∏ s ∈ Finset.univ.erase τ, ((a τ : C) - (a s : C)))
def yExp (v : AddValuation C (WithTop ℝ)) (a : S → Int0 v) {N : ℕ}
    (Fil : Submodule (RS a) (Fin N → RS a)) (τ : S) : WithTop ℝ :=
  ∑ s ∈ Finset.univ.erase τ, eigRank v a Fil s • v ((a s : C) - (a τ : C))
def DetIdentity (v : AddValuation C (WithTop ℝ)) (a : S → Int0 v) {N : ℕ}
    (Fil : Submodule (RS a) (Fin N → RS a)) (τ : S) : Prop :=
  ∃ p : ℕ, p + eigRank v a Fil τ = N ∧
    Nonempty (Basis (Fin N) (Int0 v) (eigSub a τ (Fin N → RS a))) ∧
    Nonempty (Basis (Fin p) (Int0 v) (eigSub a τ ((Fin N → RS a) ⧸ Fil))) ∧
    Nonempty (Basis (Fin (eigRank v a Fil τ)) (Int0 v) (eigQuot a Fil τ)) ∧
    ∀ (h : Basis (Fin N) (Int0 v) (eigSub a τ (Fin N → RS a)))
      (l : Basis (Fin p) (Int0 v) (eigSub a τ ((Fin N → RS a) ⧸ Fil)))
      (x : Fin p → (Fin N → RS a))
      (_ : ∀ i, proj a Fil (x i) = (l i : (Fin N → RS a) ⧸ Fil))
      (f : Basis (Fin (eigRank v a Fil τ)) (Int0 v) (eigQuot a Fil τ))
      (e : Fin N ≃ Fin p ⊕ Fin (eigRank v a Fil τ)),
      ∃ c : C, v c = yExp v a Fil τ ∧
        (Matrix.of fun k : Fin N =>
          Sum.elim (fun i => comp a N τ (x i)) (fun i => (f i : Fin N → Int0 v)) (e k)).det ≠ 0 ∧
        ((Matrix.of fun k : Fin N => comp a N τ (h k : Fin N → RS a)).det : C) =
          c * ((Matrix.of fun k : Fin N =>
            Sum.elim (fun i => comp a N τ (x i)) (fun i => (f i : Fin N → Int0 v)) (e k)).det : C)
def KernelIdentity (v : AddValuation C (WithTop ℝ)) (a : S → Int0 v) {N : ℕ}
    (Fil : Submodule (RS a) (Fin N → RS a)) (τ : S) : Prop :=
  (eigSub a τ (Fin N → RS a)).map (proj a Fil) ≤ eigSub a τ ((Fin N → RS a) ⧸ Fil) ∧
  eigSub a τ (Fin N → RS a) ⊓ LinearMap.ker (proj a Fil) = (eigSub a τ Fil).map (incl a Fil)
def LengthIdentities (v : AddValuation C (WithTop ℝ)) (a : S → Int0 v) {N : ℕ}
    (Fil : Submodule (RS a) (Fin N → RS a)) (τ : S) : Prop :=
  ∃ δ e₂ m : ℝ,
    RelLen v ((eigSub a τ (Fin N → RS a)).map (proj a Fil))
      (eigSub a τ ((Fin N → RS a) ⧸ Fil)) δ ∧
    RelLen v (imMul a (lin a τ) Fil) (kerMul a (cofac a τ) Fil) δ ∧
    RelLen v (imMul a (cofac a τ) Fil) (eigSub a τ Fil) e₂ ∧
    RelLen v ((eigSub a τ Fil).map ((comp a N τ).comp (incl a Fil))) (eigQuot a Fil τ) m ∧
    ((m + e₂ : ℝ) : WithTop ℝ) = eigRank v a Fil τ • vd v a τ ∧
    ((∀ s, eigRank v a Fil s = eigRank v a Fil τ) →
      0 ≤ δ ∧ (δ : WithTop ℝ) ≤ eigRank v a Fil τ • vd v a τ ∧
      0 ≤ m ∧ (m : WithTop ℝ) ≤ eigRank v a Fil τ • vd v a τ)
def HerbrandDet : Prop :=
  ∀ (C : Type) [Field C] (v : AddValuation C (WithTop ℝ))
    (S : Type) [Fintype S] [DecidableEq S] (a : S → Int0 v), Function.Injective a →
    ∀ (N : ℕ) (Fil : Submodule (RS a) (Fin N → RS a)),
      (∀ (c : Int0 v) (x : Fin N → RS a), c ≠ 0 → c • x ∈ Fil → x ∈ Fil) →
      ∀ τ : S, DetIdentity v a Fil τ ∧ KernelIdentity v a Fil τ ∧ LengthIdentities v a Fil τ
end GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity


