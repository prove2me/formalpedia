-- Prove2me | Definitions.hex_d5.hex_4c.Def_WeilConjectures_GaloisCohomology_Amitsur
-- name    : WeilConjectures_GaloisCohomology_Amitsur
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:48:47.987136+00:00
-- url     : https://prove2.me/theorems/d54c9019-7984-5d16-8cd5-35903b3ed46e
-- title:
--   Tensor powers of a finite Galois extension: $B\otimes_AB\cong\prod_{G}B$ and the coproduct of $n+1$ copies of $B$
-- statement:
--   Let $B/A$ be a finite Galois extension of fields with group $G$.
--   - The map $B\otimes_AB\to\prod_{\sigma\in G}B$, $x\otimes y\mapsto(\sigma\mapsto x\,\sigma(y))$, is an isomorphism of $B$-algebras (Dedekind independence of characters and a dimension count).
--   - Let $R_n=\prod_{G^n}B$ (functions $G^n\to B$), with the $A$-algebra maps $\iota_k:B\to R_n$, $\iota_k(b)(g)=(g_0\cdots g_{k-1})(b)$ for $0\le k\le n$. Then $R_n$, with the $\iota_k$, is a coproduct of $n+1$ copies of $B$ in commutative $A$-algebras (`IsCoprod`): every family of $n+1$ $A$-algebra maps $B\to T$ factors uniquely through $R_n$.
--   - The inductive step is the isomorphism $\Theta:B\otimes_AR_n\cong R_{n+1}$, $x\otimes r\mapsto(g\mapsto x\cdot g_0(r(\mathrm{tail}\,g)))$.
--
--   These identify the Amitsur complex of $B/A$ with the standard cochain complex of $G$ with values in $B$.
-- source:
--   Auxiliary statement of this formalization (standard Galois theory, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tensor powers of a finite Galois extension: $B\otimes_AB\cong\prod_{G}B$ and the coproduct of $n+1$ copies of $B$ -/

noncomputable section

open TensorProduct

namespace WeilConjectures.GaloisCohomology

variable (A B : Type) [Field A] [Field B] [Algebra A B]

/-- The `B`-algebra map `B ⊗[A] B → (Gal(B/A) → B)`, `x ⊗ y ↦ (σ ↦ x σ(y))`. -/
def galoisTensorHom : B ⊗[A] B →ₐ[B] (Gal(B/A) → B) :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B (Gal(B/A) → B))
    (AlgHom.pi fun σ ↦ (σ : B →ₐ[A] B))

@[simp]
lemma galoisTensorHom_tmul (x y : B) (σ : Gal(B/A)) :
    galoisTensorHom A B (x ⊗ₜ y) σ = x * σ y := rfl

section Tensor

variable [FiniteDimensional A B] [IsGalois A B]

omit [IsGalois A B] in
theorem galoisTensorHom_surjective : Function.Surjective (galoisTensorHom A B) := by
  classical
  let Ψ : B ⊗[A] B →ₗ[B] (Gal(B/A) → B) := (galoisTensorHom A B).toLinearMap
  change Function.Surjective Ψ
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  let c : Gal(B/A) → B := fun σ ↦ f (Pi.single σ 1)
  have hf_apply : ∀ φ : Gal(B/A) → B, f φ = ∑ σ, c σ * φ σ := fun φ ↦ by
    conv_lhs => rw [show φ = ∑ σ, φ σ • Pi.single σ (1 : B) by
      ext τ; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, c, mul_comm]
  have hc : ∑ σ, c σ • ((σ : B →ₐ[A] B).toLinearMap) = 0 := by
    ext y
    have hmem : f (Ψ (1 ⊗ₜ y)) ∈ (LinearMap.range Ψ).map f := ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [hfW, Submodule.mem_bot, hf_apply] at hmem
    simpa [Ψ, Finset.sum_apply] using hmem
  have hli : LinearIndependent B (fun σ : Gal(B/A) ↦ ((σ : B →ₐ[A] B).toLinearMap)) :=
    (linearIndependent_toLinearMap A B B).comp (fun σ : Gal(B/A) ↦ (σ : B →ₐ[A] B))
      (fun σ τ h ↦ AlgEquiv.coe_toAlgHom_injective h)
  have hc0 : ∀ σ, c σ = 0 := Fintype.linearIndependent_iff.1 hli c hc
  apply hf
  ext φ
  simp [hf_apply, hc0]

theorem galoisTensorHom_bijective : Function.Bijective (galoisTensorHom A B) := by
  let Ψ : B ⊗[A] B →ₗ[B] (Gal(B/A) → B) := (galoisTensorHom A B).toLinearMap
  have hdim : Module.finrank B (B ⊗[A] B) = Module.finrank B (Gal(B/A) → B) := by
    rw [Module.finrank_baseChange, Module.finrank_pi, ← IsGalois.card_aut_eq_finrank,
      Nat.card_eq_fintype_card]
  have hs := galoisTensorHom_surjective A B
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := Ψ)).2 hs, hs⟩

/-- The `B`-algebra isomorphism `B ⊗[A] B ≃ (Gal(B/A) → B)`. -/
def galoisTensorEquiv : B ⊗[A] B ≃ₐ[B] (Gal(B/A) → B) :=
  AlgEquiv.ofBijective _ (galoisTensorHom_bijective A B)

@[simp]
lemma galoisTensorEquiv_apply (t : B ⊗[A] B) : galoisTensorEquiv A B t = galoisTensorHom A B t :=
  rfl

end Tensor

section Coprod

/-- `R` with the maps `ι k` is a coproduct of `n + 1` copies of `B` in commutative `A`-algebras. -/
def IsCoprod (n : ℕ) (R : Type) [CommRing R] [Algebra A R] (ι : Fin (n + 1) → (B →ₐ[A] R)) :
    Prop :=
  ∀ (T : Type) [CommRing T] [Algebra A T] (f : Fin (n + 1) → (B →ₐ[A] T)),
    ∃! h : R →ₐ[A] T, ∀ k, h.comp (ι k) = f k

/-- The algebra of functions `(Fin n → Gal(B/A)) → B`. -/
abbrev Rn (n : ℕ) : Type := (Fin n → Gal(B/A)) → B

/-- The `k`-th map `B → Rn A B n`, `b ↦ (g ↦ (g 0 ⋯ g (k - 1))(b))`. -/
def ιn (n : ℕ) (k : Fin (n + 1)) : B →ₐ[A] Rn A B n :=
  AlgHom.pi fun g ↦ ((Fin.partialProd g k : Gal(B/A)) : B →ₐ[A] B)

@[simp]
lemma ιn_apply (n : ℕ) (k : Fin (n + 1)) (b : B) (g : Fin n → Gal(B/A)) :
    ιn A B n k b g = Fin.partialProd g k b := rfl

/-- The isomorphism `((Fin n → G) → (G → B)) ≃ ((Fin (n + 1) → G) → B)`, `F ↦ (g ↦ F (tail g) (g 0))`. -/
def consEquiv (n : ℕ) : ((Fin n → Gal(B/A)) → (Gal(B/A) → B)) ≃ₐ[B] Rn A B (n + 1) where
  toFun F g := F (Fin.tail g) (g 0)
  invFun f h σ := f (Fin.cons σ h)
  left_inv F := by ext h σ; simp
  right_inv f := by ext g; simp
  map_mul' F G' := rfl
  map_add' F G' := rfl
  commutes' b := rfl

variable [FiniteDimensional A B] [IsGalois A B]

open scoped Classical in

/-- The isomorphism `B ⊗[A] Rn A B n ≃ Rn A B (n + 1)`, `x ⊗ r ↦ (g ↦ x · (g 0)(r (tail g)))`. -/
def thetaEquiv (n : ℕ) : B ⊗[A] Rn A B n ≃ₐ[B] Rn A B (n + 1) :=
  (Algebra.TensorProduct.piRight A B B fun _ : Fin n → Gal(B/A) ↦ B).trans
    ((AlgEquiv.piCongrRight fun _ ↦ galoisTensorEquiv A B).trans (consEquiv A B n))

lemma thetaEquiv_tmul (n : ℕ) (x : B) (r : Rn A B n) (g : Fin (n + 1) → Gal(B/A)) :
    thetaEquiv A B n (x ⊗ₜ r) g = x * g 0 (r (Fin.tail g)) := by
  simp [thetaEquiv]
  rfl

lemma thetaEquiv_left (n : ℕ) (b : B) : thetaEquiv A B n (b ⊗ₜ 1) = ιn A B (n + 1) 0 b := by
  ext g
  rw [thetaEquiv_tmul]
  simp

lemma thetaEquiv_right (n : ℕ) (k : Fin (n + 1)) (b : B) :
    thetaEquiv A B n (1 ⊗ₜ ιn A B n k b) = ιn A B (n + 1) k.succ b := by
  ext g
  rw [thetaEquiv_tmul, one_mul, ιn_apply, ιn_apply, Fin.partialProd_succ']
  rfl

theorem isCoprod (n : ℕ) : IsCoprod A B n (Rn A B n) (ιn A B n) := by
  induction n with
  | zero =>
    intro T _ _ f
    let e : Rn A B 0 ≃ₐ[A] B := AlgEquiv.funUnique A (Fin 0 → Gal(B/A)) B
    have hι : ∀ φ : Rn A B 0, ιn A B 0 0 (e φ) = φ := fun φ ↦ by
      ext g
      simp [e, Unique.eq_default g]
    refine ⟨(f 0).comp e.toAlgHom, fun k ↦ ?_, fun h hh ↦ ?_⟩
    · obtain rfl : k = 0 := Fin.fin_one_eq_zero k
      ext b
      simp [e]
    · ext φ
      rw [← hι φ, ← AlgHom.comp_apply, hh 0]
      simp [e]
  | succ n ih =>
    intro T _ _ f
    obtain ⟨hn, hhn, huniq⟩ := ih T (fun k ↦ f k.succ)
    let Θ : B ⊗[A] Rn A B n ≃ₐ[A] Rn A B (n + 1) := (thetaEquiv A B n).restrictScalars A
    let P : B ⊗[A] Rn A B n →ₐ[A] T := Algebra.TensorProduct.productMap (f 0) hn
    refine ⟨P.comp Θ.symm.toAlgHom, fun k ↦ ?_, fun h hh ↦ ?_⟩
    · refine Fin.cases ?_ (fun k ↦ ?_) k
      · ext b
        have : Θ.symm (ιn A B (n + 1) 0 b) = b ⊗ₜ 1 := by
          rw [AlgEquiv.symm_apply_eq]
          exact (thetaEquiv_left A B n b).symm
        simp [this, P]
      · ext b
        have : Θ.symm (ιn A B (n + 1) k.succ b) = 1 ⊗ₜ ιn A B n k b := by
          rw [AlgEquiv.symm_apply_eq]
          exact (thetaEquiv_right A B n k b).symm
        show P (Θ.symm (ιn A B (n + 1) k.succ b)) = f k.succ b
        rw [this]
        simp only [P, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
        exact congr($(hhn k) b)
    · have hR : (h.comp Θ.toAlgHom).comp Algebra.TensorProduct.includeRight = hn := by
        refine huniq _ fun k ↦ ?_
        ext b
        change h (thetaEquiv A B n (1 ⊗ₜ ιn A B n k b)) = _
        rw [thetaEquiv_right]
        exact congr($(hh k.succ) b)
      have hcomp : h.comp Θ.toAlgHom = P := by
        apply Algebra.TensorProduct.ext'
        intro x r
        have hx : x ⊗ₜ[A] r = (x ⊗ₜ[A] 1) * (1 ⊗ₜ r) := by simp
        rw [hx, map_mul, map_mul]
        congr 1
        · change h (thetaEquiv A B n (x ⊗ₜ 1)) = _
          rw [thetaEquiv_left]
          simp only [P, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
          exact congr($(hh 0) x)
        · have := congr($hR r)
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply] at this
          exact this.trans (by simp [P])
      ext φ
      obtain ⟨y, rfl⟩ := Θ.surjective φ
      have := congr($hcomp y)
      simp only [AlgHom.comp_apply] at this ⊢
      rw [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
      exact this

end Coprod

end WeilConjectures.GaloisCohomology


