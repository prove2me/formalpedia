-- Prove2me | Definitions.hex_65.hex_4d.Def_WeilConjectures_Etale_TorsorDescentAlg
-- name    : WeilConjectures_Etale_TorsorDescentAlg
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:01:32.059813+00:00
-- url     : https://prove2.me/theorems/654d9951-00fb-4553-8a5f-487eaa140658
-- title:
--   Descent of a trivialized torsor under a finite abelian group along a flat ring map: the descended algebra
-- statement:
--   Let $R\to S$ be a map of commutative rings and $\iota$ a finite abelian group (written additively). Write $\mathrm{pr}_{12},\mathrm{pr}_{13},\mathrm{pr}_{23}:S\otimes_RS\to S\otimes_RS\otimes_RS$ for the three maps $s\otimes t\mapsto s\otimes t\otimes1$, $s\otimes1\otimes t$, $1\otimes s\otimes t$, and $\mu:S\otimes_RS\to S$ for multiplication.
--
--   - A family $(e_a)_{a\in\iota}$ in a commutative ring is **orthogonal** if each $e_a$ is idempotent, $e_ae_b=0$ for $a\neq b$, and $\sum_ae_a=1$. In a field exactly one $e_a$ equals $1$; its index is recorded. For a ring map $\psi:S^\iota\to K$ from the ring of functions $\iota\to S$ to a field, this gives the index $a$ with $\psi(\delta_a)=1$, and then $\psi(f)=\psi(\text{the constant function }f(a))$ for every $f$.
--   - A **torsor cocycle** is an orthogonal family $(e_a)$ in $S\otimes_RS$ with $\mu(e_a)=1$ if $a=0$ and $0$ otherwise, and
--   $$\mathrm{pr}_{13}(e_x)=\sum_{a\in\iota}\mathrm{pr}_{12}(e_a)\,\mathrm{pr}_{23}(e_{x-a})\qquad(x\in\iota).$$
--   Equivalently, a locally constant function $g:\operatorname{Spec}(S\otimes_RS)\to\iota$ vanishing on the diagonal with $g_{13}=g_{12}+g_{23}$: the descent datum of an $\iota$-torsor trivialized over $\operatorname{Spec}S$.
--   - The **descended algebra** $C\subseteq\prod_{\iota}S$ is the equalizer of the two $R$-algebra maps $\prod_\iota S\rightrightarrows\prod_\iota(S\otimes_RS)$,
--   $$C=\Big\{c:\iota\to S\ \Big|\ 1\otimes c(b)=\sum_{a}e_a\,\big(c(b+a)\otimes1\big)\ \text{for all }b\Big\}.$$
--   - **Effectivity.** If $S$ is **flat** over $R$, the map $S\otimes_RC\to\prod_\iota S$, $s\otimes c\mapsto(s\,c(b))_b$, is bijective, hence an isomorphism of $S$-algebras. Consequently $S\otimes_RC$ is étale and finite over $S$ (both registered as instances, under flatness).
--   - If $S$ is **faithfully flat** over $R$, then $C$ is étale, finite and faithfully flat over $R$.
--   - For a ring map $\rho:S\otimes_RC\to K$ to a field ($S$ flat), the index $h(\rho)\in\iota$ of the corresponding point of $\prod_\iota S$ satisfies $\rho(1\otimes c)=\rho(c(h(\rho))\otimes1)$, and it is the unique index with this property for all $c\in C$. Similarly, a ring map $S\otimes_RS\to K$ singles out the index $a$ with $e_a\mapsto1$.
--
--   Hypotheses are exactly as stated: flatness alone for the isomorphism $S\otimes_RC\cong\prod_\iota S$, faithful flatness for the properties of $C$ over $R$. The file does not construct the $\iota$-action on $C$, does not state that the isomorphism is compatible with the descent data, and contains no statement about schemes or sheaves.
--
--   **Formalization Note.** $R$ and $S$ live in universes $u$ and $v$, $\iota$ is any type with `AddCommGroup`, `Fintype` and `DecidableEq`. The auxiliary objects of the proof are public: the linear identifications $S\otimes_R\prod_\iota S\cong\prod_\iota(S\otimes_RS)$ and $S\otimes_R\prod_\iota(S\otimes_RS)\cong\prod_\iota(S\otimes_RS\otimes_RS)$ (Mathlib's `TensorProduct.piRight`), the descent locus $\{d:\iota\to S\otimes_RS\mid \mathrm{pr}_{13}(d_b)=\sum_a\mathrm{pr}_{23}(e_a)\mathrm{pr}_{12}(d_{b+a})\}$, and the split element $d_f(b)=\sum_ae_a(f(b+a)\otimes1)$. Étaleness and finiteness over $R$ come from Mathlib's descent along faithfully flat maps (`Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat`, `Module.Finite.of_finite_tensorProduct_of_faithfullyFlat`).
-- source:
--   Stacks Project, chapter Descent (chapter PDF compiled 2026-07-14), Proposition 3.9 (tag 023N), p. 8, and Lemma 37.1 (tag 0245), p. 89, whose affine case with B the product of copies of A this is; finiteness and étaleness descend by Lemmas 23.25 (tag 02LA), p. 59, and 23.31 (tag 02VN), p. 60. Used as in chapter Étale Cohomology (same compilation), Lemma 64.4 (tag 03RV), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Descent of a trivialized torsor under a finite abelian group along a flat ring map: the descended algebra -/

noncomputable section

open TensorProduct

namespace WeilConjectures.Etale.Torsor

universe u v w

set_option linter.unusedSectionVars false

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- The `R`-algebra map `S → S ⊗[R] S`, `s ↦ s ⊗ 1`. -/
abbrev inl : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft (S := R)

/-- The `R`-algebra map `S → S ⊗[R] S`, `s ↦ 1 ⊗ s`. -/
abbrev inr : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight

/-- The map `S ⊗ S → S ⊗ (S ⊗ S)`, `s ⊗ t ↦ s ⊗ t ⊗ 1`. -/
abbrev p12 : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id R S) (inl R S)

/-- The map `S ⊗ S → S ⊗ (S ⊗ S)`, `s ⊗ t ↦ s ⊗ 1 ⊗ t`. -/
abbrev p13 : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id R S) (inr R S)

/-- The map `S ⊗ S → S ⊗ (S ⊗ S)`, `s ⊗ t ↦ 1 ⊗ s ⊗ t`. -/
abbrev p23 : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.includeRight

/-- The map `S ⊗ (S ⊗ S) → S ⊗ S`, `x ⊗ y ⊗ z ↦ x y ⊗ z`, multiplying the first two factors. -/
abbrev m12 : S ⊗[R] (S ⊗[R] S) →ₐ[R] S ⊗[R] S :=
  (Algebra.TensorProduct.map (Algebra.TensorProduct.lmul' R) (AlgHom.id R S)).comp
    (Algebra.TensorProduct.assoc R R R S S S).symm.toAlgHom

variable {R S}

@[simp] lemma inl_apply (s : S) : inl R S s = s ⊗ₜ 1 := rfl

@[simp] lemma inr_apply (s : S) : inr R S s = 1 ⊗ₜ s := rfl

lemma m12_tmul (x y z : S) : m12 R S (x ⊗ₜ (y ⊗ₜ z)) = (x * y) ⊗ₜ z := by
  simp [m12]

lemma m12_p13 (t : S ⊗[R] S) : m12 R S (p13 R S t) = t := by
  induction t with
  | zero => simp
  | tmul x y => simp [m12_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma m12_p23 (t : S ⊗[R] S) : m12 R S (p23 R S t) = t := by
  induction t with
  | zero => simp
  | tmul x y => simp [m12_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma m12_p12 (t : S ⊗[R] S) :
    m12 R S (p12 R S t) = inl R S (Algebra.TensorProduct.lmul' R t) := by
  induction t with
  | zero => simp
  | tmul x y => simp [m12_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma p13_inl (s : S) :
    p13 R S (inl R S s) = p12 R S (inl R S s) := by
  simp [Algebra.TensorProduct.one_def]

section Orth

variable {T : Type w} [CommRing T] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family of pairwise orthogonal idempotents with sum `1`. -/
structure IsOrthFamily (e : ι → T) : Prop where
  idem : ∀ a, e a * e a = e a
  orth : ∀ a b, a ≠ b → e a * e b = 0
  sum_one : ∑ a, e a = 1

variable {e : ι → T}

lemma IsOrthFamily.sum_mul_sum (he : IsOrthFamily e) (x y : ι → T) :
    (∑ a, e a * x a) * (∑ a, e a * y a) = ∑ a, e a * (x a * y a) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · rw [show e a * x a * (e a * y a) = (e a * e a) * (x a * y a) by ring, he.idem]
  · intro b _ hb
    rw [show e a * x a * (e b * y b) = (e a * e b) * (x a * y b) by ring, he.orth a b (Ne.symm hb),
      zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

lemma IsOrthFamily.map {T' : Type*} [CommRing T'] (he : IsOrthFamily e) (f : T →+* T') :
    IsOrthFamily (fun a ↦ f (e a)) where
  idem a := by rw [← map_mul, he.idem]
  orth a b h := by rw [← map_mul, he.orth a b h, map_zero]
  sum_one := by rw [← map_sum, he.sum_one, map_one]

lemma IsOrthFamily.existsUnique_eq_one {K : Type*} [Field K] {e : ι → K} (he : IsOrthFamily e) :
    ∃! a, e a = 1 := by
  have h01 : ∀ a, e a = 0 ∨ e a = 1 := fun a ↦ by
    have := he.idem a
    rcases mul_eq_zero.1 (show e a * (e a - 1) = 0 by rw [mul_sub, this, mul_one, sub_self])
      with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  obtain ⟨a, ha⟩ : ∃ a, e a ≠ 0 := by
    by_contra h
    push Not at h
    have := he.sum_one
    simp [h] at this
  have ha1 : e a = 1 := (h01 a).resolve_left ha
  refine ⟨a, ha1, fun b hb ↦ ?_⟩
  by_contra hab
  have := he.orth b a hab
  rw [hb, ha1, one_mul] at this
  exact one_ne_zero this

/-- In a field, the unique index at which an orthogonal family of idempotents equals `1`. -/
def IsOrthFamily.idx {K : Type*} [Field K] {e : ι → K} (he : IsOrthFamily e) : ι :=
  he.existsUnique_eq_one.choose

lemma IsOrthFamily.idx_spec {K : Type*} [Field K] {e : ι → K} (he : IsOrthFamily e) :
    e he.idx = 1 :=
  he.existsUnique_eq_one.choose_spec.1

lemma IsOrthFamily.eq_idx {K : Type*} [Field K] {e : ι → K} (he : IsOrthFamily e) {a : ι}
    (ha : e a = 1) : a = he.idx :=
  he.existsUnique_eq_one.choose_spec.2 a ha

lemma IsOrthFamily.sum_mul_eq {K : Type*} [Field K] {e : ι → K} (he : IsOrthFamily e)
    (x : ι → K) : ∑ a, e a * x a = x he.idx := by
  rw [Finset.sum_eq_single he.idx]
  · rw [he.idx_spec, one_mul]
  · intro b _ hb
    have h := he.orth b he.idx hb
    rw [he.idx_spec, mul_one] at h
    rw [h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Orth

section Ind

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma isOrthFamily_single : IsOrthFamily (fun a : ι ↦ (Pi.single a 1 : ι → S)) where
  idem a := by rw [← Pi.single_mul, mul_one]
  orth a b h := by
    ext c
    by_cases hc : c = a
    · subst hc; simp [Pi.single_apply, h]
    · simp [Pi.single_apply, hc]
  sum_one := by
    ext c
    simp [Finset.sum_apply, Pi.single_apply]

lemma eq_sum_single_mul (f : ι → S) :
    f = ∑ b, (Pi.single b 1 : ι → S) * (fun _ ↦ f b) := by
  ext c
  simp [Finset.sum_apply, Pi.single_apply]

variable {K : Type*} [Field K]

/-- For a ring homomorphism `ψ : (ι → S) →+* K` to a field, the index `a` with `ψ (Pi.single a 1) = 1`. -/
def ind (ψ : (ι → S) →+* K) : ι :=
  ((isOrthFamily_single (S := S)).map ψ).idx

lemma ind_spec (ψ : (ι → S) →+* K) : ψ (Pi.single (ind ψ) 1) = 1 :=
  ((isOrthFamily_single (S := S)).map ψ).idx_spec

lemma eq_ind (ψ : (ι → S) →+* K) {a : ι} (ha : ψ (Pi.single a 1) = 1) : a = ind ψ :=
  ((isOrthFamily_single (S := S)).map ψ).eq_idx ha

lemma apply_eq_ind (ψ : (ι → S) →+* K) (f : ι → S) : ψ f = ψ (fun _ ↦ f (ind ψ)) := by
  conv_lhs => rw [eq_sum_single_mul f]
  rw [map_sum]
  simp only [map_mul]
  exact ((isOrthFamily_single (S := S)).map ψ).sum_mul_eq (fun b ↦ ψ (fun _ ↦ f b))

end Ind

variable (R S) in

/-- A descent datum of an `ι`-torsor trivialized over `Spec S`: an orthogonal family of idempotents of `S ⊗[R] S` indexed by `ι`, equal to the indicator of `0` on the diagonal and satisfying the cocycle condition. -/
structure TorsorCocycle (ι : Type*) [AddCommGroup ι] [Fintype ι] [DecidableEq ι] where

  e : ι → S ⊗[R] S
  isOrth : IsOrthFamily e

  diag : ∀ a, Algebra.TensorProduct.lmul' R (e a) = if a = 0 then 1 else 0

  cocycle : ∀ x, p13 R S (e x) = ∑ a, p12 R S (e a) * p23 R S (e (x - a))

variable {ι : Type*} [AddCommGroup ι] [Fintype ι] [DecidableEq ι] (E : TorsorCocycle R S ι)

/-- The `R`-algebra map `(ι → S) → (ι → S ⊗[R] S)`, `c ↦ (b ↦ 1 ⊗ c b)`. -/
abbrev alphaHom : (ι → S) →ₐ[R] (ι → S ⊗[R] S) :=
  AlgHom.compLeft (inr R S) ι

/-- The `R`-algebra map `(ι → S) → (ι → S ⊗[R] S)`, `c ↦ (b ↦ ∑ a, e a * (c (b + a) ⊗ 1))`. -/
def betaHom : (ι → S) →ₐ[R] (ι → S ⊗[R] S) where
  toFun c b := ∑ a, E.e a * inl R S (c (b + a))
  map_one' := by
    ext b
    simp only [Pi.one_apply, map_one, mul_one]
    exact E.isOrth.sum_one
  map_mul' c d := by
    ext b
    simp only [Pi.mul_apply, map_mul]
    exact (E.isOrth.sum_mul_sum _ _).symm
  map_zero' := by
    ext b
    simp
  map_add' c d := by
    ext b
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  commutes' r := by
    ext b
    change ∑ a, E.e a * inl R S (algebraMap R S r) = algebraMap R (S ⊗[R] S) r
    rw [AlgHom.commutes, ← Finset.sum_mul, E.isOrth.sum_one, one_mul]

lemma betaHom_apply (c : ι → S) (b : ι) :
    betaHom E c b = ∑ a, E.e a * inl R S (c (b + a)) := rfl

/-- The descended `R`-algebra: the equalizer of `alphaHom` and `betaHom` in `ι → S`. -/
def descAlg : Subalgebra R (ι → S) := AlgHom.equalizer (alphaHom (R := R) (S := S) (ι := ι))
  (betaHom E)

lemma mem_descAlg {c : ι → S} :
    c ∈ descAlg E ↔ ∀ b, (1 : S) ⊗ₜ[R] c b = ∑ a, E.e a * (c (b + a) ⊗ₜ[R] 1) := by
  change alphaHom c = betaHom E c ↔ _
  rw [funext_iff]
  simp [betaHom_apply]

/-- The `S`-algebra map `S ⊗[R] descAlg E → (ι → S)`, `s ⊗ c ↦ s • c`. -/
def descHom : S ⊗[R] descAlg E →ₐ[S] (ι → S) :=
  Algebra.TensorProduct.lift (Algebra.ofId S (ι → S)) (descAlg E).val (fun _ _ ↦ Commute.all _ _)

lemma descHom_tmul (s : S) (c : descAlg E) : descHom E (s ⊗ₜ c) = fun b ↦ s * (c : ι → S) b := by
  ext b
  simp [descHom, Algebra.TensorProduct.lift_tmul]

/-- The descent locus: functions `d : ι → S ⊗[R] S` with `p13 (d b) = ∑ a, p23 (e a) * p12 (d (b + a))` for all `b`. -/
def DescLocus (d : ι → S ⊗[R] S) : Prop :=
  ∀ b, p13 R S (d b) = ∑ a, p23 R S (E.e a) * p12 R S (d (b + a))

lemma eq_of_descLocus {d : ι → S ⊗[R] S} (hd : DescLocus E d) (b : ι) :
    d b = ∑ a, E.e a * inl R S
      (Algebra.TensorProduct.lmul' R (d (b + a))) := by
  have h := congrArg (m12 R S) (hd b)
  rw [m12_p13, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, m12_p23, m12_p12]

/-- The element `b ↦ ∑ a, e a * (f (b + a) ⊗ 1)` of `ι → S ⊗[R] S` attached to `f : ι → S`. -/
def splitElt (f : ι → S) : ι → S ⊗[R] S :=
  fun b ↦ ∑ a, E.e a * inl R S (f (b + a))

lemma lmul'_splitElt (f : ι → S) (b : ι) :
    Algebra.TensorProduct.lmul' R (splitElt E f b) = f b := by
  simp only [splitElt, map_sum, map_mul, E.diag]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma descLocus_splitElt (f : ι → S) : DescLocus E (splitElt E f) := by
  intro b
  set J : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := (p12 R S).comp (inl R S) with hJ
  have hJ13 : ∀ s, p13 R S (inl R S s) = J s :=
    fun s ↦ p13_inl s
  have hJ12 : ∀ s, p12 R S (inl R S s) = J s := fun s ↦ rfl
  simp only [splitElt, map_sum, map_mul, hJ13, hJ12, E.cocycle, Finset.sum_mul, Finset.mul_sum]

  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addLeft a)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [show b + (a + c) = b + c + a by abel]
  ring

variable (R S ι) in

/-- The `S`-linear identification `S ⊗[R] (ι → S) ≃ (ι → S ⊗[R] S)`. -/
abbrev E1 : S ⊗[R] (ι → S) ≃ₗ[S] (ι → S ⊗[R] S) := TensorProduct.piRight R S S (fun _ : ι ↦ S)

variable (R S ι) in

/-- The `S`-linear identification `S ⊗[R] (ι → S ⊗[R] S) ≃ (ι → S ⊗[R] (S ⊗[R] S))`. -/
abbrev E2 : S ⊗[R] (ι → S ⊗[R] S) ≃ₗ[S] (ι → S ⊗[R] (S ⊗[R] S)) :=
  TensorProduct.piRight R S S (fun _ : ι ↦ S ⊗[R] S)

lemma E2_lTensor_alpha (t : S ⊗[R] (ι → S)) :
    E2 R S ι (AlgebraTensorModule.lTensor S S (alphaHom (R := R) (S := S) (ι := ι)).toLinearMap t) =
      fun b ↦ p13 R S (E1 R S ι t b) := by
  induction t with
  | zero => ext; simp
  | tmul s c => ext b; simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]; ext b; simp

lemma E2_lTensor_beta (t : S ⊗[R] (ι → S)) :
    E2 R S ι (AlgebraTensorModule.lTensor S S (betaHom E).toLinearMap t) =
      fun b ↦ ∑ a, p23 R S (E.e a) * p12 R S (E1 R S ι t (b + a)) := by
  induction t with
  | zero => ext; simp
  | tmul s c =>
    ext b
    simp only [AlgebraTensorModule.lTensor_tmul, AlgHom.toLinearMap_apply,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, betaHom_apply, tmul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    induction E.e a with
    | zero => simp
    | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [add_mul, tmul_add, map_add, hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    ext b
    simp [mul_add, Finset.sum_add_distrib]

/-- The base change `S ⊗[R] descAlg E → S ⊗[R] (ι → S)` of the inclusion of the descended algebra. -/
abbrev L0 : S ⊗[R] descAlg E →ₗ[S] S ⊗[R] (ι → S) :=
  AlgebraTensorModule.lTensor S S (descAlg E).val.toLinearMap

lemma descHom_eq (t : S ⊗[R] descAlg E) :
    descHom E t = fun b ↦ Algebra.TensorProduct.lmul' R (E1 R S ι (L0 E t) b) := by
  induction t with
  | zero => ext; simp
  | tmul s c => ext b; simp [descHom_tmul]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; ext b; simp

lemma descLocus_L0 (t : S ⊗[R] descAlg E) : DescLocus E (E1 R S ι (L0 E t)) := by
  have h : AlgebraTensorModule.lTensor S S (alphaHom (R := R) (S := S) (ι := ι)).toLinearMap (L0 E t) =
      AlgebraTensorModule.lTensor S S (betaHom E).toLinearMap (L0 E t) := by
    induction t with
    | zero => simp
    | tmul s c =>
      simp only [AlgebraTensorModule.lTensor_tmul, AlgHom.toLinearMap_apply]
      rw [show alphaHom (R := R) (S := S) (ι := ι) ((descAlg E).val c) = betaHom E ((descAlg E).val c)
        from c.2]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  intro b
  have h2 := congrFun (congrArg (E2 R S ι) h) b
  rw [E2_lTensor_alpha, E2_lTensor_beta] at h2
  exact h2

lemma injective_L0 [Module.Flat R S] : Function.Injective (L0 E) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ Subtype.val_injective

lemma exists_L0_eq [Module.Flat R S] {d : ι → S ⊗[R] S} (hd : DescLocus E d) :
    ∃ t, E1 R S ι (L0 E t) = d := by
  have hmem : (E1 R S ι).symm d ∈ LinearMap.eqLocus
      (AlgebraTensorModule.lTensor S S (alphaHom (R := R) (S := S) (ι := ι)).toLinearMap)
      (AlgebraTensorModule.lTensor S S (betaHom E).toLinearMap) := by
    change _ = _
    apply (E2 R S ι).injective
    rw [E2_lTensor_alpha, E2_lTensor_beta, LinearEquiv.apply_symm_apply]
    funext b
    exact hd b
  rw [Module.Flat.eqLocus_lTensor_eq] at hmem
  obtain ⟨t', ht'⟩ := hmem
  let κ : LinearMap.eqLocus (alphaHom (R := R) (S := S) (ι := ι)).toLinearMap
      (betaHom E).toLinearMap →ₗ[R] descAlg E :=
    { toFun x := ⟨x.1, x.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨AlgebraTensorModule.lTensor S S κ t', ?_⟩
  have : L0 E (AlgebraTensorModule.lTensor S S κ t') =
      AlgebraTensorModule.lTensor S S (LinearMap.eqLocus _ _).subtype t' := by
    rw [← LinearMap.comp_apply, ← AlgebraTensorModule.lTensor_comp]
    rfl
  rw [this, ht', LinearEquiv.apply_symm_apply]

theorem bijective_descHom [Module.Flat R S] : Function.Bijective (descHom E) := by
  constructor
  · intro t t' h
    rw [descHom_eq, descHom_eq] at h
    apply injective_L0 E
    apply (E1 R S ι).injective
    funext b
    rw [eq_of_descLocus E (descLocus_L0 E t) b, eq_of_descLocus E (descLocus_L0 E t') b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [congrFun h (b + a)]
  · intro f
    obtain ⟨t, ht⟩ := exists_L0_eq E (descLocus_splitElt E f)
    refine ⟨t, ?_⟩
    rw [descHom_eq, ht]
    funext b
    exact lmul'_splitElt E f b

/-- For `S` flat over `R`, the `S`-algebra isomorphism `S ⊗[R] descAlg E ≃ (ι → S)`. -/
def descEquiv [Module.Flat R S] : S ⊗[R] descAlg E ≃ₐ[S] (ι → S) :=
  AlgEquiv.ofBijective (descHom E) (bijective_descHom E)

lemma descEquiv_tmul [Module.Flat R S] (s : S) (c : descAlg E) :
    descEquiv E (s ⊗ₜ c) = fun b ↦ s * (c : ι → S) b :=
  descHom_tmul E s c

lemma descEquiv_symm_const [Module.Flat R S] (s : S) :
    (descEquiv E).symm (fun _ ↦ s) = s ⊗ₜ 1 := by
  apply (descEquiv E).injective
  rw [AlgEquiv.apply_symm_apply, descEquiv_tmul]
  ext b
  simp

lemma descEquiv_symm_coe [Module.Flat R S] (c : descAlg E) :
    (descEquiv E).symm (c : ι → S) = 1 ⊗ₜ c := by
  apply (descEquiv E).injective
  rw [AlgEquiv.apply_symm_apply, descEquiv_tmul]
  ext b
  simp

/-- For `S` flat over `R`, `S ⊗[R] descAlg E` is étale over `S`. Registered as an instance. -/
instance etale_tensor_descAlg [Module.Flat R S] : Algebra.Etale S (S ⊗[R] descAlg E) :=
  Algebra.Etale.of_equiv (descEquiv E).symm

/-- For `S` flat over `R`, `S ⊗[R] descAlg E` is a finite `S`-module. Registered as an instance. -/
instance finite_tensor_descAlg [Module.Flat R S] : Module.Finite S (S ⊗[R] descAlg E) :=
  Module.Finite.equiv (descEquiv E).symm.toLinearEquiv

theorem etale_descAlg [Module.FaithfullyFlat R S] : Algebra.Etale R (descAlg E) :=
  Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat S

theorem finite_descAlg [Module.FaithfullyFlat R S] : Module.Finite R (descAlg E) :=
  Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S

theorem faithfullyFlat_descAlg [Module.FaithfullyFlat R S] :
    Module.FaithfullyFlat R (descAlg E) := by
  have : Algebra.Etale R (descAlg E) := etale_descAlg E
  refine Module.FaithfullyFlat.of_comap_surjective fun p ↦ ?_
  obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := S) p

  let r : S ⊗[R] descAlg E →+* S := (Pi.evalRingHom (fun _ : ι ↦ S) 0).comp
    (descEquiv E).toAlgHom.toRingHom
  have hr : r.comp (algebraMap S (S ⊗[R] descAlg E)) = RingHom.id S := by
    ext s
    simp [r, Algebra.TensorProduct.algebraMap_apply, descEquiv_tmul]
  let incR : descAlg E →+* S ⊗[R] descAlg E :=
    (Algebra.TensorProduct.includeRight : descAlg E →ₐ[R] S ⊗[R] descAlg E).toRingHom
  have h1 : incR.comp (algebraMap R (descAlg E)) =
      (algebraMap S (S ⊗[R] descAlg E)).comp (algebraMap R S) := by
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact AlgHom.commutes _ r
  refine ⟨PrimeSpectrum.comap incR (PrimeSpectrum.comap r q), ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, h1, PrimeSpectrum.comap_comp_apply,
    ← PrimeSpectrum.comap_comp_apply (f := algebraMap S _) (g := r), hr, PrimeSpectrum.comap_id]

variable {K : Type*} [Field K]

/-- For a ring homomorphism `σ : S ⊗[R] S →+* K` to a field, the index `a` with `σ (e a) = 1`. -/
def gind (σ : S ⊗[R] S →+* K) : ι := (E.isOrth.map σ).idx

/-- For `S` flat and a ring homomorphism `ρ : S ⊗[R] descAlg E →+* K` to a field, the index of the corresponding point of `ι → S`. -/
def hind [Module.Flat R S] (ρ : S ⊗[R] descAlg E →+* K) : ι :=
  ind (ρ.comp (descEquiv E).symm.toAlgHom.toRingHom)

lemma rho_one_tmul [Module.Flat R S] (ρ : S ⊗[R] descAlg E →+* K) (c : descAlg E) :
    ρ (1 ⊗ₜ c) = ρ ((c : ι → S) (hind E ρ) ⊗ₜ 1) := by
  have h := apply_eq_ind (ρ.comp (descEquiv E).symm.toAlgHom.toRingHom) (c : ι → S)
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgEquiv.toAlgHom_toRingHom, RingHom.coe_coe] at h
  rw [descEquiv_symm_coe, descEquiv_symm_const] at h
  exact h

lemma hind_unique [Module.Flat R S] (ρ : S ⊗[R] descAlg E →+* K) {a' : ι}
    (h : ∀ c : descAlg E, ρ ((c : ι → S) a' ⊗ₜ 1) = ρ ((c : ι → S) (hind E ρ) ⊗ₜ 1)) :
    a' = hind E ρ := by
  let ψ' : (ι → S) →+* K := (ρ.comp (algebraMap S (S ⊗[R] descAlg E))).comp
    (Pi.evalRingHom (fun _ : ι ↦ S) a')
  have hψ : ψ'.comp (descEquiv E).toAlgHom.toRingHom = ρ := by
    apply RingHom.ext
    intro t
    induction t with
    | zero => simp
    | tmul s c =>
      have e1 : (s * (c : ι → S) a') ⊗ₜ[R] (1 : descAlg E) =
          (s ⊗ₜ 1) * (((c : ι → S) a') ⊗ₜ 1) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have e2 : s ⊗ₜ[R] c = (s ⊗ₜ 1) * (1 ⊗ₜ c) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      change ρ (algebraMap S (S ⊗[R] descAlg E) ((descEquiv E (s ⊗ₜ c)) a')) = ρ (s ⊗ₜ c)
      rw [descEquiv_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, e1, map_mul, h, ← rho_one_tmul, ← map_mul, ← e2]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  apply eq_ind
  have : ψ' = ρ.comp (descEquiv E).symm.toAlgHom.toRingHom := by
    refine RingHom.ext fun f ↦ ?_
    have := congrArg (fun φ : S ⊗[R] descAlg E →+* K ↦ φ ((descEquiv E).symm f)) hψ
    simpa using this
  rw [← this]
  simp [ψ', Algebra.TensorProduct.algebraMap_apply, ← Algebra.TensorProduct.one_def]

end WeilConjectures.Etale.Torsor


