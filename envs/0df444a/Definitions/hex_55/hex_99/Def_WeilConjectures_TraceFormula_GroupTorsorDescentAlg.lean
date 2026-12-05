-- Prove2me | Definitions.hex_55.hex_99.Def_WeilConjectures_TraceFormula_GroupTorsorDescentAlg
-- name    : WeilConjectures_TraceFormula_GroupTorsorDescentAlg
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T21:36:49.052399+00:00
-- url     : https://prove2.me/theorems/55997495-6c88-5236-8d14-61a993d47f63
-- title:
--   Descent of a trivialized torsor under a finite, possibly non-commutative, group along a flat ring map: the descended algebra
-- statement:
--   Let $R\to S$ be a map of commutative rings and $G$ a finite group, written additively but **not assumed commutative**. Write $\mathrm{pr}_{12},\mathrm{pr}_{13},\mathrm{pr}_{23}:S\otimes_RS\to S\otimes_RS\otimes_RS$ for the three insertions of a factor $1$ and $\mu:S\otimes_RS\to S$ for multiplication (these maps, orthogonal families and the index of a field point come from `TorsorDescentAlg`).
--
--   - A **$G$-cocycle** is an orthogonal family of idempotents $(e_a)_{a\in G}$ in $S\otimes_RS$ (pairwise products $0$, sum $1$) with $\mu(e_a)=1$ if $a=0$ and $0$ otherwise, and
--   $$\mathrm{pr}_{13}(e_x)=\sum_{a\in G}\mathrm{pr}_{12}(e_a)\,\mathrm{pr}_{23}(e_{-a+x})\qquad(x\in G).$$
--   It is the descent datum of a $G$-torsor trivialized over $\operatorname{Spec}S$: $e_a$ is the indicator of $g=a$ for a locally constant $g$ with $g=0$ on the diagonal and $g_{13}=g_{12}+g_{23}$.
--   - The **descended algebra** $C\subseteq\prod_GS$ is the equalizer of the two $R$-algebra maps $\prod_GS\rightrightarrows\prod_G(S\otimes_RS)$,
--   $$C=\Big\{c:G\to S\ \Big|\ 1\otimes c(b)=\sum_{a}e_a\,\big(c(a+b)\otimes1\big)\ \text{for all }b\Big\}.$$
--   - **Effectivity.** If $S$ is **flat** over $R$, the map $S\otimes_RC\to\prod_GS$, $s\otimes c\mapsto(s\,c(b))_b$, is bijective, hence an isomorphism of $S$-algebras; it sends $s\otimes1$ to the constant function $s$ and $1\otimes c$ to $c$. Consequently $S\otimes_RC$ is étale and finite over $S$ (both registered as instances, under flatness).
--   - If $S$ is **faithfully flat** over $R$, then $C$ is étale and finite over $R$.
--   - For a ring map $\rho:S\otimes_RC\to K$ to a field ($S$ flat), the index $h(\rho)\in G$ of the corresponding point of $\prod_GS$ satisfies $\rho(1\otimes c)=\rho(c(h(\rho))\otimes1)$ for all $c\in C$, and it is the unique index with this property. A ring map $S\otimes_RS\to K$ singles out the index $a$ with $e_a\mapsto1$.
--   - For a commutative ring $T$ and a finite additive group $G$, the idempotents attached to locally constant functions $\operatorname{Spec}T\to G$ (from `LocallyConstantIdempotents`) satisfy $e_a(0)=1$ for $a=0$ and $0$ otherwise, and $e_x(g+h)=\sum_ae_a(g)\,e_{-a+x}(h)$, without commutativity.
--
--   This is the version of `TorsorDescentAlg` for a non-commutative group; the order of the sums ($-a+x$, $a+b$) is the one that makes the statements true without commutativity. Hypotheses are exactly as stated: flatness alone for the isomorphism, faithful flatness for the properties of $C$ over $R$. The file does not construct the $G$-action on $C$ and contains no statement about schemes or sheaves.
--
--   **Formalization Note.** $R$ and $S$ live in universes $u$ and $v$; $G$ is any type with `AddGroup`, `Fintype` and `DecidableEq`. The auxiliary objects of the proof are public, as in `TorsorDescentAlg`: the identifications given by Mathlib's `TensorProduct.piRight`, the descent locus and the split element. Étaleness and finiteness over $R$ come from Mathlib's `Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat` and `Module.Finite.of_finite_tensorProduct_of_faithfullyFlat`. Faithful flatness is not stated for $C$ here.
-- source:
--   Stacks Project, chapter Descent (chapter PDF compiled 2026-07-14), Proposition 3.9 (tag 023N), p. 8, and Lemma 37.1 (tag 0245), p. 89, whose affine case with B the product of copies of A this is; finiteness and étaleness descend by Lemmas 23.25 (tag 02LA), p. 59, and 23.31 (tag 02VN), p. 60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_49.hex_c6.Def_WeilConjectures_Etale_LocallyConstantIdempotents
import Definitions.hex_65.hex_4d.Def_WeilConjectures_Etale_TorsorDescentAlg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Descent of a trivialized torsor under a finite, possibly non-commutative, group along a flat ring map: the descended algebra -/

noncomputable section

open TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale.Torsor

universe u v

set_option linter.unusedSectionVars false

section Idem

variable {T : Type u} [CommRing T] {G : Type v} [AddGroup G] [Fintype G] [DecidableEq G]

lemma idemOf_zero' (a : G) :
    idemOf (0 : LocallyConstant (PrimeSpectrum T) G) a = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · apply idem_ext (isIdempotentElem_idemOf _ a) IsIdempotentElem.one
    intro p
    rw [idemOf_mem_iff, ha]
    simp only [LocallyConstant.coe_zero, Pi.zero_apply, ne_eq, not_true_eq_false, false_iff]
    exact fun h ↦ p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  · apply idem_ext (isIdempotentElem_idemOf _ a) IsIdempotentElem.zero
    intro p
    rw [idemOf_mem_iff]
    simp only [LocallyConstant.coe_zero, Pi.zero_apply, Submodule.zero_mem, iff_true]
    exact Ne.symm ha

lemma idemOf_add' (g h : LocallyConstant (PrimeSpectrum T) G) (x : G) :
    idemOf (g + h) x = ∑ a, idemOf g a * idemOf h (-a + x) := by
  set u : G → T := fun a ↦ idemOf g a * idemOf h (-a + x) with hu
  have hi : ∀ a, u a * u a = u a := fun a ↦
    ((isIdempotentElem_idemOf g a).mul (isIdempotentElem_idemOf h (-a + x))).eq
  have ho : ∀ a b, a ≠ b → u a * u b = 0 := fun a b hab ↦ by
    simp only [hu]
    rw [show idemOf g a * idemOf h (-a + x) * (idemOf g b * idemOf h (-b + x)) =
      (idemOf g a * idemOf g b) * (idemOf h (-a + x) * idemOf h (-b + x)) by ring,
      idemOf_orth g a b hab, zero_mul]
  apply idem_ext (isIdempotentElem_idemOf _ x) (isIdempotentElem_sum_of_orth hi ho)
  intro p
  rw [sum_mem_iff_of_orth hi ho p, idemOf_mem_iff]
  simp only [hu, LocallyConstant.coe_add, Pi.add_apply]
  constructor
  · intro hne a
    by_cases hga : g p = a
    · refine p.asIdeal.mul_mem_left _ ((idemOf_mem_iff h _ p).2 ?_)
      intro hh
      exact hne (by rw [hga, hh, add_neg_cancel_left])
    · exact p.asIdeal.mul_mem_right _ ((idemOf_mem_iff g a p).2 hga)
  · intro hall heq
    have := hall (g p)
    rcases p.isPrime.mem_or_mem this with h1 | h1
    · exact (idemOf_mem_iff g _ p).1 h1 rfl
    · exact (idemOf_mem_iff h _ p).1 h1 (by rw [← heq, neg_add_cancel_left])

end Idem

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- A descent datum of a `G`-torsor trivialized over `Spec S`, for a finite group `G` not assumed commutative: an orthogonal family of idempotents of `S ⊗[R] S` indexed by `G`, equal to the indicator of `0` on the diagonal and satisfying `p13 (e x) = ∑ a, p12 (e a) * p23 (e (-a + x))`. -/
structure GCocycle (G : Type*) [AddGroup G] [Fintype G] [DecidableEq G] where

  e : G → S ⊗[R] S
  isOrth : IsOrthFamily e

  diag : ∀ a, Algebra.TensorProduct.lmul' R (e a) = if a = 0 then 1 else 0

  cocycle : ∀ x, p13 R S (e x) = ∑ a, p12 R S (e a) * p23 R S (e (-a + x))

variable {R S}
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (E : GCocycle R S G)

/-- The `R`-algebra map `(G → S) → (G → S ⊗[R] S)`, `c ↦ (b ↦ 1 ⊗ c b)`. -/
abbrev alphaG : (G → S) →ₐ[R] (G → S ⊗[R] S) :=
  AlgHom.compLeft (inr R S) G

/-- The `R`-algebra map `(G → S) → (G → S ⊗[R] S)`, `c ↦ (b ↦ ∑ a, e a * (c (a + b) ⊗ 1))`. -/
def betaG : (G → S) →ₐ[R] (G → S ⊗[R] S) where
  toFun c b := ∑ a, E.e a * inl R S (c (a + b))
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

lemma betaG_apply (c : G → S) (b : G) :
    betaG E c b = ∑ a, E.e a * inl R S (c (a + b)) := rfl

/-- The descended `R`-algebra: the equalizer of `alphaG` and `betaG E` in `G → S`. -/
def descG : Subalgebra R (G → S) := AlgHom.equalizer (alphaG (R := R) (S := S) (G := G))
  (betaG E)

lemma mem_descG {c : G → S} :
    c ∈ descG E ↔ ∀ b, (1 : S) ⊗ₜ[R] c b = ∑ a, E.e a * (c (a + b) ⊗ₜ[R] 1) := by
  change alphaG c = betaG E c ↔ _
  rw [funext_iff]
  simp [betaG_apply]

/-- The `S`-algebra map `S ⊗[R] descG E → (G → S)`, `s ⊗ c ↦ (b ↦ s * c b)`. -/
def descHomG : S ⊗[R] descG E →ₐ[S] (G → S) :=
  Algebra.TensorProduct.lift (Algebra.ofId S (G → S)) (descG E).val (fun _ _ ↦ Commute.all _ _)

lemma descHomG_tmul (s : S) (c : descG E) :
    descHomG E (s ⊗ₜ c) = fun b ↦ s * (c : G → S) b := by
  ext b
  simp [descHomG, Algebra.TensorProduct.lift_tmul]

/-- The descent locus: functions `d : G → S ⊗[R] S` with `p13 (d b) = ∑ a, p23 (e a) * p12 (d (a + b))` for all `b`. -/
def DescLocusG (d : G → S ⊗[R] S) : Prop :=
  ∀ b, p13 R S (d b) = ∑ a, p23 R S (E.e a) * p12 R S (d (a + b))

lemma eq_of_descLocusG {d : G → S ⊗[R] S} (hd : DescLocusG E d) (b : G) :
    d b = ∑ a, E.e a * inl R S (Algebra.TensorProduct.lmul' R (d (a + b))) := by
  have h := congrArg (m12 R S) (hd b)
  rw [m12_p13, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, m12_p23, m12_p12]

/-- The element `b ↦ ∑ a, e a * (f (a + b) ⊗ 1)` of `G → S ⊗[R] S` attached to `f : G → S`. -/
def splitG (f : G → S) : G → S ⊗[R] S :=
  fun b ↦ ∑ a, E.e a * inl R S (f (a + b))

lemma lmul'_splitG (f : G → S) (b : G) :
    Algebra.TensorProduct.lmul' R (splitG E f b) = f b := by
  simp only [splitG, map_sum, map_mul, E.diag]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma descLocus_splitG (f : G → S) : DescLocusG E (splitG E f) := by
  intro b
  set J : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := (p12 R S).comp (inl R S) with hJ
  have hJ13 : ∀ s, p13 R S (inl R S s) = J s := fun s ↦ p13_inl s
  have hJ12 : ∀ s, p12 R S (inl R S s) = J s := fun s ↦ rfl
  simp only [splitG, map_sum, map_mul, hJ13, hJ12, E.cocycle, Finset.sum_mul, Finset.mul_sum]

  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addLeft a)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Equiv.coe_addLeft, neg_add_cancel_left]
  rw [show a + y + b = a + (y + b) by rw [add_assoc]]
  ring

variable (R S G) in

/-- The `S`-linear identification `S ⊗[R] (G → S) ≃ (G → S ⊗[R] S)`. -/
abbrev E1G : S ⊗[R] (G → S) ≃ₗ[S] (G → S ⊗[R] S) := TensorProduct.piRight R S S (fun _ : G ↦ S)

variable (R S G) in

/-- The `S`-linear identification `S ⊗[R] (G → S ⊗[R] S) ≃ (G → S ⊗[R] (S ⊗[R] S))`. -/
abbrev E2G : S ⊗[R] (G → S ⊗[R] S) ≃ₗ[S] (G → S ⊗[R] (S ⊗[R] S)) :=
  TensorProduct.piRight R S S (fun _ : G ↦ S ⊗[R] S)

lemma E2G_lTensor_alpha (t : S ⊗[R] (G → S)) :
    E2G R S G (AlgebraTensorModule.lTensor S S (alphaG (R := R) (S := S) (G := G)).toLinearMap t) =
      fun b ↦ p13 R S (E1G R S G t b) := by
  induction t with
  | zero => ext; simp
  | tmul s c => ext b; simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]; ext b; simp

lemma E2G_lTensor_beta (t : S ⊗[R] (G → S)) :
    E2G R S G (AlgebraTensorModule.lTensor S S (betaG E).toLinearMap t) =
      fun b ↦ ∑ a, p23 R S (E.e a) * p12 R S (E1G R S G t (a + b)) := by
  induction t with
  | zero => ext; simp
  | tmul s c =>
    ext b
    simp only [AlgebraTensorModule.lTensor_tmul, AlgHom.toLinearMap_apply,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, betaG_apply, tmul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    induction E.e a with
    | zero => simp
    | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [add_mul, tmul_add, map_add, hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    ext b
    simp [mul_add, Finset.sum_add_distrib]

/-- The base change `S ⊗[R] descG E → S ⊗[R] (G → S)` of the inclusion of the descended algebra. -/
abbrev L0G : S ⊗[R] descG E →ₗ[S] S ⊗[R] (G → S) :=
  AlgebraTensorModule.lTensor S S (descG E).val.toLinearMap

lemma descHomG_eq (t : S ⊗[R] descG E) :
    descHomG E t = fun b ↦ Algebra.TensorProduct.lmul' R (E1G R S G (L0G E t) b) := by
  induction t with
  | zero => ext; simp
  | tmul s c => ext b; simp [descHomG_tmul]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; ext b; simp

lemma descLocus_L0G (t : S ⊗[R] descG E) : DescLocusG E (E1G R S G (L0G E t)) := by
  have h : AlgebraTensorModule.lTensor S S (alphaG (R := R) (S := S) (G := G)).toLinearMap
      (L0G E t) = AlgebraTensorModule.lTensor S S (betaG E).toLinearMap (L0G E t) := by
    induction t with
    | zero => simp
    | tmul s c =>
      simp only [AlgebraTensorModule.lTensor_tmul, AlgHom.toLinearMap_apply]
      rw [show alphaG (R := R) (S := S) (G := G) ((descG E).val c) = betaG E ((descG E).val c)
        from c.2]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  intro b
  have h2 := congrFun (congrArg (E2G R S G) h) b
  rw [E2G_lTensor_alpha, E2G_lTensor_beta] at h2
  exact h2

lemma injective_L0G [Module.Flat R S] : Function.Injective (L0G E) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ Subtype.val_injective

lemma exists_L0G_eq [Module.Flat R S] {d : G → S ⊗[R] S} (hd : DescLocusG E d) :
    ∃ t, E1G R S G (L0G E t) = d := by
  have hmem : (E1G R S G).symm d ∈ LinearMap.eqLocus
      (AlgebraTensorModule.lTensor S S (alphaG (R := R) (S := S) (G := G)).toLinearMap)
      (AlgebraTensorModule.lTensor S S (betaG E).toLinearMap) := by
    change _ = _
    apply (E2G R S G).injective
    rw [E2G_lTensor_alpha, E2G_lTensor_beta, LinearEquiv.apply_symm_apply]
    funext b
    exact hd b
  rw [Module.Flat.eqLocus_lTensor_eq] at hmem
  obtain ⟨t', ht'⟩ := hmem
  let κ : LinearMap.eqLocus (alphaG (R := R) (S := S) (G := G)).toLinearMap
      (betaG E).toLinearMap →ₗ[R] descG E :=
    { toFun x := ⟨x.1, x.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨AlgebraTensorModule.lTensor S S κ t', ?_⟩
  have : L0G E (AlgebraTensorModule.lTensor S S κ t') =
      AlgebraTensorModule.lTensor S S (LinearMap.eqLocus _ _).subtype t' := by
    rw [← LinearMap.comp_apply, ← AlgebraTensorModule.lTensor_comp]
    rfl
  rw [this, ht', LinearEquiv.apply_symm_apply]

theorem bijective_descHomG [Module.Flat R S] : Function.Bijective (descHomG E) := by
  constructor
  · intro t t' h
    rw [descHomG_eq, descHomG_eq] at h
    apply injective_L0G E
    apply (E1G R S G).injective
    funext b
    rw [eq_of_descLocusG E (descLocus_L0G E t) b, eq_of_descLocusG E (descLocus_L0G E t') b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [congrFun h (a + b)]
  · intro f
    obtain ⟨t, ht⟩ := exists_L0G_eq E (descLocus_splitG E f)
    refine ⟨t, ?_⟩
    rw [descHomG_eq, ht]
    funext b
    exact lmul'_splitG E f b

/-- For `S` flat over `R`, the `S`-algebra isomorphism `S ⊗[R] descG E ≃ (G → S)`. -/
def descEquivG [Module.Flat R S] : S ⊗[R] descG E ≃ₐ[S] (G → S) :=
  AlgEquiv.ofBijective (descHomG E) (bijective_descHomG E)

lemma descEquivG_tmul [Module.Flat R S] (s : S) (c : descG E) :
    descEquivG E (s ⊗ₜ c) = fun b ↦ s * (c : G → S) b :=
  descHomG_tmul E s c

lemma descEquivG_symm_const [Module.Flat R S] (s : S) :
    (descEquivG E).symm (fun _ ↦ s) = s ⊗ₜ 1 := by
  apply (descEquivG E).injective
  rw [AlgEquiv.apply_symm_apply, descEquivG_tmul]
  ext b
  simp

lemma descEquivG_symm_coe [Module.Flat R S] (c : descG E) :
    (descEquivG E).symm (c : G → S) = 1 ⊗ₜ c := by
  apply (descEquivG E).injective
  rw [AlgEquiv.apply_symm_apply, descEquivG_tmul]
  ext b
  simp

/-- For `S` flat over `R`, `S ⊗[R] descG E` is étale over `S`. Registered as an instance. -/
instance etale_tensor_descG [Module.Flat R S] : Algebra.Etale S (S ⊗[R] descG E) :=
  Algebra.Etale.of_equiv (descEquivG E).symm

/-- For `S` flat over `R`, `S ⊗[R] descG E` is a finite `S`-module. Registered as an instance. -/
instance finite_tensor_descG [Module.Flat R S] : Module.Finite S (S ⊗[R] descG E) :=
  Module.Finite.equiv (descEquivG E).symm.toLinearEquiv

theorem etale_descG [Module.FaithfullyFlat R S] : Algebra.Etale R (descG E) :=
  Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat S

theorem finite_descG [Module.FaithfullyFlat R S] : Module.Finite R (descG E) :=
  Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S

variable {K : Type*} [Field K]

/-- For a ring homomorphism `σ : S ⊗[R] S →+* K` to a field, the index `a` with `σ (e a) = 1`. -/
def gindG (σ : S ⊗[R] S →+* K) : G := (E.isOrth.map σ).idx

/-- For `S` flat and a ring homomorphism `ρ : S ⊗[R] descG E →+* K` to a field, the index of the corresponding point of `G → S`. -/
def hindG [Module.Flat R S] (ρ : S ⊗[R] descG E →+* K) : G :=
  ind (ρ.comp (descEquivG E).symm.toAlgHom.toRingHom)

lemma rho_one_tmulG [Module.Flat R S] (ρ : S ⊗[R] descG E →+* K) (c : descG E) :
    ρ (1 ⊗ₜ c) = ρ ((c : G → S) (hindG E ρ) ⊗ₜ 1) := by
  have h := apply_eq_ind (ρ.comp (descEquivG E).symm.toAlgHom.toRingHom) (c : G → S)
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgEquiv.toAlgHom_toRingHom, RingHom.coe_coe] at h
  rw [descEquivG_symm_coe, descEquivG_symm_const] at h
  exact h

lemma hindG_unique [Module.Flat R S] (ρ : S ⊗[R] descG E →+* K) {a' : G}
    (h : ∀ c : descG E, ρ ((c : G → S) a' ⊗ₜ 1) = ρ ((c : G → S) (hindG E ρ) ⊗ₜ 1)) :
    a' = hindG E ρ := by
  let ψ' : (G → S) →+* K := (ρ.comp (algebraMap S (S ⊗[R] descG E))).comp
    (Pi.evalRingHom (fun _ : G ↦ S) a')
  have hψ : ψ'.comp (descEquivG E).toAlgHom.toRingHom = ρ := by
    apply RingHom.ext
    intro t
    induction t with
    | zero => simp
    | tmul s c =>
      have e1 : (s * (c : G → S) a') ⊗ₜ[R] (1 : descG E) =
          (s ⊗ₜ 1) * (((c : G → S) a') ⊗ₜ 1) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have e2 : s ⊗ₜ[R] c = (s ⊗ₜ 1) * (1 ⊗ₜ c) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      change ρ (algebraMap S (S ⊗[R] descG E) ((descEquivG E (s ⊗ₜ c)) a')) = ρ (s ⊗ₜ c)
      rw [descEquivG_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, e1, map_mul, h, ← rho_one_tmulG, ← map_mul, ← e2]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  apply eq_ind
  have : ψ' = ρ.comp (descEquivG E).symm.toAlgHom.toRingHom := by
    refine RingHom.ext fun f ↦ ?_
    have := congrArg (fun φ : S ⊗[R] descG E →+* K ↦ φ ((descEquivG E).symm f)) hψ
    simpa using this
  rw [← this]
  simp [ψ', Algebra.TensorProduct.algebraMap_apply, ← Algebra.TensorProduct.one_def]

end WeilConjectures.TraceFormula.Finiteness


