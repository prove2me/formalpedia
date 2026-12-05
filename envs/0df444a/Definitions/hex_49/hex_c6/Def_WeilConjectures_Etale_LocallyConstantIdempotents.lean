-- Prove2me | Definitions.hex_49.hex_c6.Def_WeilConjectures_Etale_LocallyConstantIdempotents
-- name    : WeilConjectures_Etale_LocallyConstantIdempotents
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:32:44.028207+00:00
-- url     : https://prove2.me/theorems/49c679bb-46ac-5a36-a044-da6253e07132
-- title:
--   Locally constant functions on $\operatorname{Spec}T$ with values in a finite set, and orthogonal families of idempotents
-- statement:
--   Let $T$ be a commutative ring and $\iota$ a finite type with decidable equality.
--
--   - **From functions to idempotents.** For a locally constant $g:\operatorname{Spec}T\to\iota$ and $a\in\iota$, $e_a(g)$ is the idempotent of $T$ corresponding to the open and closed set $g^{-1}(a)$: $e_a(g)\notin\mathfrak p$ if and only if $g(\mathfrak p)=a$. The family $(e_a(g))_a$ is orthogonal (idempotents, pairwise products $0$, sum $1$).
--   - **From idempotents to functions.** For an orthogonal family $(f_a)$, at each prime $\mathfrak p$ exactly one $f_a$ lies outside $\mathfrak p$; the resulting function $\operatorname{Spec}T\to\iota$ is locally constant, with fibre over $a$ the basic open $D(f_a)$.
--   - **Points.** If $\mathfrak p$ is the kernel of a ring map $\rho:T\to K$ to a field, both constructions read at $\mathfrak p$ give the unique index $a$ with $\rho(\cdot_a)=1$.
--   - **Functoriality.** For a ring map $\varphi:T\to T'$, $e_a(g\circ\operatorname{Spec}\varphi)=\varphi(e_a(g))$.
--   - **Group structure.** If $\iota$ is an additive group: $e_a(0)$ is $1$ for $a=0$ and $0$ otherwise, and $e_x(g+h)=\sum_ae_a(g)\,e_{x-a}(h)$.
--   - Two idempotents lying in the same primes are equal.
--
--   The file does not state that the two constructions are mutually inverse.
--
--   **Formalization Note.** $T$ lives in `Type u`, $\iota$ in `Type v`. The correspondence between idempotents and open and closed sets is Mathlib's `PrimeSpectrum.isIdempotentElemEquivClopens`; orthogonal families are `IsOrthFamily` from `TorsorDescentAlg`. On the platform, the theorems `PrimeSpectrum.exists_completeOrthogonalIdempotents_forall_apply_eq_of_isLocallyConstant` and `PrimeSpectrum.exists_completeOrthogonalIdempotents_forall_apply_eq_iff` of another contributor state the existence of such families; this file gives an explicit construction.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 21.3 (tag 00EE), p. 42, for the correspondence between idempotents and open and closed subsets. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_4d.Def_WeilConjectures_Etale_TorsorDescentAlg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally constant functions on $\operatorname{Spec}T$ with values in a finite set, and orthogonal families of idempotents -/

noncomputable section

namespace WeilConjectures.Etale.Torsor

universe u v

set_option linter.unusedSectionVars false

variable {T : Type u} [CommRing T] {ι : Type v} [Fintype ι] [DecidableEq ι]

lemma idem_ext {t t' : T} (ht : IsIdempotentElem t) (ht' : IsIdempotentElem t')
    (h : ∀ p : PrimeSpectrum T, t ∈ p.asIdeal ↔ t' ∈ p.asIdeal) : t = t' := by
  have : (⟨t, ht⟩ : {e : T | IsIdempotentElem e}) = ⟨t', ht'⟩ := by
    apply PrimeSpectrum.isIdempotentElemEquivClopens.injective
    apply SetLike.coe_injective
    rw [PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply,
      PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply]
    ext p
    simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    exact not_congr (h p)
  exact congrArg Subtype.val this

lemma sum_mul_sum_of_orth {u : ι → T} (hi : ∀ a, u a * u a = u a)
    (ho : ∀ a b, a ≠ b → u a * u b = 0) (b : ι) : (∑ a, u a) * u b = u b := by
  rw [Finset.sum_mul, Finset.sum_eq_single b]
  · exact hi b
  · intro a _ hab
    exact ho a b hab
  · intro h
    exact absurd (Finset.mem_univ b) h

lemma isIdempotentElem_sum_of_orth {u : ι → T} (hi : ∀ a, u a * u a = u a)
    (ho : ∀ a b, a ≠ b → u a * u b = 0) : IsIdempotentElem (∑ a, u a) := by
  change (∑ a, u a) * (∑ a, u a) = ∑ a, u a
  conv_lhs => rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ sum_mul_sum_of_orth hi ho b

lemma sum_mem_iff_of_orth {u : ι → T} (hi : ∀ a, u a * u a = u a)
    (ho : ∀ a b, a ≠ b → u a * u b = 0) (p : PrimeSpectrum T) :
    (∑ a, u a) ∈ p.asIdeal ↔ ∀ a, u a ∈ p.asIdeal := by
  constructor
  · intro h a
    rw [← sum_mul_sum_of_orth hi ho a]
    exact p.asIdeal.mul_mem_right _ h
  · intro h
    exact p.asIdeal.sum_mem fun a _ ↦ h a

/-- The idempotent of `T` corresponding to the open and closed fibre `g ⁻¹' {a}` of a locally constant function `g`. -/
def idemOf (g : LocallyConstant (PrimeSpectrum T) ι) (a : ι) : T :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm
    ⟨g ⁻¹' {a}, (g.isLocallyConstant.isClopen_fiber a)⟩).1

lemma isIdempotentElem_idemOf (g : LocallyConstant (PrimeSpectrum T) ι) (a : ι) :
    IsIdempotentElem (idemOf g a) :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm
    ⟨g ⁻¹' {a}, (g.isLocallyConstant.isClopen_fiber a)⟩).2

lemma idemOf_mem_iff (g : LocallyConstant (PrimeSpectrum T) ι) (a : ι) (p : PrimeSpectrum T) :
    idemOf g a ∈ p.asIdeal ↔ g p ≠ a := by
  have h := PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm (R := T)
    ⟨g ⁻¹' {a}, (g.isLocallyConstant.isClopen_fiber a)⟩
  have h2 : p ∈ PrimeSpectrum.basicOpen (idemOf g a) ↔ g p = a := by
    rw [idemOf, h]
    rfl
  rw [PrimeSpectrum.mem_basicOpen] at h2
  rw [← not_iff_not, not_not]
  exact h2

lemma idemOf_orth (g : LocallyConstant (PrimeSpectrum T) ι) (a b : ι) (hab : a ≠ b) :
    idemOf g a * idemOf g b = 0 := by
  apply idem_ext ((isIdempotentElem_idemOf g a).mul (isIdempotentElem_idemOf g b))
    IsIdempotentElem.zero
  intro p
  simp only [Submodule.zero_mem, iff_true]
  rcases eq_or_ne (g p) a with h | h
  · exact p.asIdeal.mul_mem_left _ ((idemOf_mem_iff g b p).2 (h ▸ hab))
  · exact p.asIdeal.mul_mem_right _ ((idemOf_mem_iff g a p).2 h)

lemma isOrthFamily_idemOf (g : LocallyConstant (PrimeSpectrum T) ι) :
    IsOrthFamily (idemOf g) where
  idem a := isIdempotentElem_idemOf g a
  orth := idemOf_orth g
  sum_one := by
    have hi : ∀ a, idemOf g a * idemOf g a = idemOf g a := fun a ↦ isIdempotentElem_idemOf g a
    apply idem_ext (isIdempotentElem_sum_of_orth hi (idemOf_orth g)) IsIdempotentElem.one
    intro p
    rw [sum_mem_iff_of_orth hi (idemOf_orth g) p]
    constructor
    · intro h
      exact absurd rfl ((idemOf_mem_iff g (g p) p).1 (h (g p)))
    · intro h
      exact absurd ((Ideal.eq_top_iff_one _).2 h) p.isPrime.ne_top

lemma existsUnique_not_mem {f : ι → T} (hf : IsOrthFamily f) (p : PrimeSpectrum T) :
    ∃! a, f a ∉ p.asIdeal := by
  obtain ⟨a, ha⟩ : ∃ a, f a ∉ p.asIdeal := by
    by_contra h
    push Not at h
    have := (sum_mem_iff_of_orth hf.idem hf.orth p).2 h
    rw [hf.sum_one] at this
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  by_contra hab
  have h0 := hf.orth b a hab
  have : f b * f a ∉ p.asIdeal := fun hm ↦ (p.isPrime.mem_or_mem hm).elim hb ha
  rw [h0] at this
  exact this p.asIdeal.zero_mem

/-- For an orthogonal family of idempotents `f`, the unique index `a` with `f a ∉ p`. -/
def lcOfFun {f : ι → T} (hf : IsOrthFamily f) (p : PrimeSpectrum T) : ι :=
  (existsUnique_not_mem hf p).choose

lemma lcOfFun_spec {f : ι → T} (hf : IsOrthFamily f) (p : PrimeSpectrum T) :
    f (lcOfFun hf p) ∉ p.asIdeal :=
  (existsUnique_not_mem hf p).choose_spec.1

lemma lcOfFun_eq_iff {f : ι → T} (hf : IsOrthFamily f) (p : PrimeSpectrum T) (a : ι) :
    lcOfFun hf p = a ↔ f a ∉ p.asIdeal := by
  constructor
  · rintro rfl; exact lcOfFun_spec hf p
  · intro h; exact ((existsUnique_not_mem hf p).choose_spec.2 a h).symm

/-- The locally constant function on `PrimeSpectrum T` attached to an orthogonal family of idempotents. -/
def lcOf {f : ι → T} (hf : IsOrthFamily f) : LocallyConstant (PrimeSpectrum T) ι where
  toFun := lcOfFun hf
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro a
    have : lcOfFun hf ⁻¹' {a} = PrimeSpectrum.basicOpen (f a) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
        PrimeSpectrum.mem_basicOpen]
      exact lcOfFun_eq_iff hf p a
    rw [this]
    exact (PrimeSpectrum.basicOpen (f a)).isOpen

lemma lcOf_eq_iff {f : ι → T} (hf : IsOrthFamily f) (p : PrimeSpectrum T) (a : ι) :
    lcOf hf p = a ↔ f a ∉ p.asIdeal :=
  lcOfFun_eq_iff hf p a

lemma lcOf_eq_idx {K : Type*} [Field K] {f : ι → T} (hf : IsOrthFamily f) (ρ : T →+* K)
    (p : PrimeSpectrum T) (hp : ∀ t, t ∈ p.asIdeal ↔ ρ t = 0) :
    lcOf hf p = (hf.map ρ).idx := by
  rw [lcOf_eq_iff, hp]
  rw [(hf.map ρ).idx_spec]
  exact one_ne_zero

lemma idemOf_eq_idx {K : Type*} [Field K] (g : LocallyConstant (PrimeSpectrum T) ι) (ρ : T →+* K)
    (p : PrimeSpectrum T) (hp : ∀ t, t ∈ p.asIdeal ↔ ρ t = 0) :
    g p = ((isOrthFamily_idemOf g).map ρ).idx := by
  apply ((isOrthFamily_idemOf g).map ρ).eq_idx
  have h := (idemOf_mem_iff g (g p) p)
  rw [hp] at h
  have hidem := (isIdempotentElem_idemOf g (g p)).map ρ
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hidem with h0 | h1
  · exact absurd rfl (h.1 h0)
  · exact h1

lemma idemOf_comap {T' : Type*} [CommRing T'] (φ : T →+* T')
    (g : LocallyConstant (PrimeSpectrum T) ι) (a : ι) :
    idemOf (g.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩) a =
      φ (idemOf g a) := by
  apply idem_ext (isIdempotentElem_idemOf _ a) ((isIdempotentElem_idemOf g a).map φ)
  intro p
  rw [idemOf_mem_iff, ← Ideal.mem_comap, ← PrimeSpectrum.comap_asIdeal, idemOf_mem_iff]
  rfl

section Group

variable {ι : Type v} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]

lemma idemOf_zero (a : ι) :
    idemOf (0 : LocallyConstant (PrimeSpectrum T) ι) a = if a = 0 then 1 else 0 := by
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

lemma idemOf_add (g h : LocallyConstant (PrimeSpectrum T) ι) (x : ι) :
    idemOf (g + h) x = ∑ a, idemOf g a * idemOf h (x - a) := by
  set u : ι → T := fun a ↦ idemOf g a * idemOf h (x - a) with hu
  have hi : ∀ a, u a * u a = u a := fun a ↦
    ((isIdempotentElem_idemOf g a).mul (isIdempotentElem_idemOf h (x - a))).eq
  have ho : ∀ a b, a ≠ b → u a * u b = 0 := fun a b hab ↦ by
    simp only [hu]
    rw [show idemOf g a * idemOf h (x - a) * (idemOf g b * idemOf h (x - b)) =
      (idemOf g a * idemOf g b) * (idemOf h (x - a) * idemOf h (x - b)) by ring,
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
      exact hne (by rw [hga, hh]; abel)
    · exact p.asIdeal.mul_mem_right _ ((idemOf_mem_iff g a p).2 hga)
  · intro hall heq
    have := hall (g p)
    rcases p.isPrime.mem_or_mem this with h1 | h1
    · exact (idemOf_mem_iff g _ p).1 h1 rfl
    · exact (idemOf_mem_iff h _ p).1 h1 (by rw [← heq]; abel)

end Group

end WeilConjectures.Etale.Torsor


