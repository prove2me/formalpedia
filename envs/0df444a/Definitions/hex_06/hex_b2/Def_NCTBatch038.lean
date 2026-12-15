-- Prove2me | Definitions.hex_06.hex_b2.Def_NCTBatch038
-- name    : NCTBatch038
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:07:09.761492+00:00
-- url     : https://prove2.me/theorems/06b29c69-7852-54a5-9885-4aae2ad394d2
-- title:
--   Canonical complements and linear restrictions
-- statement:
--   Canonical choices of complements and linear maps make the restriction construction deterministic. The associated reindexing identities compare conditionally linear distributions before and after the change of coordinates.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/CL/Downsize.lean
--   Companion modules in the same revision include MIPRE.Foundations.CL.Canonical, MIPRE.Foundations.CL.Graph, MIPRE.Foundations.CL.Embedding.

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.LinearAlgebra.Basis.Defs
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.CL.Canonical -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Canonical complements and canonical linear maps

The paper's `preliminaries.tex`, `sec:linear-spaces`: two different "perps", both needed by the
seeded CL low-degree test, whose questions are `(u₀, s)` and `(u₀, s, v)` with
`u₀ = L^Ln_v(u)` the canonical representative of a line.

* **The orthogonal complement** `Sᗮ` for the standard dot product (`def` before
  `lem:perp_perp`). Over a finite field this is *not* a direct-sum complement --- `span{(1,1)}`
  over `𝔽₂` is orthogonal to itself --- but `dim S + dim Sᗮ = n` and `(Sᗮ)ᗮ = S` hold over
  every field (`lem:perp_perp`). Here it is Mathlib's `LinearMap.BilinForm.orthogonal` of
  `dotForm`, and the lemma is Mathlib's, once `dotForm` is shown reflexive and nondegenerate.
* **The canonical complement** `F^⊥` of a *set* `F` of linearly independent vectors
  (`def:canonical-complement`), which *is* a direct-sum complement (`lem:canonical-complement`)
  and is a set of standard basis vectors.

The paper defines the canonical complement by reduced row echelon form. This file uses the
equivalent characterization `rk:cancomp` credits to a referee, which is what makes the
construction formalizable and its well-definedness immediate: with
`uⱼ = dim (S ⊓ span {eᵢ : i ≥ j})`, the complement is `{eⱼ : uⱼ = u_{j+1}}`. It depends on the
subspace `S = span F` alone, with no echelon form, no choice of basis and no ordering of `F` to
quotient by --- so `canonLin`, the projector onto that complement parallel to `S`
(`def:cl-canonical`), is a function of `S`, which is exactly what `rk:cancomp` has to argue.

`pivots S` is the paper's set `J` of pivot columns, and `#(pivots S) = dim S`
(`card_pivots`): the two characterizations agree.
-/

namespace MIPRE.CL

open Finset Module Submodule LinearMap

variable {F : Type*} [Field F] {n : ℕ}

/-! ## Coordinate subspaces cut out by vanishing -/

/-- `coordSub J`, the vectors vanishing on `J`: the span of `{eⱼ : j ∉ J}`. -/
def coordSub (J : Finset (Fin n)) : Submodule F (Fin n → F) where
  carrier := {x | ∀ j ∈ J, x j = 0}
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' _ _ := rfl
  smul_mem' c x hx j hj := by simp [hx j hj]

@[simp] theorem mem_coordSub {J : Finset (Fin n)} {x : Fin n → F} :
    x ∈ coordSub (F := F) J ↔ ∀ j ∈ J, x j = 0:= Iff.rfl

/-- The projection onto the coordinates in `J`. -/
def projTo (J : Finset (Fin n)) : (Fin n → F) →ₗ[F] (J → F) :=
  LinearMap.pi fun j => LinearMap.proj (R := F) (φ := fun _ : Fin n => F) j.1

@[simp] theorem projTo_apply (J : Finset (Fin n)) (x : Fin n → F) (j : J) :
    projTo J x j = x j.1 := rfl

theorem ker_projTo (J : Finset (Fin n)) : ker (projTo (F := F) J) = coordSub J := by
  ext x
  simp [projTo, LinearMap.mem_ker, funext_iff, Subtype.forall]

theorem surjective_projTo (J : Finset (Fin n)) : Function.Surjective (projTo (F := F) J) := by
  intro y
  classical
  refine ⟨fun i => if h : i ∈ J then y ⟨i, h⟩ else 0, ?_⟩
  funext j
  simp [projTo, j.2]

theorem finrank_coordSub (J : Finset (Fin n)) :
    finrank F (coordSub (F := F) J) = n - J.card := by
  have hr : range (projTo (F := F) J) = ⊤ := range_eq_top.mpr (surjective_projTo J)
  have h := LinearMap.finrank_range_add_finrank_ker (projTo (F := F) J)
  rw [hr, ker_projTo] at h
  have h1 : finrank F (⊤ : Submodule F (J → F)) = J.card := by
    simp [finrank_top, Module.finrank_fintype_fun_eq_card]
  have h2 : finrank F (Fin n → F) = n := by simp [Module.finrank_fintype_fun_eq_card]
  omega

/-! ## The tail subspaces and the pivot set -/

/-- `tail j = span {eᵢ : i ≥ j}`, the vectors whose coordinates below `j` vanish. -/
def tail (n j : ℕ) : Submodule F (Fin n → F) := coordSub (univ.filter fun i : Fin n => i.val < j)

@[simp] theorem mem_tail {j : ℕ} {x : Fin n → F} :
    x ∈ tail (F := F) n j ↔ ∀ i : Fin n, i.val < j → x i = 0 := by
  simp [tail]

@[simp] theorem tail_zero : tail (F := F) n 0 = ⊤ := by
  ext x; simp

@[simp] theorem tail_card : tail (F := F) n n = ⊥ := by
  ext x
  simp only [mem_tail, Submodule.mem_bot, funext_iff]
  exact ⟨fun h i => h i i.isLt, fun h i _ => by simp [h]⟩

theorem tail_mono {j k : ℕ} (h : j ≤ k) : tail (F := F) n k ≤ tail n j := by
  intro x hx
  rw [mem_tail] at hx ⊢
  exact fun i hi => hx i (lt_of_lt_of_le hi h)

/-- `uⱼ = dim (S ⊓ tail j)`, the dimension sequence of `rk:cancomp`. -/
noncomputable def dimTail (S : Submodule F (Fin n → F)) (j : ℕ) : ℕ :=
  finrank F (S ⊓ tail n j : Submodule F (Fin n → F))

/-- The pivot set `J` of `S`: the indices at which the dimension sequence drops. -/
noncomputable def pivots (S : Submodule F (Fin n → F)) : Finset (Fin n) :=
  univ.filter fun j => dimTail S (j.val + 1) < dimTail S j.val

theorem mem_pivots {S : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ pivots S ↔ dimTail S (j.val + 1) < dimTail S j.val := by
  simp [pivots]

/- `pivots` is a `Finset.filter` over a `Nat` inequality between `finrank`s, so it carries a
`Decidable` instance that no tactic can evaluate. Unfolding it is never useful and, at the
membership hypotheses of the counting argument below, `isDefEq` chases it until it gives up.
Everything past this point goes through `mem_pivots`. -/
attribute [irreducible] pivots

theorem dimTail_antitone (S : Submodule F (Fin n → F)) {j k : ℕ} (h : j ≤ k) :
    dimTail S k ≤ dimTail S j :=
  Submodule.finrank_mono (inf_le_inf_left _ (tail_mono h))

theorem tail_eq_bot {j : ℕ} (h : n ≤ j) : tail (F := F) n j = ⊥ :=
  le_bot_iff.mp (tail_card (F := F) (n := n) ▸ tail_mono h)

theorem dimTail_le_succ (S : Submodule F (Fin n → F)) (j : ℕ) :
    dimTail S j ≤ dimTail S (j + 1) + 1 := by
  rcases lt_or_ge j n with hj | hj
  · -- The `j`-th coordinate, as a linear functional on `S ⊓ tail j`, has kernel
    -- `S ⊓ tail (j+1)` and one-dimensional codomain.
    have hQP : (S ⊓ tail (F := F) n (j + 1)) ≤ S ⊓ tail n j :=
      inf_le_inf_left _ (tail_mono (Nat.le_succ j))
    let g : (S ⊓ tail (F := F) n j : Submodule F (Fin n → F)) →ₗ[F] F :=
      { toFun := fun x => (x : Fin n → F) ⟨j, hj⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : ker g = Submodule.comap (S ⊓ tail (F := F) n j).subtype
        (S ⊓ tail n (j + 1)) := by
      ext x
      have hxS : (x : Fin n → F) ∈ S := (Submodule.mem_inf.mp x.2).1
      have hxT : ∀ i : Fin n, i.val < j → (x : Fin n → F) i = 0 :=
        mem_tail.mp (Submodule.mem_inf.mp x.2).2
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.mem_inf, mem_tail, g, LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨fun h => ⟨hxS, fun i hi => ?_⟩, fun h => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
        · exact hxT i hi'
        · have : i = ⟨j, hj⟩ := Fin.ext hi'
          rw [this]; exact h
      · exact h.2 ⟨j, hj⟩ (Nat.lt_succ_self j)
    have h1 : finrank F (ker g) = dimTail S (j + 1) := by
      rw [hker]
      exact (Submodule.comapSubtypeEquivOfLe hQP).finrank_eq
    have h2 : finrank F (range g) ≤ 1 := by
      simpa using Submodule.finrank_le (range g)
    have h3 := LinearMap.finrank_range_add_finrank_ker g
    rw [h1] at h3
    simp only [dimTail] at h3 ⊢
    omega
  · rw [dimTail, dimTail, tail_eq_bot hj, tail_eq_bot (le_trans hj (Nat.le_succ j)),
      inf_bot_eq, finrank_bot]
    omega

@[simp] theorem dimTail_zero (S : Submodule F (Fin n → F)) : dimTail S 0 = finrank F S := by
  rw [dimTail, tail_zero, inf_top_eq]

@[simp] theorem dimTail_top (S : Submodule F (Fin n → F)) : dimTail S n = 0 := by
  simp [dimTail]

/-- Counting the pivots below `j + 1`, for an arbitrary index set, in the two cases separately.
Stated for a *variable* `Finset`, and with no `if`, on purpose: `pivots S` is a
`Finset.filter` over a `Nat` inequality between `finrank`s, so it carries a `Decidable`
instance that cannot be evaluated, and either letting `simp` see through it or asking `rw` to
unify it against a `Classical` instance costs a `whnf` timeout. -/
theorem card_filter_lt_succ_of_mem (P : Finset (Fin n)) {j : ℕ} (hj : j < n)
    (hp : (⟨j, hj⟩ : Fin n) ∈ P) :
    (P.filter fun i : Fin n => i.val < j + 1).card
      = (P.filter fun i : Fin n => i.val < j).card + 1 := by
  classical
  have hfil : (P.filter fun i : Fin n => i.val < j + 1)
      = insert (⟨j, hj⟩ : Fin n) (P.filter fun i : Fin n => i.val < j) := by
    ext i
    simp only [mem_filter, mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h.2 with h' | h'
      · exact Or.inr ⟨h.1, h'⟩
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · exact ⟨hp, Nat.lt_succ_self j⟩
      · exact ⟨h.1, by omega⟩
  rw [hfil, Finset.card_insert_of_notMem (by simp)]

theorem card_filter_lt_succ_of_notMem (P : Finset (Fin n)) {j : ℕ} (hj : j < n)
    (hp : (⟨j, hj⟩ : Fin n) ∉ P) :
    (P.filter fun i : Fin n => i.val < j + 1)
      = (P.filter fun i : Fin n => i.val < j) := by
  classical
  ext i
  simp only [mem_filter]
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, by omega⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp h.2 with h' | h'
  · exact h'
  · exact absurd ((Fin.ext h' : i = (⟨j, hj⟩ : Fin n)) ▸ h.1) hp

theorem filter_lt_of_le (P : Finset (Fin n)) {j : ℕ} (hj : n ≤ j) :
    (P.filter fun i : Fin n => i.val < j) = P := by
  classical
  exact Finset.filter_true_of_mem fun i _ => lt_of_lt_of_le i.isLt hj

theorem dimTail_add_card_pivots (S : Submodule F (Fin n → F)) (j : ℕ) :
    dimTail S j + ((pivots S).filter fun i : Fin n => i.val < j).card = finrank F S := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases lt_or_ge j n with hj | hj
    · rcases Classical.em ((⟨j, hj⟩ : Fin n) ∈ pivots S) with hp | hp
      · rw [card_filter_lt_succ_of_mem (pivots S) hj hp]
        -- `j` is given explicitly: leaving it to unification asks the elaborator to solve
        -- `Fin.val ?j =?= j`, which it cannot invert and will not give up on cheaply.
        have hlt : dimTail S (j + 1) < dimTail S j :=
          (mem_pivots (S := S) (j := ⟨j, hj⟩)).mp hp
        have hle : dimTail S j ≤ dimTail S (j + 1) + 1 := dimTail_le_succ S j
        omega
      · rw [card_filter_lt_succ_of_notMem (pivots S) hj hp]
        have heq : dimTail S (j + 1) = dimTail S j := by
          have h1 : dimTail S (j + 1) ≤ dimTail S j := dimTail_antitone S (Nat.le_succ j)
          have h2 : ¬ dimTail S (j + 1) < dimTail S j := fun h => hp (mem_pivots.mpr h)
          omega
        rw [heq]; exact ih
    · rw [filter_lt_of_le (pivots S) (le_trans hj (Nat.le_succ j))]
      rw [filter_lt_of_le (pivots S) hj] at ih
      have h1 : dimTail S (j + 1) = 0 := by
        rw [dimTail, tail_eq_bot (le_trans hj (Nat.le_succ j)), inf_bot_eq, finrank_bot]
      have h2 : dimTail S j = 0 := by rw [dimTail, tail_eq_bot hj, inf_bot_eq, finrank_bot]
      rw [h1]
      rw [h2] at ih
      exact ih

theorem card_pivots (S : Submodule F (Fin n → F)) : (pivots S).card = finrank F S := by
  classical
  have h := dimTail_add_card_pivots S n
  rw [dimTail_top] at h
  have hfilter : ((pivots S).filter fun i : Fin n => i.val < n) = pivots S :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  rw [hfilter] at h
  omega

/-! ## The canonical complement and the canonical linear map -/

/-- The **canonical complement** of `S` (`def:canonical-complement`): the span of the standard
basis vectors off the pivot set. -/
noncomputable def canonCompl (S : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  coordSub (pivots S)

/-- **`lem:canonical-complement`**: `S` and its canonical complement are complementary. -/
theorem isCompl_canonCompl (S : Submodule F (Fin n → F)) : IsCompl S (canonCompl S) := by
  classical
  have hdisj : S ⊓ canonCompl S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxS, hxT⟩ := hx
    by_contra hne
    have hex : (univ.filter fun i : Fin n => x i ≠ 0).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
      exact hne (funext fun i => not_not.mp (hcon (mem_univ i)))
    set j := (univ.filter fun i : Fin n => x i ≠ 0).min' hex with hj
    have hxj : x j ≠ 0 := (Finset.mem_filter.mp ((univ.filter fun i : Fin n =>
      x i ≠ 0).min'_mem hex)).2
    have hmin : ∀ i : Fin n, i.val < j.val → x i = 0 := by
      intro i hi
      by_contra h
      have := (univ.filter fun i : Fin n => x i ≠ 0).min'_le i
        (Finset.mem_filter.mpr ⟨mem_univ i, h⟩)
      rw [← hj] at this
      exact absurd (Fin.le_def.mp this) (by omega)
    have hmemP : x ∈ S ⊓ tail (F := F) n j.val :=
      ⟨hxS, mem_tail.mpr hmin⟩
    have hnotQ : x ∉ S ⊓ tail (F := F) n (j.val + 1) := by
      intro h
      exact hxj ((mem_tail.mp h.2) j (Nat.lt_succ_self _))
    have hlt : (S ⊓ tail (F := F) n (j.val + 1)) < S ⊓ tail n j.val :=
      lt_of_le_of_ne (inf_le_inf_left _ (tail_mono (Nat.le_succ _)))
        (fun h => hnotQ (h ▸ hmemP))
    have : j ∈ pivots S := mem_pivots.mpr (Submodule.finrank_lt_finrank_of_lt hlt)
    exact hxj (hxT j this)
  have hdim : finrank F S + finrank F (canonCompl (F := F) S) = n := by
    have hle : (pivots S).card ≤ n := by simpa using (pivots S).card_le_univ
    have h1 : finrank F (canonCompl (F := F) S) = n - (pivots S).card := by
      rw [canonCompl, finrank_coordSub]
    rw [h1, ← card_pivots S]
    omega
  refine ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr ?_⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S (canonCompl (F := F) S)
  rw [hdisj, finrank_bot, add_zero, hdim] at hsup
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [hsup]
  simp [Module.finrank_fintype_fun_eq_card]

/-- The **canonical linear map with kernel `S`** (`def:cl-canonical`): the projector onto the
canonical complement of `S`, parallel to `S`. It is a function of `S` alone, which is what
`rk:cancomp` argues. -/
noncomputable def canonLin (S : Submodule F (Fin n → F)) : (Fin n → F) →ₗ[F] (Fin n → F) :=
  (canonCompl S).projection S (isCompl_canonCompl S).symm

/-- The canonical linear map has kernel exactly `S`: it is "the canonical linear map with
kernel `S`" of `def:cl-canonical`. -/
@[simp] theorem ker_canonLin (S : Submodule F (Fin n → F)) : ker (canonLin S) = S :=
  Submodule.ker_projection _

@[simp] theorem range_canonLin (S : Submodule F (Fin n → F)) :
    range (canonLin S) = canonCompl S :=
  Submodule.range_projection _

/-- **A point differs from its canonical representative by an element of `S`.** For a line ---
`S = span {w}` --- this is the statement that the base point the seeded test reports lies on the
line through the sampled point, which is what lets a line answer be evaluated at the point. -/
theorem sub_canonLin_mem (S : Submodule F (Fin n → F)) (x : Fin n → F) :
    x - canonLin S x ∈ S :=
  Submodule.sub_projection_mem _ x

/-! ## The dot product and orthogonal complements

The paper's other perp: the orthogonal complement for the standard dot product. Over a finite
field it need not be a direct-sum complement, but `lem:perp_perp` holds over every field.
-/

/-- The standard dot product on `Fin n → F`, as a bilinear form. -/
def dotForm (F : Type*) [Field F] (n : ℕ) : LinearMap.BilinForm F (Fin n → F) :=
  LinearMap.mk₂ F (fun x y => ∑ i, x i * y i)
    (fun x y z => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc])
    (fun x y z => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])

@[simp] theorem dotForm_apply (x y : Fin n → F) : dotForm F n x y = ∑ i, x i * y i := rfl

theorem dotForm_comm (x y : Fin n → F) : dotForm F n x y = dotForm F n y x := by
  simp only [dotForm_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dotForm_isRefl : (dotForm F n).IsRefl := fun x y h => by
  rw [dotForm_comm]; exact h

theorem dotForm_nondegenerate : (dotForm F n).Nondegenerate := by
  have key : ∀ x : Fin n → F, ∀ i : Fin n,
      dotForm F n x (Pi.single i 1) = x i := by
    intro x i
    rw [dotForm_apply, Finset.sum_eq_single i
      (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ i) h)]
    simp
  refine ⟨fun x hx => funext fun i => ?_, fun y hy => funext fun i => ?_⟩
  · rw [← key x i]; exact hx _
  · rw [← key y i, dotForm_comm]; exact hy _

/-- The **orthogonal complement** of `S` for the dot product. Over a finite field this need
not be a complement of `S` --- `span{(1,1)}` over `𝔽₂` is orthogonal to itself --- which is
exactly why the canonical complement above exists. -/
def perp (S : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  (dotForm F n).orthogonal S

theorem mem_perp {S : Submodule F (Fin n → F)} {x : Fin n → F} :
    x ∈ perp S ↔ ∀ y ∈ S, ∑ i, y i * x i = 0 := by
  simp [perp, LinearMap.BilinForm.mem_orthogonal_iff]

/-- **`lem:perp_perp`**, first part: `dim S + dim Sᗮ = n`. -/
theorem finrank_perp (S : Submodule F (Fin n → F)) :
    finrank F (perp S) = n - finrank F S := by
  rw [perp, LinearMap.BilinForm.finrank_orthogonal dotForm_nondegenerate]
  simp [Module.finrank_fintype_fun_eq_card]

/-- **`lem:perp_perp`**, second part: the dot-product perp is an involution on subspaces, over
every field. -/
theorem perp_perp (S : Submodule F (Fin n → F)) : perp (perp S) = S :=
  LinearMap.BilinForm.orthogonal_orthogonal dotForm_nondegenerate dotForm_isRefl S

/-! ## `L^⊥` -/

/-- `L^⊥` of `def:Lperp`: the canonical linear map whose kernel is `(ker L)ᗮ`. -/
noncomputable def lperp (L : (Fin n → F) →ₗ[F] (Fin n → F)) : (Fin n → F) →ₗ[F] (Fin n → F) :=
  canonLin (perp (ker L))

/-- **`lem:L_perp_perp`**: `ker (L^⊥) = (ker L)ᗮ`. -/
@[simp] theorem ker_lperp (L : (Fin n → F) →ₗ[F] (Fin n → F)) :
    ker (lperp L) = perp (ker L) :=
  ker_canonLin _

end MIPRE.CL

end

/- MIPRE.Foundations.CL.Graph -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # The two-level graph sampler

The graph may have loops. Its law is uniform on ordered adjacent pairs, so each
loop is counted once. This file supplies the semantic CL presentations; compiling
their finite graph table into an ambient sampler program is a separate obligation.
-/

noncomputable section

namespace MIPRE.CL.Graph

open Finset Classical

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Four binary blocks: player, vertex/neighbor indicator, vertex. -/
abbrev Coord (T : Type*) := Bool × (Bool × T)

/-- A vertex's one-hot indicator together with its neighbor indicator. -/
def encode (E : T → T → Prop) [DecidableRel E] (u : T) : Bool × T → ZMod 2 :=
  fun p => if p.1 then (if E u p.2 then 1 else 0) else (if p.2 = u then 1 else 0)

/-- The one-hot half makes the encoding injective, even for an isolated vertex. -/
theorem encode_injective (E : T → T → Prop) [DecidableRel E] :
    Function.Injective (encode E) := by
  intro u v h
  have hh := congrFun h (false, u)
  by_contra huv
  simpa [encode, huv] using hh

/-- Decode the finite graph table; malformed blocks have no decoded vertex. -/
def decode (E : T → T → Prop) [DecidableRel E] (x : Bool × T → ZMod 2) : Option T :=
  if h : ∃ u, x = encode E u then some h.choose else none

/-- Successful decoding means equality with the whole vertex-and-neighbor encoding. -/
theorem decode_eq_some_iff (E : T → T → Prop) [DecidableRel E]
    (x : Bool × T → ZMod 2) (u : T) : decode E x = some u ↔ x = encode E u := by
  unfold decode
  split_ifs with h
  · constructor
    · intro he
      have hc := Option.some.inj he
      exact h.choose_spec.trans (congrArg (encode E) hc)
    · intro hx
      congr 1
      exact encode_injective E (h.choose_spec.symm.trans hx)
  · constructor
    · intro he
      cases he
    · intro hx
      exact False.elim (h ⟨u, hx⟩)

/-- The first factor consists of the two blocks belonging to one player. -/
def own (w : Bool) : Finset (Coord T) := univ.filter fun p => p.1 = w

@[simp] theorem mem_own (w : Bool) (p : Coord T) : p ∈ own w ↔ p.1 = w := by
  simp [own]

/-- The second stage keeps just the relevant opposite neighbor bit when decoding succeeds. -/
def mask (E : T → T → Prop) [DecidableRel E] (w : Bool) (x : Coord T → ZMod 2) :
    Finset (Coord T) :=
  match decode E (fun p => x (w, p)) with
  | some u => {(!w, (true, u))}
  | none => ∅

/-- The second-stage mask is contained in the complement of the first factor. -/
theorem mask_subset (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (x : Coord T → ZMod 2) : mask E w x ⊆ (own w)ᶜ := by
  unfold mask
  split
  · intro p hp
    simp only [mem_singleton] at hp
    subst p
    simp
  · exact empty_subset _

/-- The graph sampler's second-stage linear map, on the entire remaining factor. -/
def second (E : T → T → Prop) [DecidableRel E] (w : Bool) (x : Coord T → ZMod 2) :
    RegLinear (ZMod 2) (own (T := T) w)ᶜ where
  toLinearMap := proj (mask E w x)
  proj_comp_proj' z := by
    rw [proj_proj_of_subset (mask_subset E w x), proj_proj_of_subset' (mask_subset E w x)]

/-- The actual two-level CL presentation: own blocks, then one opposite neighbor bit. -/
def presentation (E : T → T → Prop) [DecidableRel E] (w : Bool) :
    CLFun (ZMod 2) (Coord T) 2 :=
  .cons (own w) (RegLinear.id (own w)) fun x =>
    .cons (own w)ᶜ (second E w x) fun _ => .zero

/-- Its two factors partition all four blocks on every prefix, valid or otherwise. -/
theorem presentation_exactlyOn (E : T → T → Prop) [DecidableRel E] (w : Bool) :
    (presentation E w).ExactlyOn univ := by
  simp [presentation, CLFun.ExactlyOn, Finset.compl_eq_univ_sdiff]

/-- Projecting onto one's own first-stage block does not affect decoding. -/
theorem mask_proj_own (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) : mask E w (proj (own w) z) = mask E w z := by
  unfold mask
  have he : (fun p => proj (own w) z (w, p)) = fun p => z (w, p) := by
    funext p
    simp
  rw [he]

/-- The semantic output is the own block plus the selected opposite neighbor bit. -/
theorem presentation_eval (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) :
    (presentation E w).eval z = proj (own w) z + proj (mask E w z) z := by
  simp only [presentation, CLFun.eval_cons, CLFun.eval_zero, add_zero, RegLinear.id_apply]
  change _ + proj (mask E w (proj (own w) z)) (proj (own w)ᶜ z) = _
  rw [mask_proj_own, proj_proj_of_subset (mask_subset E w z)]

/-- A player sees its entire own block unchanged. -/
theorem presentation_eval_own (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) (p : Bool × T) :
    (presentation E w).eval z (w, p) = z (w, p) := by
  have hn : (w, p) ∉ mask E w z := by
    intro hh
    have := mask_subset E w z hh
    simpa using this
  rw [presentation_eval]
  simp [proj_apply, hn]

/-- On an encoded first-stage block, the selected opposite neighbor bit is visible unchanged. -/
theorem presentation_eval_bit (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) {u : T} (hu : (fun p => z (w, p)) = encode E u) :
    (presentation E w).eval z (!w, (true, u)) = z (!w, (true, u)) := by
  have hd := (decode_eq_some_iff E _ u).mpr hu
  rw [presentation_eval]
  simp [proj_apply, mask, hd]

/-- The local valid-view predicate, stated on the seed before applying the graph sampler. -/
def localValid (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) : Prop :=
  ∃ u, (fun p => z (w, p)) = encode E u ∧ z (!w, (true, u)) = 1

/-- Validity can be decided from the local sampled question, with no access to the seed. -/
theorem localValid_output_iff (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) :
    localValid E w ((presentation E w).eval z) ↔ localValid E w z := by
  have hown : (fun p => (presentation E w).eval z (w, p)) = fun p => z (w, p) := by
    funext p
    exact presentation_eval_own E w z p
  unfold localValid
  rw [hown]
  constructor <;> rintro ⟨u, hu, hbit⟩ <;> refine ⟨u, hu, ?_⟩
  · rwa [presentation_eval_bit E w z hu] at hbit
  · rwa [presentation_eval_bit E w z hu]

/-- The opposite part of the sampled question contains exactly the selected bit. -/
theorem opposite_output (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) :
    proj (own w)ᶜ ((presentation E w).eval z) = proj (mask E w z) z := by
  rw [presentation_eval, map_add, proj_proj_of_disjoint disjoint_compl_left, zero_add,
    proj_proj_of_subset' (mask_subset E w z)]

/-- An invalid local view has zero opposite-neighbor block, as required for PCC detyping. -/
theorem opposite_output_zero_of_invalid (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) (h : ¬localValid E w z) :
    proj (own w)ᶜ ((presentation E w).eval z) = 0 := by
  rw [opposite_output]
  cases hd : decode E (fun p => z (w, p)) with
  | none => simp [mask, hd, proj_empty]
  | some u =>
    have hu := (decode_eq_some_iff E _ u).mp hd
    have hb : z (!w, (true, u)) = 0 := by
      have hbit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      exact (hbit _).resolve_right fun hb => h ⟨u, hu, hb⟩
    funext p
    by_cases hp : p = (!w, (true, u))
    · subst p
      simp [mask, hd, proj_apply, hb]
    · simp [mask, hd, proj_apply, hp]

/-- A seed encoding a pair of types. Each ordered pair has precisely this one seed. -/
def pairSeed (E : T → T → Prop) [DecidableRel E] (uv : T × T) : Coord T → ZMod 2 :=
  fun p => encode E (if p.1 then uv.2 else uv.1) p.2

/-- Encoding an ordered pair is injective. -/
theorem pairSeed_injective (E : T → T → Prop) [DecidableRel E] :
    Function.Injective (pairSeed E) := by
  intro uv uv' h
  apply Prod.ext
  · apply encode_injective E
    funext p
    exact congrFun h (false, p)
  · apply encode_injective E
    funext p
    exact congrFun h (true, p)

/-- Both local valid views are exactly the encodings of adjacent ordered pairs. -/
theorem localValid_both_iff (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (z : Coord T → ZMod 2) :
    localValid E false z ∧ localValid E true z ↔
      ∃ uv : T × T, E uv.1 uv.2 ∧ z = pairSeed E uv := by
  constructor
  · rintro ⟨⟨u, hu, hbit⟩, ⟨v, hv, _⟩⟩
    have hbits := congrFun hv (true, u)
    have hEvu : E v u := by
      by_contra hh
      simp [encode, hh] at hbits
      simp only [Bool.not_false] at hbit
      rw [hbit] at hbits
      exact one_ne_zero hbits
    refine ⟨(u, v), hE v u hEvu, ?_⟩
    funext p
    rcases p with ⟨w, p⟩
    cases w
    · exact congrFun hu p
    · exact congrFun hv p
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    constructor
    · exact ⟨u, rfl, by simp [pairSeed, encode, hE u v huv]⟩
    · exact ⟨v, rfl, by simp [pairSeed, encode, huv]⟩

/-- Ordered edges; a loop contributes once. -/
def edges (E : T → T → Prop) [DecidableRel E] : Finset (T × T) :=
  univ.filter fun p => E p.1 p.2

/-- The valid seeds, expressed as an image so their exact number is transparent. -/
def validSeeds (E : T → T → Prop) [DecidableRel E] : Finset (Coord T → ZMod 2) :=
  (edges E).image (pairSeed E)

/-- The rejection event has exactly one seed per ordered edge. -/
theorem card_validSeeds (E : T → T → Prop) [DecidableRel E] :
    (validSeeds E).card = (edges E).card :=
  Finset.card_image_of_injective _ (pairSeed_injective E)

/-- The rejection event is the event that both players have valid local views. -/
theorem mem_validSeeds_iff (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (z : Coord T → ZMod 2) :
    z ∈ validSeeds E ↔ localValid E false z ∧ localValid E true z := by
  rw [localValid_both_iff E hE]
  simp only [validSeeds, Finset.mem_image, edges, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor <;> rintro ⟨uv, hu, hz⟩ <;> exact ⟨uv, hu, hz.symm⟩

/-- On every rejected seed, at least one player recognizes an invalid local question. -/
theorem invalid_seed_locally_detected (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (z : Coord T → ZMod 2) :
    z ∉ validSeeds E ↔
      ¬localValid E false ((presentation E false).eval z) ∨
      ¬localValid E true ((presentation E true).eval z) := by
  rw [mem_validSeeds_iff E hE, localValid_output_iff, localValid_output_iff, not_and_or]

/-- The four binary blocks have `16 ^ |T|` seeds. -/
theorem card_seeds : Fintype.card (Coord T → ZMod 2) = 16 ^ Fintype.card T := by
  simp only [Fintype.card_fun, ZMod.card, Coord, Fintype.card_prod, Fintype.card_bool]
  rw [← mul_assoc, pow_mul]
  norm_num

/-- Uniform averaging on valid seeds is uniform averaging on ordered edges, without multiplicity. -/
theorem sum_validSeeds {M : Type*} [AddCommMonoid M]
    (E : T → T → Prop) [DecidableRel E] (f : (Coord T → ZMod 2) → M) :
    ∑ z ∈ validSeeds E, f z = ∑ uv ∈ edges E, f (pairSeed E uv) := by
  exact Finset.sum_image (fun _ _ _ _ h => pairSeed_injective E h)

/-- The probability of the valid-edge event under the uniform binary seed. -/
def validProbability (E : T → T → Prop) [DecidableRel E] : ℝ :=
  (validSeeds E).card / Fintype.card (Coord T → ZMod 2)

/-- Exact rejection probability, with loops counted once among the ordered edges. -/
theorem validProbability_eq (E : T → T → Prop) [DecidableRel E] :
    validProbability E = (edges E).card / (16 : ℝ) ^ Fintype.card T := by
  simp only [validProbability, card_validSeeds, card_seeds, Nat.cast_pow, Nat.cast_ofNat]

/-- A graph with an edge has acceptance probability at least `16 ^ (-|T|)`. -/
theorem inv_pow_le_validProbability (E : T → T → Prop) [DecidableRel E]
    (hne : (edges E).Nonempty) :
    ((16 : ℝ) ^ Fintype.card T)⁻¹ ≤ validProbability E := by
  rw [validProbability_eq, ← one_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by norm_num) _)
  exact_mod_cast hne.card_pos

/-- Conditioning uniform seeds on acceptance gives the uniform ordered-edge law. -/
theorem conditional_average (E : T → T → Prop) [DecidableRel E]
    (f : (Coord T → ZMod 2) → ℝ) :
    (∑ z ∈ validSeeds E, f z) / (validSeeds E).card =
      (∑ uv ∈ edges E, f (pairSeed E uv)) / (edges E).card := by
  rw [sum_validSeeds, card_validSeeds]

end MIPRE.CL.Graph

end

end

/- MIPRE.Foundations.CL.Embedding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Embedding conditionally linear presentations in a larger register

Extending a presentation by zero along an injection preserves its evaluation,
marginal, factor and linear-map queries. This puts the graph and content parts
of detyping on disjoint registers without changing their query interfaces.
-/

noncomputable section

namespace MIPRE.CL

open Classical

set_option linter.unusedSectionVars false

variable {F ι κ : Type*} [Semiring F] [DecidableEq ι] [DecidableEq κ]

/-- Read the coordinates in the image of an embedding. -/
def pull (e : ι ↪ κ) (x : κ → F) : ι → F := fun i => x (e i)

/-- Extend by zero outside the image of an embedding. -/
def push (e : ι ↪ κ) (x : ι → F) : κ → F :=
  fun j => if h : ∃ i, e i = j then x h.choose else 0

@[simp] theorem push_apply (e : ι ↪ κ) (x : ι → F) (i : ι) : push e x (e i) = x i := by
  have h : ∃ a, e a = e i := ⟨i, rfl⟩
  rw [push, dif_pos h]
  congr 1
  exact e.injective h.choose_spec

@[simp] theorem pull_push (e : ι ↪ κ) (x : ι → F) : pull e (push e x) = x := by
  funext i
  exact push_apply e x i

@[simp] theorem push_zero (e : ι ↪ κ) : push e (0 : ι → F) = 0 := by
  funext j
  simp [push]

@[simp] theorem push_add (e : ι ↪ κ) (x y : ι → F) :
    push e (x + y) = push e x + push e y := by
  funext j
  simp only [push, Pi.add_apply]
  split_ifs <;> simp

@[simp] theorem pull_add (e : ι ↪ κ) (x y : κ → F) :
    pull e (x + y) = pull e x + pull e y := rfl

@[simp] theorem pull_zero (e : ι ↪ κ) : pull e (0 : κ → F) = 0 := rfl

@[simp] theorem push_inl_left (x : ι → F) (i : ι) :
    push (Function.Embedding.inl (β := κ)) x (Sum.inl i) = x i := push_apply _ _ _

@[simp] theorem push_inr_right (x : κ → F) (j : κ) :
    push (Function.Embedding.inr (α := ι)) x (Sum.inr j) = x j := push_apply _ _ _

@[simp] theorem push_inl_right (x : ι → F) (j : κ) :
    push Function.Embedding.inl x (Sum.inr j) = 0 := by simp [push]

@[simp] theorem push_inr_left (x : κ → F) (i : ι) :
    push Function.Embedding.inr x (Sum.inl i) = 0 := by simp [push]

/-- Restriction of the projection onto an embedded register. -/
theorem pull_proj (e : ι ↪ κ) (S : Finset ι) (x : κ → F) :
    pull e (proj (S.map e) x) = proj S (pull e x) := by
  funext i
  simp [pull]

/-- Restriction of the projection onto the remaining registers. -/
theorem pull_proj_compl [Fintype ι] [Fintype κ] (e : ι ↪ κ) (S : Finset ι)
    (x : κ → F) : pull e (proj (S.map e)ᶜ x) = proj Sᶜ (pull e x) := by
  funext i
  simp [pull]

/-- Projection commutes with extension by zero. -/
theorem proj_push (e : ι ↪ κ) (S : Finset ι) (x : ι → F) :
    proj (S.map e) (push e x) = push e (proj S x) := by
  funext j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := h
    simp
  · have hm : j ∉ S.map e := by
      simpa only [Finset.mem_map, not_exists, not_and] using
        fun i (_ : i ∈ S) => fun hi => h ⟨i, hi⟩
    simp [push, h, hm]

namespace RegLinear

/-- The same register-linear operation on an embedded register. -/
def embed (e : ι ↪ κ) {S : Finset ι} (L : RegLinear F S) : RegLinear F (S.map e) where
  toLinearMap :=
    { toFun := fun x => push e (L (pull e x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        change push e (L (c • pull e x)) = c • push e (L (pull e x))
        rw [map_smul]
        funext j
        simp only [push, Pi.smul_apply]
        split_ifs <;> simp }
  proj_comp_proj' x := by
    change proj (S.map e) (push e (L (pull e (proj (S.map e) x)))) = _
    rw [pull_proj, L.apply_proj, proj_push, L.proj_apply]
    rfl

@[simp] theorem embed_apply (e : ι ↪ κ) {S : Finset ι} (L : RegLinear F S) (x : κ → F) :
    L.embed e x = push e (L (pull e x)) := rfl

end RegLinear

namespace CLFun

variable {ℓ : ℕ}

/-- Extend every factor and map of a presentation along a coordinate injection. -/
def embed (e : ι ↪ κ) : {ℓ : ℕ} → CLFun F ι ℓ → CLFun F κ ℓ
  | _, zero => zero
  | _, cons S L next => cons (S.map e) (L.embed e) fun x => (next (pull e x)).embed e

/-- Embedded factors still partition precisely the embedded original register. -/
theorem ExactlyOn.embed (e : ι ↪ κ) {P : CLFun F ι ℓ} {S : Finset ι}
    (hP : P.ExactlyOn S) : (P.embed e).ExactlyOn (S.map e) := by
  induction P generalizing S with
  | zero =>
    change S = ∅ at hP
    simp [CLFun.embed, hP]
  | cons U L next ih =>
    refine ⟨Finset.map_subset_map.mpr hP.1, fun x => ?_⟩
    rw [← Finset.map_sdiff]
    exact ih _ (hP.2 _)

variable [Fintype ι] [Fintype κ]

/-- The embedded CL function acts only on its original coordinates. -/
theorem eval_embed (e : ι ↪ κ) (P : CLFun F ι ℓ) (x : κ → F) :
    (P.embed e).eval x = push e (P.eval (pull e x)) := by
  induction P generalizing x with
  | zero => simp [embed]
  | cons S L next ih =>
    simp only [embed, eval_cons, RegLinear.embed_apply, pull_push, ih,
      pull_proj_compl, push_add]

/-- Marginal queries are transported by the same coordinate embedding. -/
theorem eval_truncate_embed (e : ι ↪ κ) (P : CLFun F ι ℓ) (j : ℕ) (x : κ → F) :
    ((P.embed e).truncate j).eval x = push e ((P.truncate j).eval (pull e x)) := by
  induction j generalizing ℓ P x with
  | zero => simp
  | succ j ih =>
    cases P with
    | zero => simp [embed, eval_truncate_zero]
    | cons S L next =>
      simp only [embed, truncate_succ_cons, eval_cons, RegLinear.embed_apply,
        pull_push, ih, pull_proj_compl, push_add]

/-- Factor queries from an arbitrary prefix commute with embedding. -/
theorem factorOfPrefix_embed (e : ι ↪ κ) (P : CLFun F ι ℓ) (j : ℕ) (x : κ → F) :
    (P.embed e).factorOfPrefix j x = (P.factorOfPrefix j (pull e x)).map e := by
  induction P generalizing j x with
  | zero => simp [embed]
  | cons S L next ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [embed, factorOfPrefix_cons_succ, pull_proj, ih, pull_proj_compl]

/-- Linear-map queries from an arbitrary prefix commute with embedding. -/
theorem mapOfPrefix_embed (e : ι ↪ κ) (P : CLFun F ι ℓ) (j : ℕ) (x y : κ → F) :
    (P.embed e).mapOfPrefix j x y = push e (P.mapOfPrefix j (pull e x) (pull e y)) := by
  induction P generalizing j x with
  | zero => simp [embed]
  | cons S L next ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [embed, mapOfPrefix_cons_succ, pull_proj, ih, pull_proj_compl]

end CLFun
end MIPRE.CL

end
end

/- MIPRE.Foundations.CL.Downsize -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Downsizing conditionally linear functions, and reindexing

Paper `linear.tex`, `def:cl-downsize`, `lem:cl-downsize` and `lem:downsize-cl-dist`; blueprint
`lem:cl-downsize`. The CL functions of the pipeline are native to `𝔽_{2^t}` (the low-degree
tests, the introspection sampler), while samplers of normal form verifiers are over `𝔽₂`
(`def:sampler`). *Downsizing* bridges the two: a basis `b` of a field `F` over a subfield `K`
gives the `K`-linear bijection `↓ : F^ι ≃ K^{ι × κ}` reading off coordinates entry by entry
(`downsizeEquiv`), and `L ↦ ↓ ∘ L ∘ ↓⁻¹` carries `ℓ`-level CL functions on `F^ι` to `ℓ`-level CL
functions on `K^{ι × κ}` — on presentations, `CLFun.downsize`, whose decomposition data are
the downsized data of the original: register subspaces `S` become `S × κ`, stage maps are
conjugated by `↓`, and the marginals, factor spaces and stage maps of `lem:cl-kth` correspond
(`eval_truncate_downsize`, `factorOfPrefix_downsize`, `mapOfPrefix_downsize`). Exactness is
preserved, and the CL distribution is pushed forward along `↓` (`clDist_downsize`).

The paper states this for admissible field sizes `q = 2^t`, `t` odd, with the self-dual
normal basis of blueprint `lem:self-dual-basis`. Nothing here depends on the choice of basis:
the self-duality matters for the *arithmetic* of `𝔽_{2^t}` to be computable from `𝔽₂`-data
by the programs that use it, which is a matter for the efficient-computability toolkit. The
paper's downsized *sampler* (`def:downsize_sampler`), a machine wrapping a sampler over
`𝔽_{2^t}`, has no counterpart: samplers are over `𝔽₂` by definition, and a construction native
to `𝔽_{2^t}` is to present the downsized CL functions directly.

The second half of the file is the transport of presentations along a bijection of
coordinates `e : ι ≃ ι'` (`reindexEquiv`, `CLFun.reindex`), with the same list of lemmas; it is
the identification `K^{ι × κ} = K^{|ι| · |κ|}` the paper leaves implicit, and it is what puts a
downsized presentation on the coordinates `Fin (s · t)` of a sampler.
-/

namespace MIPRE.CL

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F]
variable {ι ι' : Type*} {κ : Type*} [Fintype κ]

/-! ## The downsize map, and the transport along a bijection of coordinates -/

/-- The downsize map of a basis `b` of `F` over `K`, on vectors: `F^ι ≃ K^{ι × κ}`, sending
`v` to the coordinates of its entries, `↓v (i, j) = (b.repr (v i)) j`. -/
noncomputable def downsizeEquiv (b : Module.Basis κ K F) : (ι → F) ≃ₗ[K] (ι × κ → K) where
  toFun x p := b.repr (x p.1) p.2
  invFun y i := b.repr.symm (Finsupp.equivFunOnFinite.symm fun j => y (i, j))
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp
  left_inv x := by
    funext i
    simp only
    rw [Finsupp.equivFunOnFinite_symm_coe, LinearEquiv.symm_apply_apply]
  right_inv y := by
    funext p
    simp only
    rw [LinearEquiv.apply_symm_apply]
    rfl

@[simp] theorem downsizeEquiv_apply (b : Module.Basis κ K F) (x : ι → F) (p : ι × κ) :
    downsizeEquiv b x p = b.repr (x p.1) p.2 := rfl

/-- Transport of vectors along a bijection of coordinates, `x ↦ x ∘ e.symm`: the identification
`K^{ι} = K^{ι'}` (for instance `K^{ι × κ} = K^{|ι| · |κ|}`, the paper's `𝔽_2^{nt}`). -/
def reindexEquiv (e : ι ≃ ι') : (ι → F) ≃ₗ[F] (ι' → F) where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

@[simp] theorem reindexEquiv_apply (e : ι ≃ ι') (x : ι → F) (i : ι') :
    reindexEquiv e x i = x (e.symm i) := rfl

@[simp] theorem reindexEquiv_symm_apply (e : ι ≃ ι') (y : ι' → F) (i : ι) :
    (reindexEquiv e).symm y i = y (e i) := rfl

variable [DecidableEq ι] [DecidableEq κ]

theorem downsizeEquiv_proj (b : Module.Basis κ K F) (S : Finset ι) (x : ι → F) :
    downsizeEquiv b (proj S x) = proj (S ×ˢ Finset.univ) (downsizeEquiv b x) := by
  ext ⟨i, j⟩
  simp only [downsizeEquiv_apply, proj_apply, Finset.mem_product, Finset.mem_univ, and_true]
  split_ifs <;> simp

theorem downsizeEquiv_symm_proj (b : Module.Basis κ K F) (S : Finset ι) (y : ι × κ → K) :
    (downsizeEquiv b).symm (proj (S ×ˢ Finset.univ) y) = proj S ((downsizeEquiv b).symm y) := by
  conv_lhs => rw [← (downsizeEquiv b).apply_symm_apply y]
  rw [← downsizeEquiv_proj, LinearEquiv.symm_apply_apply]

theorem sdiff_product_univ (S T : Finset ι) :
    (T ×ˢ (Finset.univ : Finset κ)) \ (S ×ˢ Finset.univ) = (T \ S) ×ˢ Finset.univ := by
  ext ⟨i, j⟩; simp

namespace RegLinear

variable {S : Finset ι}

/-- The downsized linear map `↓ ∘ L ∘ ↓⁻¹` of a map on `V_S`: a map on `V_{S × κ}` over `K`. -/
noncomputable def downsize (b : Module.Basis κ K F) (L : RegLinear F S) :
    RegLinear K (S ×ˢ (Finset.univ : Finset κ)) where
  toLinearMap := (downsizeEquiv (ι := ι) b).toLinearMap ∘ₗ
    (L.toLinearMap.restrictScalars K) ∘ₗ (downsizeEquiv (ι := ι) b).symm.toLinearMap
  proj_comp_proj' y := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply,
      toLinearMap_apply, downsizeEquiv_symm_proj, apply_proj, ← downsizeEquiv_proj, proj_apply]

@[simp] theorem downsize_apply (b : Module.Basis κ K F) (L : RegLinear F S) (y : ι × κ → K) :
    L.downsize b y = downsizeEquiv b (L ((downsizeEquiv b).symm y)) := rfl

@[simp] theorem downsize_zero (b : Module.Basis κ K F) :
    (0 : RegLinear F S).downsize b = 0 := by
  ext y; simp

end RegLinear

namespace CLFun

variable {ℓ : ℕ}

/-- The downsized presentation `L^↓` (paper `def:cl-downsize`): register subspaces `S` become
`S × κ`, the linear maps are conjugated by the downsize map, and the continuations are selected
through it. -/
noncomputable def downsize (b : Module.Basis κ K F) : {ℓ : ℕ} → CLFun F ι ℓ → CLFun K (ι × κ) ℓ
  | _, zero => zero
  | _, cons S L₁ next =>
    cons (S ×ˢ (Finset.univ : Finset κ)) (L₁.downsize b)
      fun v => (next ((downsizeEquiv b).symm v)).downsize b

@[simp] theorem downsize_zero (b : Module.Basis κ K F) :
    (zero : CLFun F ι 0).downsize b = zero := rfl

@[simp] theorem downsize_cons (b : Module.Basis κ K F) {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) :
    (cons S L₁ next).downsize b =
      cons (S ×ˢ (Finset.univ : Finset κ)) (L₁.downsize b)
        fun v => (next ((downsizeEquiv b).symm v)).downsize b := rfl

theorem SupportedOn.downsize (b : Module.Basis κ K F) {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) : (P.downsize b).SupportedOn (T ×ˢ Finset.univ) := by
  induction P generalizing T with
  | zero => trivial
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    refine ⟨Finset.product_subset_product hS (Finset.Subset.refl _), fun v => ?_⟩
    rw [sdiff_product_univ]
    exact ih _ (hnext _)

theorem ExactlyOn.downsize (b : Module.Basis κ K F) {P : CLFun F ι ℓ} {T : Finset ι}
    (hP : P.ExactlyOn T) : (P.downsize b).ExactlyOn (T ×ˢ Finset.univ) := by
  induction P generalizing T with
  | zero =>
    have hT : T = ∅ := hP
    show T ×ˢ Finset.univ = ∅
    rw [hT, Finset.empty_product]
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    refine ⟨Finset.product_subset_product hS (Finset.Subset.refl _), fun v => ?_⟩
    rw [sdiff_product_univ]
    exact ih _ (hnext _)

theorem lift_downsize (b : Module.Basis κ K F) (T : Finset ι) (P : CLFun F ι ℓ) :
    (P.lift T).downsize b = (P.downsize b).lift (T ×ˢ Finset.univ) := by
  induction P generalizing T with
  | zero => simp [lift]
  | cons S L₁ next ih =>
    simp only [lift, downsize_cons]
    congr 1
    funext v
    rw [ih, sdiff_product_univ]

theorem truncate_downsize (b : Module.Basis κ K F) (k : ℕ) (P : CLFun F ι ℓ) :
    (P.downsize b).truncate k = (P.truncate k).downsize b := by
  induction k generalizing ℓ P with
  | zero => simp
  | succ k ih =>
    cases P with
    | zero =>
      rw [downsize_zero, truncate_succ_zero, truncate_succ_zero, lift_downsize, ← ih,
        downsize_zero, Finset.empty_product]
    | cons S L₁ next =>
      rw [downsize_cons, truncate_succ_cons, truncate_succ_cons, downsize_cons]
      congr 1
      funext v
      exact ih _

end CLFun

/-! ## Reindexing coordinates -/

section Reindex

variable [DecidableEq ι']

theorem reindexEquiv_proj (e : ι ≃ ι') (S : Finset ι) (x : ι → F) :
    reindexEquiv e (proj S x) = proj (S.map e.toEmbedding) (reindexEquiv e x) := by
  ext i
  simp [Finset.mem_map_equiv]

theorem reindexEquiv_symm_proj (e : ι ≃ ι') (S : Finset ι) (y : ι' → F) :
    (reindexEquiv e).symm (proj (S.map e.toEmbedding) y) = proj S ((reindexEquiv e).symm y) := by
  conv_lhs => rw [← (reindexEquiv e).apply_symm_apply y]
  rw [← reindexEquiv_proj, LinearEquiv.symm_apply_apply]

theorem map_sdiff' (e : ι ≃ ι') (S T : Finset ι) :
    T.map e.toEmbedding \ S.map e.toEmbedding = (T \ S).map e.toEmbedding := by
  ext i; simp [Finset.mem_map_equiv]

/-- A map on `V_S`, transported along `e`. -/
def RegLinear.reindex (e : ι ≃ ι') {S : Finset ι} (L : RegLinear F S) :
    RegLinear F (S.map e.toEmbedding) where
  toLinearMap := (reindexEquiv e).toLinearMap ∘ₗ L.toLinearMap ∘ₗ (reindexEquiv e).symm.toLinearMap
  proj_comp_proj' y := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, RegLinear.toLinearMap_apply,
      reindexEquiv_symm_proj, RegLinear.apply_proj, ← reindexEquiv_proj, RegLinear.proj_apply]

@[simp] theorem RegLinear.reindex_apply (e : ι ≃ ι') {S : Finset ι} (L : RegLinear F S)
    (y : ι' → F) : L.reindex e y = reindexEquiv e (L ((reindexEquiv e).symm y)) := rfl

@[simp] theorem RegLinear.reindex_zero (e : ι ≃ ι') {S : Finset ι} :
    (0 : RegLinear F S).reindex e = 0 := by
  ext y; simp

namespace CLFun

variable {ℓ : ℕ}

/-- A presentation, transported along a bijection of coordinates. -/
def reindex (e : ι ≃ ι') : {ℓ : ℕ} → CLFun F ι ℓ → CLFun F ι' ℓ
  | _, zero => zero
  | _, cons S L₁ next =>
    cons (S.map e.toEmbedding) (L₁.reindex e) fun v => (next ((reindexEquiv e).symm v)).reindex e

@[simp] theorem reindex_zero (e : ι ≃ ι') : (zero : CLFun F ι 0).reindex e = zero := rfl

@[simp] theorem reindex_cons (e : ι ≃ ι') {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) :
    (cons S L₁ next).reindex e =
      cons (S.map e.toEmbedding) (L₁.reindex e)
        fun v => (next ((reindexEquiv e).symm v)).reindex e := rfl

theorem SupportedOn.reindex (e : ι ≃ ι') {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T) :
    (P.reindex e).SupportedOn (T.map e.toEmbedding) := by
  induction P generalizing T with
  | zero => trivial
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    refine ⟨Finset.map_subset_map.mpr hS, fun v => ?_⟩
    rw [map_sdiff']
    exact ih _ (hnext _)

theorem ExactlyOn.reindex (e : ι ≃ ι') {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) :
    (P.reindex e).ExactlyOn (T.map e.toEmbedding) := by
  induction P generalizing T with
  | zero =>
    have hT : T = ∅ := hP
    show T.map e.toEmbedding = ∅
    rw [hT, Finset.map_empty]
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    refine ⟨Finset.map_subset_map.mpr hS, fun v => ?_⟩
    rw [map_sdiff']
    exact ih _ (hnext _)

theorem lift_reindex (e : ι ≃ ι') (T : Finset ι) (P : CLFun F ι ℓ) :
    (P.lift T).reindex e = (P.reindex e).lift (T.map e.toEmbedding) := by
  induction P generalizing T with
  | zero => simp [lift]
  | cons S L₁ next ih =>
    simp only [lift, reindex_cons]
    congr 1
    funext v
    rw [ih, map_sdiff']

theorem truncate_reindex (e : ι ≃ ι') (k : ℕ) (P : CLFun F ι ℓ) :
    (P.reindex e).truncate k = (P.truncate k).reindex e := by
  induction k generalizing ℓ P with
  | zero => simp
  | succ k ih =>
    cases P with
    | zero =>
      rw [reindex_zero, truncate_succ_zero, truncate_succ_zero, lift_reindex, ← ih, reindex_zero,
        Finset.map_empty]
    | cons S L₁ next =>
      rw [reindex_cons, truncate_succ_cons, truncate_succ_cons, reindex_cons]
      congr 1
      funext v
      exact ih _

end CLFun

end Reindex

/-! ## Evaluation, and the data of `lem:cl-kth` -/

variable [Fintype ι]

namespace CLFun

variable {ℓ : ℕ}

theorem compl_product_univ (S : Finset ι) :
    (S ×ˢ (Finset.univ : Finset κ))ᶜ = Sᶜ ×ˢ Finset.univ := by
  ext ⟨i, j⟩; simp

/-- `L^↓ = ↓ ∘ L ∘ ↓⁻¹`. -/
theorem eval_downsize (b : Module.Basis κ K F) (P : CLFun F ι ℓ) (x : ι → F) :
    (P.downsize b).eval (downsizeEquiv b x) = downsizeEquiv b (P.eval x) := by
  induction P generalizing x with
  | zero => simp
  | cons S L₁ next ih =>
    rw [downsize_cons, eval_cons, eval_cons, RegLinear.downsize_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, compl_product_univ,
      ← downsizeEquiv_proj, ih, map_add]

theorem eval_downsize' (b : Module.Basis κ K F) (P : CLFun F ι ℓ) (y : ι × κ → K) :
    (P.downsize b).eval y = downsizeEquiv b (P.eval ((downsizeEquiv b).symm y)) := by
  conv_lhs => rw [← (downsizeEquiv b).apply_symm_apply y]
  rw [eval_downsize]

/-- Item 1 of `lem:cl-downsize`: the marginals of `L^↓` are the downsized marginals of `L`. -/
theorem eval_truncate_downsize (b : Module.Basis κ K F) (k : ℕ) (P : CLFun F ι ℓ) (x : ι → F) :
    ((P.downsize b).truncate k).eval (downsizeEquiv b x) =
      downsizeEquiv b ((P.truncate k).eval x) := by
  rw [truncate_downsize, eval_downsize]

/-- Item 2 of `lem:cl-downsize`, factor spaces: `V^↓_{k, ↓u} = V_{k,u} × κ`. -/
theorem factorOfPrefix_downsize (b : Module.Basis κ K F) (P : CLFun F ι ℓ) (k : ℕ)
    (u : ι → F) :
    (P.downsize b).factorOfPrefix k (downsizeEquiv b u) =
      P.factorOfPrefix k u ×ˢ Finset.univ := by
  induction P generalizing k u with
  | zero => simp
  | cons S L₁ next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [downsize_cons, factorOfPrefix_cons_succ, factorOfPrefix_cons_succ, compl_product_univ,
        ← downsizeEquiv_proj, ← downsizeEquiv_proj, LinearEquiv.symm_apply_apply, ih]

/-- Item 2 of `lem:cl-downsize`, linear maps: `L^↓_{k, ↓u} = ↓ ∘ L_{k,u} ∘ ↓⁻¹`. -/
theorem mapOfPrefix_downsize (b : Module.Basis κ K F) (P : CLFun F ι ℓ) (k : ℕ) (u : ι → F) :
    (P.downsize b).mapOfPrefix k (downsizeEquiv b u) =
      (downsizeEquiv (ι := ι) b).toLinearMap ∘ₗ (P.mapOfPrefix k u).restrictScalars K ∘ₗ
        (downsizeEquiv (ι := ι) b).symm.toLinearMap := by
  induction P generalizing k u with
  | zero => ext y; simp
  | cons S L₁ next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [downsize_cons, mapOfPrefix_cons_succ, mapOfPrefix_cons_succ, compl_product_univ,
        ← downsizeEquiv_proj, ← downsizeEquiv_proj, LinearEquiv.symm_apply_apply, ih]

end CLFun

/-- `lem:cl-downsize` for functions: `↓ ∘ f ∘ ↓⁻¹` is an `ℓ`-level CL function on `V_{T × κ}`
over `K` whenever `f` is one on `V_T` over `F`. -/
theorem IsCLFun.downsize (b : Module.Basis κ K F) {ℓ : ℕ} {T : Finset ι}
    {f : (ι → F) → (ι → F)} (hf : IsCLFun ℓ T f) :
    IsCLFun ℓ (T ×ˢ Finset.univ) (downsizeEquiv b ∘ f ∘ (downsizeEquiv b).symm) := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨P.downsize b, hP.downsize b, funext fun y => P.eval_downsize' b y⟩

section Reindex

variable [DecidableEq ι'] [Fintype ι']

namespace CLFun

variable {ℓ : ℕ}

theorem map_compl (e : ι ≃ ι') (S : Finset ι) : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
  ext i; simp [Finset.mem_map_equiv]

theorem eval_reindex (e : ι ≃ ι') (P : CLFun F ι ℓ) (x : ι → F) :
    (P.reindex e).eval (reindexEquiv e x) = reindexEquiv e (P.eval x) := by
  induction P generalizing x with
  | zero => simp
  | cons S L₁ next ih =>
    rw [reindex_cons, eval_cons, eval_cons, RegLinear.reindex_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, map_compl, ← reindexEquiv_proj, ih, map_add]

theorem eval_reindex' (e : ι ≃ ι') (P : CLFun F ι ℓ) (y : ι' → F) :
    (P.reindex e).eval y = reindexEquiv e (P.eval ((reindexEquiv e).symm y)) := by
  conv_lhs => rw [← (reindexEquiv e).apply_symm_apply y]
  rw [eval_reindex]

theorem factorOfPrefix_reindex (e : ι ≃ ι') (P : CLFun F ι ℓ) (k : ℕ) (u : ι → F) :
    (P.reindex e).factorOfPrefix k (reindexEquiv e u) =
      (P.factorOfPrefix k u).map e.toEmbedding := by
  induction P generalizing k u with
  | zero => simp
  | cons S L₁ next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [reindex_cons, factorOfPrefix_cons_succ, factorOfPrefix_cons_succ, map_compl,
        ← reindexEquiv_proj, ← reindexEquiv_proj, LinearEquiv.symm_apply_apply, ih]

theorem mapOfPrefix_reindex (e : ι ≃ ι') (P : CLFun F ι ℓ) (k : ℕ) (u : ι → F) :
    (P.reindex e).mapOfPrefix k (reindexEquiv e u) =
      (reindexEquiv e).toLinearMap ∘ₗ P.mapOfPrefix k u ∘ₗ (reindexEquiv e).symm.toLinearMap := by
  induction P generalizing k u with
  | zero => ext y; simp
  | cons S L₁ next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [reindex_cons, mapOfPrefix_cons_succ, mapOfPrefix_cons_succ, map_compl,
        ← reindexEquiv_proj, ← reindexEquiv_proj, LinearEquiv.symm_apply_apply, ih]

end CLFun

/-- Reindexing, for functions. -/
theorem IsCLFun.reindex (e : ι ≃ ι') {ℓ : ℕ} {T : Finset ι} {f : (ι → F) → (ι → F)}
    (hf : IsCLFun ℓ T f) :
    IsCLFun ℓ (T.map e.toEmbedding) (reindexEquiv e ∘ f ∘ (reindexEquiv e).symm) := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨P.reindex e, hP.reindex e, funext fun y => P.eval_reindex' e y⟩

end Reindex

section Distribution

variable [Fintype K] [DecidableEq K] [Fintype F] [DecidableEq F]

/-- `lem:downsize-cl-dist`: the CL distribution of the downsized functions is the image of the
CL distribution under `↓`. -/
theorem clDist_downsize (b : Module.Basis κ K F) (L R : (ι → F) → (ι → F)) (a c : ι → F) :
    clDist (downsizeEquiv b ∘ L ∘ (downsizeEquiv b).symm)
      (downsizeEquiv b ∘ R ∘ (downsizeEquiv b).symm) (downsizeEquiv b a) (downsizeEquiv b c) =
      clDist L R a c := by
  unfold clDist
  have hcard : Fintype.card (ι × κ → K) = Fintype.card (ι → F) :=
    Fintype.card_congr (downsizeEquiv b).toEquiv.symm
  rw [hcard]
  congr 2
  rw [← Finset.map_univ_equiv (downsizeEquiv b).toEquiv, Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp [Function.comp, (downsizeEquiv b).injective.eq_iff]

end Distribution

end MIPRE.CL

end


