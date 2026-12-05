-- Prove2me | Definitions.hex_ed.hex_44.Def_WeilConjectures_Tsen_Tsen
-- name    : WeilConjectures_Tsen_Tsen
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:44:09.083126+00:00
-- url     : https://prove2.me/theorems/ed440500-182b-59e1-abe4-0894288f21fe
-- title:
--   Generic polynomial substitutions for Tsen's theorem
-- statement:
--   Let $k$ be a field and $f\in k[t][T_1,\dots,T_n]$ a polynomial with coefficients in $k[t]$. The file sets up the counting argument of Tsen's theorem.
--
--   - `HC p d`: a polynomial $p\in A[V][t]$ (in $t$, with coefficients polynomials in variables $V$ over a commutative ring $A$) all of whose coefficients are homogeneous of degree $d$ in $V$; stable under sums, products, powers and constants.
--   - `genericX m j` $=\sum_{l\le m}X_{j,l}t^l$, a generic polynomial of degree $\le m$ in $t$ with indeterminate coefficients $X_{j,l}$.
--   - `genericEval m f`: $f$ evaluated at $(\texttt{genericX}\ m\ j)_j$; if $f$ is homogeneous of degree $d$ with coefficients of degree $\le r$ in $t$, it has degree $\le r+dm$ in $t$ and coefficients homogeneous of degree $d$.
--   - `specX m a`: the specialization of the generic polynomials at $a\in k^{n(m+1)}$, with `map_genericEval` identifying the specialization of `genericEval m f` with $f$ evaluated at `specX m a`.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Section 13, definition of quasi-algebraically closed fields and 13.5(b) (Tsen's theorem), p. 86, and Proposition 13.6 with its proof, p. 86–87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_c6.Def_WeilConjectures_Tsen_C1
import Definitions.hex_32.hex_dc.Def_WeilConjectures_Tsen_CommonZero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic polynomial substitutions for Tsen's theorem -/

noncomputable section

open MvPolynomial

namespace WeilConjectures.Tsen

section HC

variable {A : Type} [CommRing A] {V : Type}

/-- A polynomial in `t` whose coefficients are all homogeneous of degree `d` in the variables `V`. -/
def HC (p : Polynomial (MvPolynomial V A)) (d : ℕ) : Prop := ∀ s, (p.coeff s).IsHomogeneous d

lemma HC.sum {ι : Type} (s : Finset ι) (p : ι → Polynomial (MvPolynomial V A)) {d : ℕ}
    (hp : ∀ i ∈ s, HC (p i) d) : HC (∑ i ∈ s, p i) d := fun t ↦ by
  rw [Polynomial.finsetSum_coeff]
  exact IsHomogeneous.sum _ _ _ fun i hi ↦ hp i hi t

lemma HC.mul {p q : Polynomial (MvPolynomial V A)} {d d' : ℕ} (hp : HC p d) (hq : HC q d') :
    HC (p * q) (d + d') := fun s ↦ by
  rw [Polynomial.coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun x _ ↦ (hp x.1).mul (hq x.2)

lemma HC.one : HC (1 : Polynomial (MvPolynomial V A)) 0 := fun s ↦ by
  rw [Polynomial.coeff_one]
  split_ifs
  · exact isHomogeneous_one _ _
  · exact isHomogeneous_zero _ _ _

lemma HC.pow {p : Polynomial (MvPolynomial V A)} {d : ℕ} (hp : HC p d) (e : ℕ) :
    HC (p ^ e) (d * e) := by
  induction e with
  | zero => simpa using HC.one
  | succ e ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hp

lemma HC.prod {ι : Type} (s : Finset ι) (p : ι → Polynomial (MvPolynomial V A)) (d : ι → ℕ)
    (hp : ∀ i ∈ s, HC (p i) (d i)) : HC (∏ i ∈ s, p i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HC.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))

lemma HC.map_C (c : Polynomial A) : HC (c.map (C : A →+* MvPolynomial V A)) 0 := fun s ↦ by
  rw [Polynomial.coeff_map]
  exact isHomogeneous_C _ _

end HC

section Core

variable {k : Type} [Field k] {n d : ℕ}

/-- The generic polynomial `∑ l ≤ m, X (j, l) * t ^ l` of degree at most `m` in `t`. -/
def genericX (m : ℕ) (j : Fin n) : Polynomial (MvPolynomial (Fin n × Fin (m + 1)) k) :=
  ∑ l : Fin (m + 1), Polynomial.C (X (j, l)) * Polynomial.X ^ (l : ℕ)

lemma hc_genericX (m : ℕ) (j : Fin n) : HC (genericX (k := k) m j) 1 := fun s ↦ by
  simp only [genericX, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact IsHomogeneous.sum _ _ _ fun l _ ↦ by
    split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _

lemma natDegree_genericX (m : ℕ) (j : Fin n) : (genericX (k := k) m j).natDegree ≤ m := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  exact Nat.lt_succ_iff.1 l.2

/-- The evaluation of `f` at the generic polynomials `genericX m j`. -/
def genericEval (m : ℕ) (f : MvPolynomial (Fin n) (Polynomial k)) :
    Polynomial (MvPolynomial (Fin n × Fin (m + 1)) k) :=
  eval₂ (Polynomial.mapRingHom C) (genericX m) f

lemma hc_genericEval (m : ℕ) {f : MvPolynomial (Fin n) (Polynomial k)} (hf : f.IsHomogeneous d) :
    HC (genericEval m f) d := by
  rw [genericEval, eval₂_eq]
  refine HC.sum _ _ fun μ hμ ↦ ?_
  have h := (HC.map_C (V := Fin n × Fin (m + 1)) (f.coeff μ)).mul
    (HC.prod μ.support (fun j ↦ genericX (k := k) m j ^ μ j) (fun j ↦ 1 * μ j)
      fun j _ ↦ (hc_genericX m j).pow (μ j))
  have hdeg : 0 + ∑ j ∈ μ.support, 1 * μ j = d := by
    rw [zero_add]
    simp only [one_mul]
    have := hf (mem_support_iff.1 hμ)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [hdeg] at h
  exact h

lemma natDegree_genericEval (m r : ℕ) {f : MvPolynomial (Fin n) (Polynomial k)}
    (hf : f.IsHomogeneous d) (hr : ∀ μ, (f.coeff μ).natDegree ≤ r) :
    (genericEval m f).natDegree ≤ r + d * m := by
  rw [genericEval, eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans (add_le_add ((Polynomial.natDegree_map_le).trans (hr μ)) ?_)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hdeg : ∑ j ∈ μ.support, μ j = d := by
    have := hf (mem_support_iff.1 hμ)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  calc ∑ j ∈ μ.support, (genericX (k := k) m j ^ μ j).natDegree
      ≤ ∑ j ∈ μ.support, μ j * m := Finset.sum_le_sum fun j _ ↦
        (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_genericX m j))
    _ = d * m := by rw [← Finset.sum_mul, hdeg]

/-- The specialization `∑ l ≤ m, a (j, l) * t ^ l` of the generic polynomial at the values `a`. -/
def specX (m : ℕ) (a : Fin n × Fin (m + 1) → k) (j : Fin n) : Polynomial k :=
  ∑ l : Fin (m + 1), Polynomial.C (a (j, l)) * Polynomial.X ^ (l : ℕ)

lemma map_genericEval (m : ℕ) (f : MvPolynomial (Fin n) (Polynomial k))
    (a : Fin n × Fin (m + 1) → k) :
    (genericEval m f).map (MvPolynomial.eval a) = eval (specX m a) f := by
  rw [genericEval, ← Polynomial.coe_mapRingHom, eval₂_comp_left]
  have h1 : (Polynomial.mapRingHom (MvPolynomial.eval a)).comp (Polynomial.mapRingHom C) =
      RingHom.id (Polynomial k) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  have h2 : (Polynomial.mapRingHom (MvPolynomial.eval a)) ∘ genericX m = specX m a := by
    funext j
    simp [genericX, specX, Polynomial.map_sum]
  rw [h1, h2]
  rfl

end Core

end WeilConjectures.Tsen


