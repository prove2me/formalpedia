-- Prove2me | Definitions.hex_0c.hex_1f.Def_WeilConjectures_Tsen_TsenHeavy1
-- name    : WeilConjectures_Tsen_TsenHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:48:54.367761+00:00
-- url     : https://prove2.me/theorems/0c1f1b11-ca40-5048-8113-98eac7939b09
-- title:
--   Tsen's theorem: the rational function field over an algebraically closed field is C1
-- statement:
--   Let $k$ be algebraically closed.
--
--   - `exists_zero_polynomial`: a homogeneous $f\in k[t][T_1,\dots,T_n]$ of degree $d$ with $0<d<n$ has a nonzero zero in $k[t]^n$, found among the specializations `specX m a` of the generic polynomials.
--   - `isC1_of_isFractionRing`: every fraction field $K$ of $k[t]$ is $C_1$ (clear denominators).
--   - `isC1_ratFunc`: $k(t)$ is $C_1$.
--
--   **Formalization Note.** Companion file of `WeilConjectures_Tsen_Tsen`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Section 13, definition of quasi-algebraically closed fields and 13.5(b) (Tsen's theorem), p. 86, and Proposition 13.6 with its proof, p. 86–87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ee.hex_de.Thm_WeilConjectures_Tsen_exists_ne_zero_common_zero
import Definitions.hex_ed.hex_44.Def_WeilConjectures_Tsen_Tsen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tsen's theorem: the rational function field over an algebraically closed field is C1 -/

noncomputable section

open MvPolynomial

namespace WeilConjectures.Tsen

section Core

variable {k : Type} [Field k] {n d : ℕ}

theorem exists_zero_polynomial [IsAlgClosed k] (f : MvPolynomial (Fin n) (Polynomial k))
    (hf : f.IsHomogeneous d) (hd : 0 < d) (hdn : d < n) :
    ∃ x : Fin n → Polynomial k, x ≠ 0 ∧ eval x f = 0 := by
  classical
  let r := f.support.sup fun μ ↦ (f.coeff μ).natDegree
  have hr : ∀ μ, (f.coeff μ).natDegree ≤ r := fun μ ↦ by
    by_cases hμ : μ ∈ f.support
    · exact Finset.le_sup (f := fun μ ↦ (f.coeff μ).natDegree) hμ
    · rw [notMem_support_iff.1 hμ]
      simp
  let m := r + 1
  let R := r + d * m + 1
  have hRN : R < Fintype.card (Fin n × Fin (m + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have : (d + 1) * (m + 1) ≤ n * (m + 1) := Nat.mul_le_mul_right _ hdn
    simp only [R, m] at this ⊢
    nlinarith
  let P := genericEval m f
  let e := Fintype.equivFin (Fin n × Fin (m + 1))
  obtain ⟨z, hz, hzQ⟩ := exists_ne_zero_common_zero (k := k)
    (fun s : Fin R ↦ rename e (P.coeff s))
    (fun s ↦ ⟨d, hd, (hc_genericEval m hf s).rename_isHomogeneous⟩) hRN
  let a := z ∘ e
  have ha : a ≠ 0 := fun h ↦ hz (funext fun i ↦ by simpa [a] using congr_fun h (e.symm i))
  refine ⟨specX m a, fun hx ↦ ?_, ?_⟩
  · obtain ⟨⟨j, l⟩, hjl⟩ := Function.ne_iff.1 ha
    apply hjl
    have := congr_arg (fun x ↦ (x j).coeff l) hx
    simp only [specX, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Pi.zero_apply,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by rw [if_neg (fun h ↦ hl' (Fin.ext h.symm))])
      (by simp), if_pos rfl] at this
    exact this
  · rw [← map_genericEval]
    ext s
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hs : s < R
    · have := hzQ ⟨s, hs⟩
      rwa [eval_rename] at this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_genericEval m r hf hr).trans_lt
        (by omega)), map_zero]

end Core

theorem isC1_of_isFractionRing (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (Polynomial k) K]
    [IsFractionRing (Polynomial k) K] : IsC1 K := by
  intro n d f hf hd hdn
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Polynomial k))
    (f.support.image fun μ ↦ f.coeff μ)
  have hint : ∀ μ, ∃ c : (Polynomial k), algebraMap (Polynomial k) K c = (b : (Polynomial k)) • f.coeff μ := fun μ ↦ by
    by_cases hμ : μ ∈ f.support
    · exact hb _ (Finset.mem_image_of_mem _ hμ)
    · exact ⟨0, by rw [notMem_support_iff.1 hμ, smul_zero, map_zero]⟩
  choose c hc using hint
  let f' : MvPolynomial (Fin n) (Polynomial k) := ∑ μ ∈ f.support, monomial μ (c μ)
  have hcoeff : ∀ μ, f'.coeff μ = if μ ∈ f.support then c μ else 0 := fun μ ↦ by
    simp only [f', coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hmap : MvPolynomial.map (algebraMap (Polynomial k) K) f' = (b : (Polynomial k)) • f := by
    ext μ
    rw [coeff_map, hcoeff, coeff_smul]
    split_ifs with hμ
    · exact hc μ
    · rw [map_zero, notMem_support_iff.1 hμ, smul_zero]
  have hf' : f'.IsHomogeneous d := fun μ hμ ↦ by
    rw [hcoeff] at hμ
    split_ifs at hμ with h
    · exact hf (mem_support_iff.1 h)
    · exact absurd rfl hμ
  obtain ⟨x, hx, hfx⟩ := exists_zero_polynomial f' hf' hd hdn
  have hinj := IsFractionRing.injective (Polynomial k) K
  refine ⟨fun j ↦ algebraMap (Polynomial k) K (x j), fun h ↦ hx (funext fun j ↦ hinj (by
    simpa using congr_fun h j)), ?_⟩
  have h1 : eval (fun j ↦ algebraMap (Polynomial k) K (x j)) (MvPolynomial.map (algebraMap (Polynomial k) K) f') =
      algebraMap (Polynomial k) K (eval x f') := by
    rw [eval_map]
    exact (eval₂_comp_left (algebraMap (Polynomial k) K) (RingHom.id _) x f').symm
  rw [hmap, hfx, map_zero, Algebra.smul_def, MvPolynomial.algebraMap_apply, map_mul, eval_C] at h1
  exact (mul_eq_zero.1 h1).resolve_left
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)

theorem isC1_ratFunc (k : Type) [Field k] [IsAlgClosed k] : IsC1 (RatFunc k) :=
  isC1_of_isFractionRing k (RatFunc k)

end WeilConjectures.Tsen


