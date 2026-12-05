-- Prove2me | Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
-- name    : WeilConjectures_Etale_FiniteEtaleRankOne
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:34:08.088842+00:00
-- url     : https://prove2.me/theorems/07b1d548-cac3-42ec-b619-448e07276e0a
-- title:
--   Finite étale algebras with a single point over a prime
-- statement:
--   - Let $S$ be an integral $A$-algebra, $P$ a prime of $A$ and $I$ an ideal of $S$ such that no prime of $S$ containing $I$ lies over $P$. Then some $a\in A\setminus P$ maps into $I$.
--   - Let $T$ be a finite étale $B$-algebra, $r$ a prime of $B$ and $R$ a prime of $T$ over $r$. Assume $R$ is the only prime of $T$ over $r$ and $\kappa(r)\to\kappa(R)$ is bijective. Then there is $b\in B\setminus r$ with $b\cdot(1\otimes s-s\otimes1)=0$ in $T\otimes_BT$ for all $s\in T$.
--
--   The second statement says that $B\to T$ becomes an epimorphism of rings after inverting $b$; it is the step towards surjectivity of $B\to T$ near $r$, which is not stated in this bundle.
-- source:
--   No published statement was used; the argument uses the idempotent of the diagonal of an unramified algebra, Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.4 (tag 02FL), p. 406. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite étale algebras with a single point over a prime -/

open TensorProduct

namespace WeilConjectures.Etale

universe u

lemma exists_algebraMap_mem_of_forall_not_liesOver {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] [Algebra.IsIntegral A S] (P : Ideal A) [P.IsPrime] (I : Ideal S)
    (h : ∀ Q : Ideal S, Q.IsPrime → I ≤ Q → Q.comap (algebraMap A S) ≠ P) :
    ∃ a ∉ P, algebraMap A S a ∈ I := by
  by_contra hc
  push Not at hc
  have hle : I.comap (algebraMap A S) ≤ P := fun a ha ↦ by
    by_contra hna
    exact hc a hna ha
  obtain ⟨Q, hIQ, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P I hle
  exact h Q hQ hIQ hQP

variable {B T : Type u} [CommRing B] [CommRing T] [Algebra B T] [Module.Finite B T]
  [Algebra.Etale B T] (r : Ideal B) [r.IsPrime] (R : Ideal T) [R.IsPrime] [R.LiesOver r]

set_option backward.isDefEq.respectTransparency false in

lemma exists_smul_tmul_sub_eq_zero
    (hR : ∀ R' : Ideal T, R'.IsPrime → R'.LiesOver r → R' = R)
    (hκ : Function.Bijective (Ideal.ResidueField.mapₐ r R (Algebra.ofId B T) (R.over_def r))) :
    ∃ b₁ ∉ r, ∀ s : T, b₁ • ((1 : T) ⊗ₜ[B] s - s ⊗ₜ[B] (1 : T)) = 0 := by
  obtain ⟨t₀, ht₀, hμ⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := B)
    (S := T)).1 inferInstance
  obtain ⟨b₁, hb₁, hmem⟩ := exists_algebraMap_mem_of_forall_not_liesOver r
    (Ideal.span {t₀}) (fun Q hQ hle hQr ↦ by
      have ht₀Q : t₀ ∈ Q := hle (Ideal.subset_span rfl)

      have hleft : Q.comap (algebraMap T (T ⊗[B] T)) = R := by
        refine hR _ (Ideal.comap_isPrime _ _) ⟨?_⟩
        rw [Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, hQr]
      have hright : Q.comap (Algebra.TensorProduct.includeRight (R := B) (A := T)
          (B := T)).toRingHom = R := by
        refine hR _ (Ideal.comap_isPrime _ _) ⟨?_⟩
        rw [Ideal.under, Ideal.comap_comap]
        have : (Algebra.TensorProduct.includeRight (R := B) (A := T) (B := T)).toRingHom.comp
            (algebraMap B T) = algebraMap B (T ⊗[B] T) := by
          ext b; simp [Algebra.algebraMap_eq_smul_one]
        rw [this, hQr]
      let μ := (Algebra.TensorProduct.lmul' (S := T) B : T ⊗[B] T →ₐ[B] T)
      let M : Ideal (T ⊗[B] T) := R.comap μ.toRingHom
      have hMleft : M.comap (algebraMap T (T ⊗[B] T)) = R := by
        ext t; simp [M, μ, Algebra.TensorProduct.algebraMap_apply]
      have hMright : M.comap (Algebra.TensorProduct.includeRight (R := B) (A := T)
          (B := T)).toRingHom = R := by
        ext t; simp [M, μ]
      have : Q.IsPrime := hQ
      have hMp : M.IsPrime := Ideal.comap_isPrime _ _
      have hQl : Q.LiesOver R := ⟨hleft.symm⟩
      have hMl : M.LiesOver R := ⟨hMleft.symm⟩
      have hQM : Q = M := Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hκ Q M
        (by rw [hright, hMright])
      have : μ t₀ ∈ R := by
        have h' : t₀ ∈ M := hQM ▸ ht₀Q
        exact h'
      rw [show μ t₀ = 1 from hμ] at this
      exact ‹R.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one))
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨b₁, hb₁, fun s ↦ ?_⟩
  rw [Algebra.smul_def, ← hx, mul_assoc, mul_comm t₀, ht₀ s, mul_zero]

end WeilConjectures.Etale


