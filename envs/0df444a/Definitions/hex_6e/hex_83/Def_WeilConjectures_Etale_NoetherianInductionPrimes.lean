-- Prove2me | Definitions.hex_6e.hex_83.Def_WeilConjectures_Etale_NoetherianInductionPrimes
-- name    : WeilConjectures_Etale_NoetherianInductionPrimes
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:51:13.253581+00:00
-- url     : https://prove2.me/theorems/6e83350c-bc62-487b-8981-1cdaf8f6d7da
-- title:
--   A step of noetherian induction on prime ideals
-- statement:
--   Let $A$ be a noetherian ring, $I$ an ideal, $\mathfrak p$ a minimal prime over $I$ and $f\notin\mathfrak p$. Then there is an ideal $J$ strictly containing $I$ such that every prime $y\supseteq I$ that does not satisfy both $\mathfrak p\subseteq y$ and $f\notin y$ contains $J$.
--
--   In other words, the part of $V(I)$ outside the locally closed set $V(\mathfrak p)\cap D(f)$ is contained in a strictly smaller closed set $V(J)$. This bundle contains only this lemma.
-- source:
--   Elementary commutative algebra; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A step of noetherian induction on prime ideals -/

namespace WeilConjectures.Etale.Embed

variable {A : Type*} [CommRing A] [IsNoetherianRing A] {ι : Type*}

open Ideal in

private theorem exists_gt_of_minimalPrimes {I 𝔭 : Ideal A} (h𝔭 : 𝔭 ∈ I.minimalPrimes) {f : A}
    (hf : f ∉ 𝔭) : ∃ J : Ideal A, I < J ∧ ∀ y : Ideal A, y.IsPrime → I ≤ y →
      (¬ (𝔭 ≤ y ∧ f ∉ y)) → J ≤ y := by
  classical
  have hfin := I.finite_minimalPrimes_of_isNoetherianRing A
  let T : Finset (Ideal A) := (hfin.toFinset).erase 𝔭
  let J : Ideal A := I ⊔ span {f} * T.prod id
  have h𝔭prime : 𝔭.IsPrime := h𝔭.1.1
  have hI𝔭 : I ≤ 𝔭 := h𝔭.1.2
  have hT : ∀ 𝔮 ∈ T, 𝔮 ∈ I.minimalPrimes ∧ 𝔮 ≠ 𝔭 := by
    intro 𝔮 h𝔮
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at h𝔮
    exact ⟨h𝔮.2, h𝔮.1⟩
  refine ⟨J, lt_of_le_of_ne le_sup_left ?_, ?_⟩
  · intro hIJ
    have hJ𝔭 : J ≤ 𝔭 := hIJ ▸ hI𝔭
    have h2 : span {f} * T.prod id ≤ 𝔭 := le_sup_right.trans hJ𝔭
    rcases h𝔭prime.mul_le.1 h2 with h3 | h3
    · exact hf (h3 (subset_span rfl))
    · obtain ⟨𝔮, h𝔮, h𝔮𝔭⟩ := (h𝔭prime.prod_le).1 h3
      obtain ⟨h𝔮min, hne⟩ := hT 𝔮 h𝔮
      exact hne (le_antisymm h𝔮𝔭 (h𝔭.2 h𝔮min.1 h𝔮𝔭))
  · intro y hy hIy hnot
    refine sup_le hIy ?_
    by_cases hfy : f ∈ y
    · exact Ideal.mul_le_left.trans ((span_singleton_le_iff_mem y).2 hfy)
    · obtain ⟨𝔮, h𝔮, h𝔮y⟩ := Ideal.exists_minimalPrimes_le hIy
      have h𝔮𝔭 : 𝔮 ≠ 𝔭 := by
        rintro rfl
        exact hnot ⟨h𝔮y, hfy⟩
      have h𝔮T : 𝔮 ∈ T := by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset]
        exact ⟨h𝔮𝔭, h𝔮⟩
      refine Ideal.mul_le_right.trans ((Ideal.prod_le_inf.trans ?_).trans h𝔮y)
      exact Finset.inf_le h𝔮T

end WeilConjectures.Etale.Embed


