-- Prove2me | Definitions.hex_7b.hex_a4.Def_WeilConjectures_GaloisCohomology_Vanishing
-- name    : WeilConjectures_GaloisCohomology_Vanishing
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:59.814664+00:00
-- url     : https://prove2.me/theorems/7ba4f928-587c-5e71-aad7-f101df9ad367
-- title:
--   Norm classes of fields and vanishing of Galois cohomology of units
-- statement:
--   A **norm class** (`NormClass C`) is a property $C$ of fields which passes to finite extensions and such that for every cyclic Galois extension $L/K$ with $C(K)$, every element of $K^\times$ is a norm from $L$. `VanishingAt C m` states that $H^{n+1}(\operatorname{Gal}(E/F),E^\times)=0$ for all $n$ and all finite Galois $E/F$ of degree $m$ with $C(F)$.
--
--   - `isZero_res_congr`: equal subgroups give the same restricted cohomology.
--   - `finrank_fixedField_lt`: a nontrivial subgroup of $\operatorname{Gal}(E/F)$ has fixed field of degree $<[E:F]$ over $F$.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Proposition 13.6 and its proof, p. 86–87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9c.hex_75.Def_WeilConjectures_GaloisCohomology_Galois

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Norm classes of fields and vanishing of Galois cohomology of units -/

noncomputable section

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

/-- A property of fields stable under finite extensions and such that norms of cyclic Galois extensions are surjective onto nonzero elements. -/
structure NormClass (C : ∀ (K : Type) [Field K], Prop) : Prop where
  ext : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L], C K → C L
  norm : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)], C K → ∀ a : K, a ≠ 0 → ∃ b : L, Algebra.norm K b = a

/-- The vanishing of `H^(n+1)(Gal(E/F), Eˣ)` for all `n` and all finite Galois extensions of degree `m` of fields satisfying `C`. -/
def VanishingAt (C : ∀ (K : Type) [Field K], Prop) (m : ℕ) : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E],
    Module.finrank F E = m → C F → ∀ n, IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F E) (n + 1))

lemma isZero_res_congr {k G : Type} [CommRing k] [Group G] (A : Rep k G) {K₁ K₂ : Subgroup G}
    (h : K₁ = K₂) (n : ℕ) :
    IsZero (groupCohomology (Rep.res K₁.subtype A) n) ↔
      IsZero (groupCohomology (Rep.res K₂.subtype A) n) := by
  subst h; rfl

variable {C : ∀ (K : Type) [Field K], Prop}

lemma finrank_fixedField_lt {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] (Z : Subgroup Gal(E/F)) (hZ : Z ≠ ⊥) :
    Module.finrank F (IntermediateField.fixedField Z) < Module.finrank F E := by
  have hmul := Module.finrank_mul_finrank F (IntermediateField.fixedField Z) E
  have hcard : Module.finrank (IntermediateField.fixedField Z) E = Nat.card Z := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr ((IntermediateField.fixingSubgroupEquiv _).symm.trans
      (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField Z))).toEquiv)
  have h1 : 1 < Nat.card Z := by
    rw [Subgroup.one_lt_card_iff_ne_bot]
    exact hZ
  have hpos : 0 < Module.finrank F (IntermediateField.fixedField Z) := Module.finrank_pos
  rw [← hmul, hcard]
  exact lt_mul_of_one_lt_right hpos h1

end WeilConjectures.GaloisCohomology


