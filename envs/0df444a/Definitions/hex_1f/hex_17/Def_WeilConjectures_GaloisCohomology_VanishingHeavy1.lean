-- Prove2me | Definitions.hex_1f.hex_17.Def_WeilConjectures_GaloisCohomology_VanishingHeavy1
-- name    : WeilConjectures_GaloisCohomology_VanishingHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:50.973831+00:00
-- url     : https://prove2.me/theorems/1f178f31-644e-564e-a055-6170f82f6855
-- title:
--   Induction steps for the vanishing of Galois cohomology of units
-- statement:
--   Let $C$ be a norm class and assume `VanishingAt C m` for all $m<d$. For a finite Galois extension $E/F$ of degree $\le d$ with $C(F)$, $H^{n+1}(\operatorname{Gal}(E/F),E^\times)=0$ in two cases:
--
--   - `step_center`: $\operatorname{Gal}(E/F)$ has a nontrivial cyclic normal subgroup $Z$;
--   - `pgroup_case`: $\operatorname{Gal}(E/F)$ is a $p$-group.
--
--   **Formalization Note.** Companion file of `WeilConjectures_GaloisCohomology_Vanishing`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Proposition 13.6, proof of (b), p. 87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_92.hex_38.Thm_WeilConjectures_GaloisCohomology_isZero_H2_units_of_norm
import Theorems.hex_03.hex_8a.Thm_WeilConjectures_GaloisCohomology_isZero_inflation_iff
import Theorems.hex_c0.hex_b8.Thm_WeilConjectures_GaloisCohomology_isZero_quotient_iff
import Definitions.hex_7b.hex_a4.Def_WeilConjectures_GaloisCohomology_Vanishing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Induction steps for the vanishing of Galois cohomology of units -/

noncomputable section

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable {C : ∀ (K : Type) [Field K], Prop}

lemma step_center (hC : NormClass C) {d : ℕ} (ih : ∀ m < d, VanishingAt C m)
    (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (hd : Module.finrank F E ≤ d) (hF : C F) (Z : Subgroup Gal(E/F)) [Z.Normal] [IsCyclic Z]
    (hZ : Z ≠ ⊥) (n : ℕ) :
    IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F E) (n + 1)) := by
  let M := IntermediateField.fixedField Z
  have hfix : M.fixingSubgroup = Z := IntermediateField.fixingSubgroup_fixedField Z
  have hM : C M := hC.ext F M hF
  have : IsCyclic Gal(E/M) := (MulEquiv.isCyclic ((IntermediateField.fixingSubgroupEquiv M).symm.trans
    (MulEquiv.subgroupCongr hfix))).2 inferInstance
  have hZi : ∀ i, IsZero (groupCohomology (Rep.res Z.subtype (Rep.ofAlgebraAutOnUnits F E)) (i + 1)) :=
    fun i ↦ by
      rw [← isZero_res_congr _ hfix, isZero_fixingSubgroup_iff]
      exact isZero_of_isCyclic _ isZero_H1_units (isZero_H2_units_of_norm (hC.norm M E hM)) i
  rw [← isZero_inflation_iff Z n _ hZi, isZero_quotient_iff Z]
  exact ih _ ((finrank_fixedField_lt Z hZ).trans_le hd) F M rfl hF n

lemma pgroup_case (hC : NormClass C) {d : ℕ} (ih : ∀ m < d, VanishingAt C m)
    (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (hd : Module.finrank F E ≤ d) (hF : C F) (p : ℕ) [Fact p.Prime] (hG : IsPGroup p Gal(E/F))
    (n : ℕ) : IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F E) (n + 1)) := by
  rcases subsingleton_or_nontrivial Gal(E/F) with hs | hnt
  · exact isZero_groupCohomology_succ_of_subsingleton _ n
  have := hG.center_nontrivial
  obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center Gal(E/F))
  have hz1' : z ≠ 1 := fun h ↦ hz1 (Subtype.ext h)
  let Z := Subgroup.zpowers z
  have : Z.Normal := ⟨fun x hx g ↦ by
    have hxc : x ∈ Subgroup.center Gal(E/F) :=
      (Subgroup.zpowers_le.2 hz) hx
    rw [Subgroup.mem_center_iff] at hxc
    rw [hxc g, mul_assoc, mul_inv_cancel, mul_one]
    exact hx⟩
  have hZ : Z ≠ ⊥ := by
    intro h
    exact hz1' ((Subgroup.zpowers_eq_bot).1 h)
  exact step_center hC ih F E hd hF Z hZ n

end WeilConjectures.GaloisCohomology


