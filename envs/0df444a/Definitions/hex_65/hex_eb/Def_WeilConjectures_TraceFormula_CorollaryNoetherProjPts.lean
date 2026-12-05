-- Prove2me | Definitions.hex_65.hex_eb.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjPts
-- name    : WeilConjectures_TraceFormula_CorollaryNoetherProjPts
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:39:54.205466+00:00
-- url     : https://prove2.me/theorems/65eb52f6-77d4-5938-ad63-29bbe95b04a3
-- title:
--   Avoiding a point by a generic linear form
-- statement:
--   For a point $z\in\mathbb P^N_K$ and the family of linear forms `evW N t` indexed by $t\in K$, the set of $t$ such that $z$ lies outside $D(\mathrm{evW}\,N\,t)$ is finite (`finite_bad`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7e.hex_21.Def_WeilConjectures_TraceFormula_ChainDimensionBoundComplement
import Definitions.hex_8a.hex_9f.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjLin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Avoiding a point by a generic linear form -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.TraceFormula.NoetherProj

open WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] {N : ℕ}

theorem finite_bad (z : PS K N) : {t : K | z ∉ DL (evW N t)}.Finite := by
  classical
  have hz : z ∈ ⨆ i, DX K N i := by rw [iSup_DX]; trivial
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
  have hd := Describes.of_le (V := DX K N k) (𝟙 (PS K N)) k le_rfl
  let c := fun j ↦ Scheme.Hom.appLE (𝟙 (PS K N)) (DX K N k) (DX K N k) le_rfl (rX K N k j)
  let φ : Γ(PS K N, DX K N k) →+* IsLocalRing.ResidueField ((PS K N).presheaf.stalk z) :=
    (IsLocalRing.residue _).comp ((PS K N).presheaf.germ (DX K N k) z hk).hom
  let F := 𝟙 (PS K N) ≫ ProjSpace.π K N
  let ψ : K →+* Γ(PS K N, DX K N k) :=
    (Scheme.Hom.appLE F ⊤ (DX K N k) le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  have key : ∀ t, z ∉ DL (evW N t) → ((vecPoly c).map φ).IsRoot ((φ.comp ψ) t) := by
    intro t ht
    have e := hd.preimage_DL (evW N t)
    rw [pullR_evW_sum, sum_pow_mul_eq_eval] at e
    rw [Polynomial.IsRoot, Polynomial.eval_map, RingHom.comp_apply, Polynomial.eval₂_hom]
    by_contra hne
    apply ht
    have hmem : z ∈ (PS K N).basicOpen ((vecPoly c).eval (pullR F (DX K N k) t)) := by
      rw [Scheme.mem_basicOpen _ _ z hk]
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hne
    rw [← e] at hmem
    exact hmem.1
  have hP : (vecPoly c).map φ ≠ 0 := by
    rw [map_vecPoly]
    refine vecPoly_ne_zero (j := k) ?_
    change φ (c k) ≠ 0
    have hc : c k = 1 := by
      change Scheme.Hom.appLE (𝟙 (PS K N)) (DX K N k) (DX K N k) le_rfl (rX K N k k) = 1
      rw [rX_self, map_one]
    rw [hc, map_one]
    exact one_ne_zero
  have hinj : Function.Injective (φ.comp ψ) := (φ.comp ψ).injective
  refine ((((vecPoly c).map φ).roots.toFinset.finite_toSet).preimage hinj.injOn).subset ?_
  intro t ht
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots hP).2 (key t ht)

end WeilConjectures.TraceFormula.NoetherProj


