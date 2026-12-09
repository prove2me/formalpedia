-- Prove2me | Definitions.hex_cd.hex_d8.Def_RPLib_FX_EtArithC1_015
-- name    : RPLib_FX_EtArithC1_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:12:05.297964+00:00
-- url     : https://prove2.me/theorems/cdd82f02-f0f1-59f2-9993-e6c53a619395
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 015
-- statement:
--   File 015 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdH0`: S4-EtCompact, E6b (O9c-1): degree 0 of the boundary sequence
--   * `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_b5.hex_e5.Def_RPLib_FX_EtArithB1_005
import Definitions.hex_4b.hex_d6.Def_RPLib_FX_EtArithP_005

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 015

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdH0`: S4-EtCompact, E6b (O9c-1): degree 0 of the boundary sequence
* `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_BdH0 =====
section

/-!
# S4-EtCompact, E6b (O9c-1): degree 0 of the boundary sequence

* `cmp_injective_zero`: `H^0(X, j_! G) → H^0(X, j_* G)` is injective;
* `precompAddEquiv`: precomposition with an isomorphism as an additive equivalence of hom groups;
* **`h0Push`**: `H^0(X, j_* G) ≃ H^0(U, G)` (adjunction `j^* ⊣ j_*` and `j^* Λ_X ≅ Λ_U`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- Precomposition with an isomorphism, as an additive equivalence of hom groups. -/
def precompAddEquiv {C : Type*} [Category C] [Preadditive C] {A A' B : C} (e : A ≅ A') :
    (A' ⟶ B) ≃+ (A ⟶ B) where
  toFun f := e.hom ≫ f
  invFun f := e.inv ≫ f
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := Preadditive.comp_add _ _ _ _ _ _

/-- **`H^0(X, j_* G) ≃ H^0(U, G)`** (adjunction `j^* ⊣ j_*` and `j^* Λ_X ≅ Λ_U`). -/
def h0Push (G : EtSh Λ U) : H Λ ((push j Λ).obj G) 0 ≃+ H Λ G 0 :=
  Abelian.Ext.addEquiv₀.trans <| ((resAdj j Λ).homAddEquiv _ _).symm.trans <|
    (precompAddEquiv (resUnitIsoOf (Λ := Λ) j).symm).trans Abelian.Ext.addEquiv₀.symm

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_RelVa =====
section

/-!
# S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit

* `h0Eval_mk₀`, `h0Eval_Hmap_mk₀`, `vS_isUnit`, `h0Push_mk₀`, `bdδ_toQ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
theorem h0Push_mk₀ (ψ : (res j Λ).obj (unitSh Λ (P1 k)) ⟶ G) :
    h0Push j G (Ext.mk₀ (((resAdj j Λ).homEquiv _ _) ψ)) = Ext.mk₀ ((resUnitIsoOf (Λ := Λ) j).inv ≫ ψ) := by
  rw [h0Push, ← Ext.addEquiv₀_symm_apply, ← Ext.addEquiv₀_symm_apply]
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    Adjunction.homAddEquiv_symm_apply,
    Equiv.symm_apply_apply]
  rfl

end RamanujanPetersson.EtCompact.RelDat

end

end


