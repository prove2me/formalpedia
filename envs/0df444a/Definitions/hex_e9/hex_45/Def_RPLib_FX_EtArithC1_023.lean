-- Prove2me | Definitions.hex_e9.hex_45.Def_RPLib_FX_EtArithC1_023
-- name    : RPLib_FX_EtArithC1_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:52:19.064863+00:00
-- url     : https://prove2.me/theorems/e945b31f-e198-5d52-a280-8141d5214f9e
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 023
-- statement:
--   File 023 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_RelA0a`: S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`
--   * `S4.Def_RP_EtCompact_RelA0b`: S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_cd.hex_d8.Def_RPLib_FX_EtArithC1_015
import Definitions.hex_ef.hex_5e.Def_RPLib_FX_EtArithC1_016
import Definitions.hex_7a.hex_7f.Def_RPLib_FX_EtArithC1_004
import Definitions.hex_e1.hex_0b.Def_RPLib_FX_EtArithC1_005
import Definitions.hex_5f.hex_4b.Def_RPLib_FX_EtArithC1_009

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 023

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_RelA0a`: S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`
* `S4.Def_RP_EtCompact_RelA0b`: S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_H0 =====
section

/-!
# S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk

* `galRep_unitSh`: `Gal(κ(x)^sep/κ(x))` acts trivially on the stalks of `Λ_X`;
* `h0Eval G x : H⁰(X, G) →+ G_x̄`, evaluation of a global section at `1 ∈ (Λ_X)_x̄ ≅ Λ`; it lands in the
  Galois invariants (`h0Eval_mem`);
* **`h0Equiv`**: for `A` a noetherian integrally closed domain and `G` lisse on `Spec A`,
  `H⁰(Spec A, G) ≃+ (G_η̄)^{Gal(η)}`; `fibRep_invariants`: the same submodule is the `π₁`-invariants of the
  fibre representation, so `H⁰(Spec A, G) ≃+ (G_η̄)^{π₁}` (`h0EquivPi1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr

universe u

section General

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (Λ : Type) [CommRing Λ]

theorem h0Equiv_apply (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) (α : H Λ G 0) :
    (h0Equiv A Λ G hG α : stalk Λ G (genPt A)) = h0Eval Λ G (genPt A) α := rfl

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]

/-- **`H⁰(Spec A, G) ≃+ (G_η̄)^{π₁}`** for lisse `G`. -/
def h0EquivPi1 (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    H Λ G 0 ≃+ (EssSurj.fibRep A K G hG).invariants :=
  (h0Equiv A Λ G hG).trans (LinearEquiv.ofEq _ _ (fibRep_invariants A Λ K G hG).symm).toAddEquiv

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_RelA0a =====
section

/-!
# S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`

* `sq3`, `alpha0`, `alpha0_surjective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

variable [IsNoetherianRing A]

/-- **`α₀ y := v⁻¹ • (h0Push y)_η̄ ∈ M^{π₁}`.** -/
def alpha0 (y : H Λ ((push j Λ).obj G) 0) : CurveCoh.H0 (EssSurj.fibRep A K G hG) ⊤ :=
  ⟨Ring.inverse (vS Λ j) • (h0EquivPi1 A Λ K G hG (h0Push j G y) : stalk Λ G (genPt A)),
    (CurveCoh.mem_H0 _ _ _).2 fun g => by
      rw [map_smul, (h0EquivPi1 A Λ K G hG (h0Push j G y)).2 g.1]⟩

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelA0b =====
section

/-!
# S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)

* `alpha0_mk₀`, **`sq1`**: `α₁ ∘ toQ = h0ToBdry ∘ α₀`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

variable [IsNoetherianRing A]

omit [IsAlgClosed k] in
theorem alpha0_mk₀ (ψ : (res j Λ).obj (unitSh Λ (P1 k)) ⟶ G) :
    (alpha0 j K hG (Ext.mk₀ (((resAdj j Λ).homEquiv _ _) ψ)) : stalk Λ G (genPt A)) =
      (((geomPtAt (genPt A)).stalkF Λ).map ψ).hom
        ((resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A)))) := by
  show Ring.inverse (vS Λ j) • h0Eval Λ G (genPt A) (h0Push j G (Ext.mk₀ (((resAdj j Λ).homEquiv _ _) ψ))) = _
  rw [h0Push_mk₀, h0Eval_mk₀, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, vS_spec, map_smul,
    smul_smul, Ring.inverse_mul_cancel _ (vS_isUnit j), one_smul]

end RamanujanPetersson.EtCompact.RelDat

end

end


