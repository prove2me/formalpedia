-- Prove2me | Definitions.hex_a2.hex_38.Def_RPLib_FX_EtArithC1_012
-- name    : RPLib_FX_EtArithC1_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:17:39.265734+00:00
-- url     : https://prove2.me/theorems/a238a4ac-4d92-5fd7-9f10-b8e05601d614
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 012
-- statement:
--   File 012 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_RelA0b`: S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)
--   * `S4.Def_RP_EtPD2_A_H0c`: S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`
--   * `S4.Def_RP_EtArith_C1_H0c`: S4-EtArith-C1, degree 0 (H0c): `H⁰_c(U, G) = 0` for lisse `G` on `U = A¹` and `U = A¹ ∖ Z(g)`
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_85.hex_0e.Def_RPLib_FX_EtArithC1_014
import Definitions.hex_e9.hex_45.Def_RPLib_FX_EtArithC1_023
import Definitions.hex_21.hex_86.Def_RPLib_FX_EtArithC1_017
import Definitions.hex_d0.hex_c6.Def_RPLib_FX_EtArithC1_019
import Definitions.hex_d4.hex_9b.Def_RPLib_FX_EtArithC1_022

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 012

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_RelA0b`: S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)
* `S4.Def_RP_EtPD2_A_H0c`: S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`
* `S4.Def_RP_EtArith_C1_H0c`: S4-EtArith-C1, degree 0 (H0c): `H⁰_c(U, G) = 0` for lisse `G` on `U = A¹` and `U = A¹ ∖ Z(g)`
-/

set_option autoImplicit false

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

/-- **(Sq1)** `α₁ ∘ toQ = h0ToBdry ∘ α₀`. -/
theorem sq1 (y : H Λ ((push j Λ).obj G) 0) :
    alpha1 j K hG (toQ j G 0 y) =
      CurveCoh.h0ToBdry (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) (alpha0 j K hG y) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : (res j Λ).obj (unitSh Λ (P1 k)) ⟶ G, Ext.mk₀ (((resAdj j Λ).homEquiv _ _) ψ) = y :=
    ⟨((resAdj j Λ).homEquiv _ _).symm (Ext.addEquiv₀ y), by rw [Equiv.apply_symm_apply, Ext.mk₀_addEquiv₀_apply]⟩
  refine Subtype.ext (funext fun b => ?_)
  rw [alpha1_apply, h0Eval_Hmap_mk₀, bdStk_g_apply, sp_glob]
  exact (alpha0_mk₀ j K hG ψ).symm

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtPD2_A_H0c =====
section

/-!
# S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`

For `j : Spec A ⟶ P¹_k` an open immersion with nonempty boundary and `G` lisse on `Spec A`:
`H^0_c(U, G) ↪ H^0(P¹, j_* G)` (`cmp_injective_zero`), its image is `ker toQ` (`cmp_exact`), and
`α₁ ∘ toQ = h0ToBdry ∘ α₀` (`sq1`) with `α₀` injective and `h0ToBdry` injective (nonempty boundary).

* `alpha0_injective`, `P1.hc_zero_eq_zero_lisse`, `P1.subsingleton_hc_zero_lisse`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtCompact.CurveHn

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

section
variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (hG : IsLisse Λ G)

omit [IsAlgClosed k] in
/-- `α₀ : H^0(P¹, j_* G) → (M)^{π₁}` is injective. -/
theorem alpha0_injective : Function.Injective (alpha0 j K hG) := by
  intro y y' h
  have h1 := congrArg (fun m : CurveCoh.H0 (EssSurj.fibRep A K G hG) ⊤ =>
    vS Λ j • (m : stalk Λ G (genPt A))) h
  simp only [alpha0, smul_smul] at h1
  rw [Ring.mul_inverse_cancel _ (vS_isUnit (Λ := Λ) j), one_smul, one_smul] at h1
  exact (h0Push j G).injective ((h0EquivPi1 A Λ K G hG).injective (Subtype.ext h1))

end

/-- **P13-D1, degree 0**: `H^0_c(U, G) = 0` for lisse `G` on `U = Spec A ⊂ P¹` with nonempty boundary. -/
theorem P1.hc_zero_eq_zero_lisse (hG : IsLisse Λ G) [Nonempty (Bd j)] (x : (P1.cptOf j).Hc Λ Set.univ G 0) :
    x = 0 := by
  let K := FractionRing A
  set x' := P1.hcLshEquiv j G 0 x with hx'
  have hq : toQ j G 0 (cmp j G 0 x') = toQ j G 0 0 := by rw [toQ_cmp, map_zero]
  have hb := congrArg (alpha1 j K hG) hq
  rw [sq1, sq1] at hb
  have h0 := alpha0_injective j K hG (CurveCoh.h0ToBdry_injective _ _ _ hb)
  have h1 : x' = 0 := cmp_injective_zero j G (h0.trans (map_zero _).symm)
  rw [hx'] at h1
  exact (P1.hcLshEquiv j G 0).injective (h1.trans (map_zero _).symm)

theorem P1.subsingleton_hc_zero_lisse (hG : IsLisse Λ G) [Nonempty (Bd j)] :
    Subsingleton ((P1.cptOf j).Hc Λ Set.univ G 0) :=
  ⟨fun x y => (P1.hc_zero_eq_zero_lisse j hG x).trans (P1.hc_zero_eq_zero_lisse j hG y).symm⟩

end RamanujanPetersson.EtPD2A

end

end

-- ===== S4.Def_RP_EtArith_C1_H0c =====
section

/-!
# S4-EtArith-C1, degree 0 (H0c): `H⁰_c(U, G) = 0` for lisse `G` on `U = A¹` and `U = A¹ ∖ Z(g)`

S4-EtPD2-A's `P1.subsingleton_hc_zero_lisse` at the two charts (the boundary contains `∞`):
* **`hc_zero_A1`**: `Subsingleton (H⁰_c(A¹_k, G))`;
* **`hc_zero_U`**: `Subsingleton (H⁰_c(U, G))` for `U = Spec K[T]_G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat
  RamanujanPetersson.EtPi1Punct Polynomial

/-- **`H⁰_c(A¹_k, G) = 0`** for lisse `G`. -/
theorem hc_zero_A1 (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]
    {G : EtSh Λ (Spec (CommRingCat.of k[X]))} (hG : IsLisse Λ G) :
    Subsingleton ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ G 0) :=
  haveI : Nonempty (Bd (A := k[X]) (chartA1 k)) := ⟨bInf k⟩
  EtPD2A.P1.subsingleton_hc_zero_lisse (A := k[X]) (chartA1 k) hG

end RamanujanPetersson.EtArithC1

end


end


