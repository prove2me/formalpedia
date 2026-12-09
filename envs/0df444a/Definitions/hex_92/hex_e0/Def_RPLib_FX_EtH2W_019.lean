-- Prove2me | Definitions.hex_92.hex_e0.Def_RPLib_FX_EtH2W_019
-- name    : RPLib_FX_EtH2W_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:57:15.314475+00:00
-- url     : https://prove2.me/theorems/92e06151-506d-5340-bc04-408b583ecbbe
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 019
-- statement:
--   File 019 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtCompact_BdCmp`: S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_e5.hex_e4.Def_RPLib_FX_EtH2W_017
import Definitions.hex_85.hex_c5.Def_RPLib_FX_EtH2W_018

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 019

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtCompact_BdCmp`: S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_BdSeq =====
section

/-!
# S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`

For an open immersion `j : U ⟶ X` and `G` on `U`:
* `cnt j G : j_! j^* j_* G ⟶ j_* G` (the counit; mono), `bdQ j G` its cokernel, **`bd_shortExact`**;
* `lshIso j G : j_! G ≅ j_! j^* j_* G`; the long exact sequence maps `cmp` (`H^n(j_! G) → H^n(j_* G)`) and
  `toQ`; elementwise exactness **`bd_exact₂`**, `toQ_cmp`, **`cmp_exact`**.

The boundary map `bdδ` and the other exactness statements are in `Def_RP_EtCompact_BdLes`, the injectivity and
surjectivity of `cmp` and `H^0(X, j_* G) ≃ H^0(U, G)` in `Def_RP_EtCompact_BdCmp`, the `P¹` part in
`Def_RP_EtCompact_BdP1`. (Split for compile time: every declaration mentioning `H` costs the kernel ≥ 2 s.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem cmp_apply (G : EtSh Λ U) (n : ℕ) (x : H Λ ((lsh j Λ).obj G) n) :
    cmp j G n x = Hmap Λ (bdSC j G).f n (Hiso Λ (lshIso j G) n x) :=
  rfl

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_BdCmp =====
section

/-!
# S4-EtCompact, E6b (O9c-1): injectivity and surjectivity in degrees >= 1 of `H^n(X, j_! G) → H^n(X, j_* G)`

* when `H^(m+1)(X, Q) = 0` for all `m`: **`cmp_surjective`** (degree `n + 1`), `cmp_injective` and **`cmpEquiv`**
  (degree `n + 2`).

(`cmp_injective_zero` and `h0Push` moved to `Def_RP_EtCompact_BdH0` in s36 to keep this file under the 150 user-s limit.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

section Acyclic

variable {j} {G : EtSh Λ U} (hQ : ∀ (m : ℕ) (e : H Λ (bdQ j G) (m + 1)), e = 0)

include hQ

/-- **`H^(n+1)(X, j_! G) → H^(n+1)(X, j_* G)` is surjective** when `Q` is acyclic. -/
theorem cmp_surjective (n : ℕ) : Function.Surjective (cmp j G (n + 1)) := by
  intro y
  obtain ⟨x, hx⟩ := bd_exact₂ j G (n + 1) y (hQ n _)
  exact ⟨(Hiso Λ (lshIso j G) (n + 1)).symm x, by rw [cmp_apply, AddEquiv.apply_symm_apply, hx]⟩

/-- `H^(n+2)(X, j_! G) → H^(n+2)(X, j_* G)` is injective when `Q` is acyclic. -/
theorem cmp_injective (n : ℕ) : Function.Injective (cmp j G (n + 2)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (Hiso Λ (lshIso j G) (n + 2)).map_eq_zero_iff.1 ?_
  obtain ⟨z, hz⟩ := bd_exact₁ j G (n + 1) _ hx
  have hz' : bdδ j G (n + 1) z = Hiso Λ (lshIso j G) (n + 2) x := hz
  rw [← hz', hQ n z, map_zero]

end Acyclic

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtH2W_Loc =====
section

/-!
# S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts

`k` algebraically closed, `t` a closed point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `FixAt k t jI G'`: on every etale chart `Spec B ⟶ A¹` (`B` a domain) and every point `v` over `t`, every lisse
  extension of `Λ` by `G'` (pulled back to `Spec B ×_{A¹} U`) has an `II B v`-fixed generic lift of `1`;
* `exists_pre_of_natIso`: preimages transported along a natural isomorphism;
* `exists_gg_lift`: on one chart, global germs of `j_* Q` lift through `j_* I` (`exists_lift_of_fix'`, `pushResBC`);
* **`epi_stalk_of_fixAt`**: for `0 → G' → I → Q → 0` on `U` with `G'` lisse, `FixAt` makes `(jI_* I)_t̄ → (jI_* Q)_t̄`
  onto (germs, `GenPt.exists_chart_lift`, `germ_mem_range`);
* **`locInf_of_fixAt`**: hence `LocInf k G` for `G` lisse on `A¹`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **`LocInf` from fixed lifts** on the etale charts over `∞`. -/
theorem locInf_of_fixAt (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hfix : FixAt k (PushBC.p1Pt k (P1.infPt k)) (pullback.fst (PushBC.p1Chart k (P1.infPt k)) (chartA1 k))
      ((res (pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ).obj G)) : LocInf k G :=
  epi_stalk_of_fixAt k _ (PushBC.isClosed_p1Pt k _ (P1.isClosed_infPt k)) _
    ((injPres G).map (res (pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ))
    ((injPres_shortExact G).map_of_exact _) (PushBC.isLisse_res _ hG) hfix

end RamanujanPetersson.EtH2W

end

end


