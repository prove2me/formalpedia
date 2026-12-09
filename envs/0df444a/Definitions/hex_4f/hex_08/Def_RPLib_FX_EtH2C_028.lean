-- Prove2me | Definitions.hex_4f.hex_08.Def_RPLib_FX_EtH2C_028
-- name    : RPLib_FX_EtH2C_028
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:25:21.056222+00:00
-- url     : https://prove2.me/theorems/4f086358-5860-558d-8ddc-c1a52ad3081c
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 028
-- statement:
--   File 028 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Bridge`: S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`
--   * `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
--   * `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_1f.hex_25.Def_RPLib_FX_EtH2C_003
import Definitions.hex_11.hex_be.Def_RPLib_FX_EtH2C_025

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 028

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Bridge`: S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`
* `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
* `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Bridge =====
section

/-!
# S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`

* `fibRep_natural`: stalk maps intertwine the fibre representations;
* `kappa_comp` (naturality), **`kappa_add`**, `kappa_zero`, **`kappa_coboundary`** (`κ(dm) = 0`);
* **`exists_coboundary_of_kappa_eq_zero`**: `κ(c) = 0` only for coboundaries.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

/-- **Injectivity of `κ` on classes**: `κ(c) = 0` only for coboundaries. -/
theorem exists_coboundary_of_kappa_eq_zero {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    {c : Pi1 A K → stalk Λ G (genPt A)} (hc : IsCocycle (EssSurj.fibRep A K G hG) c) (hcl : IsLocallyConstant c)
    (h : kappa A K hG c hc hcl = 0) :
    ∃ m₀ : stalk Λ G (genPt A), ∀ τ, c τ = EssSurj.fibRep A K G hG τ m₀ - m₀ := by
  let R := Classical.choice (nonempty_realExt A K hG hc hcl)
  obtain ⟨r, hr⟩ := (extClass_eq_zero_iff R.se).1 h
  have hR := isRepExt_stalk (genPt A) R.se
  have hw : (unitCoord Λ (genPt A) ∘ₗ gs A R.g) R.w = 1 := by
    rw [LinearMap.comp_apply, R.real.one, unitCoord_oneStalk]
  obtain ⟨m₀, hm₀⟩ := (exists_retraction_iff (galRep Λ G (genPt A)) (isCocycle_extCocycle hR R.w)).1
    ⟨gs A r ∘ₗ (extIso hR R.w hw).symm.toLinearMap, LinearMap.ext fun m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← extIsoFun_i hR R.w hw m,
        ← extIso_apply, LinearEquiv.symm_apply_apply, ← gs_comp_apply, hr, gs_id_apply, LinearMap.id_apply],
      fun σ => LinearMap.ext fun y => by
      have he : (extIso hR R.w hw).symm (extRep (galRep Λ G (genPt A)) _ (isCocycle_extCocycle hR R.w) σ y) =
          galRep Λ R.P (genPt A) σ ((extIso hR R.w hw).symm y) := by
        apply (extIso hR R.w hw).injective
        rw [LinearEquiv.apply_symm_apply, extIso_apply, extIsoFun_equivariant, ← extIso_apply,
          LinearEquiv.apply_symm_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [he]
      exact LinearMap.congr_fun (galRep_natural Λ r (genPt A) σ) _⟩
  refine ⟨m₀, fun τ => ?_⟩
  obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
  rw [EssSurj.fibRep_genToPi1, ← hm₀ σ]
  exact (hR.inj ((i_extCocycle hR R.w σ).trans (R.real.coc σ))).symm

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_ParInj =====
section

/-!
# S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`

For an open immersion `j : U ⟶ X`:
* `resH j F n : H^n(X, F) → H^n(U, F|_U)` (`e ↦ mk₀ (Λ_U ≅ j^* Λ_X) ∘ j^*(e)`), `resH_extClass`;
* **`resH_push_injective`**: for `F = j_* G` the map `H¹(X, j_* G) → H¹(U, j^* j_* G)` is injective
  (an extension of `Λ_X` by `j_* G` that splits on `U` splits: retraction `η ≫ j_* r ≫ j_* ε`);
* `resPush j G : H¹(X, j_* G) →+ H¹(U, G)` (composed with the counit iso) and `resPush_injective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParInj

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem resH_apply (F : EtSh Λ X) (n : ℕ) (e : H Λ F n) :
    resH j F n e =
      (Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).inv).comp (e.mapExactFunctor (res j Λ)) (zero_add n) :=
  rfl

end RamanujanPetersson.EtCompact.ParInj

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinA =====
section

/-!
# S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear

* `kappa_smul`: `κ(r • c) = r • κ(c)` (naturality `kappa_comp` along `r • 𝟙`);
* **`h1EquivL A K hG : H¹(Spec A, G) ≃ₗ[Λ] H¹_cont(π₁, G_η̄)`** (the `Λ`-linear `h1Equiv`).
`Gm.nonempty_h1EquivL` is in `Def_RP_EtPBC_C3_LinG`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

section Kappa

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

/-- **`κ` commutes with scalars.** -/
theorem kappa_smul {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    {c c' : Pi1 A K → stalk Λ G (genPt A)} (hc : IsCocycle (EssSurj.fibRep A K G hG) c)
    (hcl : IsLocallyConstant c) (hc' : IsCocycle (EssSurj.fibRep A K G hG) c')
    (hcl' : IsLocallyConstant c') (r : Λ) (h : ∀ τ, c' τ = r • c τ) :
    kappa A K hG c' hc' hcl' = r • kappa A K hG c hc hcl := by
  rw [← kappa_comp A K hG hG hc hcl hc' hcl' (r • 𝟙 G) (fun τ => by rw [gs_smul_apply', gs_id_apply, h]),
    Abelian.Ext.mk₀_smul, Abelian.Ext.comp_smul, Abelian.Ext.comp_mk₀_id]

end Kappa

end RamanujanPetersson.EtPBC.C3

end

end


