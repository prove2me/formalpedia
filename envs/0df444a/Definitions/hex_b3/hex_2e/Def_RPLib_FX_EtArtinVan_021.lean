-- Prove2me | Definitions.hex_b3.hex_2e.Def_RPLib_FX_EtArtinVan_021
-- name    : RPLib_FX_EtArtinVan_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:35:20.055993+00:00
-- url     : https://prove2.me/theorems/b32ee13d-79bf-5f5a-b370-233037d339f9
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 021
-- statement:
--   File 021 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_01.hex_e1.Def_RPLib_FX_EtArtinVan_019

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 021

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_PtCd =====
section

/-!
# S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)

`X ≅ Spec κ(x0)` (`IsIso (X.fromSpecResidueField x0)`), `G = Gal x0`.

* `PtH2 x0 F`: every locally constant 2-cocycle of `G` in `F_x̄` is the coboundary of a locally constant cochain;
* `coboundary_of_coker`: if `PtH2 x0 F`, every locally constant 1-cocycle in `(I/F)_x̄` (`F ↪ I` injective) is a
  coboundary (lift it to `I_x̄`, correct the lift by a cochain in `F_x̄`, use `coboundary_of_injective`);
* `h1_coker_eq_zero`: then `H¹(X, I/F) = 0` (an extension of `Λ_X` by `I/F` splits on stalks, hence as sheaves);
* **`pt_H_eq_zero`**: if `PtH2 x0 F` for all `F`, then `H^(n+2)(X, F) = 0` (dimension shifting);
* **`pt_H_eq_zero_of_hypL`**: the same when `Gal x0` satisfies `HypL ℓ` and `ℓ^k = 0` in `Λ` (`h2_lcCob`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- **`H¹(X, I/F) = 0`** when `H²(Gal x0, F_x̄) = 0`. -/
theorem h1_coker_eq_zero (F : EtSh Λ X) (hF : PtH2 x0 F) (e : H Λ (cokernel (Injective.ι F)) 1) : e = 0 := by
  obtain ⟨s, hs⟩ := exists_extClass_eq e
  have hS := pbSES_shortExact s
  rw [← hs, extClass_eq_zero_iff hS]
  have hep : Epi (((geomPtAt x0).stalkF Λ).map (pbSES s).g) := (epi_iff_stalk Λ _).1 hS.epi_g x0
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective _).1 hep (oneStalk Λ x0)
  have hR := isRepExt_stalk x0 (f := (pbSES s).f) (g := (pbSES s).g) (hfg := (pbSES s).zero) hS
  have hw1 : (unitCoord Λ x0 ∘ₗ (((geomPtAt x0).stalkF Λ).map (pbSES s).g).hom) w = 1 := by
    rw [LinearMap.comp_apply]
    erw [hw]
    exact unitCoord_oneStalk Λ x0
  obtain ⟨H0, hH0, hfix⟩ := exists_open_fix Λ (pbSES s).X₂ x0 w
  have hcl : IsLocallyConstant (extCocycle hR w) := by
    refine lc_of_coset H0 hH0 _ fun g σ hσ => ?_
    have h0 : extCocycle hR w σ = 0 := hR.inj (by rw [i_extCocycle, hfix σ hσ, sub_self, map_zero])
    rw [isCocycle_extCocycle hR w g σ, h0, map_zero, add_zero]
  obtain ⟨m₀, hm₀⟩ := coboundary_of_coker x0 F hF (isCocycle_extCocycle hR w) hcl
  obtain ⟨r', hr'1, hr'2⟩ := (exists_retraction_iff _ (isCocycle_extCocycle hR w)).2 ⟨m₀, hm₀⟩
  let r₀ := r' ∘ₗ (extIso hR w hw1).toLinearMap
  have hr₀eq : ∀ σ : Gal x0, r₀ ∘ₗ galRep Λ (pbSES s).X₂ x0 σ = galRep Λ (pbSES s).X₁ x0 σ ∘ₗ r₀ := by
    intro σ
    refine LinearMap.ext fun v => ?_
    show r' (extIso hR w hw1 (galRep Λ (pbSES s).X₂ x0 σ v)) =
      galRep Λ (pbSES s).X₁ x0 σ (r' (extIso hR w hw1 v))
    rw [extIso_apply, extIso_apply, extIsoFun_equivariant, ← LinearMap.comp_apply r', hr'2, LinearMap.comp_apply]
  have hr₀i : r₀ ∘ₗ (((geomPtAt x0).stalkF Λ).map (pbSES s).f).hom = LinearMap.id := by
    refine LinearMap.ext fun m => ?_
    show r' (extIso hR w hw1 ((((geomPtAt x0).stalkF Λ).map (pbSES s).f).hom m)) = m
    rw [extIso_apply, extIsoFun_i, ← LinearMap.comp_apply r', hr'1, LinearMap.id_apply]
  refine ⟨(specField_homEquiv x0 Λ (pbSES s).X₂ (pbSES s).X₁).symm ⟨r₀, hr₀eq⟩, ?_⟩
  apply (specField_homEquiv x0 Λ (pbSES s).X₁ (pbSES s).X₁).injective
  apply Subtype.ext
  rw [specField_homEquiv_apply, specField_homEquiv_apply, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
    CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  have hr := congrArg Subtype.val
    ((specField_homEquiv x0 Λ (pbSES s).X₂ (pbSES s).X₁).apply_symm_apply ⟨r₀, hr₀eq⟩)
  rw [specField_homEquiv_apply] at hr
  rw [hr]
  exact hr₀i

end RamanujanPetersson.EtCompact

end

end


