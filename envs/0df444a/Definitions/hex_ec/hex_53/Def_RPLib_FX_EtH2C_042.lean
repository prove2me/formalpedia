-- Prove2me | Definitions.hex_ec.hex_53.Def_RPLib_FX_EtH2C_042
-- name    : RPLib_FX_EtH2C_042
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:36:36.855702+00:00
-- url     : https://prove2.me/theorems/ec53ab3f-5ff8-5147-b6d3-ebc5ad6c9357
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 042
-- statement:
--   File 042 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_2f.hex_38.Def_RPLib_FX_EtH2C_034
import Definitions.hex_3b.hex_9f.Def_RPLib_FX_EtH2C_036
import Definitions.hex_94.hex_f0.Def_RPLib_FX_EtH2C_038

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 042

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Exc =====
section

/-!
# S4-EtCompact, part 5: the excision sequence (compact supports, subset model)

On an ambient scheme `P` (the compactification), cohomology with compact supports of the
locally closed set `W ∩ Vᶜ` (`W, V` open) is `HcWV W V F n := H^n(P, cutWV W V F)`.
For opens `V ≤ V'` the set `S = W ∩ Vᶜ` splits into the relatively open `U = (W ⊓ V') ∩ Vᶜ`
and the relatively closed `Z = W ∩ V'ᶜ`, and
`0 ⟶ cutWV (W ⊓ V') V F ⟶ cutWV W V F ⟶ cutWV W V' F ⟶ 0`
is short exact (checked on stalks). Hence the **excision long exact sequence**
`… ⟶ H^n_c(U) ⟶ H^n_c(S) ⟶ H^n_c(Z) ⟶ H^(n+1)_c(U) ⟶ …` (E0Probe P2a).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

variable {Λ} (W : X.Opens) {V V' : X.Opens} (h : V ≤ V') (F : EtSh Λ X)

theorem excδ_apply (n : ℕ) (x : HcWV Λ W V' F n) :
    excδ W h F n x = x.comp (excComplex_shortExact W h F).extClass rfl :=
  rfl

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Exc =====
section

/-!
# S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)

General facts:
* `Hmap_zero_injective`: `H^0(X, -)` sends monomorphisms to injections; so `extO` is injective in degree 0.
* `cutUnivIso : cut univ F ≅ F`; `cutRangeIso i F : cut (range i) F ≅ i_* i^* F` for a closed immersion `i`
  (from the EtSheaves cut sequence), hence `hcRangeEquiv : H^n_c(range i, F) ≃+ H^n(Z, i^* F)`.
* The point scheme `Spec κ(y)` of a point `y`: `Spec κ(y) ⟶ Spec κ(y)`'s residue map is an isomorphism and
  `κ(pt) ≅ κ(y)`; for `κ(y)` algebraically closed, `H^(n+1)(Spec κ(y), -) = 0` (`H_ptOf_eq_zero`), so
  `H^(n+1)_c({y}, F) = 0` for every closed point `y` with algebraically closed residue field (`hc_closedPt_eq_zero`).

On `P^1_K` (`K` algebraically closed), with `S = univ` and `O = A^1 = D₊(X₀)` (`S \ O = {∞}`), the excision sequence
gives: `extO : H^m_c(A^1 ⊆ P^1, F) → H^m(P^1, cut univ F)` is bijective for `m ≥ 2`, surjective for `m = 1` and
injective for `m = 0` (`P1.extO_bijective`, `P1.extO_one_surjective`, `extO_zero_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section General

section Closed

end Closed

end General

section Point

end Point

section P1

variable (K : Type u) [Field K] [IsAlgClosed K] (Λ : Type u) [CommRing Λ]

theorem P1.hc_inf_eq_zero (F : EtSh Λ (P1 K)) (n : ℕ) (e : HcSet Λ {P1.infPt K} F (n + 1)) : e = 0 :=
  hc_closedPt_eq_zero (P1.infPt K) Λ (P1.isClosed_infPt K) F n e

end P1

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

/-- **An extension of `Λ_X` by `j_* G` that splits on `U` splits.** -/
theorem resH_push_injective (G : EtSh Λ U) : Function.Injective (resH j ((push j Λ).obj G) 1) := by
  rw [injective_iff_map_eq_zero]
  intro e he
  obtain ⟨s, rfl⟩ := exists_extClass_eq e
  have hS := pbSES_shortExact s
  rw [resH_eq_zero_iff, Ext.mapExactFunctor_extClass] at he
  obtain ⟨r, hr⟩ := (extClass_eq_zero_iff (hS.map_of_exact (res j Λ))).1 he
  refine (extClass_eq_zero_iff hS).2
    ⟨(resAdj j Λ).unit.app _ ≫ (push j Λ).map r ≫ (push j Λ).map ((resAdj j Λ).counit.app G), ?_⟩
  exact adj_retract (resAdj j Λ) (pbSES s).f r hr

end RamanujanPetersson.EtCompact.ParInj

end

end

-- ===== S4.Def_RP_EtPi1Geo_Cmp =====
section

/-!
# S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification

`A'` a domain with fraction field `F` (characteristic `p`), `FK ⊇ F` algebraic and generated by constants
(`hgen`), `AK` an `A'`-algebra integral over `A'` with `AK → FK` (e.g. `A'_K = K ⊗ A'`, `FK = Frac A'_K`).
* `phiFK : FK →ₐ[F] F̄`, `iotaK : F̄ ≃ₐ[F] F̄K` (`FK`-linear for `phiFK`);
* `jι` (S4-EtPi1) is bijective (`jK_surjective`, by the descent `mem_maxUnram_of_unrIn_const`);
  **`iota : maxUnram AK FK ≃ₐ[F] maxUnram A' F`** its inverse, `iota_algebraMap` (`ι` is `phiFK` on `FK`);
* **`cmp : Pi1 AK FK ≃ₜ* pi1geo A' F q`** (`q = p ^ e`, `FK` containing the constants of `F̄K`: `hcl`),
  **`cmp_apply`**: `cmp g x = iota (g (iota.symm x))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Cmp

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

/-- `ι = iotaK` restricted: `maxUnram A' F → maxUnram AK FK` is bijective. -/
theorem jK_surjective (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) :
    Function.Surjective (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom) := fun y =>
  ⟨⟨(iotaK F FK).symm y, iotaK_symm_mem p A' F FK AK hgen y.2⟩, Subtype.ext ((iotaK F FK).apply_symm_apply _)⟩

/-- `jι` as an isomorphism `maxUnram A' F ≃ₐ[F] maxUnram AK FK`. -/
def jEquiv (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) : maxUnram A' F ≃ₐ[F] maxUnram AK FK :=
  AlgEquiv.ofBijective (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom)
    ⟨EtPi1.jι_injective _, jK_surjective p A' F FK AK hgen⟩

theorem jEquiv_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (x : maxUnram A' F) :
    jEquiv p A' F FK AK hgen x = EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom x := rfl

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end


