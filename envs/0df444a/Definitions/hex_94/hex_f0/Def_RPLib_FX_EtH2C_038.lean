-- Prove2me | Definitions.hex_94.hex_f0.Def_RPLib_FX_EtH2C_038
-- name    : RPLib_FX_EtH2C_038
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:34:31.100998+00:00
-- url     : https://prove2.me/theorems/94f018c8-2515-5a17-b7ed-dff88f56ee36
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 038
-- statement:
--   File 038 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
--   * `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
--   * `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_96.hex_1a.Def_RPLib_FX_EtH2C_017
import Definitions.hex_c7.hex_2e.Def_RPLib_FX_EtH2C_026
import Definitions.hex_4f.hex_08.Def_RPLib_FX_EtH2C_028
import Definitions.hex_9c.hex_0d.Def_RPLib_FX_EtH2C_031
import Definitions.hex_82.hex_3e.Def_RPLib_FX_EtH2C_032
import Definitions.hex_98.hex_74.Def_RPLib_FX_EtH2C_033

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 038

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
* `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
* `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Pres =====
section

/-!
# S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`

`cutWV W V F` only depends on the locally closed set `W ∩ Vᶜ` (up to a canonical chain of stalkwise
isomorphisms). So `HcSet S F n := H^n(X, cut S F)` (`cut` from `Def_RP_EtSheaves_CutSet`, which is
`cutWV (cutOpen S) (cutCompl S)`) is computed by any presentation `S = W ∩ Vᶜ`, and the excision
long exact sequence holds for every locally closed `S` and open `O`:
`… → H^n_c(S ∩ O) → H^n_c(S) → H^n_c(S \ O) → H^(n+1)_c(S ∩ O) → …` (E0Probe P2 in subset form).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Pres

end Pres

section HcSet

end HcSet

section SetExc

variable (F : EtSh Λ X) {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)

/-- **Excision (sets), exactness at `H^n_c(S)`.** -/
theorem extO_resC_exact (n : ℕ) : Function.Exact (extO F hS O n) (resC F hS O n) :=
  exact_conj (hcSetEquiv F (wvSet_U hS O) n) (hcSetEquiv F (wvSet_cut hS) n)
    (hcSetEquiv F (wvSet_Z hS O) n) (exc_exact₂ (cutOpen S) le_sup_left F n)

/-- **Excision (sets), exactness at `H^(n+1)_c(S ∩ O)`.** -/
theorem bdSet_extO_exact (n : ℕ) : Function.Exact (bdSet F hS O n) (extO F hS O (n + 1)) :=
  exact_conj (hcSetEquiv F (wvSet_Z hS O) n) (hcSetEquiv F (wvSet_U hS O) (n + 1))
    (hcSetEquiv F (wvSet_cut hS) (n + 1)) (exc_exact₁ (cutOpen S) le_sup_left F n)

end SetExc

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_H1 =====
section

/-!
# S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`

* `isRepExt_fibRep`: the generic stalk of `0 → G → P → Λ_X → 0` (`G`, `P` lisse) is an extension of
  `π₁`-representations;
* **`exists_kappa_eq`**: `κ` is surjective (write `e` as the class of a short exact sequence, its middle term is lisse
  by `isLisse_of_ext`, its generic stalk gives the cocycle);
* `kappaZ : Z¹ →+ H¹`, with kernel the coboundaries;
* **`h1Equiv A K hG : H Λ G 1 ≃+ CurveCoh.H1 (fibRep G) ⊤`**, with `h1Equiv_symm_mk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

section Z1

end Z1

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

theorem kappaZ_apply (z : CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤) :
    kappaZ A K hG z = kappa A K hG (cz z) (isCocycle_cz z) (isLocallyConstant_cz z) := rfl

theorem kappaZ_eq_zero_iff (z : CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤) :
    kappaZ A K hG z = 0 ↔ z ∈ (CurveCoh.B1 (EssSurj.fibRep A K G hG) ⊤).comap
      (CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤).subtype := by
  rw [kappaZ_apply, Submodule.mem_comap, Submodule.subtype_apply, CurveCoh.mem_B1]
  constructor
  · intro h
    obtain ⟨m₀, hm⟩ := exists_coboundary_of_kappa_eq_zero A K hG _ _ h
    exact ⟨z.2, m₀, fun g => hm g.1⟩
  · rintro ⟨-, m₀, hm⟩
    exact kappa_coboundary A K hG _ _ m₀ fun τ => hm ⟨τ, Subgroup.mem_top τ⟩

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

/-- `resH x = 0 ↔ j^* x = 0`. -/
theorem resH_eq_zero_iff (F : EtSh Λ X) (n : ℕ) (e : H Λ F n) :
    resH j F n e = 0 ↔ e.mapExactFunctor (res j Λ) = 0 := by
  rw [resH_apply]
  constructor
  · intro h
    have h' := congrArg (fun x => (Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).hom).comp x (zero_add n)) h
    simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_zero] at h'
    exact h'
  · intro h
    rw [h, Ext.comp_zero]

end RamanujanPetersson.EtCompact.ParInj

end

end


