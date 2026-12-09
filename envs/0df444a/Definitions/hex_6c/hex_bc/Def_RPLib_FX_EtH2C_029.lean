-- Prove2me | Definitions.hex_6c.hex_bc.Def_RPLib_FX_EtH2C_029
-- name    : RPLib_FX_EtH2C_029
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:27:21.87685+00:00
-- url     : https://prove2.me/theorems/6cbcee0a-3d03-5e25-8353-650cbc68560f
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 029
-- statement:
--   File 029 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Bridge`: S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`
--   * `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_1f.hex_25.Def_RPLib_FX_EtH2C_003
import Definitions.hex_11.hex_be.Def_RPLib_FX_EtH2C_025

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 029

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

/-- **`κ` is additive.** -/
theorem kappa_add {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    {c₁ c₂ c₃ : Pi1 A K → stalk Λ G (genPt A)}
    (hc₁ : IsCocycle (EssSurj.fibRep A K G hG) c₁) (hcl₁ : IsLocallyConstant c₁)
    (hc₂ : IsCocycle (EssSurj.fibRep A K G hG) c₂) (hcl₂ : IsLocallyConstant c₂)
    (hc₃ : IsCocycle (EssSurj.fibRep A K G hG) c₃) (hcl₃ : IsLocallyConstant c₃) (h : ∀ τ, c₃ τ = c₁ τ + c₂ τ) :
    kappa A K hG c₃ hc₃ hcl₃ = kappa A K hG c₁ hc₁ hcl₁ + kappa A K hG c₂ hc₂ hcl₂ := by
  have hGG := IsLisse.biprod' hG hG
  obtain ⟨c, hcdef⟩ : ∃ c : Pi1 A K → stalk Λ (G ⊞ G) (genPt A),
      ∀ τ, c τ = gs A biprod.inl (c₁ τ) + gs A biprod.inr (c₂ τ) := ⟨_, fun _ => rfl⟩
  have hcc : IsCocycle (EssSurj.fibRep A K (G ⊞ G) hGG) c := by
    intro g g'
    simp only [hcdef, hc₁ g g', hc₂ g g', map_add, fibRep_natural A K hG hGG]
    abel
  have hccl : IsLocallyConstant c := by
    rw [show c = (gs A biprod.inl ∘ c₁) + (gs A biprod.inr ∘ c₂) from funext hcdef]
    exact (hcl₁.comp _).add (hcl₂.comp _)
  rw [← kappa_comp A K hGG hG hcc hccl hc₃ hcl₃ (biprod.fst + biprod.snd) ?_,
    ← kappa_comp A K hGG hG hcc hccl hc₁ hcl₁ biprod.fst ?_, ← kappa_comp A K hGG hG hcc hccl hc₂ hcl₂ biprod.snd ?_,
    Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
  -- side goals come in reverse order (snd, fst, fst + snd)
  · intro τ
    rw [hcdef, map_add, ← gs_comp_apply, ← gs_comp_apply, biprod.inl_snd, biprod.inr_snd, gs_id_apply,
      gs_zero_apply, zero_add]
  · intro τ
    rw [hcdef, map_add, ← gs_comp_apply, ← gs_comp_apply, biprod.inl_fst, biprod.inr_fst, gs_id_apply,
      gs_zero_apply, add_zero]
  · intro τ
    rw [hcdef, gs_add_apply, map_add, map_add, ← gs_comp_apply, ← gs_comp_apply, ← gs_comp_apply, ← gs_comp_apply,
      biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd, gs_id_apply, gs_id_apply, gs_zero_apply,
      gs_zero_apply, add_zero, zero_add, h]

theorem kappa_zero {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    (hc : IsCocycle (EssSurj.fibRep A K G hG) 0) (hcl : IsLocallyConstant (0 : Pi1 A K → stalk Λ G (genPt A))) :
    kappa A K hG 0 hc hcl = 0 := by
  have h := kappa_add A K hG hc hcl hc hcl hc hcl (fun _ => (add_zero 0).symm)
  calc kappa A K hG 0 hc hcl = (kappa A K hG 0 hc hcl + kappa A K hG 0 hc hcl) - kappa A K hG 0 hc hcl := by abel
    _ = kappa A K hG 0 hc hcl - kappa A K hG 0 hc hcl := by rw [← h]
    _ = 0 := sub_self _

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

/-- `H¹(X, j_* G) → H¹(U, G)`: restriction followed by the counit iso `j^* j_* G ≅ G`. -/
def resPush (G : EtSh Λ U) : H Λ ((push j Λ).obj G) 1 →+ H Λ G 1 :=
  (Hiso Λ ((asIso (resAdj j Λ).counit).app G) 1).toAddMonoidHom.comp (resH j ((push j Λ).obj G) 1)

theorem resPush_apply (G : EtSh Λ U) (e : H Λ ((push j Λ).obj G) 1) :
    resPush j G e = Hiso Λ ((asIso (resAdj j Λ).counit).app G) 1 (resH j ((push j Λ).obj G) 1 e) :=
  rfl

end RamanujanPetersson.EtCompact.ParInj

end

end


