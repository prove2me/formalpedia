-- Prove2me | Definitions.hex_bf.hex_3d.Def_RPLib_FX_EtH2C_053
-- name    : RPLib_FX_EtH2C_053
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:45:38.331637+00:00
-- url     : https://prove2.me/theorems/bf3d4f7c-b011-55d3-9227-424d1971bade
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 053
-- statement:
--   File 053 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
--   * `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_bd.hex_e3.Def_RPLib_FX_EtH2C_050
import Definitions.hex_28.hex_eb.Def_RPLib_FX_EtH2C_051
import Definitions.hex_d2.hex_d3.Def_RPLib_FX_EtH2C_052

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 053

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtH2C_ImC`: S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`
* `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_ParSuf =====
section

/-!
# S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary

* `map_shortExact_of_epi` (generic): a right adjoint keeps a short exact sequence short exact once the last map
  stays epi;
* `epi_push_stalk_range`: over `j u`, `j_* φ` is epi on stalks when `φ` is epi at `u` (`pushStkIso_natural`);
* `epi_push_stalk_bdry`: at a boundary point `s`, `(j_* g)_s̄` is epi once an `I_s`-fixed vector maps to `1`
  (`stalkEquivInert'`, `spHom'_natural`, every element of `(Λ_U)_η̄` is a multiple of `1`);
* **`epi_push`**: `j_* g` is epi when `g` is epi and every boundary point has an inertia-fixed lift of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParSuf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.SpPr

section Adj

end Adj

section Range

end Range

section Bdry

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

/-- **`j_* g` is epi** when `g` is epi and every boundary point has an inertia-fixed lift of `1`. -/
theorem epi_push {E : EtSh Λ (Spec (CommRingCat.of A))} (hE : IsLisse Λ E)
    (g : E ⟶ unitSh Λ (Spec (CommRingCat.of A))) [Epi g]
    (hfix : ∀ s : P1 k, s ∉ Set.range j → ∃ w' ∈ invH (EssSurj.fibRep A K E hE) (Inert.inertP1 K j s),
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map g).hom w' = oneStalk Λ (GenBr.genPt A)) :
    Epi ((push j Λ).map g) := by
  refine (epi_iff_stalk Λ _).2 fun x => ?_
  by_cases hx : x ∈ Set.range j
  · obtain ⟨u, rfl⟩ := hx
    exact epi_push_stalk_range j g u ((epi_iff_stalk Λ g).1 inferInstance u)
  · obtain ⟨w', hw', h1⟩ := hfix x hx
    exact epi_push_stalk_bdry j x (PushStk.isClosed_of_not_mem_range j x hx) K hE g w' hw' h1

end Bdry

end RamanujanPetersson.EtCompact.ParSuf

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

variable (q : ℕ)

theorem cmpHom_surjective (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Function.Surjective (cmpHom p A' F FK AK q hq hcl) := fun τ => by
  refine ⟨conjPi1 p A' F FK AK q hgen hq τ, Subtype.ext ?_⟩
  rw [cmpHom_coe]
  refine (EtPi1.pi1Fun_eq_iff (A := A') (A' := AK) (iotaK F FK).toAlgHom _ _).2 fun y => ?_
  show _ = jEquiv p A' F FK AK hgen ((τ : Pi1 A' F) ((jEquiv p A' F FK AK hgen).symm
    (jEquiv p A' F FK AK hgen y)))
  rw [AlgEquiv.symm_apply_apply]
  rfl

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtH2C_ImC =====
section

/-!
# S4-EtH2-C (F8b, part B): the image of `Γ(X, j_* Q) → Γ(X, R¹ j_* G)` is `Ext¹(Λ_U, G) / range resPush`

* `rP` = `resPush` on `Ext`; `dUf ∘ ι = rP ∘ δ_X` (`dUf_iota`, from `resPush_deltaA`); `δ_X` is onto (`deltaX_surj`);
* **`card_im_eq`**: `|range(Γ(X, j_* Q) → Γ(X, R¹))| = |Ext¹(Λ_U, G) / range rP|` (generic `card_range_eq_quot`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- **F8**: `|im(Γ(X, j_* Q) → Γ(X, R¹ j_* G))| = |Ext¹(Λ_U, G) / range rP|`. -/
theorem card_im_eq (G : EtSh Λ U) :
    Nat.card (Preadditive.rightComp (unitSh Λ X) (cokernel.π (LerayG.pushπ (push j Λ) G))).range =
      Nat.card (Ext (unitSh Λ U) G 1 ⧸ (rP j G).range) :=
  card_range_eq_quot _ (Preadditive.rightComp (unitSh Λ X) (Abelian.image.ι (LerayG.pushπ (push j Λ) G)))
    (dUf j G) (rP j G) (dUf_add j G) (dUf_surj j G)
    (fun e => (deltaX_surj j G e).elim fun y hy => ⟨y, by rw [dUf_iota, hy]⟩)
    (fun y => ⟨_, dUf_iota j G y⟩) (dUf_eq_zero j G) (rightComp_eq_zero_iff j G)

end RamanujanPetersson.EtH2C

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

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

/-- **`H¹(Spec A, G) ≃ₗ[Λ] H¹_cont(π₁, G_η̄)`** for lisse `G` (`h1Equiv`, `Λ`-linear). -/
def h1EquivL : H Λ G 1 ≃ₗ[Λ] CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤ :=
  (h1Equiv A K hG).toLinearEquiv fun r x => (h1Equiv A K hG).symm.injective (by
    rw [AddEquiv.symm_apply_apply]
    show _ = h1ToH A K hG (r • (h1Equiv A K hG) x)
    rw [h1ToH_smul]
    show _ = r • (h1Equiv A K hG).symm ((h1Equiv A K hG) x)
    rw [AddEquiv.symm_apply_apply])

end Kappa

end RamanujanPetersson.EtPBC.C3

end

end


