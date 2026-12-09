-- Prove2me | Definitions.hex_5f.hex_dd.Def_RPLib_FX_EtH2C_024
-- name    : RPLib_FX_EtH2C_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:21:36.056725+00:00
-- url     : https://prove2.me/theorems/5fdd0490-379f-55a2-b159-0c3bd1ff4afc
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 024
-- statement:
--   File 024 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
--   * `S4.Def_RP_EtCompact_P1H3`: S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`
--   * `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_ae.hex_5d.Def_RPLib_FX_EtH2C_021

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 024

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
* `S4.Def_RP_EtCompact_P1H3`: S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`
* `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_FixLift =====
section

/-!
# S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point

* `eq_smul_one_of_iso`, `unitSh_stalk_span` (every element of `(Λ_X)_x̄` is `r • 1`), `resUnit_stalk_span`
  (every element of `(j^* Λ)_η̄` is `r • γ` with `γ = resTrIso⁻¹ (1_{j η̄})`);
* **`exists_fixed_lift`**: for an epi `g : E ⟶ Λ_{P¹}` with `j^* E` lisse and any `ψ : j^* Λ_{P¹} ≅ Λ_U`, some
  `w ∈ (j^* E)_η̄` is fixed by the inertia `I_s` of a closed point `s` and maps to `1` under `(j^* g ≫ ψ)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.FixLift

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.SpOne

section Span

end Span

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- The image of the specialized unit lift: `(j^* g)_η̄ (spHom' (unit_s w₁)) = γ` when `g_s̄ w₁ = 1`. -/
theorem img_spHom' {E : EtSh Λ (P1 k)} (g : E ⟶ unitSh Λ (P1 k)) (w1 : stalk Λ E s)
    (hw1 : (((geomPtAt s).stalkF Λ).map g).hom w1 = oneStalk Λ s) :
    (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((res j Λ).map g)).hom ((spHom' j s hs ((res j Λ).obj E)).hom
      ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app E)).hom w1)) =
      (resTrIso j (GenBr.genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (GenBr.genPt A))) := by
  have nat := congrArg (fun φ => ModuleCat.Hom.hom φ ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app E)).hom w1))
    (spHom'_natural j s hs ((res j Λ).map g))
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ w1)
    (((geomPtAt s).stalkF Λ).map_comp g ((resAdj j Λ).unit.app (unitSh Λ (P1 k))))
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ w1)
    (((geomPtAt s).stalkF Λ).map_comp ((resAdj j Λ).unit.app E) ((push j Λ).map ((res j Λ).map g)))
  have h3 := congrArg (fun φ => ModuleCat.Hom.hom (((geomPtAt s).stalkF Λ).map φ) w1) ((resAdj j Λ).unit.naturality g)
  have un : (((geomPtAt s).stalkF Λ).map ((push j Λ).map ((res j Λ).map g))).hom
      ((((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app E)).hom w1) =
      (((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ s) :=
    ((h2.symm.trans h3.symm).trans h1).trans (congrArg _ hw1)
  have one := spOne j s hs (Λ := Λ)
  refine nat.symm.trans ((congrArg (spHom' j s hs ((res j Λ).obj (unitSh Λ (P1 k)))).hom un).trans ?_)
  rw [← one]
  exact (congrArg (fun φ => ModuleCat.Hom.hom φ _)
    (resTrIso j (GenBr.genPt A) Λ (unitSh Λ (P1 k))).hom_inv_id).symm

end P1

end RamanujanPetersson.EtCompact.FixLift

end

end

-- ===== S4.Def_RP_EtCompact_P1H3 =====
section

/-!
# S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`

`j = chartA1 : A¹ ⟶ P¹`, `g = gen k[X]` the generic point of `A¹`.
* `P1.H_of_lsh`: `0 → j_! j^* F → F → Q → 0` with `Q` point-supported (E3) reduces to `j_! j^* F`;
* `P1.lsh_H`: `j_! Y ≅ j_! j^* j_* Y ↪ j_* Y` in `H^(n+3)` (the cokernel is point-supported);
* `P1.isZero_R1_gen`, `P1.isZero_R1_qt`, **`P1.H_push_eq_zero`**: `H^(n+3)(P¹, (g ≫ j)_* N) = 0` (Leray-lite);
* **`P1.H_add_three_eq_zero_all`**: dévissage along `j_!` of the unit `G ⟶ g_* g^* G` (kernel and cokernel vanish at
  the generic point, so they are acyclic by E3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

section H3

open RamanujanPetersson.CdOne RamanujanPetersson.Tsen RamanujanPetersson.EtCompact.GenFrac

variable (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **`H^(n+3)(P¹, F) = 0`** for every sheaf `F` (`k = k̄`, `ℓ ≠ char k`, `ℓ^m Λ = 0`). -/
theorem P1.H_add_three_eq_zero_all (F : EtSh Λ (P1 k)) (n : ℕ) (e : H Λ F (n + 3)) : e = 0 := by
  refine P1.H_of_lsh k F n (fun e' => ?_) e
  refine ext_eq_zero_of_map ((lsh (chartA1 k) Λ).map ((pullAdj (gen k[X]) Λ).unit.app ((res (chartA1 k) Λ).obj F)))
    (unitSh Λ (P1 k)) (n + 1) (fun e₁ => ?_) (fun e₂ => ?_) (fun e₃ => ?_) e'
  · refine P1.H_closed k _ ?_ (n + 2) e₁
    rw [← map_genPt k k[X] (chartA1 k)]
    exact StkTr.isZero_lsh_kernel (chartA1 k) _ _ (GenUnit.isZero_stalk_kernel_unit _)
  · refine P1.H_closed k _ ?_ (n + 1) e₂
    rw [← map_genPt k k[X] (chartA1 k)]
    exact StkTr.isZero_lsh_cokernel (chartA1 k) _ _ (GenUnit.isZero_stalk_cokernel_unit _)
  · refine P1.lsh_H k _ n (fun e₄ => ?_) e₃
    refine (Hiso Λ ((pushCompIso Λ (gen k[X]) (chartA1 k)).app _) (n + 3)).injective ?_
    rw [map_zero]
    exact P1.H_push_eq_zero k l hl m hΛ _ n _

end H3

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtLin_ExtL =====
section

/-!
# S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps

Generic (any `Λ`-linear abelian category, `HasExt` implicit): `extIsoLeftL`, `extIsoRightL`, `extAdjMap_smul`,
`extAdjEquivL` (for `L ⊣ R` with `R` linear). Étale: `HmapL`, `HisoL`. Each `…L` has `…L_apply` (`rfl`) to the
additive original.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe w v u v' u'

section Gen

end Gen

section Adj

end Adj

section Et

variable (Λ : Type u) [CommRing Λ] {X : AlgebraicGeometry.Scheme.{u}}

theorem HmapL_apply {F G : EtSh Λ X} (φ : F ⟶ G) (n : ℕ) (x : H Λ F n) : HmapL Λ φ n x = Hmap Λ φ n x :=
  rfl

end Et

end RamanujanPetersson.EtLin

end

end


