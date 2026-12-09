-- Prove2me | Definitions.hex_ac.hex_34.Def_RPLib_FX_Lisse2D_038
-- name    : RPLib_FX_Lisse2D_038
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:07:47.660008+00:00
-- url     : https://prove2.me/theorems/ac34808d-5a35-5f57-a930-b54f044e2c88
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 038
-- statement:
--   File 038 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_EtCompact_BdLes`: S4-EtCompact, E6a' (O9c-1): the boundary map of `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
--   * `S4.Def_RP_EtCompact_RelIso2`: S4-EtCompact, O9c assembly A7g (RelIso2): lifting lemmas for surjectivity
--   * `S4.Def_RP_EtPi1Geo_LpsiTr`: S4-EtPi1Geo, G11 (LpsiTr): LPSI-CMP (ii), Artin-Schreier over `k' ⊇ 𝔽_q` is the trace
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_4a.hex_1a.Def_RPLib_FX_Lisse2D_027
import Definitions.hex_7a.hex_66.Def_RPLib_FX_Lisse2D_028
import Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 038

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_EtCompact_BdLes`: S4-EtCompact, E6a' (O9c-1): the boundary map of `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_EtCompact_RelVa`: S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit
* `S4.Def_RP_EtCompact_RelIso2`: S4-EtCompact, O9c assembly A7g (RelIso2): lifting lemmas for surjectivity
* `S4.Def_RP_EtPi1Geo_LpsiTr`: S4-EtPi1Geo, G11 (LpsiTr): LPSI-CMP (ii), Artin-Schreier over `k' ⊇ 𝔽_q` is the trace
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

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]

theorem h0Eval_apply (G : EtSh Λ X) (x : X) (α : H Λ G 0) :
    h0Eval Λ G x α = (((geomPtAt x).stalkF Λ).map (Abelian.Ext.addEquiv₀ α)).hom (oneStalk Λ x) := rfl

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (Λ : Type) [CommRing Λ]

theorem h0Eval_surjective (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (v : stalk Λ G (genPt A)) (hv : v ∈ (galRep Λ G (genPt A)).invariants) :
    ∃ α : H Λ G 0, h0Eval Λ G (genPt A) α = v := by
  let e := constStalkIso Λ (geomPtAt (genPt A)) (ModuleCat.of Λ Λ)
  let f0 : stalk Λ (unitSh Λ (Spec (CommRingCat.of A))) (genPt A) →ₗ[Λ] stalk Λ G (genPt A) :=
    (LinearMap.toSpanSingleton Λ _ v) ∘ₗ e.hom.hom
  have hf0 : ∀ (σ : Gal (genPt A)) (w : stalk Λ (unitSh Λ (Spec (CommRingCat.of A))) (genPt A)),
      f0 (galRep Λ (unitSh Λ _) (genPt A) σ w) = galRep Λ G (genPt A) σ (f0 w) := by
    intro σ w
    rw [galRep_unitSh, LinearMap.id_apply]
    show e.hom.hom w • v = galRep Λ G (genPt A) σ (e.hom.hom w • v)
    rw [map_smul, hv σ]
  obtain ⟨φ, hφ⟩ := EssSurj.full A hG f0 hf0
  refine ⟨(Abelian.Ext.addEquiv₀ (X := unitSh Λ (Spec (CommRingCat.of A))) (Y := G)).symm φ, ?_⟩
  rw [h0Eval_apply, AddEquiv.apply_symm_apply, hφ]
  show e.hom.hom (e.inv.hom (1 : Λ)) • v = v
  rw [← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply, one_smul]

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GalTr =====
section

/-!
# S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points

* `resFib_stalkAut`: the germ isomorphism `resFib g t : (res g F)_t ≅ F_(t ≫ g)` intertwines the action of an
  automorphism `τ` of `Spec Ω` over `U` on both sides;
* `autHom_ptIso`: across an isomorphism `e` of geometric points, `τ` on the target corresponds to
  `e.hom.left ≫ τ ≫ e.inv.left` on the source (`ptIso e`), and `stalkAut_ptIso` on stalks;
* for an open immersion `g` and `y : U`: `sepO g y : Ω_(g y) ≃ Ω_y` (behind `StkTr.mapPtIso`), the Galois transport
  `galTr g y : Gal (g y) → Gal y` (`galTrHom`, `galTr_left`), `resTrIso g y Λ F : (g^* F)_y ≅ F_(g y)` and
  **`stalkAut_resTr`**: `resTrIso` carries `galRep (g^* F) y (galTr σ)` to `galRep F (g y) σ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Res

end Res

section Pt

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem galTr_left (σ : Gal (g y)) :
    (eO g y).hom.left ≫ galSpec (g y) σ ≫ (eO g y).inv.left = galSpec y (galTr g y σ) := by
  change Spec.map (CommRingCat.ofHom (sepO g y : SeparableClosure (X.residueField (g y)) →+*
      SeparableClosure (U.residueField y))) ≫ galSpec (g y) σ ≫ Spec.map (CommRingCat.ofHom
      ((sepO g y).symm : SeparableClosure (U.residueField y) →+* SeparableClosure (X.residueField (g y)))) =
    galSpec y (galTr g y σ)
  rw [galSpec, galSpec, ← Spec.map_comp, ← Spec.map_comp]
  rfl

variable (Λ : Type u) [CommRing Λ]

/-- **Galois equivariance of `resTrIso`**: `galRep (g^* F) y (galTr σ)` corresponds to `galRep F (g y) σ`. -/
theorem stalkAut_resTr (F : EtSh Λ X) (σ : Gal (g y)) :
    ((geomPtAt y).stalkAut Λ (galSpec y (galTr g y σ)) (galSpec_comp y _)).app ((res g Λ).obj F) ≫
        (resTrIso g y Λ F).hom =
      (resTrIso g y Λ F).hom ≫ ((geomPtAt (g y)).stalkAut Λ (galSpec (g y) σ) (galSpec_comp (g y) σ)).app F := by
  have hτs : ((eO g y).hom.left ≫ galSpec (g y) σ ≫ (eO g y).inv.left) ≫ ((geomPtAt y).map g).pt =
      ((geomPtAt y).map g).pt := by
    rw [galTr_left]
    exact map_aut g (geomPtAt y) (galSpec_comp y _)
  have hP := stalkAut_ptIso Λ (eO g y) (galSpec (g y) σ) (galSpec_comp (g y) σ) hτs
  have hP' : (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv ≫
      (geomPtAt (g y)).stalkAut Λ (galSpec (g y) σ) (galSpec_comp (g y) σ) =
      ((geomPtAt y).map g).stalkAut Λ _ hτs ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eO g y))).inv := by
    erw [Iso.inv_comp_eq, ← Category.assoc, ← hP, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hA := resFib_stalkAut g (geomPtAt y) Λ (galSpec_comp y (galTr g y σ)) F
  have hC := stalkAut_congr Λ ((geomPtAt y).map g) (map_aut g (geomPtAt y) (galSpec_comp y (galTr g y σ))) hτs
    (galTr_left g y σ).symm
  rw [resTrIso_hom]
  erw [← Category.assoc, hA, hC, Category.assoc, ← NatTrans.comp_app, ← hP', NatTrans.comp_app, Category.assoc]
  rfl

end Open

end RamanujanPetersson.EtCompact.GalTr

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

/-- The inverse transport `Gal y → Gal (g y)`. -/
def galTrInv (τ : Gal y) : Gal (g y) :=
  AlgEquiv.ofRingEquiv (f := (sepO g y).trans (τ.toRingEquiv.trans (sepO g y).symm))
    (fun r => galTrInv_fix g y τ r)

end Equiv

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (G : EtSh Λ Y) (η : U')

/-- **Galois equivariance of `chainIso`** for `σ`, `σ'` with the same transport to `Gal η`. -/
theorem chainIso_stalkAut (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ') :
    ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app
        ((push j' Λ).obj ((res i Λ).obj G)) ≫ (chainIso j' i Λ G η).hom =
      (chainIso j' i Λ G η).hom ≫
        ((geomPtAt (i η)).stalkAut Λ (galSpec (i η) σ') (galSpec_comp (i η) σ')).app G := by
  have e1 := stalkAut_resTr j' η Λ ((push j' Λ).obj ((res i Λ).obj G)) σ
  have e2 := stalkAut_resTr i η Λ G σ'
  rw [h] at e1
  have e1' : ((geomPtAt (j' η)).stalkAut Λ (galSpec (j' η) σ) (galSpec_comp (j' η) σ)).app
        ((push j' Λ).obj ((res i Λ).obj G)) ≫ (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv =
      (resTrIso j' η Λ ((push j' Λ).obj ((res i Λ).obj G))).inv ≫
        ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).app
          ((res j' Λ).obj ((push j' Λ).obj ((res i Λ).obj G))) := by
    erw [Iso.comp_inv_eq, Category.assoc, e1, Iso.inv_hom_id_assoc]
  have hN := ((geomPtAt η).stalkAut Λ (galSpec η (galTr i η σ')) (galSpec_comp η _)).naturality
    ((resAdj j' Λ).counit.app ((res i Λ).obj G))
  rw [chainIso_hom, reassoc_of% e1']
  erw [← reassoc_of% hN, e2]
  rfl

theorem chainIso_galRep (σ : Gal (j' η)) (σ' : Gal (i η)) (h : galTr j' η σ = galTr i η σ')
    (m : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (j' η)) :
    (chainIso j' i Λ G η).hom.hom (galRep Λ ((push j' Λ).obj ((res i Λ).obj G)) (j' η) σ m) =
      galRep Λ G (i η) σ' ((chainIso j' i Λ G η).hom.hom m) :=
  congrArg (fun f => ModuleCat.Hom.hom f m) (chainIso_stalkAut j' i Λ G η σ σ' h)

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_JacRRFam_D =====
section

/-!
# Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients

`FDQ K S`: every `S ⧸ (a)`, `a ≠ 0`, is finite-dimensional over `K`. Then `deg K P = dim_K S/P > 0`,
`ord`, `divS` (Fintype-free copies of S3-Places), and `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). For `Oinf K`: `dim_K Oinf/(y) = -intDegree y` (`finrank_quot_Oinf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' coe_piInf X_ne_zero' piInf_ne_zero)

section Generic

variable (K : Type*) [Field K] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra K S]

variable {K S}

theorem dq_asIdeal [FDQ K S] (P : HeightOneSpectrum S) : dq K P.asIdeal = (deg K P : ℕ∞) :=
  dq_eq_finrank (moduleFinite_residue P)

end Generic

section OinfDim

end OinfDim

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_EtCompact_BdLes =====
section

/-!
# S4-EtCompact, E6a' (O9c-1): the boundary map of `0 → j_! G → j_* G → Q → 0`

`bdδ j G n : H^n(X, Q) → H^(n+1)(X, j_! j^* j_* G)` and elementwise exactness **`bd_exact₃`** (at `H^n(X, Q)`) and
**`bd_exact₁`** (at `H^(n+1)(X, j_! j^* j_* G)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- **Exactness at `H^(n+1)(X, j_! j^* j_* G)`** (elementwise): `f x = 0 → x ∈ range bdδ`. -/
theorem bd_exact₁ (G : EtSh Λ U) (n : ℕ) (x : H Λ (bdSC j G).X₁ (n + 1))
    (hx : Hmap Λ (bdSC j G).f (n + 1) x = 0) : ∃ z : H Λ (bdQ j G) n, bdδ j G n z = x :=
  Abelian.Ext.covariant_sequence_exact₁ _ (bd_shortExact j G) x hx rfl

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_EtCompact_RelVa =====
section

/-!
# S4-EtCompact, O9c assembly A7a (RelVa): evaluation lemmas, `v` is a unit

* `h0Eval_mk₀`, `h0Eval_Hmap_mk₀`, `vS_isUnit`, `h0Push_mk₀`, `bdδ_toQ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
/-- `bdδ ∘ toQ = 0`. -/
theorem bdδ_toQ (y : H Λ ((push j Λ).obj G) 0) : bdδ j G 0 (toQ j G 0 y) = 0 := by
  show (y.comp (Ext.mk₀ (bdSC j G).g) (add_zero 0)).comp (bd_shortExact j G).extClass rfl = 0
  rw [Ext.comp_assoc_of_second_deg_zero, (bd_shortExact j G).comp_extClass, Ext.comp_zero]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelIso2 =====
section

/-!
# S4-EtCompact, O9c assembly A7g (RelIso2): lifting lemmas for surjectivity

* `sq2_pre`, `toQ_one_eq_zero`, `exists_phi_sub`.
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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

variable [IsNoetherianRing A]

omit [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] in
theorem toQ_one_eq_zero (hη : P1.genPt k ∈ Set.range j) (a : H Λ ((push j Λ).obj G) 1) : toQ j G 1 a = 0 :=
  CurveHn.P1.bdQ_acyclic j hη G 0 _

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtPi1Geo_LpsiTr =====
section

/-!
# S4-EtPi1Geo, G11 (LpsiTr): LPSI-CMP (ii), Artin-Schreier over `k' ⊇ 𝔽_q` is the trace

`A` a `k'`-algebra (`𝔽_q ⊆ k'` finite, compatible towers), `y` a root of `X^{q'} - X + f` (Katz's sign
`y - y^{q'} = f`): `z := Σ_{i < [k':𝔽_q]} y^{q^i}` is a root of `X^q - X + f` (`zU_mem_rootSet`) and
`σ z - z = Tr_{k'/𝔽_q}(σ y - y)`, so **`asVal_trace`**: `asVal_{𝔽_q} f σ = Tr (asVal_{k'} f σ)` and
**`lpsi_trace`**: `lpsi ψ f = lpsi (ψ ∘ Tr) f`; `traceChar_ne_one`: `ψ ∘ Tr ≠ 1` for `ψ ≠ 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial ArtinSchreier

noncomputable section

section LpsiTr

variable (Fq k' : Type) [Field Fq] [Fintype Fq] [Field k'] [Fintype k'] [Algebra Fq k']

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra k' A] [Algebra k' K] [IsScalarTower k' A K]
  [Algebra Fq A] [Algebra Fq K] [IsScalarTower Fq A K] [IsScalarTower Fq k' K]

/-- `z = Σ_{i < [k':𝔽_q]} y^{q^i}` for the root `y` of `f` over `k'`. -/
def zU (f : A) : maxUnram A K :=
  ∑ i ∈ Finset.range (Module.finrank Fq k'), asRootU k' A K f ^ Fintype.card Fq ^ i

omit [Algebra Fq A] [Algebra Fq K] [IsScalarTower Fq A K] [IsScalarTower Fq k' K] in
theorem coe_zU (f : A) : (zU Fq k' A K f : AlgebraicClosure K) =
    ∑ i ∈ Finset.range (Module.finrank Fq k'), asRoot k' A K f ^ Fintype.card Fq ^ i := by
  simp [zU, coe_asRootU]

omit [IsScalarTower Fq k' K] in
theorem zU_mem_rootSet (f : A) :
    (zU Fq k' A K f : AlgebraicClosure K) ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K) := by
  apply mem_rootSet_of_pow_card
  have hy := root_pow_card k' A K (asRoot_mem k' A K f)
  rw [Module.card_eq_pow_finrank (K := Fq) (V := k')] at hy
  rw [coe_zU, sum_pow_card Fq]
  have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, (asRoot k' A K f ^ Fintype.card Fq ^ i) ^ Fintype.card Fq =
      ∑ i ∈ Finset.range n, asRoot k' A K f ^ Fintype.card Fq ^ i +
        asRoot k' A K f ^ Fintype.card Fq ^ n - asRoot k' A K f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← pow_mul, ← pow_succ]; ring
  rw [hs, hy]
  ring

end LpsiTr

end

end EtPi1Geo
end RamanujanPetersson


end


