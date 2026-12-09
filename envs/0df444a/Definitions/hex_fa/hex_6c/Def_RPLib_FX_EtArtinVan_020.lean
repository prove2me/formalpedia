-- Prove2me | Definitions.hex_fa.hex_6c.Def_RPLib_FX_EtArtinVan_020
-- name    : RPLib_FX_EtArtinVan_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:36:12.286476+00:00
-- url     : https://prove2.me/theorems/fa6c033a-5c39-562a-bb33-605148f097c4
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 020
-- statement:
--   File 020 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
--   * `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
--   * `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
--   * `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
--   * `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
--   * `S4.Def_RP_EtCompact_PtSub2`: S4-EtCompact, A3: `H¹(H, (I/F)_x̄) = 0` and lifting `H`-fixed elements (`H` open in `Gal x0`)
--   * `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
--   * `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
--   * `S4.Def_RP_EtArtinVan_Lisse1`: S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_01.hex_e1.Def_RPLib_FX_EtArtinVan_019

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 020

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_GalFV`: S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`
* `S4.Def_RP_EtSheaves_GalGen`: S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`
* `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtCompact_GlobQ`: S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)
* `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
* `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
* `S4.Def_RP_EtCompact_PtSub2`: S4-EtCompact, A3: `H¹(H, (I/F)_x̄) = 0` and lifting `H`-fixed elements (`H` open in `Gal x0`)
* `S4.Def_RP_EtCompact_GenStalk`: S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point
* `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
* `S4.Def_RP_EtArtinVan_Lisse1`: S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_GalFV =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-c): the Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`

Every geometric point `s` of `X = Spec A` lifts to `Y = Spec B` (`exists_lift`); for a lift `l`, the stalk of `F_V`
at `s` is `V` (`stalkFVAt`), an automorphism `τ` of `Spec Ω` over `X` moves `l` by a unique `actOfL τ ∈ G`
(`actOfL_eq_iff`, multiplicative: `actOfL_comp`) and acts on the stalk by `ρ (actOfL τ)` (`stalkAut_stalkFVAt`).
At `x̄ = geomPtAt x` this gives a hom `galFV : Gal(κ(x)^sep/κ(x)) →* G` with open kernel (`isOpen_ker_galFV`, via
the regular representation and discreteness of stalks), and the Galois representation on `(F_V)_x̄` is
`ρ ∘ galFV` (`galRep_FV`, `stalkFVAt_galRep`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

section Act

end Act

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V] (ρ : Representation Λ C.G V)

theorem stalkAut_stalkFVAt_mk (Ω : Type) [Field Ω] [IsSepClosed Ω] (pt : Spec (CommRingCat.of Ω) ⟶ SX A)
    (l : Spec (CommRingCat.of Ω) ⟶ SY C) (hl : l ≫ pr C = pt)
    (τ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω)) (hτ : τ ≫ pt = pt) (v : V) :
    (((GeomPt.mk Ω pt).stalkAut Λ τ hτ).app (FV C Λ ρ)).hom ((stalkFVAt Λ ρ (GeomPt.mk Ω pt) l hl).inv.hom v) =
      (stalkFVAt Λ ρ (GeomPt.mk Ω pt) l hl).inv.hom (ρ (actOfL (GeomPt.mk Ω pt) l hl τ hτ) v) := by
  subst hl
  exact stalkAut_stalkFV Λ ρ (liftPt (GeomPt.mk Ω (l ≫ pr C)) l) τ hτ v

/-- **Equivariance at any geometric point**: `τ` over `X` acts on `(F_V)_s` by `ρ (actOfL τ)`. -/
theorem stalkAut_stalkFVAt (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt)
    (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt) (v : V) :
    ((s.stalkAut Λ τ hτ).app (FV C Λ ρ)).hom ((stalkFVAt Λ ρ s l hl).inv.hom v) =
      (stalkFVAt Λ ρ s l hl).inv.hom (ρ (actOfL s l hl τ hτ) v) :=
  stalkAut_stalkFVAt_mk Λ ρ s.Ω s.pt l hl τ hτ v

/-- **The Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`** (inverse form). -/
theorem galRep_FV (x : SX A) (l : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ SY C)
    (hl : l ≫ pr C = (geomPtAt x).pt) (σ : Gal x) (v : V) :
    galRep Λ (FV C Λ ρ) x σ ((stalkFVAt Λ ρ (geomPtAt x) l hl).inv.hom v) =
      (stalkFVAt Λ ρ (geomPtAt x) l hl).inv.hom (ρ (galFV x l hl σ) v) :=
  stalkAut_stalkFVAt Λ ρ (geomPtAt x) l hl (galSpec x σ) (galSpec_comp x σ) v

/-- **The Galois representation on `(F_V)_x̄` is `ρ ∘ galFV`**: `e (σ • w) = ρ (galFV σ) (e w)`. -/
theorem stalkFVAt_galRep (x : SX A) (l : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ SY C)
    (hl : l ≫ pr C = (geomPtAt x).pt) (σ : Gal x) (w : stalk Λ (FV C Λ ρ) x) :
    (stalkFVAt Λ ρ (geomPtAt x) l hl).hom.hom (galRep Λ (FV C Λ ρ) x σ w) =
      ρ (galFV x l hl σ) ((stalkFVAt Λ ρ (geomPtAt x) l hl).hom.hom w) :=
  iso_conj Λ (stalkFVAt Λ ρ (geomPtAt x) l hl) (galRep Λ (FV C Λ ρ) x σ) (ρ (galFV x l hl σ))
    (galRep_FV Λ ρ x l hl σ) w

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_GalGen =====
section

/-!
# S4-EtSheaves, part O10d-2(iv-c), generic point: `galFV` is `π₁ ↠ Gal(L/K)` after `genToPi1`

For a finite Galois subextension `L ⊆ K_U` unramified over `A` and its cover `C = coverOf L`
(`B` = integral closure of `A` in `L`, `G = Gal(L/K)`), restriction is a hom `resL : π₁ = Gal(K_U/K) →* G`
(`resL_spec`). The embedding `K_U → κ(η)^sep` of `GenBr` gives a lift `lGen : Spec κ(η)^sep → Spec B` of the
generic geometric point `η̄` (`hlGen`), and for it `galFV = resL ∘ genToPi1` (`galFV_gen`). Hence the Galois
representation on `(F_V)_η̄` is `ρ ∘ resL ∘ genToPi1` (`stalkFVGen_galRep`): it factors through `π₁`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]
  (ρ : Representation Λ (coverOf A K L hL).G V)

/-- **The Galois representation on `(F_V)_η̄` is `ρ ∘ resL ∘ genToPi1`.** -/
theorem stalkFVGen_galRep (σ : Gal (genPt A)) (w : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A)) :
    (stalkFVAt Λ ρ (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).hom.hom
        (galRep Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) σ w) =
      ρ (resL A K L hL (genToPi1 A K σ))
        ((stalkFVAt Λ ρ (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).hom.hom w) := by
  rw [stalkFVAt_galRep, galFV_gen]

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtSheaves_GalSurj =====
section

/-!
# S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf

For `π₁ = Pi1 A K = Gal(K_U/K)` and a finite unramified Galois `L ⊆ K_U` with cover `C = coverOf L`:
* `resL_surjective`, `isOpen_ker_resL`: restriction `resL : π₁ ↠ Gal(L/K)` is onto with open kernel;
* `exists_resL_ker_le`: every open subgroup of `π₁` contains `ker resL` for some such `L`;
* `factorRep`: a representation `ρ'` of `π₁` with `ker resL ≤ ker ρ'` factors as `ρ ∘ resL` (`factorRep_resL`);
* `isOpen_ker_piRep`: for every `G`-module `V`, the `π₁`-representation `ρ ∘ resL` has open kernel;
* **`exists_lisse_of_rep`**: a representation of `π₁` on a finite `Λ`-module with open kernel is, up to
  isomorphism of the stalk, the Galois representation on the generic stalk `(F_V)_η̄` of the lisse sheaf `F_V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]

variable {A K} (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

variable (A K)

/-- **Essential surjectivity at the generic fibre.** A representation `ρ'` of `π₁ = Pi1 A K` on a finite
`Λ`-module `V` with open kernel factors as `ρ ∘ resL` through a finite unramified Galois `Gal(L/K)`, the sheaf
`F_V` of `coverOf L` is lisse, and its generic stalk is `V` with Galois action `ρ' ∘ genToPi1`. -/
theorem exists_lisse_of_rep [Module.Finite Λ V] (ρ' : Representation Λ (Pi1 A K) V)
    (hρ : IsOpen (ρ'.ker : Set (Pi1 A K))) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
      (ρ : Representation Λ (coverOf A K L hL).G V),
      piRep L hL Λ ρ = ρ' ∧ IsLisse Λ (FV (coverOf A K L hL) Λ ρ) ∧
      ∃ e : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) ≅ ModuleCat.of Λ V,
        ∀ (σ : Gal (genPt A)) (w : stalk Λ (FV (coverOf A K L hL) Λ ρ) (genPt A)),
          e.hom.hom (galRep Λ (FV (coverOf A K L hL) Λ ρ) (genPt A) σ w) =
            ρ' (genToPi1 A K σ) (e.hom.hom w) := by
  obtain ⟨L, hL, hk⟩ := exists_resL_ker_le A K ρ'.ker hρ
  refine ⟨L, hL, factorRep L hL Λ ρ' hk, factorRep_comp L hL Λ ρ' hk, isLisse_FV Λ _,
    stalkFVAt Λ _ (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL), fun σ w => ?_⟩
  rw [stalkFVGen_galRep, factorRep_resL]

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtCompact_SgUnit =====
section

/-!
# S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)

For `g : Y ⟶ X` and a `Λ`-module `M`, `uC g M : M_X ⟶ g_* M_Y` is the sheafified map sending a constant section `m`
over `V` to the constant section `m` over `V ×_X Y` (`uC_constUnit`).
* `mono_uC`: it is a monomorphism when every nonempty etale `V` has nonempty `V ×_X Y` (constant sections over a
  nonempty object are injective, `constUnit_injective`, and every section is locally constant);
* `epi_uC`: it is an epimorphism when every point of every etale `V` has an etale neighbourhood `V'` with
  `V' ×_X Y` having at most one point (every section of `M_Y` over such an object is constant, `eq_constUnit`);
* **`isIso_uC_genPt`**, **`unitIsoPush`**: for `A` a noetherian integrally closed domain, `U = Spec A`, `η` its
  generic point and `g = Spec κ(η) ⟶ U`: `Λ_U ≅ g_* Λ_η` (charts with one generic point, `ChartSch.hChart`, and
  `g` a preimmersion, so `V ×_U Spec κ(η) ↪ V`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

namespace SgUnit

universe u

section General

end General

section Spec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

variable {Λ : Type} [CommRing Λ]

theorem unitIsoPush_hom : (unitIsoPush A (Λ := Λ)).hom = uC (gη A) (ModuleCat.of Λ Λ) := rfl

end Spec

end SgUnit

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_EssSurj =====
section

/-!
# S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations

`A` is a noetherian integrally closed domain with fraction field `K`, `η` the generic point of `Spec A`.
* `full`: every Galois-equivariant map of generic stalks `F_η̄ → G_η̄` (`G` lisse) is the stalk of a sheaf map;
* `fibRep`: the Galois action on the generic stalk of a lisse `F` factors through `π₁ = Pi1 A K`, with open kernel
  (`isOpen_ker_fibRep`);
* `nonempty_iso_of_stalk`: lisse sheaves with equivariantly isomorphic generic stalks are isomorphic;
* **`essSurj`**: every lisse `F` is isomorphic to the sheaf `F_V` of its fibre representation `V = F_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.EssSurj

open GenBr TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

section Full

end Full

section Rep

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- The fibre representation has open kernel. -/
theorem isOpen_ker_fibRep (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : IsLisse Λ F) :
    IsOpen ((fibRep A K F hF).ker : Set (Pi1 A K)) := by
  let H := (galRep Λ F (genPt A)).ker
  have hH : IsOpen (H : Set (Gal (genPt A))) := isOpen_ker_galRep hF (genPt A)
  have hk : (genToPi1 A K).ker ≤ H := fun σ hσ =>
    MonoidHom.mem_ker.2 ((UnramMain.galRep_unram A K F hF σ (MonoidHom.mem_ker.1 hσ)).trans rfl)
  have : T2Space (Pi1 A K) := krullTopology_t2
  have : Finite (Gal (genPt A) ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient (H := H)
  have : (H.map (genToPi1 A K)).FiniteIndex :=
    ⟨by rw [H.index_map_eq (genToPi1_surjective A K) hk]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  refine Subgroup.isOpen_mono (fun τ hτ => ?_) (Subgroup.isOpen_of_isClosed_of_finiteIndex (H.map (genToPi1 A K)) ?_)
  · obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 hτ
    rw [MonoidHom.mem_ker, fibRep_genToPi1]
    exact MonoidHom.mem_ker.1 hσ
  · rw [Subgroup.coe_map]
    exact ((H.isClosed_of_isOpen hH).isCompact.image (genToPi1_continuous A K)).isClosed

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

end

end

-- ===== S4.Def_RP_EtCompact_GlobQ =====
section

/-!
# S4-EtCompact, part 54: the global Kummer section at a closed point (F7c of plan v5)

`A` a domain, `g = gen A`, `Ω = κ(η)^sep`, `ι : Ns ⟶ I`, `p : I ⟶ Q` on `Spec κ(η)` with `ι ≫ p = 0`, exact on
stalks, `I` injective, `Gal` trivial on `Ns_x̄`, `d • Ns_x̄ = 0`, `d` a unit of `A`, `ζ ∈ Ω` a primitive `d`-th root
fixed by `Gal`. For `π ≠ 0` in `A` and `r ∈ Ns_x̄`:

* `ϖ ^ d = π`, the character `σ ↦ (dlog(σϖ/ϖ)).val • r` (additive, open kernel), its twist lift `m ∈ I_x̄`;
* `alpha y₀ : Λ_Y ⟶ Q` (stalk `1 ↦ y₀` for a fixed `y₀`), `aMap y₀ := uC g ≫ g_* alpha : Λ_{Spec A} ⟶ g_* Q`;
* **`exists_globQ`**: a global `a : Λ ⟶ g_* Q` whose germs are all `p m`, and `a ≫ c` vanishes near every point of
  `D(π)` for every `c` killing `g_* p` (local triviality over `A[1/π]` with the unit `π`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GlobQ

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer
  RamanujanPetersson.EtCompact.LT

section Char

end Char

variable (A : Type) [CommRing A] [IsDomain A]

section Alpha

variable {Λ : Type} [CommRing Λ] {Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))}

theorem alpha_stalk (y₀ : stalk Λ Q (x0 A)) (hy : ∀ σ, galRep Λ Q (x0 A) σ y₀ = y₀) :
    (((geomPtAt (x0 A)).stalkF Λ).map (alpha A y₀ hy)).hom (oneStalk Λ (x0 A)) = y₀ := by
  have hs := congrArg Subtype.val ((specField_homEquiv (x0 A) Λ (unitSh Λ _) Q).apply_symm_apply
    ⟨(LinearMap.toSpanSingleton Λ _ y₀) ∘ₗ (constStalkIso Λ (geomPtAt (x0 A)) (ModuleCat.of Λ Λ)).hom.hom,
      fun σ => by
        rw [galRep_unitSh, LinearMap.comp_id]
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.map_smul, hy]⟩)
  rw [specField_homEquiv_apply] at hs
  have h1 : (constStalkIso Λ (geomPtAt (x0 A)) (ModuleCat.of Λ Λ)).hom.hom (oneStalk Λ (x0 A)) = (1 : Λ) := by
    show ((constStalkIso Λ (geomPtAt (x0 A)) (ModuleCat.of Λ Λ)).inv ≫
      (constStalkIso Λ (geomPtAt (x0 A)) (ModuleCat.of Λ Λ)).hom).hom (1 : Λ) = (1 : Λ)
    rw [Iso.inv_hom_id]
    rfl
  rw [alpha, hs, LinearMap.comp_apply, h1, LinearMap.toSpanSingleton_apply, one_smul]

/-- The global section map `Λ_{Spec A} ⟶ g_* Λ_Y ⟶ g_* Q`. -/
def aMap (y₀ : stalk Λ Q (x0 A)) (hy : ∀ σ, galRep Λ Q (x0 A) σ y₀ = y₀) :
    unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q :=
  SgUnit.uC (gen A) (ModuleCat.of Λ Λ) ≫ (push (gen A) Λ).map (alpha A y₀ hy)

theorem sc_aMap (y₀ : stalk Λ Q (x0 A)) (hy : ∀ σ, galRep Λ Q (x0 A) σ y₀ = y₀) (V : (Spec (CommRingCat.of A)).Etale) :
    Supp.sc (aMap A y₀ hy) V = Supp.sc (alpha A y₀ hy) ((etPull (gen A)).obj V) := by
  rw [aMap, Supp.sc_comp, Supp.sc, Supp.sc, SgUnit.uC_constUnit]
  rfl

end Alpha

section Main

end Main

end RamanujanPetersson.EtCompact.GlobQ

end

end

-- ===== S4.Def_RP_EtSheaves_FVMap =====
section

/-!
# S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms

* `eqShMap`: a map `φ : S ⟶ S'` intertwining `a, b` with `a', b'` restricts to the equaliser subsheaves.
* `cMap f : V_X ⟶ W_X` (constant sheaf map), `cMap_constUnit`; `sMap f : SV V ⟶ SV W`.
* `FVMap f hf : F_V ⟶ F_W` for a `G`-equivariant `f : V →ₗ W`; `eT_FVMap`, `FVMap_unitFV`.
* `stalkFV_FVMap`, `stalkFVAt_FVMap`, `stalkFVAt_FVMap_hom`: under `stalkFVAt`, the stalk map of `FVMap f` is `f`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section EqMap

universe u

end EqMap

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]

variable (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W) (f : V →ₗ[Λ] W)
  (hf : ∀ g : C.G, f ∘ₗ ρV g = ρW g ∘ₗ f)

/-- **Under `stalkFVAt`, the stalk map of `FVMap f` is `f`** (any geometric point with a lift). -/
theorem stalkFVAt_FVMap (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt)
    (v : V) :
    ((s.stalkF Λ).map (FVMap Λ ρV ρW f hf)).hom ((stalkFVAt Λ ρV s l hl).inv.hom v) =
      (stalkFVAt Λ ρW s l hl).inv.hom (f v) :=
  stalkFVAt_FVMap_mk Λ ρV ρW f hf s.Ω s.pt l hl v

theorem stalkFVAt_FVMap_hom (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C)
    (hl : l ≫ pr C = s.pt) (w : (s.stalkF Λ).obj (FV C Λ ρV)) :
    (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map (FVMap Λ ρV ρW f hf)).hom w) =
      f ((stalkFVAt Λ ρV s l hl).hom.hom w) := by
  conv_lhs => rw [← iso_hom_inv_apply Λ (stalkFVAt Λ ρV s l hl) w]
  rw [stalkFVAt_FVMap, iso_inv_hom_apply]

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_Cartan =====
section

/-!
# S4-EtCompact: Cartan's lemma (O8c (B), file C5b)

**`H_eq_zero_of_cechExact`**: on an affine scheme `Y`, an etale sheaf `F` that is Cech-exact on surjective arrows
between affine etale objects (`CechExact Λ F`) has `H^(n+1)(Y, F) = 0` for all `n`.

Proof: embed `F` into the injective, Cech-exact sheaf `god Λ F`; the quotient `Q` is Cech-exact (`cechExact_X₃`), global
sections of `god Λ F → Q` are surjective (`sections_surj`), so `H¹(F) = 0`, and `H^(n+2)(F) ≅ H^(n+1)(Q)`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- **Cartan's lemma**: a Cech-exact etale sheaf on an affine scheme has no higher cohomology. -/
theorem H_eq_zero_of_cechExact [IsAffine Y] (n : ℕ) :
    ∀ F : EtSh Λ Y, CechExact Λ F → ∀ e : H Λ F (n + 1), e = 0 := by
  have hT : IsTerminal (etId Y) := IsTerminal.ofUniqueHom
    (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _))
    (fun V m => MorphismProperty.Over.Hom.ext ((Category.comp_id m.left).symm.trans (MorphismProperty.Over.w m)))
  have : IsAffine (etId Y).left := inferInstanceAs (IsAffine Y)
  induction n with
  | zero =>
    intro F hF e
    have hE := godSC_shortExact F
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hE e (Ext.eq_zero_of_injective _)
      (show 0 + 1 = 0 + 1 from rfl)
    obtain ⟨a, ha⟩ := lift_unit hT (godSC Λ F).g (sections_surj hE hF (etId Y)) (Ext.homEquiv₀ x₃)
    have hx : x₃ = (Ext.mk₀ a).comp (Ext.mk₀ (godSC Λ F).g) (zero_add 0) := by
      rw [Ext.mk₀_comp_mk₀, ha, Ext.mk₀_homEquiv₀_apply]
    rw [hx, Ext.comp_assoc_of_second_deg_zero, hE.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro F hF e
    have hE := godSC_shortExact F
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hE e (Ext.eq_zero_of_injective _)
      (show n + 1 + 1 = n + 1 + 1 from rfl)
    rw [ih _ (cechExact_X₃ hE hF (cechExact_god F)) x₃, Ext.zero_comp]

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_PtSub2 =====
section

/-!
# S4-EtCompact, A3: `H¹(H, (I/F)_x̄) = 0` and lifting `H`-fixed elements (`H` open in `Gal x0`)

* **`coboundary_of_coker_sub`**: `H`-cocycles in `(I/F)_x̄` are coboundaries when `H²(H, F_x̄) = 0`
  (`H`-version of `PtCd.coboundary_of_coker`, using `coboundary_of_injective_sub`);
* **`lift_fixed_sub`**: an `H`-fixed element of `(I/N)_x̄` lifts to an `H`-fixed element of `I_x̄` when
  `H`-cocycles in `N_x̄` are coboundaries.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSub

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- **`H`-cocycles in `(I/F)_x̄` are coboundaries** when `H²(H, F_x̄) = 0`. -/
theorem coboundary_of_coker_sub (F : EtSh Λ X) (H : Subgroup (Gal x0)) (hH : IsOpen (H : Set (Gal x0)))
    (hF : PtH2Sub x0 H F) {c : H → stalk Λ (cokernel (Injective.ι F)) x0}
    (hc : IsCocycle ((galRep Λ (cokernel (Injective.ι F)) x0).comp H.subtype) c) (hcl : IsLocallyConstant c) :
    ∃ m₀, ∀ g : H, c g = galRep Λ (cokernel (Injective.ι F)) x0 g m₀ - m₀ := by
  set ρQ := galRep Λ (cokernel (Injective.ι F)) x0
  set ρI := galRep Λ (Injective.under F) x0
  set ρF := galRep Λ F x0
  set ι := (((geomPtAt x0).stalkF Λ).map (Injective.ι F)).hom
  set π := (((geomPtAt x0).stalkF Λ).map (cokernel.π (Injective.ι F))).hom
  have hc' : ∀ g h : H, c (g * h) = c g + ρQ g (c h) := hc
  have hP := injPres_shortExact F
  have hinj : Function.Injective ι :=
    (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ _).1 hP.mono_f x0)
  have hsurj : Function.Surjective π :=
    (ModuleCat.epi_iff_surjective _).1 ((epi_iff_stalk Λ _).1 hP.epi_g x0)
  have hex : LinearMap.ker π ≤ LinearMap.range ι := by
    have := (exact_iff_stalk Λ _).1 hP.exact x0
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at this
    exact this
  have hπι : ∀ y, π (ι y) = 0 := fun y => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← CategoryTheory.Functor.map_comp, cokernel.condition,
      CategoryTheory.Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hιeq : ∀ g y, ι (ρF g y) = ρI g (ι y) := fun g y =>
    LinearMap.congr_fun (galRep_natural Λ (Injective.ι F) x0 g) y
  have hπeq : ∀ g y, π (ρI g y) = ρQ g (π y) := fun g y =>
    LinearMap.congr_fun (galRep_natural Λ (cokernel.π (Injective.ι F)) x0 g) y
  obtain ⟨b, hbπ, hbl⟩ : ∃ b : H → stalk Λ (Injective.under F) x0, (∀ g, π (b g) = c g) ∧
      IsLocallyConstant b :=
    ⟨fun g => Function.surjInv hsurj (c g), fun g => Function.surjInv_eq hsurj _,
      by exact hcl.comp (Function.surjInv hsurj)⟩
  have hρI := galRep_isDiscrete x0 (Injective.under F)
  have hf2l : IsLocallyConstant fun p : H × H => ρI p.1 (b p.2) - b (p.1 * p.2) + b p.1 := by
    have h1 : IsLocallyConstant fun p : H × H => ρI p.1 (b p.2) :=
      hρI.lc_apply (continuous_subtype_val.comp continuous_fst) (hbl.comp_continuous continuous_snd)
    have h2 : IsLocallyConstant fun p : H × H => b (p.1 * p.2) := hbl.comp_continuous continuous_mul
    have h3 : IsLocallyConstant fun p : H × H => b p.1 := hbl.comp_continuous continuous_fst
    exact (h1.comp₂ h2 (· - ·)).comp₂ h3 (· + ·)
  have hmem : ∀ p : H × H, ∃ y, ι y = ρI p.1 (b p.2) - b (p.1 * p.2) + b p.1 := by
    intro p
    refine LinearMap.mem_range.1 (hex (LinearMap.mem_ker.2 ?_))
    rw [map_add, map_sub, hπeq, hbπ, hbπ, hbπ, hc' p.1 p.2]
    abel
  choose f' hf' using hmem
  have hf'l : IsLocallyConstant f' := by
    refine IsLocallyConstant.desc f' ι ?_ hinj
    have : (⇑ι ∘ f') = fun p : H × H => ρI p.1 (b p.2) - b (p.1 * p.2) + b p.1 := funext hf'
    rw [this]
    exact hf2l
  have hf'c : ∀ g h j : H, f' (g * h, j) + f' (g, h) = ρF g (f' (h, j)) + f' (g, h * j) := by
    intro g h j
    apply hinj
    rw [map_add, map_add, hιeq, hf', hf', hf', hf']
    simp only [map_add, map_sub, Subgroup.coe_mul, map_mul, Module.End.mul_apply, mul_assoc]
    abel
  obtain ⟨a, hal, ha⟩ := hF f' hf'l hf'c
  have hb'c : IsCocycle (ρI.comp H.subtype) (fun g => b g - ι (a g)) := by
    intro g h
    have e1 := hf' (g, h)
    rw [ha g h, map_add, map_sub, hιeq] at e1
    show b (g * h) - ι (a (g * h)) = b g - ι (a g) + ρI g (b h - ι (a h))
    rw [← sub_eq_zero, ← sub_eq_zero.2 e1]
    simp only [map_sub]
    abel
  have hb'l : IsLocallyConstant fun g : H => b g - ι (a g) := hbl.comp₂ (hal.comp ι) (· - ·)
  obtain ⟨m₀, hm₀⟩ := coboundary_of_injective_sub x0 (Injective.under F) H hH hb'c hb'l
  refine ⟨π m₀, fun g => ?_⟩
  have hm : b g - ι (a g) = ρI g m₀ - m₀ := hm₀ g
  rw [← hbπ g, ← hπeq, ← map_sub, ← hm, map_sub, hπι, sub_zero]

end RamanujanPetersson.EtCompact.PtSub

end

end

-- ===== S4.Def_RP_EtCompact_GenStalk =====
section

/-!
# S4-EtCompact, B1c: `g_*` of an epimorphism is epi at the generic geometric point

`A` an integrally closed domain, `g = gen A : Y = Spec κ(η) ⟶ U = Spec A`, `x̄0 = geomPtAt x0`, `p : I ⟶ Q` on `Y`.

* **`exists_lift_std`**: a section `q` of `Q` over `g^* Spec B` whose germ at `a` is `p(m)` lifts to `I` over
  `g^* Spec S` for an étale `A`-subalgebra `S ⊆ Ω` with `fibOf S.val ↦ a` (`S ⊇ φ_a(B)` and a finite fixing set
  of `m`, `StdSub.exists_sub`; one Galois orbit on the fibre, `GalLift.exists_lift_of_fixed`);
* **`epi_push`**: for `p` epi, `(g_* p)` is epi on the stalks at the point `comapPt g x̄0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenStalk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT
  RamanujanPetersson.EtCompact.FibMk

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]
  {I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} (p : I ⟶ Q)

/-- **B1c**: `g_* p` is epi on the stalks at `comapPt g x̄0` when `p` is epi. -/
theorem epi_push [Epi p] :
    Epi ((comapPt (gen A) (geomPtAt (x0 A))).sheafFiber.map ((push (gen A) Λ).map p)) := by
  rw [ModuleCat.epi_iff_surjective]
  intro y
  obtain ⟨W, a, q, rfl⟩ := GrothendieckTopology.Point.toPresheafFiber_jointly_surjective (A := ModuleCat.{0} Λ)
    (comapPt (gen A) (geomPtAt (x0 A))) (P := ((push (gen A) Λ).obj Q).obj) y
  let a₀ : (geomPtAt (x0 A)).point.fiber.obj ((etPull (gen A)).obj W) := a
  obtain ⟨R, _, _, _, F, r, hr⟩ := Supp.exists_affine A W (pullback.fst W.hom (gen A) (Cech.fpt (x0 A) a₀))
  obtain ⟨t, ht⟩ := etPull_exists_preimage (gen A) F r (Cech.fpt (x0 A) a₀) hr
  obtain ⟨aR, haR, -⟩ := Cech.exists_lift_fib ((etPull (gen A)).map F) (x0 A) a₀ t ht
  let qR : Q.obj.obj (op ((etPull (gen A)).obj (specEt A R))) := (Q.obj.map ((etPull (gen A)).map F).op).hom q
  have : Epi (((geomPtAt (x0 A)).stalkF Λ).map p) := inferInstance
  obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective _).1 this
    (((geomPtAt (x0 A)).point.toPresheafFiber _ aR Q.obj).hom qR)
  obtain ⟨S, hS, ψ, f, hfb, hf⟩ := exists_lift_std p R aR qR m hm
  refine ⟨((comapPt (gen A) (geomPtAt (x0 A))).toPresheafFiber (specEt A S) (fibOf S.val)
    ((push (gen A) Λ).obj I).obj).hom f, ?_⟩
  have h1 := congrArg (fun φ => φ.hom f) (GrothendieckTopology.Point.toPresheafFiber_naturality
    (comapPt (gen A) (geomPtAt (x0 A))) ((push (gen A) Λ).map p).hom (specEt A S) (fibOf S.val))
  have h2 := congrArg (fun φ => φ.hom qR) (GrothendieckTopology.Point.toPresheafFiber_w
    (Φ := comapPt (gen A) (geomPtAt (x0 A))) (specEtMap ψ) (fibOf S.val) ((push (gen A) Λ).obj Q).obj)
  have h3 := congrArg (fun φ => φ.hom q) (GrothendieckTopology.Point.toPresheafFiber_w
    (Φ := comapPt (gen A) (geomPtAt (x0 A))) F aR ((push (gen A) Λ).obj Q).obj)
  have hf' : (((push (gen A) Λ).map p).hom.app (op (specEt A S))).hom f =
      (((push (gen A) Λ).obj Q).obj.map (specEtMap ψ).op).hom qR := hf
  have hfb' : (comapPt (gen A) (geomPtAt (x0 A))).fiber.map (specEtMap ψ) (fibOf S.val) = aR := hfb
  have haR' : (comapPt (gen A) (geomPtAt (x0 A))).fiber.map F aR = a := haR
  have e1 : ((comapPt (gen A) (geomPtAt (x0 A))).sheafFiber.map ((push (gen A) Λ).map p)).hom
      (((comapPt (gen A) (geomPtAt (x0 A))).toPresheafFiber (specEt A S) (fibOf S.val)
        ((push (gen A) Λ).obj I).obj).hom f) =
      ((comapPt (gen A) (geomPtAt (x0 A))).toPresheafFiber (specEt A S) (fibOf S.val)
        ((push (gen A) Λ).obj Q).obj).hom ((((push (gen A) Λ).obj Q).obj.map (specEtMap ψ).op).hom qR) :=
    h1.trans (congrArg ((comapPt (gen A) (geomPtAt (x0 A))).toPresheafFiber (specEt A S) (fibOf S.val)
      ((push (gen A) Λ).obj Q).obj).hom hf')
  refine e1.trans (h2.trans ((congrArg (fun z => ((comapPt (gen A) (geomPtAt (x0 A))).toPresheafFiber
    (specEt A R) z ((push (gen A) Λ).obj Q).obj).hom qR) hfb').trans (h3.trans ?_)))
  exact congrArg (fun z => ((comapPt (gen A) (geomPtAt (x0 A))).toPresheafFiber W z
    ((push (gen A) Λ).obj Q).obj).hom q) haR'

end RamanujanPetersson.EtCompact.GenStalk

end

end

-- ===== S4.Def_RP_EtArtinVan_Ind =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`

`C` a finite Galois cover with group `G`, `ρ` a representation of `G` on `V`.

* `indRep`: `G` acting on `G → V` by `(σ f)(τ) = f(σ⁻¹ τ)` (`Ind_1^G Res V`);
* `normMap`: `f ↦ ∑ τ, ρ τ (f τ)`, `G`-equivariant (`normMap_comm`), `normMap (Pi.single 1 v) = v`;
* **`epi_FVMap_norm`**: `FVMap (normMap) : F_{Ind V} ⟶ F_V` is an epimorphism (stalks at every geometric point are
  `normMap` up to `stalkFVAt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V : Type} [AddCommGroup V] [Module Λ V]

variable [Fintype C.G] (ρ : Representation Λ C.G V)

/-- **The norm epimorphism `F_{Ind V} ⟶ F_V`.** -/
theorem epi_FVMap_norm : Epi (FVMap Λ (indRep (C := C) (V := V) Λ) ρ (normMap Λ ρ) (normMap_comm Λ ρ)) := by
  classical
  refine (epi_iff_stalk Λ _).2 fun x => ?_
  obtain ⟨l, hl⟩ := TorSec.exists_lift (C := C) (geomPtAt x)
  refine (ModuleCat.epi_iff_surjective _).2 fun w => ?_
  refine ⟨(stalkFVAt Λ (indRep (C := C) (V := V) Λ) (geomPtAt x) l hl).inv.hom
    (Pi.single 1 ((stalkFVAt Λ ρ (geomPtAt x) l hl).hom.hom w)), ?_⟩
  have h1 := stalkFVAt_FVMap_hom Λ (indRep (C := C) (V := V) Λ) ρ (normMap Λ ρ) (normMap_comm Λ ρ) (geomPtAt x) l hl
    ((stalkFVAt Λ (indRep (C := C) (V := V) Λ) (geomPtAt x) l hl).inv.hom
      (Pi.single 1 ((stalkFVAt Λ ρ (geomPtAt x) l hl).hom.hom w)))
  rw [iso_inv_hom_apply, normMap_single] at h1
  have h2 := congrArg (stalkFVAt Λ ρ (geomPtAt x) l hl).inv.hom h1
  rw [iso_hom_inv_apply, iso_hom_inv_apply] at h2
  exact h2

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_Lisse1 =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover

`C` a Galois cover `π : Y → X` with group `G`.

* `epi_FVMap_of_surjective`: a surjective `G`-map `V ↠ W` gives an epimorphism `F_V ⟶ F_W`;
* **`H_FV_ind_eq_zero`**: `H^n(Y, Λ) = 0` gives `H^n(X, F_{Ind Λ^ι}) = 0`
  (`F_{Ind Λ^ι} ≅ π_* π^* Λ^ι_X`, `H^n(X, π_* -) = H^n(Y, -)`, `Λ^ι_Y` split).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]

/-- A surjective `G`-map `V ↠ W` gives an epimorphism `F_V ⟶ F_W`. -/
theorem epi_FVMap_of_surjective {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
    (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W) (f : V →ₗ[Λ] W)
    (hf : ∀ g : C.G, f ∘ₗ ρV g = ρW g ∘ₗ f) (hs : Function.Surjective f) :
    Epi (FVMap Λ ρV ρW f hf) := by
  refine (epi_iff_stalk Λ _).2 fun x => ?_
  obtain ⟨l, hl⟩ := TorSec.exists_lift (C := C) (geomPtAt x)
  refine (ModuleCat.epi_iff_surjective _).2 fun w => ?_
  obtain ⟨v, hv⟩ := hs ((stalkFVAt Λ ρW (geomPtAt x) l hl).hom.hom w)
  refine ⟨(stalkFVAt Λ ρV (geomPtAt x) l hl).inv.hom v, ?_⟩
  have h1 := stalkFVAt_FVMap_hom Λ ρV ρW f hf (geomPtAt x) l hl ((stalkFVAt Λ ρV (geomPtAt x) l hl).inv.hom v)
  rw [iso_inv_hom_apply, hv] at h1
  have h2 := congrArg (stalkFVAt Λ ρW (geomPtAt x) l hl).inv.hom h1
  rw [iso_hom_inv_apply, iso_hom_inv_apply] at h2
  exact h2

/-- **The trace step**: `H^n(Y, Λ) = 0` gives `H^n(X, F_{Ind Λ^ι}) = 0`. -/
theorem H_FV_ind_eq_zero (ι : Type) [Finite ι] (n : ℕ) (h0 : ∀ e : H Λ (unitSh Λ (SY C)) n, e = 0)
    (e : H Λ (FV C Λ (indRep (C := C) (V := ι → Λ) Λ)) n) : e = 0 := by
  have h1 := H_pi_eq_zero ι n h0 (svH C Λ (ι → Λ) n (Hiso Λ (indIso (C := C) (V := ι → Λ) Λ) n e))
  have h2 : Hiso Λ (indIso (C := C) (V := ι → Λ) Λ) n e = 0 := (svH C Λ (ι → Λ) n).map_eq_zero_iff.1 h1
  exact (Hiso Λ (indIso (C := C) (V := ι → Λ) Λ) n).map_eq_zero_iff.1 h2

end RamanujanPetersson.EtArtinVan.Lisse

end

end


