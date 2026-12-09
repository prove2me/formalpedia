-- Prove2me | Definitions.hex_d8.hex_75.Def_RPLib_FX_EtPD2B_001
-- name    : RPLib_FX_EtPD2B_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:48:17.696706+00:00
-- url     : https://prove2.me/theorems/d8752f93-d786-5854-abc3-4372fb1779c0
-- title:
--   H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 001
-- statement:
--   File 001 of the library for the natural surjection from $H^4_c$ of the affine plane onto the coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
--   * `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
--   * `S4.Def_RP_EtSheaves_FVFull`: S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful
--   * `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
--   * `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
--   * `S4.Def_RP_EtArtinVan_Lisse1`: S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover
--   * `S4.Def_RP_EtArtinVan_Rng`: S4-EtArtinVan, part 1: the vanishing-range form of Leray
--   * `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--   * `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
--   * `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
--   * `S4.Def_RP_EtH2C_IsoN1`: S4-EtH2-C (S, part 6a): the quotient `q_G : G ↠ N_G` is natural in `G`
--   * `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
--   * `S4.Def_RP_EtPD2_B_Van5A`: S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`
--   * `S4.Def_RP_EtPD2_B_Iso`: S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`
--   * `S4.Def_RP_EtPD2_B_Qt`: S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`
--
--   **Formalization note.** One file of a library formalizing a natural surjection $c_G\colon H^4_c(\mathbb{A}^2_K, G) \twoheadrightarrow (G_{\bar\eta})_{\pi_1}$ for lisse étale sheaves $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on $\operatorname{Spec} K[x, y]$, $K$ algebraically closed, $\Lambda$ finite with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$: compact supports through $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1)^2}, j_! G)$), the vanishing of $H^5_c(\mathbb{A}^2_K, -)$ through the Leray sequence of the projection to $\mathbb{A}^1_K$, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^4_c(\mathbb{A}^2_K, M) \cong M$. It builds on the published libraries `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1*`, `RPLib_FX_EtLerayHcL_*`, `RPLib_FX_EtArithA_*` and `RPLib_FX_EtPD2A_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension), Exposé XVII (cohomology with proper supports) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_e8.hex_cd.Def_RPLib_FX_EtLerayHcL_001

/-!
# H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 001

Declarations of the formalization of the natural surjection c_G : H^4_c(A^2_K, G) ->> (G_η̄)_{π₁} for lisse
étale sheaves G of Λ-modules on Spec K[x, y], K algebraically closed, Λ finite with l^m Λ = 0 and l
invertible in K: the isomorphism A^2 = A^1 ×_K (A^1 ×_K K) ≅ Spec K[x, y], the vanishing of H^5_c(A^2, -)
through the Leray sequence of the projection to A^1, the canonical quotient of G onto the constant sheaf
on the coinvariants, and the trace H^4_c(A^2, M) ≅ M, re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support, proper base change and
trace libraries RPLib_FX_EtPBC*, RPLib_FX_EtP1*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtLerayHcL_*,
RPLib_FX_EtArithA_* and RPLib_FX_EtPD2A_*. Each module contributes the declarations assigned to this
file, copied verbatim with the module's own `namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_GalSurj`: S4-EtSheaves, part O10e(i): every finite continuous `π₁`-representation is the generic fibre of a lisse sheaf
* `S4.Def_RP_EtSheaves_EssSurj`: S4-EtSheaves, O10f part f: lisse sheaves on `Spec A` are their generic Galois representations
* `S4.Def_RP_EtSheaves_FVFull`: S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful
* `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
* `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
* `S4.Def_RP_EtArtinVan_Lisse1`: S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover
* `S4.Def_RP_EtArtinVan_Rng`: S4-EtArtinVan, part 1: the vanishing-range form of Leray
* `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
* `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
* `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
* `S4.Def_RP_EtH2C_IsoN1`: S4-EtH2-C (S, part 6a): the quotient `q_G : G ↠ N_G` is natural in `G`
* `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
* `S4.Def_RP_EtPD2_B_Van5A`: S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`
* `S4.Def_RP_EtPD2_B_Iso`: S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`
* `S4.Def_RP_EtPD2_B_Qt`: S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`
-/

set_option autoImplicit false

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

theorem factorRep_comp (ρ' : Representation Λ (Pi1 A K) V) (hk : (resL A K L hL).ker ≤ ρ'.ker) :
    (factorRep L hL Λ ρ' hk).comp (resL A K L hL) = ρ' :=
  MonoidHom.ext (factorRep_resL L hL Λ ρ' hk)

/-- The `π₁`-representation of `F_V` at the generic point: `ρ ∘ resL`. -/
abbrev piRep (ρ : Representation Λ (coverOf A K L hL).G V) : Representation Λ (Pi1 A K) V :=
  ρ.comp (resL A K L hL)

end RamanujanPetersson.EtSheaves.TorSec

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

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {Λ : Type} [CommRing Λ]

/-- **Lisse sheaves on `Spec A` with equivariantly isomorphic generic stalks are isomorphic.** -/
theorem nonempty_iso_of_stalk {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (σ : Gal (genPt A)) (v : stalk Λ F (genPt A)),
      e.hom.hom (galRep Λ F (genPt A) σ v) = galRep Λ G (genPt A) σ (e.hom.hom v)) :
    Nonempty (F ≅ G) := by
  have hinv : ∀ (σ : Gal (genPt A)) (w : stalk Λ G (genPt A)),
      e.inv.hom (galRep Λ G (genPt A) σ w) = galRep Λ F (genPt A) σ (e.inv.hom w) := by
    intro σ w
    have h := he σ (e.inv.hom w)
    rw [iso_inv_hom_apply] at h
    rw [← h, iso_hom_inv_apply]
  obtain ⟨φ, hφ⟩ := full A hG e.hom.hom he
  obtain ⟨ψ, hψ⟩ := full A hF e.inv.hom hinv
  let s := geomPtAt (genPt A)
  have h1 : φ ≫ ψ = 𝟙 F := stalk_faithful hF hF.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    show ((s.stalkF Λ).map ψ).hom (((s.stalkF Λ).map φ).hom v) = v
    rw [hφ, hψ]
    exact iso_hom_inv_apply Λ e v)
  have h2 : ψ ≫ φ = 𝟙 G := stalk_faithful hG hG.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    show ((s.stalkF Λ).map φ).hom (((s.stalkF Λ).map ψ).hom w) = w
    rw [hφ, hψ]
    exact iso_inv_hom_apply Λ e w)
  exact ⟨⟨φ, ψ, h1, h2⟩⟩

end Full

section Rep

end Rep

end RamanujanPetersson.EtSheaves.EssSurj

end

end

-- ===== S4.Def_RP_EtSheaves_FVFull =====
section

/-!
# S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful

* `Spec A` is connected for a domain `A` (`preconnectedSpace_SX`).
* `FV_hom_ext`: maps `F_V ⟶ F_W` (finite `V`, `W`) agreeing on one stalk (read through `stalkFVAt`) are equal.
* For `C = coverOf L` (`L` finite Galois unramified over `A`), `galFV = resL ∘ genToPi1` at the generic point is onto
  `G = Gal(L/K)` (`galFV_gen_surjective`).
* `genMap φ : V → W`, the generic-stalk map of `φ : F_V ⟶ F_W`, is `G`-equivariant (`genMap_equivariant`).
* **`FV_full`**: every `φ : F_V ⟶ F_W` is `FVMap (genMap φ)`; `genMap_FVMap`; **`homEquiv`**:
  `(F_V ⟶ F_W) ≃ {f : V →ₗ W // f G-equivariant}`; `FVMap_id`, `FVMap_comp` (functoriality).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.TorSec

open GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal genAlg genAlgSep genTower

section Ext

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
  (ρV : Representation Λ C.G V) (ρW : Representation Λ C.G W)

/-- **Maps `F_V ⟶ F_W` are determined by one stalk** (read through `stalkFVAt`). -/
theorem FV_hom_ext [Module.Finite Λ V] [Module.Finite Λ W] {φ ψ : FV C Λ ρV ⟶ FV C Λ ρW} (s : GeomPt (SX A))
    (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt)
    (h : ∀ w, (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map φ).hom w) =
      (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map ψ).hom w)) : φ = ψ :=
  stalk_faithful (isLisse_FV Λ ρV) (isLisse_FV Λ ρW).isLocConst s
    (ModuleCat.hom_ext (LinearMap.ext fun w =>
      (iso_hom_inv_apply Λ (stalkFVAt Λ ρW s l hl) _).symm.trans
        ((congrArg (stalkFVAt Λ ρW s l hl).inv.hom (h w)).trans
          (iso_hom_inv_apply Λ (stalkFVAt Λ ρW s l hl) _))))

/-- The map `V → W` induced by `φ : F_V ⟶ F_W` on the stalk at `s`, read through `stalkFVAt` at a lift `l`. -/
def fvStalkMap (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt)
    (φ : FV C Λ ρV ⟶ FV C Λ ρW) : V →ₗ[Λ] W :=
  (stalkFVAt Λ ρW s l hl).hom.hom ∘ₗ ((s.stalkF Λ).map φ).hom ∘ₗ (stalkFVAt Λ ρV s l hl).inv.hom

theorem fvStalkMap_apply (s : GeomPt (SX A)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt)
    (φ : FV C Λ ρV ⟶ FV C Λ ρW) (v : V) :
    fvStalkMap Λ ρV ρW s l hl φ v =
      (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map φ).hom ((stalkFVAt Λ ρV s l hl).inv.hom v)) :=
  (LinearMap.comp_apply _ _ v).trans
    (congrArg (stalkFVAt Λ ρW s l hl).hom.hom (LinearMap.comp_apply _ _ v))

/-- `FVMap` of the stalk map of `φ` is `φ` (any equivariance proof). -/
theorem FVMap_fvStalkMap [Module.Finite Λ V] [Module.Finite Λ W] (s : GeomPt (SX A))
    (l : Spec (CommRingCat.of s.Ω) ⟶ SY C) (hl : l ≫ pr C = s.pt) (φ : FV C Λ ρV ⟶ FV C Λ ρW)
    (h : ∀ g : C.G, fvStalkMap Λ ρV ρW s l hl φ ∘ₗ ρV g = ρW g ∘ₗ fvStalkMap Λ ρV ρW s l hl φ) :
    FVMap Λ ρV ρW (fvStalkMap Λ ρV ρW s l hl φ) h = φ :=
  FV_hom_ext Λ ρV ρW s l hl fun w =>
    (stalkFVAt_FVMap_hom Λ ρV ρW (fvStalkMap Λ ρV ρW s l hl φ) h s l hl w).trans <|
      (fvStalkMap_apply Λ ρV ρW s l hl φ ((stalkFVAt Λ ρV s l hl).hom.hom w)).trans <|
        congrArg (fun y => (stalkFVAt Λ ρW s l hl).hom.hom (((s.stalkF Λ).map φ).hom y))
          (iso_hom_inv_apply Λ (stalkFVAt Λ ρV s l hl) w)

/-- **The stalk map at `x̄` is `G`-equivariant when `galFV` is onto.** -/
theorem fvStalkMap_equivariant (x : SX A) (l : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ SY C)
    (hl : l ≫ pr C = (geomPtAt x).pt) (hs : Function.Surjective (galFV x l hl))
    (φ : FV C Λ ρV ⟶ FV C Λ ρW) (g : C.G) :
    fvStalkMap Λ ρV ρW (geomPtAt x) l hl φ ∘ₗ ρV g = ρW g ∘ₗ fvStalkMap Λ ρV ρW (geomPtAt x) l hl φ := by
  obtain ⟨σ, rfl⟩ := hs g
  refine LinearMap.ext fun v => ?_
  have h1 := galRep_FV Λ ρV x l hl σ v
  have h2 := LinearMap.congr_fun (galRep_natural Λ φ x σ) ((stalkFVAt Λ ρV (geomPtAt x) l hl).inv.hom v)
  have h2' := ((LinearMap.comp_apply _ _ _).symm.trans h2).trans (LinearMap.comp_apply _ _ _)
  have h3 := stalkFVAt_galRep Λ ρW x l hl σ
    ((((geomPtAt x).stalkF Λ).map φ).hom ((stalkFVAt Λ ρV (geomPtAt x) l hl).inv.hom v))
  exact (LinearMap.comp_apply _ _ v).trans <|
    (fvStalkMap_apply Λ ρV ρW (geomPtAt x) l hl φ _).trans <|
    (congrArg (fun u => (stalkFVAt Λ ρW (geomPtAt x) l hl).hom.hom ((((geomPtAt x).stalkF Λ).map φ).hom u))
      h1.symm).trans <|
    (congrArg (stalkFVAt Λ ρW (geomPtAt x) l hl).hom.hom h2').trans <|
    h3.trans <|
    (congrArg (ρW (galFV x l hl σ)) (fvStalkMap_apply Λ ρV ρW (geomPtAt x) l hl φ v).symm).trans
      (LinearMap.comp_apply _ _ v).symm

end Ext

section Full

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
  (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

/-- At the generic point, `galFV = resL ∘ genToPi1` is onto `G = Gal(L/K)`. -/
theorem galFV_gen_surjective :
    Function.Surjective (galFV (genPt A) (lGen A K L hL) (hlGen A K L hL)) := fun g => by
  obtain ⟨τ, rfl⟩ := resL_surjective A K L hL g
  obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
  exact ⟨σ, galFV_gen A K L hL σ⟩

variable (Λ : Type) [CommRing Λ] {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
  (ρV : Representation Λ (coverOf A K L hL).G V) (ρW : Representation Λ (coverOf A K L hL).G W)

/-- The map `V → W` induced by `φ : F_V ⟶ F_W` on generic stalks (`(F_V)_η̄ ≅ V` by `stalkFVAt`). -/
abbrev genMap (φ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW) : V →ₗ[Λ] W :=
  fvStalkMap Λ ρV ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL) φ

theorem genMap_apply (φ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW) (v : V) :
    genMap A K L hL Λ ρV ρW φ v =
      (stalkFVAt Λ ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).hom.hom
        ((((geomPtAt (genPt A)).stalkF Λ).map φ).hom
          ((stalkFVAt Λ ρV (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).inv.hom v)) :=
  (LinearMap.comp_apply _ _ v).trans
    (congrArg (stalkFVAt Λ ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).hom.hom
      (LinearMap.comp_apply _ _ v))

/-- **The generic-stalk map of `φ : F_V ⟶ F_W` is `G`-equivariant.** -/
theorem genMap_equivariant (φ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW)
    (g : (coverOf A K L hL).G) :
    genMap A K L hL Λ ρV ρW φ ∘ₗ ρV g = ρW g ∘ₗ genMap A K L hL Λ ρV ρW φ :=
  fvStalkMap_equivariant Λ ρV ρW (genPt A) (lGen A K L hL) (hlGen A K L hL)
    (galFV_gen_surjective A K L hL) φ g

/-- **`V ↦ F_V` is full**: every `φ : F_V ⟶ F_W` is `FVMap` of its generic-stalk map. -/
theorem FV_full [Module.Finite Λ V] [Module.Finite Λ W]
    (φ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW) :
    FVMap Λ ρV ρW (genMap A K L hL Λ ρV ρW φ) (genMap_equivariant A K L hL Λ ρV ρW φ) = φ :=
  FVMap_fvStalkMap Λ ρV ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL) φ
    (genMap_equivariant A K L hL Λ ρV ρW φ)

end Full

end RamanujanPetersson.EtSheaves.TorSec

end

end

-- ===== S4.Def_RP_EtCompact_HcBd =====
section

/-!
# S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`

* `StkTr.isIso_residueFieldMap`: maps surjective on stalks (closed immersions) induce isomorphisms of residue fields;
  `StkTr.mapPtIso'`, **`StkTr.isZero_push_closed`**: `(i_* G)_(i t) = 0` when `G_t = 0` (`i` a closed immersion);
* `hc_genStalk`: the generic stalk of `ι_* i_* j_! F_S` vanishes when no point of `S` lies over the generic point;
* **`Cpt.hc_add_three_eq_zero_P1`**: `H^(n+3)_c(S, F) = 0` for every compactification `c` whose ambient embeds into
  `P¹` by a closed immersion, every `S` and every `F` (`dim ≤ 1`);
* **`Cpt.hc_succ_eq_zero_P1`**: `H^(n+1)_c(S, F) = 0` when no point of `S` lies over the generic point of `P¹`
  (`dim S = 0`);
* `A1.hc_add_three_eq_zero_all`: the case `A¹ ⊆ P¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtCompact.StkTr

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **Dimension bound for curves in `P¹`**: `H^(n+3)_c(S, F) = 0` for every compactification whose ambient is a
closed subscheme of `P¹`, every `S` and every `F`. -/
theorem Cpt.hc_add_three_eq_zero_P1 {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (ι : c.P ⟶ P1 k)
    [IsClosedImmersion ι] (S : Set X) (F : EtSh Λ X) (n : ℕ) (e : c.Hc Λ S F (n + 3)) : e = 0 :=
  (closedH Λ ι _ (n + 3)).symm.injective (by
    rw [map_zero]
    exact P1.H_add_three_eq_zero_all k l hl m hΛ _ n _)

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtArith_A_FrobNat =====
section

/-!
# S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`

* `hcMapU c a n : H^n_c(X, F) →+ H^n_c(X, G)` for a sheaf map `a : F ⟶ G` (`S = univ`);
* `hcIso_natural`: `hcIso` (S4-EtPBC-B) commutes with `hcMapU`.
(Part 6b, `Def_RP_EtArith_A_FrobNatB`: `hcTr_natural`, `arithHc_natural`, `frobHc_natural`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section ExtAlg

end ExtAlg

variable {Λ : Type u} [CommRing Λ]

section Map

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable (Λ) in
/-- **`H^n_c(X, -)` on sheaf maps** (`S = univ`, through `cut univ ≅ id`). -/
def hcMapU {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) : c.Hc Λ Set.univ F n →+ c.Hc Λ Set.univ G n :=
  Hmap Λ ((c.ext Λ).map ((cutUnivIso F).hom ≫ a ≫ (cutUnivIso G).inv)) n

end Map

end RamanujanPetersson.EtArithA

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

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_Rng =====
section

/-!
# S4-EtArtinVan, part 1: the vanishing-range form of Leray

`adj : L ⊣ R` with `L` exact, `C` with enough injectives.
* **`ext_eq_zero_of_range`**: if `R^q N = 0` for all `q > a` and `Ext^p(A, M) = 0` for every `M` and
  every `p > b`, then `Ext^n(L A, N) = 0` for every `n > a + b`
  (induction on `a` by the dimension shift `N ↪ P⁰ ↠ Qc P` of S4-EtLeray).
* **`H_eq_zero_of_range`** (étale sheaves, `h : X ⟶ Y`): `R^q h_* N = 0` for `q > a` and
  cohomological dimension `≤ b` on `Y` give `H^n(X, N) = 0` for `n > a + b`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtArtinVan

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe w v v' u u'

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [EnoughInjectives C]

include adj in

/-- **Vanishing-range Leray**: `R^q N = 0` for `q > a` and `Ext^p(A, -) = 0` for `p > b` give
`Ext^n(L A, N) = 0` for `n > a + b`. -/
theorem ext_eq_zero_of_range (A : D) (b : ℕ)
    (hb : ∀ (M : D) (p : ℕ), b < p → ∀ e : Ext A M p, e = 0) :
    ∀ (a : ℕ) (N : C), (∀ q : ℕ, a < q → IsZero ((R.rightDerived q).obj N)) →
      ∀ (n : ℕ), a + b < n → ∀ e : Ext (L.obj A) N n, e = 0
  | 0, N, hN, n, hn, e => by
    obtain ⟨x, rfl⟩ := (edgeEquiv adj A N (fun q => hN (q + 1) (by omega)) n).surjective e
    rw [hb _ n (by omega) x, map_zero]
  | a + 1, N, hN, n, hn, e => by
    let P : InjectiveResolution N := injectiveResolution N
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hQ : ∀ q : ℕ, a < q → IsZero ((R.rightDerived q).obj (Qc P)) := by
      intro q hq
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact (hN (q' + 2) (by omega)).of_iso (dsIso P R q')
    obtain ⟨x, rfl⟩ := (deltaEquiv (L.obj A) P k (k + 2) rfl).surjective e
    rw [ext_eq_zero_of_range A b hb a (Qc P) hQ (k + 1) (by omega) x, map_zero]

end Generic

end RamanujanPetersson.EtArtinVan

end

end

-- ===== S4.Def_RP_EtH2C_EpiC =====
section

/-!
# S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi

`epi_toConst`: for `F` lisse on `Spec A` and `φ : F ⟶ N_X` (constant, `N` finite) with `φ_η̄` onto, `φ` is an
epimorphism (`F ≅ F_V` and `N_X ≅ F_{triv}` over one Galois cover, `FV_full`, `epi_FVMap_of_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

/-- Constant sheaves have trivial Galois action. -/
theorem galRep_const {Λ : Type} [CommRing Λ] {X : Scheme.{0}} (M : ModuleCat.{0} Λ) (x : X) (σ : Gal x) :
    galRep Λ (constSh Λ X M) x σ = LinearMap.id :=
  galRep_eq_id_of_triv (𝟙 X) (constSh Λ X M) x M (pullConst Λ (𝟙 X) M) (geomPtAt x).pt
    (Category.comp_id _) σ (galSpec_comp x σ)

theorem iso_hom_surj {Λ : Type} [CommRing Λ] {M N : ModuleCat.{0} Λ} (e : M ≅ N) :
    Function.Surjective e.hom.hom := fun y =>
  ⟨e.inv.hom y, by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id]; rfl⟩

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

theorem iso_hom_inj {M N : ModuleCat.{0} Λ} (e : M ≅ N) : Function.Injective e.hom.hom := fun a b h => by
  have h2 := congrArg e.inv.hom h
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id] at h2

/-- The Galois action on the generic stalk of `F_V` for the trivial representation is trivial. -/
theorem galRep_FV_trivN (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
    {V : Type} [AddCommGroup V] [Module Λ V] (σ : Gal (genPt A))
    (y : stalk Λ (FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G V)) (genPt A)) :
    galRep Λ (FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G V)) (genPt A) σ y = y := by
  have h := stalkFVGen_galRep A K L hL Λ (Representation.trivial Λ (coverOf A K L hL).G V) σ y
  rw [Representation.trivial_apply] at h
  exact iso_hom_inj _ h

/-- The constant sheaf `N` is `F_{triv}` over any cover in `unramSet`. The stalk isomorphisms are taken
opaquely (`Nonempty`), so the kernel never unfolds the stalk colimits under them. -/
theorem nonempty_const_iso_FV (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
    (N : ModuleCat.{0} Λ) [Module.Finite Λ N] :
    Nonempty (constSh Λ (Spec (CommRingCat.of A)) N ≅
      FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G N)) := by
  obtain ⟨e1⟩ : Nonempty (stalk Λ (constSh Λ (Spec (CommRingCat.of A)) N) (genPt A) ≅ ModuleCat.of Λ N) :=
    ⟨constStalkIso Λ (geomPtAt (genPt A)) N⟩
  obtain ⟨e2⟩ : Nonempty (stalk Λ (FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G N))
      (genPt A) ≅ ModuleCat.of Λ N) :=
    ⟨stalkFVAt Λ _ (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)⟩
  exact EssSurj.nonempty_iso_of_stalk A (isLisse_constSh N) (isLisse_FV Λ _) (e1 ≪≫ e2.symm)
    (fun σ v => by
      rw [Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        galRep_const, LinearMap.id_apply, galRep_FV_trivN])

/-- Surjectivity of `genMap` for a composite through isomorphisms. -/
theorem genMap_surjective_of_stalk {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
    (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
    (ρV : Representation Λ (coverOf A K L hL).G V) (ρW : Representation Λ (coverOf A K L hL).G W)
    (ψ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW)
    (hs : Function.Surjective (((geomPtAt (genPt A)).stalkF Λ).map ψ).hom) :
    Function.Surjective (genMap A K L hL Λ ρV ρW ψ) := by
  intro w
  obtain ⟨y, hy⟩ := hs ((stalkFVAt Λ ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).inv.hom w)
  obtain ⟨v, rfl⟩ := iso_hom_surj (stalkFVAt Λ ρV (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).symm y
  refine ⟨v, ?_⟩
  rw [genMap_apply, Iso.symm_hom] at *
  rw [hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]
  rfl

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Io1 =====
section

/-!
# S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`

`HcFun Λ` packages a `Λ`-linear functor `T` on `Λ`-modules (`map_id`, `map_comp`, `map_add`, `map_smul`) that is
onto along onto maps (`surj`) and exact in the middle at `ker g ↪ M ↠ N` (`exact`); the instance used is
`H²_c(A¹, -)` on constant sheaves (`Def_RP_EtH2C_HcFn`). For `t ∈ T(Λ)`, `iota t M m := T(1 ↦ m) t` is
`Λ`-linear and natural. If `t = tr⁻¹ 1` for `tr : T(Λ) ≃ₗ[Λ] Λ`, then `ι` is bijective on `Λ^ι` and, by
right exactness, on every finite `M` over a finite `Λ`: **`iotaEquiv`** `M ≃ₗ[Λ] T(M)` (Eilenberg-Watts).
Abstract on purpose: no sheaf cohomology types here, so the kernel checks stay cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

/-- A `Λ`-linear functor on `Λ`-modules, onto along onto maps and exact at `ker g ↪ M ↠ N`. -/
structure HcFun (Λ : Type) [CommRing Λ] where
  /-- the value on objects -/
  obj : ModuleCat.{0} Λ → Type
  [acg : ∀ M, AddCommGroup (obj M)]
  [mod : ∀ M, Module Λ (obj M)]
  /-- the value on maps -/
  map : ∀ {M N : ModuleCat.{0} Λ}, (M ⟶ N) → obj M →ₗ[Λ] obj N
  map_id : ∀ (M : ModuleCat.{0} Λ) (x : obj M), map (𝟙 M) x = x
  map_comp : ∀ {M N P : ModuleCat.{0} Λ} (f : M ⟶ N) (g : N ⟶ P) (x : obj M), map (f ≫ g) x = map g (map f x)
  map_add : ∀ {M N : ModuleCat.{0} Λ} (f g : M ⟶ N) (x : obj M), map (f + g) x = map f x + map g x
  map_smul : ∀ {M N : ModuleCat.{0} Λ} (r : Λ) (f : M ⟶ N) (x : obj M), map (r • f) x = r • map f x
  surj : ∀ {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (g : M →ₗ[Λ] N),
    Function.Surjective g → Function.Surjective (map (ModuleCat.ofHom g))
  exact : ∀ {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (g : M →ₗ[Λ] N),
    Function.Surjective g → ∀ y : obj (ModuleCat.of Λ M), map (ModuleCat.ofHom g) y = 0 →
      ∃ z : obj (ModuleCat.of Λ (LinearMap.ker g)), map (ModuleCat.ofHom (LinearMap.ker g).subtype) z = y

attribute [instance] HcFun.acg HcFun.mod

namespace HcFun

variable {Λ : Type} [CommRing Λ] (T : HcFun Λ)

theorem map_zero' {M N : ModuleCat.{0} Λ} (x : T.obj M) : T.map (0 : M ⟶ N) x = 0 := by
  have h := T.map_add (0 : M ⟶ N) 0 x
  rw [add_zero] at h
  simpa using h

theorem map_sum {ι : Type} (s : Finset ι) {M N : ModuleCat.{0} Λ} (f : ι → (M ⟶ N)) (x : T.obj M) :
    T.map (∑ i ∈ s, f i) x = ∑ i ∈ s, T.map (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero']
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, ih]

/-- **`ι_M(m) = T(1 ↦ m) t`.** -/
def iota (t : T.obj (ModuleCat.of Λ Λ)) (M : ModuleCat.{0} Λ) (m : M) : T.obj M :=
  T.map (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)) t

variable (t : T.obj (ModuleCat.of Λ Λ))

section Free

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The coordinate projections and inclusions of `Λ^ι`. -/
abbrev prj (i : ι) : ModuleCat.of Λ (ι → Λ) ⟶ ModuleCat.of Λ Λ := ModuleCat.ofHom (LinearMap.proj i)

abbrev sng (i : ι) : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ (ι → Λ) :=
  ModuleCat.ofHom (LinearMap.single Λ (fun _ : ι => Λ) i)

theorem sum_prj_sng : ∑ i, prj (Λ := Λ) ι i ≫ sng ι i = 𝟙 (ModuleCat.of Λ (ι → Λ)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
  simp [Pi.single_apply]

end Free

end HcFun

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcFn =====
section

/-!
# S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves

* `CohFun Λ C`: a `Λ`-linear functor `C → Mod_Λ` (on objects `obj`, on maps `map`) that is right exact on short
  exact sequences (`surj`, `exact`). Example: `H^n_c` with `H^{n+1}_c = 0` (`Def_RP_EtH2C_HcCo`).
* `CohFun.toHcFun T Φ`: `T ∘ Φ : Mod_Λ → Mod_Λ` is an `HcFun` for an exact `Λ`-linear `Φ`.
* The constant-sheaf functor is `Λ`-linear and exact; `cS k Λ` on `A¹_k`.
All proofs are abstract (no `H_c` types), which keeps kernel checking cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLin

universe u v w

/-- A right exact `Λ`-linear "cohomology" functor `C → Mod_Λ`, unbundled. -/
structure CohFun (Λ : Type) [CommRing Λ] (C : Type w) [Category.{v} C] [Abelian C] [Linear Λ C] where
  /-- the value on objects -/
  obj : C → Type
  [acg : ∀ F, AddCommGroup (obj F)]
  [mod : ∀ F, Module Λ (obj F)]
  /-- the value on maps -/
  map : ∀ {F G : C}, (F ⟶ G) → obj F →ₗ[Λ] obj G
  map_id : ∀ (F : C) (x : obj F), map (𝟙 F) x = x
  map_comp : ∀ {F G H : C} (a : F ⟶ G) (b : G ⟶ H) (x : obj F), map (a ≫ b) x = map b (map a x)
  map_add : ∀ {F G : C} (a b : F ⟶ G) (x : obj F), map (a + b) x = map a x + map b x
  map_smul : ∀ {F G : C} (r : Λ) (a : F ⟶ G) (x : obj F), map (r • a) x = r • map a x
  surj : ∀ {S : ShortComplex C}, S.ShortExact → Function.Surjective (map S.g)
  exact : ∀ {S : ShortComplex C}, S.ShortExact → ∀ y : obj S.X₂, map S.g y = 0 → ∃ x : obj S.X₁, map S.f x = y

attribute [instance] CohFun.acg CohFun.mod

namespace CohFun

end CohFun

section Gen

variable (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]

instance sections_linear :
    ((sheafSections X.smallEtaleTopology (ModuleCat.{u} Λ)).obj (Opposite.op (⊤_ X.Etale))).Linear Λ where
  map_smul _ _ := rfl

instance constantSheaf_linear : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).Linear Λ :=
  leftAdjoint_linear (constantSheafAdj _ _ (terminalIsTerminal (C := X.Etale)))

instance constantSheaf_preservesFiniteLimits :
    PreservesFiniteLimits (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const _ ⋙ presheafToSheaf _ _))

end Gen

section A1

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcLes =====
section

/-!
# S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps

For `S` short exact: `hcMapU_exact₂` (`H^n_c(S.X₁) → H^n_c(S.X₂) → H^n_c(S.X₃)` is exact) and
`hcMapU_surjective` (`H^n_c(S.X₂) → H^n_c(S.X₃)` is onto when `H^{n+1}_c(S.X₁) = 0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- The short complex `S` conjugated by `cut univ ≅ id`. -/
abbrev cutSC (S : ShortComplex (EtSh Λ X)) : ShortComplex (EtSh Λ X) :=
  ShortComplex.mk ((cutUnivIso S.X₁).hom ≫ S.f ≫ (cutUnivIso S.X₂).inv)
    ((cutUnivIso S.X₂).hom ≫ S.g ≫ (cutUnivIso S.X₃).inv) (by simp)

theorem cutSC_shortExact {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) :
    ((cutSC S).map (c.ext Λ)).ShortExact := by
  have e : S ≅ cutSC S := ShortComplex.isoMk (cutUnivIso S.X₁).symm (cutUnivIso S.X₂).symm
    (cutUnivIso S.X₃).symm (by simp) (by simp)
  exact (ShortComplex.shortExact_of_iso e hS).map_of_exact (c.ext Λ)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoN1 =====
section

/-!
# S4-EtH2-C (S, part 6a): the quotient `q_G : G ↠ N_G` is natural in `G`

For `φ : G ⟶ G'` between lisse sheaves on `A¹_k`, the generic stalk map of `φ` intertwines the fibre
representations (`fibRep_natural`), so it induces `coinvMapG φ : N_G ⟶ N_{G'}` on coinvariants, and
**`qG_natural`**: `q_G ≫ (coinvMapG φ)_X = φ ≫ q_{G'}` (equal generic stalks, `stalk_faithful`). Stalks of
constant sheaves are natural in the value (`constStalk_inv_natural`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact GenBr

section Const

variable {Λ : Type} [CommRing Λ]

/-- Stalks of constant sheaves are natural in the value: `(g_X)_s (c_M⁻¹ m) = c_N⁻¹ (g m)`. -/
theorem constStalk_inv_natural {X : Scheme.{0}} (t : GeomPt X) {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (m : M) :
    ((t.stalkF Λ).map ((constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).map g)).hom
      ((constStalkIso Λ t M).inv.hom m) = (constStalkIso Λ t N).inv.hom (g.hom m) := by
  rw [constMap_germ, ← constUnit_germ t N (etId X) t.top]
  exact congrArg (ModuleCat.Hom.hom (t.point.toPresheafFiber (etId X) t.top (constSh Λ X N).obj))
    (congrArg (fun η => (η.app (Opposite.op (etId X))).hom m)
      (toSheafify_naturality X.smallEtaleTopology ((Functor.const (X.Etale)ᵒᵖ).map g))).symm

end Const

section Nat

end Nat

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtOrth_Fib =====
section

/-!
# S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`

`S` noetherian, locally of finite type over `K` (algebraically closed), `A^1_S = A^1_K ×_K S` with the
compactification `A1.cptOver K gS`.
* `fibSec K gS s : A^1_K ⟶ A^1_S`, the fibre at a `K`-rational geometric point `s` (through `fibA1Iso`);
  `fibSec_fst : fibSec ≫ pr_1 = 𝟙`, `fibSec_snd : fibSec ≫ pr_2 = (_ ⟶ Spec Ω) ≫ s.pt`;
* **`isZero_rshriek_A1_of_fib`**: if `H^q_c(A^1_K, fibSec^* F) = 0` at every `K`-rational `s`, then `R^q pr_! F = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C2

section Sec

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) (s : GeomPt S)
  [IsIso (s.pt ≫ gS)]

/-- The fibre section `A^1_K ≅ (A^1_S)_s ⟶ A^1_S` at a `K`-rational geometric point `s`. -/
def fibSec : A1 K ⟶ pullback (A1.toSpecK K) gS :=
  (fibA1Iso K gS s).eX.inv ≫ cptιX (A1.cptOver K gS) s

end Sec

section Van

end Van

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtPD2_B_Van5A =====
section

/-!
# S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`

* `H_gt_two_eq_zero`: sheaves on a closed subscheme of `P^1` have no cohomology above degree `2`;
* **`A2.hc_eq_zero_of_gt`** (`A^2 = An K 2`) and `A1A1.hc_eq_zero_of_gt` (`(A1.cpt K).prod (A1.cpt K)`), from the
  generic `hc_eq_zero_of_gt` of part 1b.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLeray RamanujanPetersson.EtOrth RamanujanPetersson.EtArtinVan
  RamanujanPetersson.EtCompact.CurveHn

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include hl hΛ in
/-- Sheaves on a closed subscheme of `P^1` have no cohomology above degree `2`. -/
theorem H_gt_two_eq_zero {W : Scheme.{0}} (ι : W ⟶ P1 K) [IsClosedImmersion ι] (M : EtSh Λ W) (q : ℕ)
    (hq : 2 < q) (e : H Λ M q) : e = 0 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := by simpa [nsmul_eq_mul] using hΛ 1
  exact (closedH Λ ι M (q' + 3)).symm.injective (by
    rw [map_zero]
    exact P1.H_add_three_eq_zero_all K l hl m hΛ' _ q' _)

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Iso =====
section

/-!
# S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`

S4-EtPBC-C2's tower model `An K 2` (where `An.cpt K 2`, hence `H^*_c(A², -)`, lives) against the ring model
`Spec K[x, y] = Spec (MvPolynomial (Fin 2) K)` (S4-EtFinite's `AnP K 2`, where lisse sheaves are given):
* **`a2AlgEquiv`**: `K[x, y] ≃ₐ[K] K[X] ⊗[K] K[X]`;
* **`a2Iso : An K 2 ≅ Spec K[x, y]`** (`pullback.map` with `A¹ ×_K K ≅ A¹`, then `pullbackSpecIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtCompact

variable (K : Type) [Field K]

/-- `K[x, y] ≃ₐ[K] K[X] ⊗[K] K[X]`. -/
def a2AlgEquiv : MvPolynomial (Fin 2) K ≃ₐ[K] K[X] ⊗[K] K[X] :=
  (MvPolynomial.finSuccEquiv K 1).trans
    ((Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1))).trans (polyEquivTensor K K[X]))

theorem a1_toSpecK_eq : A1.toSpecK K = Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := by
  rw [A1.toSpecK, Polynomial.algebraMap_eq]

theorem a2_eq₁ : A1.toSpecK K ≫ 𝟙 _ = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := by
  rw [Category.comp_id, Category.id_comp, a1_toSpecK_eq]

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Qt =====
section

/-!
# S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`

S4-EtH2-C's `qG` (`Def_RP_EtH2C_Qt`, `Def_RP_EtH2C_IsoN1`) for `A¹`, restated for any noetherian integrally closed
domain `A` (used for `A = K[x, y]`): for `G` lisse on `Spec A`, `N_G := (G_η̄)_{π₁}` (`coinvA`, coinvariants of
`EssSurj.fibRep`), `qA : G ⟶ N_G` (constant sheaf) with generic stalk map `G_η̄ ↠ N_G` (`qA_stalk`, `EssSurj.full`),
* **`epi_qA`**: `q_G` is an epimorphism (S4-EtH2-C `epi_toConst`);
* **`qA_natural`**: `q_G ≫ (φ_*)_X = φ ≫ q_{G'}` for `φ : G ⟶ G'` (`coinvMapA`, `stalk_faithful`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr RamanujanPetersson.EtH2C

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

variable (Λ : Type) [CommRing Λ] in
/-- The constant-sheaf functor on `Spec A`. -/
abbrev cSA : ModuleCat.{0} Λ ⥤ EtSh Λ (Spec (CommRingCat.of A)) :=
  constantSheaf (Spec (CommRingCat.of A)).smallEtaleTopology (ModuleCat.{0} Λ)

variable (FK : Type) [Field FK] [Algebra A FK] [IsFractionRing A FK] {Λ : Type} [CommRing Λ]

/-- **`N_G := (G_η̄)_{π₁}`**, the coinvariants of the fibre representation. -/
abbrev coinvA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) : ModuleCat.{0} Λ :=
  ModuleCat.of Λ (Representation.Coinvariants (EssSurj.fibRep A FK G hG))

/-- The generic stalk map of `φ`. -/
abbrev stkA {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    stalk Λ G (genPt A) →ₗ[Λ] stalk Λ G' (genPt A) :=
  (((geomPtAt (genPt A)).stalkF Λ).map φ).hom

end RamanujanPetersson.EtPD2B

end

end


