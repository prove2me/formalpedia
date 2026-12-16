-- Prove2me | Definitions.hex_1d.hex_c9.Def_RPLib_FX_EtCupB_016
-- name    : RPLib_FX_EtCupB_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:36:50.363026+00:00
-- url     : https://prove2.me/theorems/1dc99a15-e76e-5cec-a707-7f1be5a166be
-- title:
--   Duality for the cup pairing on the affine line, library file 016
-- statement:
--   File 016 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_FVFull`: S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful
--   * `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
--   * `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
--   * `S4.Def_RP_EtH2C_Qt`: S4-EtH2-C (S, part 4): the canonical quotient `q_G : G ↠ N_G` onto the constant coinvariants
--   * `S4.Def_RP_EtH2C_IsoN1`: S4-EtH2-C (S, part 6a): the quotient `q_G : G ↠ N_G` is natural in `G`
--   * `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
--   * `S4.Def_RP_EtH2C_InfG`: S4-EtH2-C phase T (InfG): generic tame vanishing of cocycles on the kernel of inflation
--   * `S4.Def_RP_EtH2C_InfS`: S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--   * `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
--   * `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
--   * `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
--   * `S4.Def_RP_EtCupB_ExtL`: S4-EtCup-B, file 3: an extension of a lisse sheaf by a lisse sheaf is lisse (`Λ` finite)
--   * `S4.Def_RP_EtCupB_T1`: S4-EtCup-B, file 4: **an extension `0 → Λ → W → N₁ → 0` on `A¹` with zero connecting map `H¹_c(N₁) → H²_c(Λ)` splits**
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_96.hex_e5.Def_RPLib_FX_EtCupB_001
import Definitions.hex_85.hex_be.Def_RPLib_FX_EtCupB_005
import Definitions.hex_b0.hex_b6.Def_RPLib_FX_EtCupB_006
import Definitions.hex_21.hex_f6.Def_RPLib_FX_EtCupB_007
import Definitions.hex_63.hex_69.Def_RPLib_FX_EtCupB_008
import Definitions.hex_57.hex_49.Def_RPLib_FX_EtCupB_010
import Definitions.hex_26.hex_43.Def_RPLib_FX_EtCupB_014

/-!
# Duality for the cup pairing on the affine line, library file 016

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_FVFull`: S4-EtSheaves, part O10e(iii): `V ↦ F_V` is fully faithful
* `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
* `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
* `S4.Def_RP_EtH2C_Qt`: S4-EtH2-C (S, part 4): the canonical quotient `q_G : G ↠ N_G` onto the constant coinvariants
* `S4.Def_RP_EtH2C_IsoN1`: S4-EtH2-C (S, part 6a): the quotient `q_G : G ↠ N_G` is natural in `G`
* `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
* `S4.Def_RP_EtH2C_InfG`: S4-EtH2-C phase T (InfG): generic tame vanishing of cocycles on the kernel of inflation
* `S4.Def_RP_EtH2C_InfS`: S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient
* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
* `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
* `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
* `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
* `S4.Def_RP_EtCupB_ExtL`: S4-EtCup-B, file 3: an extension of a lisse sheaf by a lisse sheaf is lisse (`Λ` finite)
* `S4.Def_RP_EtCupB_T1`: S4-EtCup-B, file 4: **an extension `0 → Λ → W → N₁ → 0` on `A¹` with zero connecting map `H¹_c(N₁) → H²_c(Λ)` splits**
-/

set_option autoImplicit false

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

include K in
/-- **A map from a lisse sheaf to a finite constant sheaf, onto on the generic stalk, is an epimorphism.** -/
theorem epi_toConst {F : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (N : ModuleCat.{0} Λ)
    [Module.Finite Λ N] (φ : F ⟶ constSh Λ (Spec (CommRingCat.of A)) N)
    (hs : Function.Surjective (((geomPtAt (genPt A)).stalkF Λ).map φ).hom) : Epi φ := by
  obtain ⟨L, hL, ρ, -, ⟨E1⟩⟩ := EssSurj.essSurj A K F hF
  have : Module.Finite Λ (stalk Λ F (genPt A)) := hF.finite_stalkF _
  obtain ⟨E2⟩ := nonempty_const_iso_FV A K L hL N
  have hψ : Function.Surjective (((geomPtAt (genPt A)).stalkF Λ).map (E1.inv ≫ φ ≫ E2.hom)).hom := by
    rw [Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.coe_comp,
      LinearMap.coe_comp]
    exact ((iso_hom_surj (((geomPtAt (genPt A)).stalkF Λ).mapIso E2)).comp hs).comp
      (iso_hom_surj (((geomPtAt (genPt A)).stalkF Λ).mapIso E1.symm))
  have hepi := epi_FVMap_of_surjective Λ ρ _ _ (genMap_equivariant A K L hL Λ ρ _ (E1.inv ≫ φ ≫ E2.hom))
    (genMap_surjective_of_stalk A K L hL ρ _ _ hψ)
  rw [FV_full] at hepi
  have hq : φ = E1.hom ≫ (E1.inv ≫ φ ≫ E2.hom) ≫ E2.inv := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hq]
  infer_instance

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

namespace CohFun

end CohFun

section Gen

variable (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]

instance constantSheaf_preservesFiniteLimits :
    PreservesFiniteLimits (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const _ ⋙ presheafToSheaf _ _))

end Gen

section A1

variable (k : Type) [Field k] (Λ : Type) [CommRing Λ]

/-- The constant-sheaf functor on `A¹_k`. -/
abbrev cS : ModuleCat.{0} Λ ⥤ EtSh Λ (A1 k) := constantSheaf (A1 k).smallEtaleTopology (ModuleCat.{0} Λ)

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Qt =====
section

/-!
# S4-EtH2-C (S, part 4): the canonical quotient `q_G : G ↠ N_G` onto the constant coinvariants

For `G` lisse on `A¹_k`, `N_G := (G_η̄)_{π₁}` (`coinvG`, the coinvariants of `fibRep G`). `qG` is the unique
sheaf map `G ⟶ N_G` (constant sheaf) whose generic stalk map is `G_η̄ ↠ N_G` (`qG_stalk`; `EssSurj.full`).
**`epi_qG`**: `q_G` is an epimorphism (`epi_toConst`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (k : Type) [Field k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ : Type} [CommRing Λ]

/-- **`N_G := (G_η̄)_{π₁}`**, the coinvariants of the fibre representation. -/
abbrev coinvG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : ModuleCat.{0} Λ :=
  ModuleCat.of Λ (Representation.Coinvariants (EssSurj.fibRep k[X] FK G hG))

theorem finite_coinvG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : Module.Finite Λ (coinvG k FK G hG) := by
  have : Module.Finite Λ (stalk Λ G (genPt k[X])) := hG.finite_stalkF _
  exact Module.Finite.of_surjective _ (Representation.Coinvariants.mk_surjective _)

theorem isLisse_coinvG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : IsLisse Λ ((cS k Λ).obj (coinvG k FK G hG)) := by
  have := finite_coinvG k FK G hG
  exact isLisse_constSh (coinvG k FK G hG)

/-- The generic-stalk map `G_η̄ ↠ N_G = (N_G)_η̄`. -/
def qStalk (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) :
    stalk Λ G (genPt k[X]) →ₗ[Λ] stalk Λ ((cS k Λ).obj (coinvG k FK G hG)) (genPt k[X]) :=
  (constStalkIso Λ (geomPtAt (genPt k[X])) (coinvG k FK G hG)).inv.hom ∘ₗ
    Representation.Coinvariants.mk (EssSurj.fibRep k[X] FK G hG)

theorem qStalk_surjective (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : Function.Surjective (qStalk k FK G hG) :=
  (iso_hom_surj (constStalkIso Λ (geomPtAt (genPt k[X])) (coinvG k FK G hG)).symm).comp
    (Representation.Coinvariants.mk_surjective _)

theorem qStalk_equivariant (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) (σ : Gal (genPt k[X]))
    (v : stalk Λ G (genPt k[X])) :
    qStalk k FK G hG (galRep Λ G (genPt k[X]) σ v) =
      galRep Λ ((cS k Λ).obj (coinvG k FK G hG)) (genPt k[X]) σ (qStalk k FK G hG v) := by
  rw [galRep_const, LinearMap.id_apply, qStalk, LinearMap.comp_apply, LinearMap.comp_apply,
    ← EssSurj.fibRep_genToPi1 k[X] FK G hG σ, Representation.Coinvariants.mk_self_apply]

/-- **The canonical quotient `q_G : G ⟶ N_G`** (constant sheaf on the coinvariants). -/
def qG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : G ⟶ (cS k Λ).obj (coinvG k FK G hG) :=
  (EssSurj.full k[X] (isLisse_coinvG k FK G hG) (qStalk k FK G hG) (qStalk_equivariant k FK G hG)).choose

theorem qG_stalk (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) :
    (((geomPtAt (genPt k[X])).stalkF Λ).map (qG k FK G hG)).hom = qStalk k FK G hG :=
  (EssSurj.full k[X] (isLisse_coinvG k FK G hG) (qStalk k FK G hG) (qStalk_equivariant k FK G hG)).choose_spec

/-- **`q_G` is an epimorphism** (`epi_toConst`). -/
theorem epi_qG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) : Epi (qG k FK G hG) := by
  have := finite_coinvG k FK G hG
  refine epi_toConst k[X] FK hG (coinvG k FK G hG) (qG k FK G hG) ?_
  rw [qG_stalk]
  exact qStalk_surjective k FK G hG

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

variable (k : Type) [Field k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ : Type} [CommRing Λ]

/-- The generic stalk map of `φ`. -/
abbrev stkG {G G' : EtSh Λ (A1 k)} (φ : G ⟶ G') : stalk Λ G (genPt k[X]) →ₗ[Λ] stalk Λ G' (genPt k[X]) :=
  (((geomPtAt (genPt k[X])).stalkF Λ).map φ).hom

/-- The generic stalk map of `φ` intertwines the fibre representations. -/
theorem fibRep_natural {G G' : EtSh Λ (A1 k)} (hG : IsLisse Λ G) (hG' : IsLisse Λ G') (φ : G ⟶ G')
    (τ : Pi1 k[X] FK) (v : stalk Λ G (genPt k[X])) :
    stkG k φ (EssSurj.fibRep k[X] FK G hG τ v) = EssSurj.fibRep k[X] FK G' hG' τ (stkG k φ v) := by
  obtain ⟨σ, rfl⟩ := genToPi1_surjective k[X] FK τ
  rw [EssSurj.fibRep_genToPi1, EssSurj.fibRep_genToPi1]
  exact LinearMap.congr_fun (galRep_natural Λ φ (genPt k[X]) σ) v

/-- **`φ_* : N_G ⟶ N_{G'}`** on the coinvariants of the fibre representations. -/
def coinvMapG {G G' : EtSh Λ (A1 k)} (hG : IsLisse Λ G) (hG' : IsLisse Λ G') (φ : G ⟶ G') :
    coinvG k FK G hG ⟶ coinvG k FK G' hG' :=
  ModuleCat.ofHom (Representation.Coinvariants.lift _
    (Representation.Coinvariants.mk (EssSurj.fibRep k[X] FK G' hG') ∘ₗ stkG k φ) fun τ =>
      LinearMap.ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, fibRep_natural k FK hG hG' φ τ v,
          Representation.Coinvariants.mk_self_apply])

theorem coinvMapG_mk {G G' : EtSh Λ (A1 k)} (hG : IsLisse Λ G) (hG' : IsLisse Λ G') (φ : G ⟶ G')
    (v : stalk Λ G (genPt k[X])) :
    (coinvMapG k FK hG hG' φ).hom (Representation.Coinvariants.mk (EssSurj.fibRep k[X] FK G hG) v) =
      Representation.Coinvariants.mk (EssSurj.fibRep k[X] FK G' hG') (stkG k φ v) :=
  rfl

/-- **`q_G` is natural in `G`**: `q_G ≫ (φ_*)_X = φ ≫ q_{G'}`. -/
theorem qG_natural {G G' : EtSh Λ (A1 k)} (hG : IsLisse Λ G) (hG' : IsLisse Λ G') (φ : G ⟶ G') :
    qG k FK G hG ≫ (cS k Λ).map (coinvMapG k FK hG hG' φ) = φ ≫ qG k FK G' hG' := by
  refine stalk_faithful hG (isLisse_coinvG k FK G' hG').isLocConst (geomPtAt (genPt k[X])) ?_
  rw [Functor.map_comp, Functor.map_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, qG_stalk, qG_stalk,
    qStalk, qStalk, LinearMap.comp_apply, LinearMap.comp_apply, constStalk_inv_natural, coinvMapG_mk]

end Nat

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Tm =====
section

/-!
# S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic

Generic `Swan.LocData G L` (valuation `v`, uniformizer `ϖ`) with a field of constants `k → L` that approximates every
integral element mod `𝔭` (`hres`) and has nonnegative valuation (`hv0`):
* `uT σ = σ ϖ · ϖ⁻¹` (a unit), `tameC σ ∈ k` the constant with `v(uT σ - tameC σ) ≥ 1`;
* **`tameChar : G →* kˣ`** with **`ker_tameChar : ker = G_1`** (`G_1 = ramFn.lower 1`);
* **`isCyclic_quot_lower`**: `G ⧸ G_1` is cyclic (`[Finite G]`).
Group theory used by the inflation argument (phase T, INF):
* **`exists_pow_mul_mem`**: `D ⧸ W` cyclic, `χ : D ↠ ℤ/N` trivial on `W`, `χ d = 0` ⇒ `d = y ^ N * w`, `w ∈ W`;
* `cocycle_pow`: `c (y ^ n) = Σ_{i<n} ρ(y)^i (c y)`; `sum_range_mul_eq_zero`: geometric sums collapse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.AbsWild

section Gen

end Gen

section Grp

/-- Inhomogeneous cocycles on powers: `c (y ^ n) = Σ_{i<n} ρ(y)^i (c y)`. -/
theorem cocycle_pow {R D M : Type*} [CommRing R] [Group D] [AddCommGroup M] [Module R M]
    (ρ : Representation R D M) (c : D → M) (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) (y : D) (n : ℕ) :
    c (y ^ n) = ∑ i ∈ Finset.range n, (ρ y ^ i) (c y) := by
  induction n with
  | zero =>
    have h := hc 1 1
    rw [mul_one, map_one, Module.End.one_apply] at h
    rw [pow_zero, Finset.sum_range_zero]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | succ n ih => rw [pow_succ, hc, ih, map_pow, Finset.sum_range_succ]

end Grp

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfG =====
section

/-!
# S4-EtH2-C phase T (InfG): generic tame vanishing of cocycles on the kernel of inflation

* `cocycle_pow_of_triv`: `c (n ^ u) = u • c n` when `ρ n = 1`;
* **`cocycle_eq_zero_of_tame`**: `G` profinite, `c` a locally constant cocycle, `ρ` with open kernel, `P` pro-(unit in
  `Λ`). If `ρ n = 1` and for every open normal `V` some `n ^ u` (`u` a unit of `Λ`) lies in `V · P`, then `c n = 0`;
* **`tame_pow_mem`**: finite-level tame step. `I ⧸ K` cyclic, `χ : I ↠ ℤ/N` trivial on `K ≤ φ⁻¹ W`, `χ n = 1` and
  `|H| ∣ N u` give `φ (n ^ u) ∈ W`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W

section Coc

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  {ρ : Representation Λ G M}

/-- On an element acting trivially a cocycle is additive in powers. -/
theorem cocycle_pow_of_triv {c : G → M} (hc : IsCocycle ρ c) {n : G} (hn : ρ n = 1) (u : ℕ) :
    c (n ^ u) = u • c n := by
  rw [cocycle_pow ρ c hc n u, hn]
  simp

end Coc

section Fin

end Fin

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfS =====
section

/-!
# S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient

* **`z1_eq_zero_of_tame`**: `G` profinite, `c ∈ Z1 ρ I` (locally constant cocycle on the subgroup `I`), `ρ` with open
  kernel, `P ≤ I` pro-(unit in `Λ`). If `ρ n = 1` and every open normal `V` contains `n ^ u · π⁻¹` for a unit `u` and
  `π ∈ P`, then `c n = 0`.
* **`exists_desc`**: `I ≤ G` closed (`G` compact), `ψ : G →* H` continuous (`H` T2), `c : I → M` locally constant and
  constant on the fibres of `ψ`: it descends to a locally constant `c̄` on `I.map ψ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Van

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G] {M : Type} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M) [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Tame vanishing on a subgroup.** -/
theorem z1_eq_zero_of_tame (I : Subgroup G) {c : I → M} (hc : c ∈ Z1 ρ I) (hρ : IsOpen (ρ.ker : Set G))
    (P : Subgroup G) (hPI : P ≤ I) (hP : ProUnit Λ P) {n : I} (hn : ρ n = 1)
    (hT : ∀ V : Subgroup G, IsOpen (V : Set G) → V.Normal →
      ∃ u : ℕ, IsUnit (u : Λ) ∧ ∃ v ∈ V, ∃ π ∈ P, (n : G) ^ u = v * π) : c n = 0 := by
  obtain ⟨hcl, hcc⟩ := hc
  have hcoc : IsCocycle (ρ.comp I.subtype) c := hcc
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hcl.isOpen_fiber 0)
  have h1U : (1 : G) ∈ U := by
    have h : (1 : I) ∈ (Subtype.val ⁻¹' U : Set I) := by
      rw [hUe]
      exact hcoc.map_one
    exact h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU.inter hρ)
    (⟨h1U, ρ.ker.one_mem⟩ : (1 : G) ∈ U ∩ (ρ.ker : Set G))
  have hVn : V.toSubgroup.Normal := V.isNormal'
  have hcV : ∀ x : I, (x : G) ∈ V → c x = 0 := fun x hx => by
    have h : x ∈ (Subtype.val ⁻¹' U : Set I) := (hV hx).1
    rw [hUe] at h
    exact h
  have hρV : ∀ x : G, x ∈ V → ρ x = 1 := fun x hx => (hV hx).2
  obtain ⟨u, hu, v, hv, π, hπ, he⟩ := hT V.toSubgroup V.isOpen' hVn
  have hπI : π ∈ I := hPI hπ
  have hve : v = (n : G) ^ u * π⁻¹ := by rw [he, mul_inv_cancel_right]
  have hvI : v ∈ I := by
    rw [hve]
    exact I.mul_mem (I.pow_mem n.2 u) (I.inv_mem hπI)
  have hρv : ρ v = 1 := hρV v hv
  have hρvi : ρ v⁻¹ = 1 := hρV v⁻¹ (V.toSubgroup.inv_mem hv)
  have hρπ : ρ π = 1 := by
    have hπe : π = v⁻¹ * (n : G) ^ u := by rw [he, inv_mul_cancel_left]
    rw [hπe, map_mul, hρvi, map_pow, hn, one_pow, one_mul]
  -- `c π = 0`: `π ^ e ∈ V` for the (unit) index `e = [P : P ∩ V]`
  have hπe : π ^ (V.toSubgroup.subgroupOf P).index ∈ V := by
    have h := Subgroup.pow_index_mem (V.toSubgroup.subgroupOf P) (⟨π, hπ⟩ : P)
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow] at h
    exact h
  have hcπ : c ⟨π, hπI⟩ = 0 := by
    have h1 : c (⟨π, hπI⟩ ^ (V.toSubgroup.subgroupOf P).index) = 0 :=
      hcV _ (by rw [Subgroup.coe_pow]; exact hπe)
    rw [cocycle_pow_of_triv hcoc (show (ρ.comp I.subtype) ⟨π, hπI⟩ = 1 from hρπ)] at h1
    have h2 : (((V.toSubgroup.subgroupOf P).index : ℕ) : Λ) • c ⟨π, hπI⟩ =
        (((V.toSubgroup.subgroupOf P).index : ℕ) : Λ) • 0 := by
      rw [Nat.cast_smul_eq_nsmul, h1, smul_zero]
    exact (hP V.toSubgroup V.isOpen' hVn).smul_left_cancel.1 h2
  have hnu : n ^ u = (⟨v, hvI⟩ : I) * ⟨π, hπI⟩ := Subtype.ext (by rw [Subgroup.coe_pow, he]; rfl)
  have h3 : c (n ^ u) = 0 := by
    rw [hnu, hcoc, hcV ⟨v, hvI⟩ hv, hcπ, map_zero, add_zero]
  have h4 : (u : Λ) • c n = (u : Λ) • 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← cocycle_pow_of_triv hcoc (show (ρ.comp I.subtype) n = 1 from hn) u, h3,
      smul_zero]
  exact hu.smul_left_cancel.1 h4

end Van

section Desc

end Desc

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TrK =====
section

/-!
# S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`

* `repEquiv ρ g`: `ρ g` as a linear equivalence;
* `PP_tInf_comap`: `PP(t∞)` lies over `t∞`;
* `exists_inj_conj`: `H¹(stab Q) ↪ H¹(II(t∞))` (conjugation by `g` with `g Q = PP`);
* `exists_inj_gen`: `H¹(II, (j∞* G|U∞)_η̄) ↪ H¹(II, ρ_G ∘ ψ∞)` (`GenTr.genIso`);
* `exists_inj_inf`: `H¹(II, ρ ∘ ψ∞) ↪ H¹(I∞, ρ)` (`inf_desc`);
* `exists_inj_bd`: `H¹(I∞, ρ) ↪ H1K ρ ⊤ I` (one boundary point);
* **`exists_inj_K`**: the composite.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Gen

end Gen

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **Conjugation step**: `H¹(stab Q, M) ↪ H¹(II(t∞), M)` for `Q` over `t∞`. -/
theorem exists_inj_conj (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) [Q.IsPrime]
    (hQt : OverInf k Q) {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Gal (GenBr.genPt k[X])) M) :
    ∃ F : H1 ρ (stabQ k[X] Q) → H1 ρ (GenPt.II k[X] (tInf k)), Function.Injective F := by
  obtain ⟨g, hg⟩ := exists_conj k[X] (GenPt.PP k[X] (tInf k)) Q (hQt.trans (PP_tInf_comap k).symm)
  let e : stabQ k[X] Q ≃* GenPt.II k[X] (tInf k) :=
    (conjE g hg).trans (MulEquiv.subgroupCongr (II_eq_stabQ k[X] (tInf k)).symm)
  have he : Continuous e.symm := by
    show Continuous (fun x => (conjE g hg).symm ((MulEquiv.subgroupCongr (II_eq_stabQ k[X] (tInf k)).symm).symm x))
    exact (continuous_conjE_symm g hg).comp (continuous_subtype_val.subtype_mk _)
  have hT : ∀ (σ : stabQ k[X] Q) (m : M), repEquiv ρ g (ρ σ m) = ρ (e σ) (repEquiv ρ g m) := by
    intro σ m
    have h1 : ((e σ : GenPt.II k[X] (tInf k)) : Gal (GenBr.genPt k[X])) = g * σ * g⁻¹ := conjE_apply g hg σ
    rw [repEquiv_apply, repEquiv_apply, h1, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply,
      ← map_mul, inv_mul_cancel_right]
  exact exists_inj_H1 _ _ _ _ e (repEquiv ρ g) hT (exists_z1_of_equiv _ _ _ _ e he _ hT)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin2 =====
section

/-!
# S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`

`II = GenPt.II k[X] t∞` (absolute inertia at `∞`), `ρ` a representation of `Gal(genPt k[X])` with open kernel on a
finite `M`, `Λ` killed by `l ^ m` (`l ≠ p`).
* `exists_level_z1`: a cocycle vanishes on `ker f_L` for some level `L`;
* `z1_KL_eq_zero`: a cocycle vanishing on `Pw` vanishes on `K_{L'}` for all large `L'`;
* `exists_rep_pw`: every class has a representative vanishing on `Pw` (`exists_cobdry_pro`, `proUnit_pw`);
* **`finite_H1II`** / **`card_H1II_le`** (pigeonhole: on a common level `L`, `c ↦ c(g_L)` is injective, `g_L`
  a generator of the cyclic `II ⧸ K_L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh Polynomial

variable (k : Type) [Field k] [IsAlgClosed k] {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ (Gal (GenBr.genPt k[X])) M)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

set_option maxHeartbeats 1000000 in
include p in
/-- Every class of `H¹(II, M)` has a representative vanishing on `Pw`. -/
theorem exists_rep_pw (hρ : IsOpen (ρ.ker : Set (Gal (GenBr.genPt k[X])))) {l m : ℕ} (hl : l.Prime)
    (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) (x : H1 ρ (GenPt.II k[X] (tInf k))) :
    ∃ c : Z1 ρ (GenPt.II k[X] (tInf k)), H1.mk ρ _ c = x ∧
      ∀ (π : Gal (GenBr.genPt k[X])) (hπ : π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k)),
        (c : GenPt.II k[X] (tInf k) → M) ⟨π, pw_le_II k hπ⟩ = 0 := by
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  obtain ⟨c0, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨m, hm⟩ := exists_cobdry_pro ρ (GenPt.II k[X] (tInf k)) c0.2 (AbsWild.Pw k[X] k (h0I k) (hkI k))
    (pw_le_II k) (AbsWild.proUnit_pw k[X] k (h0I k) (hkI k) (p := p) Λ hl hlp hΛ)
  have hb : (fun g : GenPt.II k[X] (tInf k) => ρ g m - m) ∈ Z1 ρ (GenPt.II k[X] (tInf k)) := by
    refine (mem_Z1 ρ _ _).2 ⟨(PerfectCx.lcRep_of_isOpen ρ _ hρ m).sub (IsLocallyConstant.const m),
      fun g h => ?_⟩
    simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub]
    abel
  refine ⟨c0 - ⟨_, hb⟩, ?_, fun π hπ => ?_⟩
  · show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
    show (fun g : GenPt.II k[X] (tInf k) => ρ g m - m) ∈ B1 ρ (GenPt.II k[X] (tInf k))
    exact (mem_B1 ρ _ _).2 ⟨hb, m, fun _ => rfl⟩
  · show (c0 : GenPt.II k[X] (tInf k) → M) ⟨π, pw_le_II k hπ⟩ - (ρ π m - m) = 0
    rw [hm π hπ, sub_self]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoA =====
section

/-!
# S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

section Geo

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ]

/-- `H³_c(A¹, F) = 0`. -/
theorem h3_A1 {l m : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    ∀ (F : EtSh Λ (A1 k)) (e : (A1.cpt k).Hc Λ Set.univ F 3), e = 0 :=
  fun F e => CurveHn.A1.hc_add_three_eq_zero_all k l hl m hΛ Set.univ F 0 e

end Geo

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ExtC =====
section

/-!
# S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`,
`0 → j_* G → j_* I → J → 0` (`presA`, `J = im(j_* I → j_* Q)`).
* `flatU j a : Λ_U ⟶ F` for `a : Λ_X ⟶ j_* F` (restriction, `Λ_U ≅ j^* Λ_X`, counit);
* **`resPush_deltaA`**: `resPush (δ_A y) = δ_U (flatU (y ≫ ι_J))` for `y : Λ_X ⟶ J`
  (`Ext.mapExactFunctor_extClass`, `extClass_naturality` along the counit map `j^*(presA) ⟶ injPres G`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- Generic bookkeeping: `((a ∘ b ∘ E) ∘ c) = (a ≫ b ≫ t) ∘ E'` from `E ∘ c = t ∘ E'`. -/
theorem ext_comp_key {C : Type*} [Category C] [Abelian C] [HasExt C] {P Q R S T R' : C}
    (a : P ⟶ Q) (b : Q ⟶ R) (E : Ext R S 1) (c : S ⟶ T) (t : R ⟶ R') (E' : Ext R' T 1)
    (f : P ⟶ R') (h : E.comp (Ext.mk₀ c) (add_zero 1) = (Ext.mk₀ t).comp E' (zero_add 1))
    (hf : a ≫ b ≫ t = f) :
    ((Ext.mk₀ a).comp ((Ext.mk₀ b).comp E (zero_add 1)) (zero_add 1)).comp (Ext.mk₀ c) (add_zero 1) =
      (Ext.mk₀ f).comp E' (zero_add 1) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, h,
    ← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, Category.assoc, hf]

theorem resPush_deltaA (G : EtSh Λ U) (y : unitSh Λ X ⟶ Abelian.image (LerayG.pushπ (push j Λ) G)) :
    ParInj.resPush j G ((Ext.mk₀ y).comp (LerayG.presA_shortExact (resAdj j Λ) G).extClass (zero_add 1)) =
      (Ext.mk₀ (flatU j (y ≫ Abelian.image.ι _))).comp (injPres_shortExact G).extClass (zero_add 1) := by
  have hS := LerayG.presA_shortExact (resAdj j Λ) G
  have hS' := hS.map_of_exact (res j Λ)
  have hnat : hS'.extClass.comp (Ext.mk₀ ((resAdj j Λ).counit.app G)) (add_zero 1) =
      (Ext.mk₀ (presAMap j G).τ₃).comp (injPres_shortExact G).extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality hS' (injPres_shortExact G) (presAMap j G)
  rw [ParInj.resPush_apply, ParInj.resH_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_extClass]
  show ((Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).inv).comp ((Ext.mk₀ ((res j Λ).map y)).comp
    hS'.extClass (zero_add 1)) (zero_add 1)).comp (Ext.mk₀ ((resAdj j Λ).counit.app G)) (add_zero 1) = _
  exact ext_comp_key _ _ hS'.extClass _ _ _ _ hnat
    (by simp only [flatU, presAMap, Functor.map_comp, Category.assoc]; rfl)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtCupB_ExtL =====
section

/-!
# S4-EtCup-B, file 3: an extension of a lisse sheaf by a lisse sheaf is lisse (`Λ` finite)

* `secMap s : E_V ⟶ P|_V` for a linear map `s : E ⟶ P(V)` (`homConstEquiv`), natural in `P` and `E`;
* `exists_germ_fin`, `exists_restrict_fin`: finitely many germs (equalities of germs) live over one `W`;
* `exists_iso_const`: in `0 → M_X → P → N_X → 0` (`M`, `N` finite), `P` is constant near every point with value
  its stalk `E = P_x`: `E` is finite, so it lifts to a linear `s : E ⟶ P(W)` compatible with both maps;
* **`isLisse_of_ext'`**: `0 → G → P → N₁ → 0` exact, `G`, `N₁` lisse ⟹ `P` lisse.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

section SecMap

variable {E M : ModuleCat.{u} Λ} {P Q : EtSh Λ X} (V : X.Etale)

/-- The map `E_V ⟶ P|_V` given by a linear map `s : E ⟶ P(V)`. -/
def secMap (s : E ⟶ P.obj.obj (op V)) : (pull V.hom Λ).obj (constSh Λ X E) ⟶ (pull V.hom Λ).obj P :=
  (pullIsoRes V.hom Λ).hom.app _ ≫ homOverEquiv _ P V ((homConstEquiv E P V).symm s) ≫
    (pullIsoRes V.hom Λ).inv.app P

/-- `homOverEquiv` on a composite with a sheaf map. -/
theorem homOverEquiv_comp {F : EtSh Λ X} (α : HomOver F P V) (g : P ⟶ Q) :
    homOverEquiv F P V α ≫ (res V.hom Λ).map g =
      homOverEquiv F Q V (α ≫ Functor.whiskerLeft (Over.forget V).op g.hom) :=
  Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl))

theorem comp_homOverEquiv {F F' : EtSh Λ X} (α : HomOver F P V) (i : F' ⟶ F) :
    (res V.hom Λ).map i ≫ homOverEquiv F P V α =
      homOverEquiv F' P V (Functor.whiskerLeft (Over.forget V).op i.hom ≫ α) :=
  Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl))

theorem homOverEquiv_one (F : EtSh Λ X) : homOverEquiv F F V (𝟙 _) = 𝟙 _ :=
  Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl))

/-- `secMap` is natural in the sheaf. -/
theorem secMap_comp (s : E ⟶ P.obj.obj (op V)) (g : P ⟶ Q) :
    secMap V s ≫ (pull V.hom Λ).map g = secMap V (s ≫ g.hom.app (op V)) := by
  have h : (homConstEquiv E P V).symm s ≫ Functor.whiskerLeft (Over.forget V).op g.hom =
      (homConstEquiv E Q V).symm (s ≫ g.hom.app (op V)) := by
    apply (homConstEquiv E Q V).injective
    rw [LinearEquiv.apply_symm_apply, homConstEquiv_apply]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom.app (op V)) ?_)
    exact (homConstEquiv_apply E P V _).symm.trans (LinearEquiv.apply_symm_apply _ _)
  rw [secMap, secMap, Category.assoc, Category.assoc, ← (pullIsoRes V.hom Λ).inv.naturality g, ← h,
    ← homOverEquiv_comp, Category.assoc]

/-- `i_X : M_X ⟶ E_X` for a linear `i : M ⟶ E`. -/
def constMap (X : Scheme.{u}) (i : M ⟶ E) : constSh Λ X M ⟶ constSh Λ X E :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).map i

theorem constUnit_constMap (i : M ⟶ E) : constUnit M V ≫ (constMap X i).hom.app (op V) = i ≫ constUnit E V :=
  (NatTrans.congr_app (toSheafify_naturality X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).map i)) (op V)).symm

/-- `secMap` is natural in the module. -/
theorem map_secMap (s : E ⟶ P.obj.obj (op V)) (i : M ⟶ E) :
    (pull V.hom Λ).map (constMap X i) ≫ secMap V s = secMap V (i ≫ s) := by
  have h : Functor.whiskerLeft (Over.forget V).op
      (constMap X i).hom ≫ (homConstEquiv E P V).symm s =
      (homConstEquiv M P V).symm (i ≫ s) := by
    apply (homConstEquiv M P V).injective
    rw [LinearEquiv.apply_symm_apply, homConstEquiv_apply]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (constUnit_constMap V i)).trans
      ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) ?_)))
    exact (homConstEquiv_apply E P V _).symm.trans (LinearEquiv.apply_symm_apply _ _)
  have hn : (pull V.hom Λ).map (constMap X i) ≫ (pullIsoRes V.hom Λ).hom.app (constSh Λ X E) =
      (pullIsoRes V.hom Λ).hom.app (constSh Λ X M) ≫ (res V.hom Λ).map (constMap X i) :=
    (pullIsoRes V.hom Λ).hom.naturality (constMap X i)
  rw [secMap, secMap, ← h, ← comp_homOverEquiv]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans ?_)
  simp only [Category.assoc]

theorem secMap_constUnit : secMap V (constUnit E V) = 𝟙 ((pull V.hom Λ).obj (constSh Λ X E)) := by
  have h : (homConstEquiv E (constSh Λ X E) V).symm (constUnit E V) = 𝟙 _ := by
    apply (homConstEquiv E _ V).injective
    rw [LinearEquiv.apply_symm_apply, homConstEquiv_apply]
    exact (Category.comp_id _).symm
  rw [secMap, h, homOverEquiv_one, Category.id_comp, Iso.hom_inv_id_app]

/-- `f|_V` for `f : M_X ⟶ P` is `secMap` of `M → M_X(V) → P(V)`. -/
theorem secMap_constUnit_comp (f : constSh Λ X M ⟶ P) :
    secMap V (constUnit M V ≫ f.hom.app (op V)) = (pull V.hom Λ).map f := by
  rw [← secMap_comp, secMap_constUnit, Category.id_comp]

end SecMap

section Germs

variable (s : GeomPt X) {ι : Type*} [Finite ι]

/-- Finitely many equalities of germs at `s` hold over one refinement. -/
theorem exists_restrict_fin (P : EtSh Λ X) (W : X.Etale) (b : s.point.fiber.obj W)
    (z z' : ι → P.obj.obj (op W))
    (h : ∀ i, (s.point.toPresheafFiber W b P.obj).hom (z i) = (s.point.toPresheafFiber W b P.obj).hom (z' i)) :
    ∃ (W' : X.Etale) (f : W' ⟶ W) (b' : s.point.fiber.obj W'), s.point.fiber.map f b' = b ∧
      ∀ i, (P.obj.map f.op).hom (z i) = (P.obj.map f.op).hom (z' i) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  suffices H : ∀ S : Finset ι, ∃ (W' : X.Etale) (f : W' ⟶ W) (b' : s.point.fiber.obj W'),
      s.point.fiber.map f b' = b ∧ ∀ i ∈ S, (P.obj.map f.op).hom (z i) = (P.obj.map f.op).hom (z' i) by
    obtain ⟨W', f, b', hb', H⟩ := H Finset.univ
    exact ⟨W', f, b', hb', fun i => H i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨W, 𝟙 W, b, by rw [CategoryTheory.Functor.map_id]; rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a S ha ih =>
    obtain ⟨W₁, f₁, b₁, hb₁, h₁⟩ := ih
    have hw : ∀ y : P.obj.obj (op W), (s.point.toPresheafFiber W₁ b₁ P.obj).hom ((P.obj.map f₁.op).hom y) =
        (s.point.toPresheafFiber W b P.obj).hom y := fun y => by
      rw [← hb₁]
      exact congrArg (fun φ => φ.hom y) (GrothendieckTopology.Point.toPresheafFiber_w (Φ := s.point) f₁ b₁ P.obj)
    obtain ⟨W₂, f₂, b₂, hb₂, h₂⟩ := (s.point.toPresheafFiber_eq_iff' W₁ b₁ _ _).1
      ((hw (z a)).trans ((h a).trans (hw (z' a)).symm))
    have hm : ∀ y : P.obj.obj (op W), (P.obj.map (f₂ ≫ f₁).op).hom y =
        (P.obj.map f₂.op).hom ((P.obj.map f₁.op).hom y) := fun y =>
      congrArg (fun φ => φ.hom y) (P.obj.map_comp f₁.op f₂.op)
    refine ⟨W₂, f₂ ≫ f₁, b₂, ?_, fun i hi => ?_⟩
    · rw [CategoryTheory.Functor.map_comp]
      exact (congrArg (s.point.fiber.map f₁) hb₂).trans hb₁
    · rw [hm, hm]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h₂
      · rw [h₁ i hi]

/-- Finitely many germs at `s` come from sections over one `W`. -/
theorem exists_germ_fin (P : EtSh Λ X) (t : ι → (s.stalkF Λ).obj P) :
    ∃ (W : X.Etale) (b : s.point.fiber.obj W) (z : ι → P.obj.obj (op W)),
      ∀ i, (s.point.toPresheafFiber W b P.obj).hom (z i) = t i := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  suffices H : ∀ S : Finset ι, ∃ (W : X.Etale) (b : s.point.fiber.obj W) (z : ι → P.obj.obj (op W)),
      ∀ i ∈ S, (s.point.toPresheafFiber W b P.obj).hom (z i) = t i by
    obtain ⟨W, b, z, H⟩ := H Finset.univ
    exact ⟨W, b, z, fun i => H i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨W, b, y, -⟩ := s.point.toPresheafFiber_jointly_surjective (P := P.obj) (0 : (s.stalkF Λ).obj P)
    exact ⟨W, b, fun _ => y, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a S ha ih =>
    obtain ⟨W₁, b₁, z₁, h₁⟩ := ih
    obtain ⟨W₂, b₂, y, hy⟩ := s.point.toPresheafFiber_jointly_surjective (P := P.obj) (t a)
    obtain ⟨⟨W, b⟩, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, -⟩ := IsCofilteredOrEmpty.cone_objs (C := s.point.fiber.Elements)
      ⟨W₁, b₁⟩ ⟨W₂, b₂⟩
    refine ⟨W, b, fun i => if i = a then (P.obj.map p₂.op).hom y else (P.obj.map p₁.op).hom (z₁ i), fun i hi => ?_⟩
    have hw₁ := fun y => congrArg (fun φ => φ.hom y)
      (GrothendieckTopology.Point.toPresheafFiber_w (Φ := s.point) p₁ b P.obj)
    have hw₂ := fun y => congrArg (fun φ => φ.hom y)
      (GrothendieckTopology.Point.toPresheafFiber_w (Φ := s.point) p₂ b P.obj)
    dsimp only
    split_ifs with hia
    · subst hia
      refine (hw₂ y).trans ?_
      rw [hp₂]
      exact hy
    · refine (hw₁ _).trans ?_
      rw [hp₁]
      exact h₁ i ((Finset.mem_insert.1 hi).resolve_left hia)

end Germs

section Main

/-- Change the ends of a short exact sequence along isomorphisms. -/
theorem shortExact_change {C : Type*} [Category C] [Preadditive C] {A B D A' D' : C} {f : A ⟶ B} {g : B ⟶ D}
    {h : f ≫ g = 0} (hS : (ShortComplex.mk f g h).ShortExact) (e : A ≅ A') (e' : D ≅ D') :
    ∃ h' : (e.inv ≫ f) ≫ g ≫ e'.hom = 0, (ShortComplex.mk (e.inv ≫ f) (g ≫ e'.hom) h').ShortExact := by
  have h' : (e.inv ≫ f) ≫ g ≫ e'.hom = 0 := by simp [reassoc_of% h]
  let φ : ShortComplex.mk f g h ≅ ShortComplex.mk (e.inv ≫ f) (g ≫ e'.hom) h' :=
    ShortComplex.isoMk (S₁ := ShortComplex.mk f g h) (S₂ := ShortComplex.mk (e.inv ≫ f) (g ≫ e'.hom) h')
      e (Iso.refl B) e' (by simp) (by simp)
  exact ⟨h', ShortComplex.shortExact_of_iso φ hS⟩

/-- `M ↦ M_X` is exact. -/
theorem shortExact_constMap {M E N : ModuleCat.{u} Λ} {i : M ⟶ E} {q : E ⟶ N} {h : i ≫ q = 0}
    (hE : (ShortComplex.mk i q h).ShortExact) :
    ∃ h' : constMap X i ≫ constMap X q = 0, (ShortComplex.mk (constMap X i) (constMap X q) h').ShortExact := by
  have : PreservesFiniteLimits (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    inferInstanceAs (PreservesFiniteLimits (Functor.const _ ⋙ presheafToSheaf _ _))
  have := (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ) (terminalIsTerminal (C := X.Etale))).isLeftAdjoint
  have : PreservesColimitsOfSize.{0, 0} (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ)
      (terminalIsTerminal (C := X.Etale))).leftAdjoint_preservesColimits
  exact ⟨_, hE.map_of_exact (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ))⟩

variable [Finite Λ]

/-- **The constant case**: in `0 → M_X → P → N_X → 0` with `M`, `N` finite, `P` is constant near `x`. -/
theorem exists_iso_const (M N : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ N] {P : EtSh Λ X}
    {f : constSh Λ X M ⟶ P} {g : P ⟶ constSh Λ X N} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) (x : X) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ ∃ E : ModuleCat.{u} Λ, Module.Finite Λ E ∧
      Nonempty ((pull W.hom Λ).obj P ≅ constSh Λ W.left E) := by
  let s := geomPtAt x
  let E : ModuleCat.{u} Λ := (s.stalkF Λ).obj P
  have hSx := hS.map_of_exact (s.stalkF Λ)
  let i : M ⟶ E := (constStalkIso Λ s M).inv ≫ (s.stalkF Λ).map f
  let q : E ⟶ N := (s.stalkF Λ).map g ≫ (constStalkIso Λ s N).hom
  obtain ⟨hiq, hE⟩ : ∃ h : i ≫ q = 0, (ShortComplex.mk i q h).ShortExact :=
    shortExact_change (h := _) hSx (constStalkIso Λ s M) (constStalkIso Λ s N)
  have : IsNoetherian Λ E := isNoetherian_of_range_eq_ker i.hom q.hom hE.exact.moduleCat_range_eq_ker
  have hfE : Module.Finite Λ E := inferInstance
  have hfinE : Finite E := Module.finite_of_finite Λ
  have hfinM : Finite M := Module.finite_of_finite Λ
  obtain ⟨W₀, b₀, z₀, hz₀⟩ := exists_germ_fin s P (fun e : E => e)
  have hf₀ : ∀ (W : X.Etale) (b : s.point.fiber.obj W) (m : M), (s.point.toPresheafFiber W b P.obj).hom
      ((f.hom.app (op W)).hom ((constUnit M W).hom m)) = i.hom m := fun W b m => by
    have e1 := congrArg (fun φ => φ.hom ((constUnit M W).hom m))
      (GrothendieckTopology.Point.toPresheafFiber_naturality (Φ := s.point) f.hom W b)
    have e2 := congrArg (fun φ => φ.hom m) (constUnit_germ s M W b)
    exact e1.symm.trans (congrArg ((s.stalkF Λ).map f).hom e2)
  have hg₀ : ∀ (W : X.Etale) (b : s.point.fiber.obj W) (y : P.obj.obj (op W)),
      (constStalkIso Λ s N).hom.hom ((s.point.toPresheafFiber W b (constSh Λ X N).obj).hom
        ((g.hom.app (op W)).hom y)) = q.hom ((s.point.toPresheafFiber W b P.obj).hom y) := fun W b m => by
    exact congrArg (constStalkIso Λ s N).hom.hom (congrArg (fun φ => φ.hom m)
      (GrothendieckTopology.Point.toPresheafFiber_naturality (Φ := s.point) g.hom W b)).symm
  obtain ⟨W₁, f₁, b₁, hb₁, h₁⟩ := exists_restrict_fin s (ι := (E × E) ⊕ ((Λ × E) ⊕ M)) P W₀ b₀
    (fun j => match j with
      | .inl a => z₀ (a.1 + a.2)
      | .inr (.inl a) => z₀ (a.1 • a.2)
      | .inr (.inr m) => z₀ (i.hom m))
    (fun j => match j with
      | .inl a => z₀ a.1 + z₀ a.2
      | .inr (.inl a) => a.1 • z₀ a.2
      | .inr (.inr m) => (f.hom.app (op W₀)).hom ((constUnit M W₀).hom m))
    (by
      rintro (a | a | m)
      · simp only [map_add, hz₀]; rfl
      · simp only [map_smul, hz₀]; rfl
      · simp only [hz₀, hf₀]; rfl)
  let z₁ : E → P.obj.obj (op W₁) := fun e => (P.obj.map f₁.op).hom (z₀ e)
  have hz₁ : ∀ e, (s.point.toPresheafFiber W₁ b₁ P.obj).hom (z₁ e) = e := fun e => by
    refine (congrArg (fun φ => φ.hom (z₀ e))
      (GrothendieckTopology.Point.toPresheafFiber_w (Φ := s.point) f₁ b₁ P.obj)).trans ?_
    rw [hb₁]
    exact hz₀ e
  let s₁ : E ⟶ P.obj.obj (op W₁) := ModuleCat.ofHom
    { toFun := z₁
      map_add' := fun a b => (h₁ (.inl (a, b))).trans (map_add _ _ _)
      map_smul' := fun c a => (h₁ (.inr (.inl (c, a)))).trans (map_smul _ _ _) }
  have hs₁ : i ≫ s₁ = constUnit M W₁ ≫ f.hom.app (op W₁) := ModuleCat.hom_ext (LinearMap.ext fun m =>
    (h₁ (.inr (.inr m))).trans (by
      have e1 := congrArg (fun φ => φ.hom ((constUnit M W₀).hom m)) (f.hom.naturality f₁.op)
      have e2 := congrArg (fun φ => φ.hom m)
        ((toSheafify X.smallEtaleTopology (constPre (X := X) M)).naturality f₁.op)
      exact e1.symm.trans (congrArg (f.hom.app (op W₁)).hom e2.symm)))
  obtain ⟨W, f₂, b, hb, h₂⟩ := exists_restrict_fin s (ι := E) (constSh Λ X N) W₁ b₁
    (fun e => (g.hom.app (op W₁)).hom (z₁ e)) (fun e => (constUnit N W₁).hom (q.hom e)) fun e => by
      apply (constStalkIso Λ s N).toLinearEquiv.injective
      refine (hg₀ W₁ b₁ (z₁ e)).trans ?_
      rw [hz₁]
      exact ((congrArg (fun φ => φ.hom (q.hom e)) (constStalkIso Λ s N).inv_hom_id).symm.trans
        (congrArg (constStalkIso Λ s N).hom.hom
          (congrArg (fun φ => φ.hom (q.hom e)) (constUnit_germ s N W₁ b₁)).symm))
  let σ : E ⟶ P.obj.obj (op W) := s₁ ≫ P.obj.map f₂.op
  have hσi : i ≫ σ = constUnit M W ≫ f.hom.app (op W) := by
    have e2 : constUnit M W = constUnit M W₁ ≫ (constSh Λ X M).obj.map f₂.op :=
      (Category.id_comp _).symm.trans
        ((toSheafify X.smallEtaleTopology (constPre (X := X) M)).naturality f₂.op)
    rw [e2]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.obj.map f₂.op) hs₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (constUnit M W₁ ≫ ·) (f.hom.naturality f₂.op).symm).trans
        (Category.assoc _ _ _).symm)))
  have hσq : σ ≫ g.hom.app (op W) = constUnit E W ≫ (constMap X q).hom.app (op W) := by
    rw [constUnit_constMap]
    refine ModuleCat.hom_ext (LinearMap.ext fun e => ?_)
    have e1 := congrArg (fun φ => φ.hom (z₁ e)) (g.hom.naturality f₂.op)
    have e2 := congrArg (fun φ => φ.hom (q.hom e))
      ((toSheafify X.smallEtaleTopology (constPre (X := X) N)).naturality f₂.op)
    exact e1.trans ((h₂ e).trans e2.symm)
  have : PreservesFiniteColimits (pull W.hom Λ) := Functor.preservesFiniteColimits_of_preservesHomology _
  obtain ⟨hc, hC⟩ := shortExact_constMap (X := X) hE
  have c1 : (pull W.hom Λ).map (constMap X i) ≫ secMap W σ = (pull W.hom Λ).map f := by
    rw [map_secMap, hσi, secMap_constUnit_comp]
  have c2 : secMap W σ ≫ (pull W.hom Λ).map g = (pull W.hom Λ).map (constMap X q) := by
    rw [secMap_comp, hσq, secMap_constUnit_comp]
  let Φ : (ShortComplex.mk _ _ hc).map (pull W.hom Λ) ⟶ (ShortComplex.mk f g hfg).map (pull W.hom Λ) :=
    { τ₁ := 𝟙 _, τ₂ := secMap W σ, τ₃ := 𝟙 _
      comm₁₂ := (Category.id_comp _).trans c1.symm
      comm₂₃ := c2.trans (Category.comp_id _).symm }
  have hiso : IsIso (secMap W σ) := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' Φ
    (hC.map_of_exact (pull W.hom Λ)) (hS.map_of_exact (pull W.hom Λ)) (inferInstanceAs (IsIso (𝟙 _)))
    (inferInstanceAs (IsIso (𝟙 _)))
  obtain ⟨w, hw⟩ := s.center_mem_range b
  exact ⟨W, w, hw.trans (center_geomPtAt x), E, hfE, ⟨(asIso (secMap W σ)).symm ≪≫ pullConst Λ W.hom E⟩⟩

/-- **An extension of a lisse sheaf by a lisse sheaf is lisse** (`Λ` finite). -/
theorem isLisse_of_ext' {G P N₁ : EtSh Λ X} (hG : IsLisse Λ G) (hN : IsLisse Λ N₁) {f : G ⟶ P} {g : P ⟶ N₁}
    {hfg : f ≫ g = 0} (hS : (ShortComplex.mk f g hfg).ShortExact) : IsLisse Λ P := by
  intro x
  obtain ⟨U, u, hu, M, hM, ⟨e⟩⟩ := hG x
  obtain ⟨U', u', hu', N, hN', ⟨e'⟩⟩ := hN x
  obtain ⟨V, v, hv, a, b, ha, hb⟩ := exists_common_refinement U U' u u' (hu'.trans hu.symm)
  let eG := (pullCongr Λ ha).app G ≪≫ restrictLocalIso U M e a
  let eN := (pullCongr Λ hb).app N₁ ≪≫ restrictLocalIso U' N e' b
  have : PreservesFiniteColimits (pull V.hom Λ) := Functor.preservesFiniteColimits_of_preservesHomology _
  have hS' := hS.map_of_exact (pull V.hom Λ)
  obtain ⟨hfg', hS''⟩ := shortExact_change (h := _) hS' eG eN
  have : Module.Finite Λ M := hM
  have : Module.Finite Λ N := hN'
  obtain ⟨W, w, hw, E, hE, ⟨eE⟩⟩ := exists_iso_const M N hS'' v
  have : Etale V.hom := V.prop
  refine ⟨(etComp V.hom).obj W, w, ?_, E, hE, ⟨(pullCompIso Λ W.hom V.hom).app P ≪≫ eE⟩⟩
  change (W.hom ≫ V.hom) w = x
  rw [Scheme.Hom.comp_apply, hw, hv, hu]

end Main

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_T1 =====
section

/-!
# S4-EtCup-B, file 4: **an extension `0 → Λ → W → N₁ → 0` on `A¹` with zero connecting map `H¹_c(N₁) → H²_c(Λ)` splits**

`Λ` finite, self-injective, killed by `l^m`. If `x ∘ [j_! S] = 0` for all `x ∈ Ext¹(Λ_P, j_! N₁)` then
`H²_c(Λ) → H²_c(W)` is injective (`hcMapU_injective_of_extClass`), hence `Λ = Λ_{π₁} → W_{π₁}` is injective
(`cG_natural`, `cG_bijective'`); a retraction of it composed with `q_W : W → (W_{π₁})_X` splits `S`:
**`exists_retraction`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial Abelian

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtH2C GenBr

section Les

universe u

end Les

section Split

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ]

/-- `Λ_{π₁} → Λ` for the constant sheaf `Λ`. -/
def coinvUnit : coinvG k FK (unitSh Λ (A1 k)) isLisse_unitSh ⟶ ModuleCat.of Λ Λ :=
  ModuleCat.ofHom (Representation.Coinvariants.lift _
    (constStalkIso Λ (geomPtAt (genPt k[X])) (ModuleCat.of Λ Λ)).hom.hom fun τ => by
      exact congrArg (_ ∘ₗ ·) (GalTrE.fibRep_unitSh' k[X] FK Λ τ))

theorem qG_unitSh_coinvUnit : qG k FK (unitSh Λ (A1 k)) isLisse_unitSh ≫ constMap (A1 k) (coinvUnit k FK) =
    𝟙 (unitSh Λ (A1 k)) := by
  refine stalk_faithful isLisse_unitSh isLisse_unitSh.isLocConst (geomPtAt (genPt k[X])) ?_
  rw [Functor.map_comp, CategoryTheory.Functor.map_id]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, qG_stalk, qStalk, LinearMap.comp_apply]
  refine (constStalk_inv_natural _ _ _).trans ?_
  exact congrArg (fun φ => φ.hom v) (constStalkIso Λ (geomPtAt (genPt k[X])) (ModuleCat.of Λ Λ)).hom_inv_id

end Split

end RamanujanPetersson.EtCupB

end

end


