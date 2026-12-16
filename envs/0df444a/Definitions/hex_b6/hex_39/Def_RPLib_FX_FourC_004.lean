-- Prove2me | Definitions.hex_b6.hex_39.Def_RPLib_FX_FourC_004
-- name    : RPLib_FX_FourC_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T14:32:08.863505+00:00
-- url     : https://prove2.me/theorems/b6398074-386b-5fb4-8257-d4fefab61deb
-- title:
--   Irreducibility of Katz's auxiliary sheaf, library file 004
-- statement:
--   File 004 of the library for the irreducibility of Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
--   * `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
--   * `S4.Def_RP_FourierC_Line`: S4-FourierC, part 1: `G` restricted to the line `b = 0` is `NFT_ψ(F ⊗ L_ψ(T^N))` (K11, step T1)
--   * `S4.Def_RP_FourierC_Seq`: S4-FourierC, part 20: the functor `NFTbar` and its short exact coefficient sequence
--   * `S4.Def_RP_FourierC_Dict`: S4-FourierC, part 28: subsheaves of a lisse sheaf from `π₁`-stable submodules
--   * `S4.Def_RP_FourierC_Ker`: S4-FourierC, part 29: kernels and cokernels of maps of lisse sheaves are lisse
--   * `S4.Def_RP_FourierC_Free`: S4-FourierC, part 30a: `NFTbar₁` on an exact sequence of lisse sheaves
--   * `S4.Def_RP_EtArith_C2_Free`: S4-EtArith-C2 T1: `H¹_c` is free when `H²_c = 0`
--   * `S4.Def_RP_FourierC_FreeTb`: S4-FourierC, part 30b: the closed stalks of `NFTbar₁ M` are free when `NFTbar₂ M = 0`
--   * `S4.Def_RP_FourierC_Zero`: S4-FourierC, part 6: vanishing of a lisse sheaf on `𝔸ⁿ` tested on a subscheme
--   * `S4.Def_RP_FourierC_Gen`: S4-FourierC, part 18: `NFTbar₂ H` has finite support
--   * `S4.Def_RP_FourierC_Sur`: S4-FourierC, part 17: quotients of a lisse sheaf on `A¹` without punctual sections
--   * `S4.Def_RP_EtSpecial_Open`: S4-EtSpecial (COSP-LISSE), part 3: lisse sheaves on opens and restriction to opens
--   * `S4.Def_RP_FourierC_ZeroCl`: S4-FourierC, part 7: closed-point stalks determine a lisse sheaf
--   * `S4.Def_RP_FourierC_Nft`: S4-FourierC, part 21: `NFTbar` on a short exact sequence of lisse sheaves
--   * `S4.Def_RP_FourierC_NftF`: S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks
--   * `S4.Def_RP_FourierC_ZeroLn`: S4-FourierC, part 8: a lisse sheaf on `𝔸ⁿ` that vanishes on a line vanishes
--   * `S4.Def_RP_FourierC_Brk`: S4-FourierC, part 4: the Katz input is of Class (1) (`UpperNoFix K (L_ψ(T^N) ⊗ F) 1`)
--   * `S4.Def_RP_FourierC_IrrF`: S4-FourierC, part 32 (T2, T3 over `O_λ / λ ^ n`): irreducibility relative to free quotients
--   * `S4.Def_RP_FourierC_Inp`: S4-FourierC, part 2: the Fourier input `L_ψ(T^N) ⊗ F` and the lisseness of its transform (K11, step 2)
--   * `S4.Def_RP_FourierC_Inv`: S4-FourierC, part 3: Fourier inversion for the Katz input `L_ψ(T^N) ⊗ F` (K11, step 1)
--   * `S4.Def_RP_FourierC_LatU`: S4-FourierC, part 34: stable saturated sublattices and their reductions (compactness)
--   * `S4.Def_RP_FourierC_LatR`: S4-FourierC, part 35: irreducibility over `E_λ` and at a finite level
--   * `S4.Def_RP_FourierC_IrrRep`: S4-FourierC, part 36: irreducibility of a lisse sheaf relative to free quotients, on the generic stalk
--   * `S4.Def_RP_FourierC_LatE`: S4-FourierC, part 35b: irreducibility of `T ⊗ E`
--   * `S4.Def_RP_FourierC_IrrE`: S4-FourierC, part 37 (K11 over `E_λ`): `G₁` is geometrically irreducible
--   * `S4.Def_RP_FourierC_DetE`: S4-FourierC, part 38a: determinants of a lattice and of its reductions
--
--   **Formalization note.** One file of a library formalizing the geometric irreducibility of Katz's auxiliary sheaf $G_1 = R^1\mathrm{pr}_!(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F)$ on $\mathbb A^2_K$, where $K$ is an algebraic closure of a finite field of characteristic $p$ and the coefficients are finite local rings of residue characteristic $\ell \ne p$ (étale sheaves of $\Lambda$-modules `EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), or a discrete valuation ring $\mathcal O$ with fraction field $E$, through lattices with compatible reductions (`KatzLevel`). The results are that $G_1$ is irreducible over $E$ if $\mathcal L_\psi(T^N) \otimes \mathcal F$ is (`irrOver_auxR`, through the naive Fourier transform and Fourier inversion, `isIrrFree_nft`), and that its determinant has finite order on $\pi_1(\mathbb A^2_K)$ (`det_auxR_lat_pow_eq_one`). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, naive Fourier transform and cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`, `RPLib_FX_EtCupB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001)

import Mathlib
import Definitions.hex_d4.hex_7f.Def_RPLib_FX_EtArithC2_006
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
import Definitions.hex_21.hex_f0.Def_RPLib_FX_FourB_002
import Definitions.hex_0c.hex_fc.Def_RPLib_FX_FourB_003
import Definitions.hex_f0.hex_72.Def_RPLib_FX_FourB_004

/-!
# Irreducibility of Katz's auxiliary sheaf, library file 004

Declarations of the formalization of the geometric irreducibility of Katz's auxiliary sheaf
G_1 = R^1 pr_!(L_psi(T^N + aT + bT^e) tensor pr_T^*F) on the affine plane over an algebraic closure of a finite
field, and of the finite order of its determinant (irrOver_auxR, det_auxR_lat_pow_eq_one): lisse subsheaves and
the naive Fourier transform, Fourier inversion, the restriction to the line b = 0, lattices over a discrete
valuation ring and their reductions, characters of the fundamental group of affine space,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Artin-Schreier and naive Fourier transform libraries RPLib_FX_EtPBC*,
RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_FourA_*, RPLib_FX_FourB_* and RPLib_FX_EtCup*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
* `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
* `S4.Def_RP_FourierC_Line`: S4-FourierC, part 1: `G` restricted to the line `b = 0` is `NFT_ψ(F ⊗ L_ψ(T^N))` (K11, step T1)
* `S4.Def_RP_FourierC_Seq`: S4-FourierC, part 20: the functor `NFTbar` and its short exact coefficient sequence
* `S4.Def_RP_FourierC_Dict`: S4-FourierC, part 28: subsheaves of a lisse sheaf from `π₁`-stable submodules
* `S4.Def_RP_FourierC_Ker`: S4-FourierC, part 29: kernels and cokernels of maps of lisse sheaves are lisse
* `S4.Def_RP_FourierC_Free`: S4-FourierC, part 30a: `NFTbar₁` on an exact sequence of lisse sheaves
* `S4.Def_RP_EtArith_C2_Free`: S4-EtArith-C2 T1: `H¹_c` is free when `H²_c = 0`
* `S4.Def_RP_FourierC_FreeTb`: S4-FourierC, part 30b: the closed stalks of `NFTbar₁ M` are free when `NFTbar₂ M = 0`
* `S4.Def_RP_FourierC_Zero`: S4-FourierC, part 6: vanishing of a lisse sheaf on `𝔸ⁿ` tested on a subscheme
* `S4.Def_RP_FourierC_Gen`: S4-FourierC, part 18: `NFTbar₂ H` has finite support
* `S4.Def_RP_FourierC_Sur`: S4-FourierC, part 17: quotients of a lisse sheaf on `A¹` without punctual sections
* `S4.Def_RP_EtSpecial_Open`: S4-EtSpecial (COSP-LISSE), part 3: lisse sheaves on opens and restriction to opens
* `S4.Def_RP_FourierC_ZeroCl`: S4-FourierC, part 7: closed-point stalks determine a lisse sheaf
* `S4.Def_RP_FourierC_Nft`: S4-FourierC, part 21: `NFTbar` on a short exact sequence of lisse sheaves
* `S4.Def_RP_FourierC_NftF`: S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks
* `S4.Def_RP_FourierC_ZeroLn`: S4-FourierC, part 8: a lisse sheaf on `𝔸ⁿ` that vanishes on a line vanishes
* `S4.Def_RP_FourierC_Brk`: S4-FourierC, part 4: the Katz input is of Class (1) (`UpperNoFix K (L_ψ(T^N) ⊗ F) 1`)
* `S4.Def_RP_FourierC_IrrF`: S4-FourierC, part 32 (T2, T3 over `O_λ / λ ^ n`): irreducibility relative to free quotients
* `S4.Def_RP_FourierC_Inp`: S4-FourierC, part 2: the Fourier input `L_ψ(T^N) ⊗ F` and the lisseness of its transform (K11, step 2)
* `S4.Def_RP_FourierC_Inv`: S4-FourierC, part 3: Fourier inversion for the Katz input `L_ψ(T^N) ⊗ F` (K11, step 1)
* `S4.Def_RP_FourierC_LatU`: S4-FourierC, part 34: stable saturated sublattices and their reductions (compactness)
* `S4.Def_RP_FourierC_LatR`: S4-FourierC, part 35: irreducibility over `E_λ` and at a finite level
* `S4.Def_RP_FourierC_IrrRep`: S4-FourierC, part 36: irreducibility of a lisse sheaf relative to free quotients, on the generic stalk
* `S4.Def_RP_FourierC_LatE`: S4-FourierC, part 35b: irreducibility of `T ⊗ E`
* `S4.Def_RP_FourierC_IrrE`: S4-FourierC, part 37 (K11 over `E_λ`): `G₁` is geometrically irreducible
* `S4.Def_RP_FourierC_DetE`: S4-FourierC, part 38a: determinants of a lattice and of its reductions
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSpecial_Chart =====
section

/-!
# S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart

`h : Y ⟶ X` etale with `e : h^* F ≅ M_Y`, and `V = chartV h` the chart as an object of `X.Etale`.

* `chartSec h F M e : M →ₗ[Λ] F(V)`: the section of `F` over the chart given by a constant.
* **`germ_bijective`**: for EVERY geometric point `P` of `X` and every lift `b` of `P` into `V`,
  `n ↦ germ_(V, b) (chartSec n)` is a bijection `M → F_P` (through `resFibIso`, the stalk of `e` and
  `constStalkIso` at the geometric point of `Y` underlying `b`; `germ_bijective_aux`).
* `sheafFiber_germ`: the stalk map of a morphism of points `f : P ⟶ Q` sends the germ at `(W, a)` to the germ
  at `(W, f a)`.
* **`sheafFiber_bijective`**: the stalk map `F_Q ⟶ F_P` of any `f : P ⟶ Q` is bijective once `Q` lifts into a
  trivialising chart (both sides are `M` through `chartSec`).
* `LisseAt F x` (some etale chart through `x` trivialises `F`), `IsLocConst.lisseAt`, `IsLisse.lisseAt`,
  **`sheafFiber_bijective_of_lisseAt`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanPetersson.EtSpecial

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

section Chart

end Chart

section Fiber

variable {X : Scheme.{u}}

/-- The stalk map of a morphism of points on germs. -/
theorem sheafFiber_germ {P Q : GeomPt X} (f : P.point ⟶ Q.point) (F : EtSh Λ X) (W : X.Etale)
    (a : Q.point.fiber.obj W) (y : F.obj.obj (op W)) :
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom
        ((Q.point.toPresheafFiber W a F.obj).hom y) =
      (P.point.toPresheafFiber W (f.hom.app W a) F.obj).hom y := by
  have e1 : Q.point.toPresheafFiber W a F.obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) f).app F.obj =
      P.point.toPresheafFiber W (f.hom.app W a) F.obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  exact congrArg (fun φ => φ.hom y) e1

/-- **The stalk map of any morphism of points `P ⟶ Q` is bijective** on a sheaf trivialised by an etale chart
into which `Q` lifts. -/
theorem sheafFiber_bijective {Y : Scheme.{u}} (h : Y ⟶ X) [Etale h] (F : EtSh Λ X) (M : ModuleCat.{u} Λ)
    (e : (pull h Λ).obj F ≅ constSh Λ Y M) {P Q : GeomPt X} (f : P.point ⟶ Q.point)
    (a : Q.point.fiber.obj (chartV h)) :
    Function.Bijective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom := by
  have hQ := germ_bijective h F M e Q a
  have hP := germ_bijective h F M e P (f.hom.app _ a)
  have hc : ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom ∘
      (fun n : M => (Q.point.toPresheafFiber (chartV h) a F.obj).hom (chartSec h F M e n)) =
      fun n : M => (P.point.toPresheafFiber (chartV h) (f.hom.app _ a) F.obj).hom (chartSec h F M e n) :=
    funext fun n => sheafFiber_germ f F (chartV h) a (chartSec h F M e n)
  exact (Function.Bijective.of_comp_iff
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom hQ).1 (hc ▸ hP)

variable (Λ)

/-- `F` is locally constant at `x`: some etale chart through `x` trivialises it. -/
def LisseAt (F : EtSh Λ X) (x : X) : Prop :=
  ∃ (Y : Scheme.{u}) (h : Y ⟶ X) (_ : Etale h) (y : Y), h y = x ∧
    ∃ M : ModuleCat.{u} Λ, Nonempty ((pull h Λ).obj F ≅ constSh Λ Y M)

variable {Λ}

theorem _root_.RamanujanPetersson.EtSheaves.IsLocConst.lisseAt {F : EtSh Λ X} (hF : IsLocConst Λ F) (x : X) : LisseAt Λ F x := by
  obtain ⟨U, v, hv, M, e⟩ := hF x
  exact ⟨U.left, U.hom, U.prop, v, hv, M, e⟩

theorem _root_.RamanujanPetersson.EtSheaves.IsLisse.lisseAt {F : EtSh Λ X} (hF : IsLisse Λ F) (x : X) : LisseAt Λ F x :=
  hF.isLocConst.lisseAt x

/-- **The stalk map `F_x̄ ⟶ F_P` of any morphism of points `P ⟶ x̄` is bijective** when `F` is locally constant
at `x`. -/
theorem sheafFiber_bijective_of_lisseAt {F : EtSh Λ X} {x : X} {P : GeomPt X} (f : P.point ⟶ (geomPtAt x).point)
    (hF : LisseAt Λ F x) :
    Function.Bijective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom := by
  obtain ⟨Y, h, _, y, hy, M, ⟨e⟩⟩ := hF
  have hy' : (chartV h).hom y = (geomPtAt x).center := by
    rw [center_geomPtAt]
    change (𝟙 Y ≫ h) y = x
    rw [Category.id_comp]
    exact hy
  obtain ⟨a⟩ := GeomPt.exists_fiber (geomPtAt x) (chartV h) y hy'
  exact sheafFiber_bijective h F M e f a

end Fiber

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_EtSpecial_Sp =====
section

/-!
# S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves

`k` algebraically closed, `A` a finitely generated `k`-domain, `t` a closed point of `X = Spec A`, `η` its generic
point and `spEta k A t ht : η̄ ⟶ t̄` the specialization morphism of points (S4-EtCompact SpGerm).

* `spMap k A t ht F : F_t̄ ⟶ F_η̄` (the stalk map of `spEta`), `spMap_germ`, **`spMap_natural`** (natural in `F`).
* **`spMap_bijective`**: bijective once `F` is locally constant at `t` (`LisseAt`, e.g. `IsLisse.lisseAt`).
* **`spIso k A t ht F hF : F_t̄ ≃ₗ[Λ] F_η̄`** (named, `LinearEquiv.ofBijective` of `spMap`), `spIso_apply`,
  **`spIso_natural`**, `spIsoM` (the `ModuleCat` iso), `cospIso` (`F_t̄ ≃ F_t̄'` for two closed points).
* `galRep_II` (the decomposition group `II A t` acts trivially on `F_η̄`), **`fibRep_spIso`** / `fibRep_II`
  (`π₁`-equivariance: `fibRep (genToPi1 σ)` fixes `F_η̄` for `σ ∈ II A t`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanPetersson.EtSpecial

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- `spMap` is natural in the sheaf. -/
theorem spMap_natural {F F' : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ F') :
    ((geomPtAt t).stalkF Λ).map φ ≫ spMap k A t ht F' =
      spMap k A t ht F ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ :=
  (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).naturality φ

theorem spMap_natural_apply {F F' : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ F') (x : stalk Λ F t) :
    (spMap k A t ht F').hom ((((geomPtAt t).stalkF Λ).map φ).hom x) =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ).hom ((spMap k A t ht F).hom x) :=
  congrArg (fun f => f.hom x) (spMap_natural k A t ht φ)

/-- **The specialization map of a sheaf locally constant at `t` is bijective.** -/
theorem spMap_bijective {F : EtSh Λ (Spec (CommRingCat.of A))} (hF : LisseAt Λ F t) :
    Function.Bijective (spMap k A t ht F).hom :=
  sheafFiber_bijective_of_lisseAt (spEta k A t ht) hF

/-- **The named specialization isomorphism** `F_t̄ ≃ₗ[Λ] F_η̄` of a sheaf locally constant at the closed point `t`
(for `IsLisse Λ F` use `hF.lisseAt t`). -/
def spIso (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : LisseAt Λ F t) :
    stalk Λ F t ≃ₗ[Λ] stalk Λ F (GenBr.genPt A) :=
  LinearEquiv.ofBijective (spMap k A t ht F).hom (spMap_bijective k A t ht hF)

theorem spIso_apply (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : LisseAt Λ F t) (x : stalk Λ F t) :
    spIso k A t ht F hF x = (spMap k A t ht F).hom x := rfl

/-- `spIso` as an isomorphism in `ModuleCat`; its `hom` is `spMap`. -/
def spIsoM (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : LisseAt Λ F t) :
    stalk Λ F t ≅ stalk Λ F (GenBr.genPt A) :=
  (spIso k A t ht F hF).toModuleIso

theorem spIsoM_hom (F : EtSh Λ (Spec (CommRingCat.of A))) (hF : LisseAt Λ F t) :
    (spIsoM k A t ht F hF).hom = spMap k A t ht F := rfl

section Pi1

end Pi1

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_FourierC_Line =====
section

/-!
# S4-FourierC, part 1: `G` restricted to the line `b = 0` is `NFT_ψ(F ⊗ L_ψ(T^N))` (K11, step T1)

On `A^2_K = Spec K[z₀, z₁]` with `G_q = auxR F N e q = R^q pr_!(L_ψ(T^N + z₀·T + z₁·T^e) ⊗ pr_T^* F)`
(S4-AuxSheaf) and the naive Fourier transform `NFT_q M = R^q pr_!(L_ψ(T·s) ⊗ pr_T^* M)` (S4-FourierA):

* `lineShiftIso` : `lineSh P l' M ≅ lineSh 0 l' (L_ψ(P) ⊗ M)` — a constant term of the kernel moves into the
  coefficient sheaf;
* `auxLineIso` : for every line `g : A¹_s ⟶ A^2` with `g^* z₀ = a₁ + s·b₁`, `g^* z₁ = a₂ + s·b₂`,
  `g^* G_1 ≅ R^1 pr_!(lineSh (T^N + a₁T + a₂T^e) (b₁T + b₂T^e) F)`;
* **`auxLine0Iso`** : on the line `b = 0` (`z₀ = s`, `z₁ = 0`, i.e. `line K 2 0 ![1, 0]`),
  `g^* G_1 ≅ NFT_1 (L_ψ(T^N) ⊗ F)` (Katz p.26).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Lisse2D RamanujanPetersson.AuxSheaf RamanujanPetersson.FourierA
  RamanujanPetersson.EtPBC.C4

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- `L_ψ(T^N) ⊗ F` on `A¹`, the Fourier input of Katz p.26. -/
abbrev twSh (N : ℕ) (F : EtSh Λ (A1 K)) : EtSh Λ (A1 K) :=
  Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N)) ⊗ F

section Shift

end Shift

section Line

end Line

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Seq =====
section

/-!
# S4-FourierC, part 20: the functor `NFTbar` and its short exact coefficient sequence

`lBarF : M ↦ pr₁^* M ⊗ L_ψ(-xy)` is exact and `TB q := R^q pr_! ∘ lBarF` satisfies `TB q M ≅ NFTbar_q M`
(`tbIso`, from `FourierB.lineShBarIso`).
* `lBarF_shortExact`: `lBarF` maps short exact sequences to short exact sequences;
* `goodA1`: proper base change holds at the closed points;
* `nftbar_isZero_zero`, `nftbar_isZero_three`: `NFTbar_0 M = 0` (`M` lisse) and `NFTbar_q M = 0` for `q ≥ 3`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- The coefficient functor `M ↦ pr₁^* M ⊗ L_ψ(-xy)` of `NFTbar`. -/
abbrev lBarF : EtSh Λ (A1 K) ⥤ EtSh Λ (pullback (A1.toSpecK K) (A1.toSpecK K)) :=
  pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ ⋙ tensorRight (lBar Fq K Λ ψ)

/-- The projection `pr₂ : A¹ × A¹ ⟶ A¹` with its compactification. -/
abbrev cQ : Cpt (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) := (A1.cpt K).baseChange (A1.toSpecK K)

/-- `NFTbar_q` as a functor. -/
abbrev TB (q : ℕ) : EtSh Λ (A1 K) ⥤ EtSh Λ (A1 K) := lBarF Fq K Λ ψ ⋙ (cQ K).Rshriek Λ q

/-- `TB q M ≅ NFTbar_q M`. -/
def tbIso (q : ℕ) (M : EtSh Λ (A1 K)) : (TB Fq K Λ ψ q).obj M ≅ NFTbar Fq K Λ ψ q M :=
  ((cQ K).Rshriek Λ q).mapIso (lineShBarIso Fq K Λ ψ M)

/-- `- ⊗ L_ψ(-xy)` maps exact complexes to exact complexes. -/
theorem tensorRight_lBar_exact (S : ShortComplex (EtSh Λ (pullback (A1.toSpecK K) (A1.toSpecK K)))) (hS : S.Exact) :
    (S.map (tensorRight (lBar Fq K Λ ψ))).Exact :=
  C4.tensorRight_map_exact (pullback.fst (A1.toSpecK K) (A1.toSpecK K) ≫ A1.toSpecK K)
    (C4.flatClosedStalks_of_free (freeClosedStalks_Lpsi Fq Λ ψ _ _)) S hS

/-- **`lBarF` is exact.** -/
theorem lBarF_shortExact {S : ShortComplex (EtSh Λ (A1 K))} (hS : S.ShortExact) :
    (S.map (lBarF Fq K Λ ψ)).ShortExact := by
  have h1 : (S.map (pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ)).ShortExact :=
    hS.map_of_exact (pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ)
  have := h1.mono_f
  have := h1.epi_g
  have := Functor.preservesMonomorphisms_of_map_exact _ (tensorRight_lBar_exact Fq K Λ ψ)
  have := Functor.preservesEpimorphisms_of_map_exact _ (tensorRight_lBar_exact Fq K Λ ψ)
  exact ShortComplex.ShortExact.mk' (tensorRight_lBar_exact Fq K Λ ψ _ h1.exact)
    (inferInstanceAs (Mono ((tensorRight (lBar Fq K Λ ψ)).map
      (S.map (pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ)).f)))
    (inferInstanceAs (Epi ((tensorRight (lBar Fq K Λ ψ)).map
      (S.map (pull (pullback.fst (A1.toSpecK K) (A1.toSpecK K)) Λ)).g)))

variable (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- Proper base change at the closed points for `pr₂ : A¹ × A¹ ⟶ A¹`. -/
theorem goodA1 (x : A1 K) (hx : IsClosed ({x} : Set (A1 K))) : PBCGood Λ (cQ K).fbar (geomPtAt x) :=
  haveI := isIso_geomPtAt (A1.toSpecK K) x hx
  good_cptOver K Λ p l hl m hΛ (A1.toSpecK K) (geomPtAt x)

include p hl hΛ in
/-- `NFTbar_0 M = 0` for `M` lisse. -/
theorem nftbar_isZero_zero (M : EtSh Λ (A1 K)) (hM : IsLisse Λ M) : IsZero (NFTbar Fq K Λ ψ 0 M) :=
  isZero_rshriek_zero_line Fq K Λ ψ p l hl m hΛ 0 _ M hM

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Dict =====
section

/-!
# S4-FourierC, part 28: subsheaves of a lisse sheaf from `π₁`-stable submodules

* **`exists_ses_of_stable`**: for `M` lisse on `Spec A` (`A` a normal noetherian domain) and a `π₁`-stable submodule
  `U` of the generic geometric stalk, there is an exact sequence `0 ⟶ H ⟶ M ⟶ Q ⟶ 0` of lisse sheaves whose image
  on the generic stalk is `U`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec
  RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

/-- Transport of a short exact sequence along an isomorphism of the middle term. -/
theorem shortExact_congr_mid {C : Type*} [Category* C] [Abelian C] {S : ShortComplex C} (hS : S.ShortExact)
    {M : C} (E : M ≅ S.X₂) :
    (ShortComplex.mk (S.f ≫ E.inv) (E.hom ≫ S.g) (by simp)).ShortExact := by
  have e : S ≅ ShortComplex.mk (S.f ≫ E.inv) (E.hom ≫ S.g) (by simp) :=
    ShortComplex.isoMk (Iso.refl _) E.symm (Iso.refl _) (by simp) (by simp)
  exact ShortComplex.shortExact_of_iso e hS

theorem gs_comp {A : Type} [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]
    {F G H : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ G) (χ : G ⟶ H) (x : stalk Λ F (genPt A)) :
    gs A (φ ≫ χ) x = gs A χ (gs A φ x) := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (φ ≫ χ)).hom x = _
  rw [Functor.map_comp]
  rfl

theorem gs_inv_hom {A : Type} [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]
    {F G : EtSh Λ (Spec (CommRingCat.of A))} (E : F ≅ G) (x : stalk Λ F (genPt A)) :
    gs A E.inv (gs A E.hom x) = x := by
  rw [← gs_comp, E.hom_inv_id]
  show (((geomPtAt (genPt A)).stalkF Λ).map (𝟙 F)).hom x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ]

/-- **`π₁`-stable submodules of the generic stalk are lisse subsheaves with lisse quotient.** -/
theorem exists_ses_of_stable {M : EtSh Λ (Spec (CommRingCat.of A))} (hM : IsLisse Λ M)
    (U : Submodule Λ (stalk Λ M (genPt A)))
    (hU : ∀ (g : Pi1 A K), ∀ v ∈ U, EssSurj.fibRep A K M hM g v ∈ U) :
    ∃ (H Q : EtSh Λ (Spec (CommRingCat.of A))) (i : H ⟶ M) (π : M ⟶ Q) (w : i ≫ π = 0),
      (ShortComplex.mk i π w).ShortExact ∧ IsLisse Λ H ∧ IsLisse Λ Q ∧
      LinearMap.range (gs A i) = U ∧ LinearMap.ker (gs A π) = U := by
  obtain ⟨L, hL, ρ, hρ, -⟩ := EssSurj.essSurj A K M hM
  have hρ' : ∀ τ, ρ (resL A K L hL τ) = EssSurj.fibRep A K M hM τ := fun τ => by rw [← hρ]; rfl
  obtain ⟨E, hE⟩ := exists_iso_FV L hL hM ρ hρ'
  have hst : ∀ σ : (coverOf A K L hL).G, U ≤ U.comap (ρ σ) := fun σ v hv => by
    obtain ⟨τ, rfl⟩ := resL_surjective A K L hL σ
    rw [Submodule.mem_comap, hρ']
    exact hU τ v hv
  have hfin : Module.Finite Λ (stalk Λ M (genPt A)) := hM.finite_stalkF _
  let ρU : Representation Λ (coverOf A K L hL).G U := ρ.subrepresentation U hst
  let ρQ : Representation Λ (coverOf A K L hL).G (stalk Λ M (genPt A) ⧸ U) := ρ.quotient U hst
  have hf : ∀ σ, U.subtype ∘ₗ ρU σ = ρ σ ∘ₗ U.subtype := fun σ => rfl
  have hg : ∀ σ, U.mkQ ∘ₗ ρ σ = ρQ σ ∘ₗ U.mkQ := fun σ => rfl
  have hS := FV_shortExact Λ ρU ρ ρQ U.subtype U.mkQ hf hg U.injective_subtype U.mkQ_surjective (by simp)
  have hS' := shortExact_congr_mid hS E
  have hf' : ∀ u : U, gs A (FVMap Λ ρU ρ U.subtype hf ≫ E.inv) ((sIso L hL ρU).inv.hom u) = (u : stalk Λ M (genPt A)) := by
    intro u
    rw [gs_comp, sIso_FVMap, ← hE, gs_inv_hom]
    rfl
  have hg' : ∀ v, gs A (E.hom ≫ FVMap Λ ρ ρQ U.mkQ hg) v = (sIso L hL ρQ).inv.hom (U.mkQ v) := by
    intro v
    rw [gs_comp, hE, sIso_FVMap]
  have hsU : ∀ x, (sIso L hL ρU).inv.hom ((sIso L hL ρU).hom.hom x) = x := fun x => by
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  have hsQ : ∀ x, (sIso L hL ρQ).hom.hom ((sIso L hL ρQ).inv.hom x) = x := fun x => by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  refine ⟨FV (coverOf A K L hL) Λ ρU, FV (coverOf A K L hL) Λ ρQ, FVMap Λ ρU ρ U.subtype hf ≫ E.inv,
    E.hom ≫ FVMap Λ ρ ρQ U.mkQ hg, _, hS', isLisse_FV _ _, isLisse_FV _ _, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      rw [← hsU x, hf']
      exact Subtype.prop _
    · intro hv
      exact ⟨_, hf' ⟨v, hv⟩⟩
  · ext v
    rw [LinearMap.mem_ker, hg']
    constructor
    · intro h
      have h2 := congrArg (sIso L hL ρQ).hom.hom h
      rw [hsQ, map_zero] at h2
      exact (Submodule.Quotient.mk_eq_zero U).1 h2
    · intro hv
      have : U.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero U).2 hv
      rw [this, map_zero]

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Ker =====
section

/-!
# S4-FourierC, part 29: kernels and cokernels of maps of lisse sheaves are lisse

On `X = Spec A`, `A` a normal domain of finite type over an algebraically closed field `k`:
* `gs_injective`: a map into a lisse sheaf is determined by its generic stalk;
* `exact_of_gen`: a complex of lisse sheaves that is exact on the generic stalk is exact;
* **`isLisse_cokernel`**, **`isLisse_kernel`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtSpecial

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [IsIntegrallyClosed A] [Algebra.FiniteType k A] {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ]

/-- The structure map `Spec A ⟶ Spec k`. -/
abbrev toK : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))

instance : LocallyOfFiniteType (toK k A) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 ‹_›

/-- On a closed stalk, the specialization maps intertwine `φ_y` and the generic `φ_η`. -/
theorem spMap_gs {F G : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ G) (y : Spec (CommRingCat.of A))
    (hy : IsClosed ({y} : Set (Spec (CommRingCat.of A)))) (x : stalk Λ F y) :
    (spMap k A y hy G).hom ((((geomPtAt y).stalkF Λ).map φ).hom x) = gs A φ ((spMap k A y hy F).hom x) := by
  have h := congrArg (fun f => f.hom x) (spMap_natural k A y hy φ)
  exact h

include k in
/-- A map into a lisse sheaf that vanishes on the generic stalk is zero. -/
theorem eq_zero_of_gs {F G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (φ : F ⟶ G)
    (h : gs A φ = 0) : φ = 0 := by
  have hI : IsZero (Abelian.image φ) := by
    refine isZero_of_closed (toK k A) _ fun y hy => ?_
    have h1 : ((geomPtAt y).stalkF Λ).map φ = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      apply (spMap_bijective k A y hy (hG.lisseAt y)).1
      rw [spMap_gs, h]
      simp
    have h2 : ((geomPtAt y).stalkF Λ).map (Abelian.factorThruImage φ) ≫
        ((geomPtAt y).stalkF Λ).map (Abelian.image.ι φ) = 0 := by
      rw [← Functor.map_comp, Abelian.image.fac, h1]
    have h3 : ((geomPtAt y).stalkF Λ).map (Abelian.factorThruImage φ) = 0 := by
      rw [← cancel_mono (((geomPtAt y).stalkF Λ).map (Abelian.image.ι φ)), h2, Limits.zero_comp]
    have h4 : Epi (((geomPtAt y).stalkF Λ).map (Abelian.factorThruImage φ)) := (epi_iff_stalk Λ _).1 inferInstance y
    exact @IsZero.of_epi_eq_zero _ _ _ _ _ _ h4 h3
  rw [← Abelian.image.fac φ, hI.eq_of_tgt (Abelian.factorThruImage φ) 0, Limits.zero_comp]

include k in
/-- A complex of lisse sheaves that is exact on the generic stalk is exact. -/
theorem exact_of_gen (S : ShortComplex (EtSh Λ (Spec (CommRingCat.of A)))) (h1 : IsLisse Λ S.X₁)
    (h2 : IsLisse Λ S.X₂) (h : LinearMap.ker (gs A S.g) ≤ LinearMap.range (gs A S.f)) : S.Exact := by
  refine exact_of_closed (toK k A) S fun y hy => ?_
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro (x : stalk Λ S.X₂ y) hx
  have hx' : (((geomPtAt y).stalkF Λ).map S.g).hom x = 0 := hx
  have hk : (spMap k A y hy S.X₂).hom x ∈ LinearMap.ker (gs A S.g) := by
    rw [LinearMap.mem_ker, ← spMap_gs, hx', map_zero]
  obtain ⟨w, hw⟩ := h hk
  obtain ⟨z, rfl⟩ := (spMap_bijective k A y hy (h1.lisseAt y)).2 w
  rw [← spMap_gs] at hw
  exact ⟨z, (spMap_bijective k A y hy (h2.lisseAt y)).1 hw⟩

include k in
/-- The cokernel of a map of lisse sheaves is lisse. -/
theorem isLisse_cokernel {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (φ : F ⟶ G) : IsLisse Λ (cokernel φ) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨H, Q, i, π, w, hS, hH, hQ, hi, hπ⟩ := exists_ses_of_stable A (FractionRing A) hG
    (LinearMap.range (gs A φ)) (by
      rintro g _ ⟨v, rfl⟩
      exact ⟨EssSurj.fibRep A (FractionRing A) F hF g v, fibRep_natural A (FractionRing A) hF hG φ g v⟩)
  have hw : φ ≫ π = 0 := by
    refine eq_zero_of_gs k A hQ _ (LinearMap.ext fun v => ?_)
    rw [gs_comp, LinearMap.zero_apply, ← LinearMap.mem_ker, hπ]
    exact ⟨v, rfl⟩
  have hex : (ShortComplex.mk φ π hw).Exact := exact_of_gen k A _ hF hG hπ.le
  have : Epi (ShortComplex.mk φ π hw).g := hS.epi_g
  let e : cokernel φ ≅ Q := (cokernelIsCokernel φ).coconePointUniqueUpToIso hex.gIsCokernel
  exact hQ.of_iso e.symm

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Free =====
section

/-!
# S4-FourierC, part 30a: `NFTbar₁` on an exact sequence of lisse sheaves

* `exists_factor`, `map_exact_of_factor`: exactness of the image of `X₁ ⟶ X₂ ⟶ X₃` under a functor, from its factorization;
* **`tb_exact`**: `NFTbar₁` of an exact sequence `X₁ ⟶ X₂ ⟶ X₃` of lisse sheaves with `NFTbar₂ (ker) = 0` is exact.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial

section Abs

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- The two short exact sequences of an exact sequence `X₁ ⟶ X₂ ⟶ X₃`. -/
theorem exists_factor (S : ShortComplex C) (hS : S.Exact) :
    ∃ (Z I : C) (z : Z ⟶ S.X₂) (q : S.X₂ ⟶ I) (j : I ⟶ S.X₃) (t : S.X₁ ⟶ Z) (w : z ≫ q = 0),
      q ≫ j = S.g ∧ t ≫ z = S.f ∧ (ShortComplex.mk z q w).ShortExact ∧
      (∃ w' : j ≫ cokernel.π S.g = 0, (ShortComplex.mk j (cokernel.π S.g) w').ShortExact) ∧
      (∃ w' : kernel.ι S.f ≫ t = 0, (ShortComplex.mk (kernel.ι S.f) t w').ShortExact) := by
  have w : kernel.ι S.g ≫ Abelian.factorThruImage S.g = 0 := by
    rw [← cancel_mono (Abelian.image.ι S.g), Category.assoc, Abelian.image.fac, kernel.condition,
        Limits.zero_comp]
  have hepi : Epi (kernel.lift S.g S.f S.zero) := hS.epi_kernelLift
  have w2 : kernel.ι S.f ≫ kernel.lift S.g S.f S.zero = 0 := by
    rw [← cancel_mono (kernel.ι S.g), Category.assoc, kernel.lift_ι, kernel.condition, Limits.zero_comp]
  refine ⟨kernel S.g, Abelian.image S.g, kernel.ι S.g, Abelian.factorThruImage S.g, Abelian.image.ι S.g,
    kernel.lift S.g S.f S.zero, w, Abelian.image.fac _, kernel.lift_ι _ _ _, ?_, ⟨kernel.condition _, ?_⟩, ⟨w2, ?_⟩⟩
  · refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    exact ShortComplex.exact_of_f_is_kernel _
      (isKernelOfComp (Abelian.image.ι S.g) S.g (kernelIsKernel S.g) _ (Abelian.image.fac S.g))
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) inferInstance inferInstance
  · refine ShortComplex.ShortExact.mk' ?_ inferInstance hepi
    exact ShortComplex.exact_of_f_is_kernel _
      (isKernelOfComp (kernel.ι S.g) S.f (kernelIsKernel S.f) _ (kernel.lift_ι _ _ _))

/-- Exactness of the image of `X₁ ⟶ X₂ ⟶ X₃` from its factorization. -/
theorem map_exact_of_factor (T : C ⥤ D) [T.PreservesZeroMorphisms] (S : ShortComplex C) {Z I : C}
    (z : Z ⟶ S.X₂) (q : S.X₂ ⟶ I) (j : I ⟶ S.X₃) (t : S.X₁ ⟶ Z) (w : z ≫ q = 0)
    (hq : q ≫ j = S.g) (ht : t ≫ z = S.f) (e1 : ((ShortComplex.mk z q w).map T).Exact)
    (e2 : Mono (T.map j)) (e3 : Epi (T.map t)) : (S.map T).Exact := by
  have w1 : T.map S.f ≫ T.map q = 0 := by
    rw [← ht, Functor.map_comp, Category.assoc, ← T.map_comp z q, w, Functor.map_zero, Limits.comp_zero]
  let φ : ShortComplex.mk (T.map S.f) (T.map q) w1 ⟶ (ShortComplex.mk z q w).map T :=
    { τ₁ := T.map t
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        show T.map t ≫ T.map z = T.map S.f ≫ 𝟙 _
        rw [← Functor.map_comp, ht, Category.comp_id]
      comm₂₃ := by
        show 𝟙 _ ≫ T.map q = T.map q ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp] }
  have hT : (ShortComplex.mk (T.map S.f) (T.map q) w1).Exact := by
    have h₁ : Epi φ.τ₁ := e3
    have h₂ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have h₃ : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 e1
  let χ : ShortComplex.mk (T.map S.f) (T.map q) w1 ⟶ S.map T :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := T.map j
      comm₁₂ := by
        show 𝟙 _ ≫ T.map S.f = T.map S.f ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp]
      comm₂₃ := by
        show 𝟙 _ ≫ T.map S.g = T.map q ≫ T.map j
        rw [Category.id_comp, ← Functor.map_comp, hq] }
  have h₁ : Epi χ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have h₂ : IsIso χ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have h₃ : Mono χ.τ₃ := e2
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono χ).1 hT

end Abs

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_EtArith_C2_Free =====
section

/-!
# S4-EtArith-C2 T1: `H¹_c` is free when `H²_c = 0`

Over a local ring `R` with principal maximal ideal `(ϖ)` and `ϖ ^ n = 0` (`n` minimal), for a three-term complex of
finite free modules `K⁰ → K¹ → K²` with `d⁰` injective and `d¹` surjective, `H¹ = ker d¹ / im d⁰` is free.
Applied to the pi1-model cone: if `H²_c` (= `H2K`) vanishes, `H¹_c` is free and the alternating cone trace of a
Frobenius is `- Tr(frob | H¹_c)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtArithC2

open IsLocalRing

section Pure

variable {R : Type} [CommRing R] [IsLocalRing R] {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ})
  {n : ℕ} (hn : ϖ ^ n = 0) (hn' : ∀ m < n, ϖ ^ m ≠ 0)
include hϖ hn'

/-- Purity in the base ring: `ϖ ^ (n - t) * r = 0` forces `ϖ ^ t ∣ r`. -/
theorem pure_ring (t : ℕ) (ht : t ≤ n) (r : R) (hr : ϖ ^ (n - t) * r = 0) : ∃ s, r = ϖ ^ t * s := by
  induction t generalizing r with
  | zero => exact ⟨r, by simp⟩
  | succ t ih =>
    have h1 : ϖ ^ (n - t) * r = 0 := by
      have e : n - t = (n - (t + 1)) + 1 := by omega
      rw [e, pow_succ, mul_comm (ϖ ^ (n - (t + 1))) ϖ, mul_assoc, hr, mul_zero]
    obtain ⟨s, rfl⟩ := ih (by omega) r h1
    have h2 : ϖ ^ (n - 1) * s = 0 := by
      have e : n - 1 = (n - (t + 1)) + t := by omega
      rw [e, pow_add, mul_assoc, hr]
    have hs : ¬ IsUnit s := fun hu => hn' (n - 1) (by omega) ((hu.mul_left_eq_zero).1 h2)
    obtain ⟨y, rfl⟩ := PerfectCx.exists_eq_mul_of_not_isUnit hϖ hs
    exact ⟨y, by ring⟩

/-- Purity in a finite free module. -/
theorem pure_free {E : Type*} [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    (t : ℕ) (ht : t ≤ n) (x : E) (hx : ϖ ^ (n - t) • x = 0) : ∃ y : E, x = ϖ ^ t • y := by
  classical
  let b := Module.Free.chooseBasis R E
  have hc : ∀ i, ∃ s, b.repr x i = ϖ ^ t * s := fun i =>
    pure_ring hϖ hn' t ht _ (by
      have := congrArg (fun z => b.repr z i) hx
      simpa [map_smul] using this)
  choose s hs using hc
  refine ⟨∑ i, s i • b i, ?_⟩
  rw [Finset.smul_sum]
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs i, smul_smul]

end Pure

section Cx

end Cx

section Cone

open CurveCoh PerfectCx Lefschetz

end Cone

end EtArithC2
end RamanujanPetersson


end

-- ===== S4.Def_RP_FourierC_FreeTb =====
section

/-!
# S4-FourierC, part 30b: the closed stalks of `NFTbar₁ M` are free when `NFTbar₂ M = 0`

`Λ` a finite chain ring (`𝔪 = (ϖ)`, `ϖ ^ n = 0`, `n` minimal), e.g. `O_λ / λ ^ n`.
* `tb_two_of_epi`: a quotient of `M` with `NFTbar₂ M = 0` has `NFTbar₂ = 0`;
* `smul_exact_iff`: exactness of `M —a→ M —b→ M` after a linear functor, on elements;
* `exact_smul`: on a sheaf with free closed stalks, `ker ϖ ^ (n - t) = im ϖ ^ t`;
* **`free_tb`**: for `M` lisse with free closed stalks and `NFTbar₂ M = 0`, the finite closed stalks of `NFTbar₁ M`
  are free.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial RamanujanPetersson.EtLin

section Lin

variable {Λ : Type} [CommRing Λ] {C : Type*} [Category* C] [Preadditive C] [Linear Λ C] (G : C ⥤ ModuleCat.{0} Λ)
  [G.Additive] [G.Linear Λ] (M : C) (a b : Λ) (w : (a • 𝟙 M) ≫ (b • 𝟙 M) = 0)

theorem map_smul_id (r : Λ) (x : G.obj M) : (G.map (r • 𝟙 M)).hom x = r • x := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

/-- Exactness of `M —a→ M —b→ M` after a linear functor, on elements. -/
theorem smul_exact_iff : ((ShortComplex.mk (a • 𝟙 M) (b • 𝟙 M) w).map G).Exact ↔
    ∀ z : G.obj M, b • z = 0 → ∃ u : G.obj M, z = a • u := by
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
  constructor
  · intro h z hz
    obtain ⟨u, hu⟩ := h (LinearMap.mem_ker.2 ((map_smul_id G M b z).trans hz))
    exact ⟨u, hu.symm.trans (map_smul_id G M a u)⟩
  · intro h z hz
    obtain ⟨u, hu⟩ := h z ((map_smul_id G M b z).symm.trans hz)
    exact ⟨u, (map_smul_id G M a u).trans hu.symm⟩

end Lin

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Smul

variable {Λ} [IsLocalRing Λ] {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {n : ℕ} (hn : ϖ ^ n = 0)
  (hn' : ∀ m < n, ϖ ^ m ≠ 0)

theorem smul_split {E : Type} [AddCommGroup E] [Module Λ E] (ϖ : Λ) {n i : ℕ} (hi : i < n) (u : E) :
    ϖ ^ (n - i) • u = ϖ • ϖ ^ (n - i - 1) • u := by
  rw [smul_smul, ← pow_succ']
  congr 2
  omega

include hϖ hn' in
/-- On a sheaf with free closed stalks, `M —ϖ^t→ M —ϖ^(n-t)→ M` is exact. -/
theorem exact_smul (hn : ϖ ^ n = 0) {M : EtSh Λ (A1 K)} (hM : C4.FreeClosedStalks Λ M) (t : ℕ) (ht : t ≤ n)
    (s : ℕ) (hs : s + t = n) :
    ∃ w : (ϖ ^ t • 𝟙 M) ≫ (ϖ ^ s • 𝟙 M) = 0, (ShortComplex.mk (ϖ ^ t • 𝟙 M) (ϖ ^ s • 𝟙 M) w).Exact := by
  have w : (ϖ ^ t • 𝟙 M) ≫ (ϖ ^ s • 𝟙 M) = 0 := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add, add_comm t s, hs, hn, zero_smul]
  refine ⟨w, exact_of_closed (A1.toSpecK K) _ fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hM y hy
  refine (smul_exact_iff ((geomPtAt y).stalkF Λ) M _ _ w).2 fun z hz => ?_
  exact EtArithC2.pure_free hϖ hn' t ht z (by rwa [← hs, Nat.add_sub_cancel])

end Smul

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Zero =====
section

/-!
# S4-FourierC, part 6: vanishing of a lisse sheaf on `𝔸ⁿ` tested on a subscheme
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtFinite

section Pull

variable {X Z : Scheme.{0}} (i : Z ⟶ X) (Λ : Type) [CommRing Λ]

/-- **`(i^*H)_t ≅ H_(i t)`** when `i` induces an isomorphism of residue fields at `t`. -/
def pullStkIso (t : Z) [IsIso (i.residueFieldMap t)] :
    pull i Λ ⋙ (geomPtAt t).stalkF Λ ≅ (geomPtAt (i t)).stalkF Λ :=
  pullStalkIso i Λ (geomPtAt t) ≪≫ ptIsoSheafFiber Λ (StkTr.mapPtIso' i t).symm

variable {Λ}

/-- If the pullback `i^*H` vanishes, every stalk of `H` on the image of `i` vanishes. -/
theorem stalk_isZero_of_isZero_pull [SurjectiveOnStalks i] (H : EtSh Λ X)
    (h : IsZero ((pull i Λ).obj H)) (t : Z) : IsZero (stalk Λ H (i t)) := by
  have : IsIso (i.residueFieldMap t) := StkTr.isIso_residueFieldMap i t
  have h0 : IsZero (((geomPtAt t).stalkF Λ).obj ((pull i Λ).obj H)) :=
    ((isZero_zero _).of_iso (Functor.mapZeroObject ((geomPtAt t).stalkF Λ))).of_iso
      (((geomPtAt t).stalkF Λ).mapIso h.isoZero)
  exact h0.of_iso ((pullStkIso i Λ t).app H).symm

end Pull

section Plane

end Plane

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Gen =====
section

/-!
# S4-FourierC, part 18: `NFTbar₂ H` has finite support

* `isZero_genStalk_of_off`: a sheaf on `A¹` with zero stalks at the closed points of a nonempty basic open set has
  zero generic stalk;
* `fibSec_liftP_poly`: at a `K`-rational point of coordinate `a` the fibre value of `f ∈ K[x]` is `f(a)`;
* **`exists_off_nftbar_two`**: for every lisse `H` (no break hypothesis) the stalks of `NFTbar₂ H` vanish at the closed
  points of a nonempty basic open set, from the finiteness of the exceptional set `BadB`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC RamanujanPetersson.FourierA

section Off

variable (K : Type) [Field K] {Λ : Type} [CommRing Λ]

/-- Zero stalks at the closed points of `D(h)`, `h ≠ 0`, give a zero generic stalk. -/
theorem isZero_genStalk_of_off (T : EtSh Λ (A1 K)) (h : K[X]) (hh : h ≠ 0)
    (hT : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) → x ∈ (A1 K).basicOpen (γA K[X] h) → IsZero (stalk Λ T x)) :
    IsZero (stalk Λ T (GenBr.genPt K[X])) := by
  let V : (A1 K).Opens := (A1 K).basicOpen (γA K[X] h)
  have hJ : JacobsonSpace (A1 K) := LocallyOfFiniteType.jacobsonSpace (A1.toSpecK K)
  have hsurj : SurjectiveOnStalks V.ι := inferInstance
  have hz : IsZero ((pull V.ι Λ).obj T) := by
    refine isZero_of_closed (V.ι ≫ A1.toSpecK K) _ fun y hy => ?_
    have hy' : IsClosed ({V.ι y} : Set (A1 K)) := by
      apply isClosed_singleton_of_isLocallyClosed_singleton
      rw [← Set.image_singleton]
      exact hy.isLocallyClosed.image V.ι.isOpenEmbedding.isInducing
        V.ι.isOpenEmbedding.isOpen_range.isLocallyClosed
    have : IsIso (V.ι.residueFieldMap y) := StkTr.isIso_residueFieldMap V.ι y
    exact (hT (V.ι y) hy' y.2).of_iso ((pullStkIso V.ι Λ y).app T)
  have hg : GenBr.genPt K[X] ∈ V := by
    have e := basicOpen_eq_of_affine (R := CommRingCat.of K[X]) h
    change GenBr.genPt K[X] ∈ (Spec (CommRingCat.of K[X])).basicOpen ((Scheme.ΓSpecIso _).inv h)
    rw [e]
    show h ∉ (⊥ : Ideal K[X])
    simpa using hh
  exact stalk_isZero_of_isZero_pull V.ι T hz ⟨GenBr.genPt K[X], hg⟩

end Off

section Coord

end Coord

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Sur =====
section

/-!
# S4-FourierC, part 17: quotients of a lisse sheaf on `A¹` without punctual sections

For `φ : G ⟶ G'` on `A¹` with `G` lisse and `H⁰_c(A¹, G') = 0` (so the specialisation maps of `G'` are injective):
* **`epi_of_gen`**: if `φ` is surjective at the generic stalk then `φ` is an epimorphism;
* **`isLisse_of_gen`**: and `G'` is lisse when its closed stalks are free.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtFinite
  RamanujanPetersson.EtSpecial

variable (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ]

/-- Surjectivity of `φ` at the generic stalk. -/
abbrev GenSurj {G G' : EtSh Λ (A1 K)} (φ : G ⟶ G') : Prop :=
  Function.Surjective (((geomPtAt (GenBr.genPt K[X])).stalkF Λ).map φ).hom

/-- `H⁰_c = 0` makes the specialisation maps injective. -/
theorem spMap_injective (x : A1 K) (hx : IsClosed ({x} : Set (A1 K))) {G' : EtSh Λ (A1 K)}
    (hG' : HcZero (A1.cpt K) G') : Function.Injective (spMap K K[X] x hx G').hom :=
  spEta_injective_A1 K x hx G' hG'

/-- Generic surjectivity specialises to every closed point. -/
theorem stalk_surjective_of_gen {G G' : EtSh Λ (A1 K)} (φ : G ⟶ G') (hG : IsLisse Λ G)
    (hG' : HcZero (A1.cpt K) G') (hφ : GenSurj K φ) (x : A1 K) (hx : IsClosed ({x} : Set (A1 K))) :
    Function.Surjective (((geomPtAt x).stalkF Λ).map φ).hom := by
  intro y
  obtain ⟨z, hz⟩ := hφ ((spMap K K[X] x hx G').hom y)
  obtain ⟨w, hw⟩ := (spMap_bijective K K[X] x hx (hG.lisseAt x)).2 z
  refine ⟨w, spMap_injective K x hx hG' ?_⟩
  rw [spMap_natural_apply, hw, hz]

/-- **Generic surjectivity gives an epimorphism.** -/
theorem epi_of_gen {G G' : EtSh Λ (A1 K)} (φ : G ⟶ G') (hG : IsLisse Λ G)
    (hG' : HcZero (A1.cpt K) G') (hφ : GenSurj K φ) : Epi φ :=
  EtPBC.C1.epi_of_closed (A1.toSpecK K) φ fun x hx =>
    (ModuleCat.epi_iff_surjective _).2 (stalk_surjective_of_gen K φ hG hG' hφ x hx)

/-- The specialisation map of `G'` is bijective at every closed point. -/
theorem spMap_bijective_of_gen {G G' : EtSh Λ (A1 K)} (φ : G ⟶ G') (hG : IsLisse Λ G)
    (hG' : HcZero (A1.cpt K) G') (hφ : GenSurj K φ) (x : A1 K) (hx : IsClosed ({x} : Set (A1 K))) :
    Function.Bijective (spMap K K[X] x hx G').hom := by
  refine ⟨spMap_injective K x hx hG', fun y => ?_⟩
  obtain ⟨z, hz⟩ := hφ y
  obtain ⟨w, hw⟩ := (spMap_bijective K K[X] x hx (hG.lisseAt x)).2 z
  exact ⟨(((geomPtAt x).stalkF Λ).map φ).hom w, by rw [spMap_natural_apply, hw, hz]⟩

/-- **The target is lisse**: `G'` is lisse when its closed stalks are free. -/
theorem isLisse_of_gen [Finite Λ] {G G' : EtSh Λ (A1 K)} (φ : G ⟶ G') (hG : IsLisse Λ G)
    (hG' : HcZero (A1.cpt K) G') (hφ : GenSurj K φ)
    (hfree : ∀ y : A1 K, IsClosed ({y} : Set (A1 K)) → Module.Free Λ (((geomPtAt y).stalkF Λ).obj G')) :
    IsLisse Λ G' :=
  isLisse_of_hc (chartA1 K) (A1.cpt K) G' hG' (Nat.card (stalk Λ G' (GenBr.genPt K[X])))
    (fun y hy => ⟨hfree y hy,
      haveI := hG.finite_stalkF (geomPtAt y)
      Module.Finite.of_surjective (((geomPtAt y).stalkF Λ).map φ).hom
        (stalk_surjective_of_gen K φ hG hG' hφ y hy)⟩)
    (fun y hy => Nat.card_congr (Equiv.ofBijective _ (spMap_bijective_of_gen K φ hG hG' hφ y hy)))

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_EtSpecial_Open =====
section

/-!
# S4-EtSpecial (COSP-LISSE), part 3: lisse sheaves on opens and restriction to opens

* `LisseAt.of_iso`, `LisseAt.pull` (any `f`), `LisseAt.res` (etale `g`), **`LisseAt.push`** (open immersion `j`:
  `G` locally constant at `u` makes `j_* G` locally constant at `j u`), `IsLisse.lisseAt_push`.
* For `G` lisse on an open `j : U ⟶ Spec A` (not necessarily affine, e.g. an open of `A^2`) and a closed point
  `t = j u`, `spIso k A t ht (j_* G) _ : (j_* G)_t̄ ≃ₗ[Λ] (j_* G)_η̄` is the specialization isomorphism
  (`spIsoPush`), natural in `G` (`spIsoPush_natural`).
* **Restriction to opens** inside the fixed ambient `Spec A` (one `spEta` for all opens):
  `restrMor j ι G : j_* G ⟶ (ι ≫ j)_* (ι^* G)` and **`spIsoPush_restr`** (the specialization isomorphisms of `G`
  on `U` and of `G|_U'` on `U' ⊆ U` commute with `restrMor`); `spIso_unit` for `F ⟶ ι_* ι^* F` on `Spec A`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanPetersson.EtSpecial

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

section Gen

universe u

variable {Λ : Type u} [CommRing Λ]

/-- Local constancy pulls back along any morphism. -/
theorem LisseAt.pull {X X' : Scheme.{u}} (f : X' ⟶ X) {F : EtSh Λ X} {x : X'} (hF : LisseAt Λ F (f x)) :
    LisseAt Λ ((EtSheaves.pull f Λ).obj F) x := by
  obtain ⟨Y, h, hh, y, hy, M, ⟨e⟩⟩ := hF
  let U : X.Etale := MorphismProperty.Over.mk ⊤ h hh
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := f) y x hy
  exact ⟨((etPull f).obj U).left, ((etPull f).obj U).hom, ((etPull f).obj U).prop, z, hz, M,
    ⟨pullLocalIso f U M e⟩⟩

end Gen

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_FourierC_ZeroCl =====
section

/-!
# S4-FourierC, part 7: closed-point stalks determine a lisse sheaf
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtFinite

section AllPts

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] {Λ : Type} [CommRing Λ]

/-- The closed immersion `Spec (A ⧸ x.asIdeal) ⟶ Spec A` of the integral closed subscheme with
generic point `x`. -/
abbrev subIm (x : Spec (CommRingCat.of A)) :
    Spec (CommRingCat.of (A ⧸ x.asIdeal)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal))

include k in
/-- **Closed-point stalks determine a lisse sheaf**: if every closed-point stalk of a lisse sheaf on
an integral affine variety over an algebraically closed field vanishes, then every stalk vanishes. -/
theorem isZero_stalk_of_closed (H : EtSh Λ (Spec (CommRingCat.of A))) (hH : IsLisse Λ H)
    (hcl : ∀ y : Spec (CommRingCat.of A), IsClosed ({y} : Set (Spec (CommRingCat.of A))) →
      IsZero (stalk Λ H y)) (x : Spec (CommRingCat.of A)) : IsZero (stalk Λ H x) := by
  have hp : x.asIdeal.IsPrime := x.isPrime
  have : IsDomain (A ⧸ x.asIdeal) := Ideal.Quotient.isDomain _
  have : Algebra.FiniteType k (A ⧸ x.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k x.asIdeal) Ideal.Quotient.mk_surjective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (A ⧸ x.asIdeal)
  have ht0 : IsClosed ({(⟨m, hm.isPrime⟩ : PrimeSpectrum (A ⧸ x.asIdeal))} :
      Set (Spec (CommRingCat.of (A ⧸ x.asIdeal)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm
  have hci : IsClosedImmersion (subIm A x) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hsurj : SurjectiveOnStalks (subIm A x) := hci.toSurjectiveOnStalks
  have hit0 : IsClosed ({subIm A x ⟨m, hm.isPrime⟩} : Set (Spec (CommRingCat.of A))) := by
    rw [show ({subIm A x ⟨m, hm.isPrime⟩} : Set (Spec (CommRingCat.of A)))
        = (subIm A x) '' {⟨m, hm.isPrime⟩} from (Set.image_singleton).symm]
    exact (IsClosedImmersion.isClosedEmbedding (subIm A x)).isClosedMap _ ht0
  have e0 : IsIso ((subIm A x).residueFieldMap ⟨m, hm.isPrime⟩) :=
    StkTr.isIso_residueFieldMap (subIm A x) _
  have e1 : IsIso ((subIm A x).residueFieldMap (GenBr.genPt (A ⧸ x.asIdeal))) :=
    StkTr.isIso_residueFieldMap (subIm A x) _
  have hz0 : IsZero (stalk Λ ((pull (subIm A x) Λ).obj H) ⟨m, hm.isPrime⟩) :=
    (hcl _ hit0).of_iso ((pullStkIso (subIm A x) Λ ⟨m, hm.isPrime⟩).app H)
  have hzg : IsZero (stalk Λ ((pull (subIm A x) Λ).obj H) (GenBr.genPt (A ⧸ x.asIdeal))) :=
    hz0.of_iso (spIsoM k (A ⧸ x.asIdeal) ⟨m, hm.isPrime⟩ ht0 ((pull (subIm A x) Λ).obj H)
      (LisseAt.pull (subIm A x) (hH.lisseAt _))).symm
  have hgen : subIm A x (GenBr.genPt (A ⧸ x.asIdeal)) = x := by
    apply PrimeSpectrum.ext
    simp only [Spec.map_apply, PrimeSpectrum.comap_asIdeal, CommRingCat.hom_ofHom,
      PrimeSpectrum.asIdeal_bot]
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hfin := hzg.of_iso ((pullStkIso (subIm A x) Λ (GenBr.genPt (A ⧸ x.asIdeal))).app H).symm
  rwa [hgen] at hfin

include k in
/-- **One closed-point stalk decides**: a lisse sheaf on an integral affine variety over an
algebraically closed field whose stalk at one closed point vanishes has all stalks zero. -/
theorem isZero_stalk_of_closedPt (H : EtSh Λ (Spec (CommRingCat.of A))) (hH : IsLisse Λ H)
    (y₀ : Spec (CommRingCat.of A)) (hy₀ : IsClosed ({y₀} : Set (Spec (CommRingCat.of A))))
    (h₀ : IsZero (stalk Λ H y₀)) (x : Spec (CommRingCat.of A)) : IsZero (stalk Λ H x) := by
  refine isZero_stalk_of_closed k A H hH (fun y hy => ?_) x
  have h2 := h₀.of_iso (spIsoM k A y₀ hy₀ H (hH.lisseAt _)).symm
  exact h2.of_iso (spIsoM k A y hy H (hH.lisseAt _))

include k in
/-- **A lisse sheaf with one vanishing closed-point stalk is zero.** -/
theorem isZero_of_closedPt (H : EtSh Λ (Spec (CommRingCat.of A))) (hH : IsLisse Λ H)
    (y₀ : Spec (CommRingCat.of A)) (hy₀ : IsClosed ({y₀} : Set (Spec (CommRingCat.of A))))
    (h₀ : IsZero (stalk Λ H y₀)) : IsZero H :=
  (isZero_iff_stalk Λ H).2 fun x => isZero_stalk_of_closedPt k A H hH y₀ hy₀ h₀ x

include k in
/-- **Vanishing of a lisse sheaf tested on a subscheme through a closed point**: if `i` is surjective
on stalks (for instance a closed immersion such as a parametrised line) and the pullback `i^*H`
vanishes, then `H` itself vanishes. -/
theorem isZero_of_isZero_pull {Z : Scheme.{0}} (i : Z ⟶ Spec (CommRingCat.of A))
    [SurjectiveOnStalks i] (H : EtSh Λ (Spec (CommRingCat.of A))) (hH : IsLisse Λ H) (t : Z)
    (ht : IsClosed ({i t} : Set (Spec (CommRingCat.of A)))) (h : IsZero ((pull i Λ).obj H)) :
    IsZero H :=
  isZero_of_closedPt k A H hH (i t) ht (stalk_isZero_of_isZero_pull i H h t)

end AllPts

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Nft =====
section

/-!
# S4-FourierC, part 21: `NFTbar` on a short exact sequence of lisse sheaves

`0 ⟶ H ⟶ M ⟶ Q ⟶ 0` lisse on `A¹` (`Λ` a finite field), `NFTbar₁ M` lisse, `NFTbar₂ M = 0`, `H, Q ≠ 0`.
No break hypothesis on `M`, `H`, `Q`:
* `genSurj_of_off`: surjectivity at the closed points of a nonempty basic open set gives generic surjectivity;
* `genSurj_tb`: `NFTbar₁ M ⟶ NFTbar₁ Q` is generically surjective (`NFTbar₂ H` has finite support);
* `epi_tb`, `isLisse_tb_quot`: it is an epimorphism and `NFTbar₁ Q` is lisse (`H⁰_c(A¹, NFTbar₁ Q) = 0`);
* `nftbar_two_sub`: `NFTbar₂ H = 0`;
* `tb_shortExact`, `isLisse_tb_sub`: `0 ⟶ NFTbar₁ H ⟶ NFTbar₁ M ⟶ NFTbar₁ Q ⟶ 0` is exact and `NFTbar₁ H` is lisse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial

section Gen

/-- Cardinalities in a short exact sequence of finite modules. -/
theorem card_of_shortExact {Λ : Type} [CommRing Λ] {S : ShortComplex (ModuleCat.{0} Λ)} (hS : S.ShortExact) :
    Nat.card S.X₂ = Nat.card S.X₁ * Nat.card S.X₃ := by
  have hi : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective _).1 hS.mono_f
  have hs : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective _).1 hS.epi_g
  have he : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 hS.exact
  have h1 : Nat.card S.X₁ = Nat.card (LinearMap.ker S.g.hom) := by
    rw [← he]
    exact Nat.card_congr (Equiv.ofInjective _ hi)
  have h2 : Nat.card S.X₃ = Nat.card (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    (Nat.card_congr (LinearMap.quotKerEquivOfSurjective _ hs).toEquiv).symm
  rw [h1, h2]
  exact Submodule.card_eq_card_quotient_mul_card (LinearMap.ker S.g.hom)

variable (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ]

/-- Surjectivity at the closed points of a nonempty basic open set gives surjectivity at the generic stalk. -/
theorem genSurj_of_off {G G' : EtSh Λ (A1 K)} (φ : G ⟶ G') (h : K[X]) (hh : h ≠ 0)
    (hφ : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) → x ∈ (A1 K).basicOpen (γA K[X] h) →
      Function.Surjective (((geomPtAt x).stalkF Λ).map φ).hom) : GenSurj K φ := by
  have hex : (ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel φ)
  have hC : IsZero (stalk Λ (cokernel φ) (GenBr.genPt K[X])) := by
    refine isZero_genStalk_of_off K _ h hh fun x hx hxh => ?_
    have h1 : Epi (((geomPtAt x).stalkF Λ).map φ) := (ModuleCat.epi_iff_surjective _).2 (hφ x hx hxh)
    have h2 : ((geomPtAt x).stalkF Λ).map φ ≫ ((geomPtAt x).stalkF Λ).map (cokernel.π φ) = 0 := by
      rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
    have h3 : ((geomPtAt x).stalkF Λ).map (cokernel.π φ) = 0 := by
      rw [← cancel_epi (((geomPtAt x).stalkF Λ).map φ), h2, Limits.comp_zero]
    have h4 : Epi (((geomPtAt x).stalkF Λ).map (cokernel.π φ)) := inferInstance
    exact IsZero.of_epi_eq_zero _ h3
  have hst := (exact_iff_stalk Λ _).1 hex (GenBr.genPt K[X])
  exact (ModuleCat.epi_iff_surjective _).1 (hst.epi_f (hC.eq_of_tgt _ _))

end Gen

section Main

end Main

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_NftF =====
section

/-!
# S4-FourierC, part 31: `NFTbar` on a short exact sequence of lisse sheaves with free stalks

`Λ` a finite chain ring (`𝔪 = (ϖ)`, `ϖ ^ n = 0`, `n` minimal), e.g. `O_λ / λ ^ n`; the analogue of part 21 (`_Nft`,
`Λ` a field).  `0 ⟶ H ⟶ M ⟶ Q ⟶ 0` lisse on `A¹`, the closed stalks of `M` and `Q` free, `Q ≠ 0`, `NFTbar₁ M` lisse
and `NFTbar₂ M = 0`:
* `free_of_ses`: in a short exact sequence of modules with free finite middle and right terms the left one is free;
* `freeClosed_tb_quot`, `isLisse_tb_quotF`: `NFTbar₁ Q` is lisse with free closed stalks;
The statements on `H` are in `_NftFs`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.EtFinite RamanujanPetersson.EtSpecial

section Gen

/-- The kernel of a surjection of finite free modules over a local ring is finite free. -/
theorem free_of_ses {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {S : ShortComplex (ModuleCat.{0} Λ)}
    (hS : S.ShortExact) (h2 : Module.Finite Λ S.X₂) (h2' : Module.Free Λ S.X₂) (h3 : Module.Free Λ S.X₃) :
    Module.Free Λ S.X₁ ∧ Module.Finite Λ S.X₁ := by
  have hg : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective _).1 hS.epi_g
  have hp : CategoryTheory.Projective S.X₃ := (IsProjective.iff_projective (R := Λ) S.X₃).1 inferInstance
  let sp := hS.splittingOfProjective
  have hr : ∀ x, sp.r.hom (S.f.hom x) = x := fun x => congrArg (fun φ => φ.hom x) sp.f_r
  have hfin : Module.Finite Λ S.X₁ := Module.Finite.of_surjective sp.r.hom fun x => ⟨_, hr x⟩
  have hproj : Module.Projective Λ S.X₁ := Module.Projective.of_split S.f.hom sp.r.hom (LinearMap.ext hr)
  exact ⟨Module.free_of_flat_of_isLocalRing, hfin⟩

variable (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ]

/-- The closed stalks of a nonzero lisse sheaf with free closed stalks have positive rank. -/
theorem closed_basis_free [Nontrivial Λ] {H : EtSh Λ (A1 K)} (hH : IsLisse Λ H) (hHf : C4.FreeClosedStalks Λ H)
    (h0 : ¬ IsZero H) (x : A1 K) (hx : IsClosed ({x} : Set (A1 K))) :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj H)) := by
  obtain ⟨h1, h2⟩ := hHf x hx
  let b := Module.Free.chooseBasis Λ (((geomPtAt x).stalkF Λ).obj H)
  have hne : Nonempty (Module.Free.ChooseBasisIndex Λ (((geomPtAt x).stalkF Λ).obj H)) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    exact h0 (isZero_of_closedPt K K[X] H hH x hx (ModuleCat.isZero_iff_subsingleton.2 b.repr.toEquiv.subsingleton))
  have hpos := Fintype.card_pos (α := Module.Free.ChooseBasisIndex Λ (((geomPtAt x).stalkF Λ).obj H))
  exact ⟨Fintype.card (Module.Free.ChooseBasisIndex Λ (((geomPtAt x).stalkF Λ).obj H)) - 1,
    ⟨b.reindex (Fintype.equivFinOfCardEq (by omega))⟩⟩

/-- In a short exact sequence of sheaves, the closed stalks of the kernel are free if the other two have free ones. -/
theorem freeClosed_of_ses [IsLocalRing Λ] {X : Scheme.{0}} {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact)
    (h2 : C4.FreeClosedStalks Λ S.X₂) (h3 : C4.FreeClosedStalks Λ S.X₃) : C4.FreeClosedStalks Λ S.X₁ := fun y hy =>
  free_of_ses (hS.map_of_exact ((geomPtAt y).stalkF Λ)) (h2 y hy).2 (h2 y hy).1 (h3 y hy).1

end Gen

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- `H⁰_c(A¹, NFTbar₁ M) = 0` for a nonzero lisse `M` with free closed stalks. -/
theorem hcZero_tbF [Nontrivial Λ] (M : EtSh Λ (A1 K)) (hM : IsLisse Λ M) (hMf : C4.FreeClosedStalks Λ M)
    (h0 : ¬ IsZero M) : HcZero (A1.cpt K) ((TB Fq K Λ ψ 1).obj M) := by
  have h : Subsingleton ((A1.cpt K).Hc Λ Set.univ (NFTbar Fq K Λ ψ 1 M) 0) :=
    fovLine Fq K Λ ψ p l hl m hΛ (lpsiLin Fq K Λ ψ l hl m hΛ) 0 _ M hM (closed_basis_free K hM hMf h0)
  exact (hcIso Λ (A1.cpt K) (tbIso Fq K Λ ψ 1 M) 0).injective.subsingleton

section Surj

end Surj

section Main

end Main

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_ZeroLn =====
section

/-!
# S4-FourierC, part 8: a lisse sheaf on `𝔸ⁿ` that vanishes on a line vanishes
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtFinite

section Line

variable (K : Type) [Field K] (n : ℕ)

/-- The section of `lineHom` along a unit direction `d i₀`. -/
def lineSec (z d : Fin n → K) (i₀ : Fin n) : K[X] →+* MvPolynomial (Fin n) K :=
  Polynomial.eval₂RingHom (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)
    ((MvPolynomial.X i₀ - MvPolynomial.C (z i₀)) * MvPolynomial.C ((d i₀)⁻¹))

variable {K n}

/-- **The ring map of a parametrised line with a unit direction is surjective.** -/
theorem lineHom_surjective (z d : Fin n → K) {i₀ : Fin n} (hd : d i₀ ≠ 0) :
    Function.Surjective (lineHom K n z d) := by
  have key : (lineHom K n z d).comp (lineSec K n z d i₀) = RingHom.id K[X] := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [lineSec, lineHom]
    · have h1 : lineSec K n z d i₀ X
          = (MvPolynomial.X i₀ - MvPolynomial.C (z i₀)) * MvPolynomial.C ((d i₀)⁻¹) := by
        simp [lineSec]
      have h2 : (lineHom K n z d) ((MvPolynomial.X i₀ - MvPolynomial.C (z i₀)) *
          MvPolynomial.C ((d i₀)⁻¹)) = C (d i₀) * X * C ((d i₀)⁻¹) := by
        simp [lineHom]
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, h1, h2]
      rw [mul_comm (C (d i₀)) X, mul_assoc, ← C_mul, mul_inv_cancel₀ hd, C_1, mul_one]
  intro p
  exact ⟨lineSec K n z d i₀ p, congrArg (fun f : K[X] →+* K[X] => f p) key⟩

/-- **A parametrised line with a unit direction is a closed immersion.** -/
theorem line_isClosedImmersion (z d : Fin n → K) {i₀ : Fin n} (hd : d i₀ ≠ 0) :
    IsClosedImmersion (line K n z d) :=
  IsClosedImmersion.spec_of_surjective _ (lineHom_surjective z d hd)

end Line

section Van

variable (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) {Λ : Type} [CommRing Λ]

open RamanujanPetersson.EtSpecial

include K in
/-- **A lisse sheaf on `𝔸ⁿ` whose restriction to one line vanishes is zero** (the line has a unit
direction, so it is a closed immersion through the closed point `line (A1o K)`). -/
theorem isZero_of_isZero_pull_line (z d : Fin n → K) {i₀ : Fin n} (hd : d i₀ ≠ 0)
    (H : EtSh Λ (AnP K n)) (hH : IsLisse Λ H) (h : IsZero ((pull (line K n z d) Λ).obj H)) :
    IsZero H := by
  have hci : IsClosedImmersion (line K n z d) := line_isClosedImmersion z d hd
  have hsurj : SurjectiveOnStalks (line K n z d) := hci.toSurjectiveOnStalks
  have hcl : IsClosed ({line K n z d (A1o K)} : Set (AnP K n)) := by
    rw [show ({line K n z d (A1o K)} : Set (AnP K n)) = (line K n z d) '' {A1o K} from
      (Set.image_singleton).symm]
    exact (IsClosedImmersion.isClosedEmbedding (line K n z d)).isClosedMap _ isClosed_A1o
  exact isZero_of_isZero_pull K (MvPolynomial (Fin n) K) (line K n z d) H hH (A1o K) hcl h

end Van

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Brk =====
section

/-!
# S4-FourierC, part 4: the Katz input is of Class (1) (`UpperNoFix K (L_ψ(T^N) ⊗ F) 1`)

The break hypothesis `hGb` of part 3 (`nftInvTw`, `nftTw_isZero`, `nftInvTw_isZero`) is discharged from a
hypothesis on `F` alone: all `∞`-breaks of `F` are `< N` (S4-EtH2-W `UpperTriv K F N`), `1 < N`, `p ∤ N`.
Indeed every `∞`-break of `L_ψ(T^N) ⊗ F` is then `N > 1`.

* `tensOneLeft`, `tensOneLeft_galRep`: the left-hand analogue of `AuxSheaf.tensOneEquiv` (a rank-one `L` in
  `L ⊗ F` turns the Galois action into `χ(σ) • σ`);
* `noFix_tens_left`: no nonzero `S`-fixed vector in `(L ⊗ F)_η̄` when `S` acts trivially on `F_η̄` and some
  `σ ∈ S` acts on `L_η̄` by a `χ σ` with `χ σ - 1` a unit;
* `rst_upper_le` (Herbrand, `Tw.map_upper12`): membership in `I(Q_L₂)^v` at a level `L₂ ≥ L₁` descends to
  membership in `I(Q_L₁)^v`;
* **`upperNoFix_twSh`**: `UpperTriv K F N`, `1 < N`, `p ∤ N`, `F` lisse ⟹ `UpperNoFix K (L_ψ(T^N) ⊗ F) 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtLpsi RamanujanPetersson.ArtinSchreier

section TensL

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

/-- `(L ⊗ F)_x̄ ≃ₗ F_x̄` for a stalk trivialisation `e : L_x̄ ≅ Λ` of the **left** factor. -/
def tensOneLeft (L F : EtSh Λ X) (x : X) (e : ((geomPtAt x).stalkF Λ).obj L ≅ ModuleCat.of Λ Λ) :
    stalk Λ (L ⊗ F) x ≃ₗ[Λ] stalk Λ F x :=
  ((tensStalk (geomPtAt x) L F).toLinearEquiv.trans
    (LinearEquiv.rTensor (stalk Λ F x) e.toLinearEquiv)).trans (TensorProduct.lid Λ (stalk Λ F x))

/-- `tensOneLeft` turns the Galois action on `(L ⊗ F)_x̄` into `χ(σ) • σ`. -/
theorem tensOneLeft_galRep (L F : EtSh Λ X) (x : X)
    (e : ((geomPtAt x).stalkF Λ).obj L ≅ ModuleCat.of Λ Λ) (χ : Gal x → Λ)
    (hχ : ∀ σ, ((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L ≫ e.hom =
      e.hom ≫ smulHom Λ (χ σ))
    (σ : Gal x) (v : stalk Λ (L ⊗ F) x) :
    tensOneLeft L F x e (galRep Λ (L ⊗ F) x σ v) = χ σ • galRep Λ F x σ (tensOneLeft L F x e v) := by
  rw [galRep_apply, galRep_apply]
  have hT := stalkAut_tensStalk_apply (geomPtAt x) (galSpec_comp x σ) L F v
  have key : ∀ w : TensorProduct Λ (stalk Λ L x) (stalk Λ F x),
      TensorProduct.lid Λ (stalk Λ F x) (LinearEquiv.rTensor (stalk Λ F x) e.toLinearEquiv
        (TensorProduct.map (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L).hom
          (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F).hom w)) =
      χ σ • (((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F).hom
        (TensorProduct.lid Λ (stalk Λ F x) (LinearEquiv.rTensor (stalk Λ F x) e.toLinearEquiv w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul a b =>
      rw [TensorProduct.map_tmul, LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul,
        TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul, smul_smul]
      congr 1
      exact apply_of_aut e (hχ σ) a
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  have h2 := key ((tensStalk (geomPtAt x) L F).hom.hom v)
  rw [← ModuleCat.hom_tensorHom, ← hT] at h2
  exact h2

/-- **No nonzero `S`-fixed vector after a left twist**: `S` acts trivially on `F_x̄` and some `σ ∈ S` acts on
the rank-one `L_x̄` by a `χ σ` with `χ σ - 1` a unit. -/
theorem noFix_tens_left (L F : EtSh Λ X) (x : X) (S : Set (Gal x))
    (e : ((geomPtAt x).stalkF Λ).obj L ≅ ModuleCat.of Λ Λ) (χ : Gal x → Λ)
    (hχ : ∀ σ, ((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app L ≫ e.hom =
      e.hom ≫ smulHom Λ (χ σ))
    (hF : ∀ σ ∈ S, ∀ w : stalk Λ F x, galRep Λ F x σ w = w)
    (hS : ∃ σ ∈ S, IsUnit (χ σ - 1)) : EtH2W.NoFix (L ⊗ F) x S := by
  intro v hv
  obtain ⟨σ, hσ, hu⟩ := hS
  have h := tensOneLeft_galRep L F x e χ hχ σ v
  rw [hv σ hσ, hF σ hσ] at h
  have h0 : (χ σ - 1) • tensOneLeft L F x e v = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  obtain ⟨u, hu'⟩ := hu
  have hz : tensOneLeft L F x e v = 0 := by
    calc tensOneLeft L F x e v
        = (((u⁻¹ : Λˣ) : Λ) * ((u : Λˣ) : Λ)) • tensOneLeft L F x e v := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = ((u⁻¹ : Λˣ) : Λ) • ((χ σ - 1) • tensOneLeft L F x e v) := by rw [mul_smul, hu']
      _ = 0 := by rw [h0, smul_zero]
  exact (tensOneLeft L F x e).map_eq_zero_iff.1 hz

end TensL

section Herb

end Herb

section Brk

end Brk

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_IrrF =====
section

/-!
# S4-FourierC, part 32 (T2, T3 over `O_λ / λ ^ n`): irreducibility relative to free quotients

`Λ` a finite chain ring (`𝔪 = (ϖ)`, `ϖ ^ n = 0`, `n` minimal), e.g. `O_λ / λ ^ n`.  `IsIrrFree Λ G`: the lisse sheaf
`G ≠ 0` has no nonzero proper lisse subsheaf whose quotient is lisse with free closed stalks.  This is the level-`n`
form of "irreducible over `E_λ`" (part 34); over a field it is `IsIrrLisse`.
* `isIrrFree_of_tb`, **`isIrrFree_nft`**: `NFT₁` preserves it (for `∞`-breaks `> 1`);
* **`isIrrFree_nftTw`**, **`isIrrFree_auxR`** (Katz pp. 26-27): the Katz input on the line `b = 0` and `G₁` on `A²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB RamanujanPetersson.AuxSheaf

section Def

variable (Λ : Type) [CommRing Λ] {X Z : Scheme.{0}}

/-- A nonzero lisse sheaf without nonzero proper lisse subsheaves whose quotient is lisse with free closed stalks. -/
def IsIrrFree (G : EtSh Λ X) : Prop :=
  IsLisse Λ G ∧ ¬ IsZero G ∧
    ∀ (H : EtSh Λ X) (i : H ⟶ G), Mono i → IsLisse Λ H → IsLisse Λ (cokernel i) →
      C4.FreeClosedStalks Λ (cokernel i) → IsZero H ∨ IsIso i

variable {Λ}

/-- `IsIrrFree` transports along an isomorphism. -/
theorem IsIrrFree.of_iso {G G' : EtSh Λ X} (e : G ≅ G') (h : IsIrrFree Λ G) : IsIrrFree Λ G' := by
  refine ⟨h.1.of_iso e, fun hz => h.2.1 (hz.of_iso e), fun H i hi hH hc hf => ?_⟩
  have := hi
  have hc' : IsLisse Λ (cokernel (i ≫ e.inv)) := hc.of_iso (cokernelCompIsIso i e.inv).symm
  rcases h.2.2 H (i ≫ e.inv) inferInstance hH hc'
    (EtCupA.freeClosedStalks_of_iso (cokernelCompIsIso i e.inv).symm hf) with h0 | h1
  · exact Or.inl h0
  · refine Or.inr ?_
    have := h1
    have h2 : IsIso ((i ≫ e.inv) ≫ e.hom) := inferInstance
    simpa using h2

/-- `IsIrrFree` descends along a map that detects vanishing of lisse sheaves and preserves free closed stalks. -/
theorem isIrrFree_of_pull (i : Z ⟶ X)
    (hz : ∀ H : EtSh Λ X, IsLisse Λ H → IsZero ((pull i Λ).obj H) → IsZero H)
    (hfr : ∀ H : EtSh Λ X, C4.FreeClosedStalks Λ H → C4.FreeClosedStalks Λ ((pull i Λ).obj H))
    (G : EtSh Λ X) (hG : IsLisse Λ G) (h : IsIrrFree Λ ((pull i Λ).obj G)) : IsIrrFree Λ G := by
  refine ⟨hG, fun h0 => h.2.1 (Functor.map_isZero _ h0), fun H j hj hH hc hf => ?_⟩
  have := hj
  have := Functor.PreservesHomology.preservesCokernel (pull i Λ) j
  have hcIso : (pull i Λ).obj (cokernel j) ≅ cokernel ((pull i Λ).map j) :=
    PreservesCokernel.iso (pull i Λ) j
  have hcl : IsLisse Λ (cokernel ((pull i Λ).map j)) := (IsLisse.pull i hc).of_iso hcIso
  rcases h.2.2 ((pull i Λ).obj H) ((pull i Λ).map j) inferInstance (IsLisse.pull i hH) hcl
    (EtCupA.freeClosedStalks_of_iso hcIso (hfr _ hf)) with h0 | h1
  · exact Or.inl (hz H hH h0)
  · refine Or.inr ?_
    have := h1
    have hz2 : IsZero (cokernel j) :=
      hz _ hc ((isZero_cokernel_of_epi ((pull i Λ).map j)).of_iso hcIso)
    have : Epi j := Preadditive.epi_of_isZero_cokernel j hz2
    exact isIso_of_mono_of_epi j

end Def

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Inp =====
section

/-!
# S4-FourierC, part 2: the Fourier input `L_ψ(T^N) ⊗ F` and the lisseness of its transform (K11, step 2)

Everything here is read off the auxiliary sheaf `G_1 = auxR F N e 1` on `A^2` through `auxLine0Iso` (T1): the
Fourier transform of the Katz input needs no separate Grothendieck-Ogg-Shafarevich count.

* `isLisse_twSh` : `L_ψ(T^N) ⊗ F` is lisse;
* **`isLisse_nftTw`** : `NFT_1(L_ψ(T^N) ⊗ F)` is lisse (K11 step 2), from `AuxSheaf.auxR_isLisse`;
* **`nftTw_stalk_basis`** : its stalk at every `K`-rational geometric point of `A¹` is free of rank `r`
  (`AuxSheaf.auxR_stalk_basis`, the fibrewise count `K4C`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Lisse2D RamanujanPetersson.AuxSheaf RamanujanPetersson.FourierA

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ' : ((l ^ m : ℕ) : Λ) = 0)

omit [IsAlgClosed K] [Algebra.IsAlgebraic Fq K] [IsNoetherianRing Λ] [Finite Λ] in
/-- The Fourier input `L_ψ(T^N) ⊗ F` is lisse. -/
theorem isLisse_twSh (N : ℕ) (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F) :
    IsLisse Λ (twSh Fq K Λ ψ N F) :=
  (isLisse_Lpsi Fq Λ ψ _ _ _).tens hFl

/-- The line `b = 0` in `A^2`, `s ↦ (s, 0)`. -/
abbrev ln0 (K : Type) [Field K] : A1 K ⟶ AnP K 2 := line K 2 0 ![1, 0]

omit [IsAlgClosed K] [Algebra.IsAlgebraic Fq K] [IsNoetherianRing Λ] [Finite Λ] in
theorem ln0_toSpecK : ln0 K ≫ AnP.toSpecK K 2 = A1.toSpecK K := line_toSpecK 0 ![1, 0]

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Inv =====
section

/-!
# S4-FourierC, part 3: Fourier inversion for the Katz input `L_ψ(T^N) ⊗ F` (K11, step 1)

S4-FourierB's involutivity (Laumon 1.2.2.1) applied to `Kx = L_ψ(T^N) ⊗ F`, with the two sheaf-side
hypotheses discharged here and the break hypothesis (`UpperNoFix K Kx 1`, Katz Class (1)) left to the caller:

* `freeClosed_twSh` : the closed stalks of `Kx` are free of finite rank;
* **`nftInvTw`** : `NFTbar_1(NFT_1 Kx) ≅ Kx`;
* **`nftTw_isZero`** : `NFT_q Kx = 0` for `q ≠ 1`;
* **`nftInvTw_isZero`** : `NFTbar_q(NFT_1 Kx) = 0` for `q ≠ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.FourierA RamanujanPetersson.FourierB

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

omit [IsAlgClosed K] [Algebra.IsAlgebraic Fq K] [IsNoetherianRing Λ] [Finite Λ] in
/-- The closed stalks of `Kx = L_ψ(T^N) ⊗ F` are free of finite rank. -/
theorem freeClosed_twSh (N : ℕ) (F : EtSh Λ (A1 K)) (hF : EtPBC.C4.FreeClosedStalks Λ F) :
    EtPBC.C4.FreeClosedStalks Λ (twSh Fq K Λ ψ N F) := by
  intro y hy
  obtain ⟨hf1, hf2⟩ := hF y hy
  obtain ⟨hl1, hl2⟩ :=
    freeClosedStalks_Lpsi Fq Λ ψ (X := A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N)) y hy
  have : Module.Free Λ (((geomPtAt y).stalkF Λ).obj F) := hf1
  have : Module.Finite Λ (((geomPtAt y).stalkF Λ).obj F) := hf2
  have : Module.Free Λ (((geomPtAt y).stalkF Λ).obj (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N)))) := hl1
  have : Module.Finite Λ (((geomPtAt y).stalkF Λ).obj (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N)))) := hl2
  have eT : ((geomPtAt y).stalkF Λ).obj (twSh Fq K Λ ψ N F) ≅
      ModuleCat.of Λ (TensorProduct Λ
        (((geomPtAt y).stalkF Λ).obj (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N))))
        (((geomPtAt y).stalkF Λ).obj F)) :=
    tensStalk (geomPtAt y) (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N))) F
  exact ⟨Module.Free.of_equiv eT.toLinearEquiv.symm, Module.Finite.equiv eT.toLinearEquiv.symm⟩

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_LatU =====
section

/-!
# S4-FourierC, part 34: stable saturated sublattices and their reductions (compactness)

`O` a commutative ring, `ϖ ∈ O`, `T` an `O`-module, complete for the `ϖ`-adic topology, with `T / ϖ ^ n T` finite, and a
representation `ρ` of a group (or monoid) `Γ` on `T` (e.g. `O = O_λ`, `T` a stable lattice in an `E_λ`-representation).
* `IsIrrLat ϖ ρ`: the only stable saturated submodules of `T` are `0` and `T` (i.e. `T ⊗ E_λ` is irreducible, part 35);
* `LevSub ϖ ρ n U`: `U ⊇ ϖ ^ n T` is stable, pure modulo `ϖ ^ n`, not inside `ϖ T`, and `U + ϖ T ≠ T`;
* **`exists_level`**: if `T` is `IsIrrLat`, then for some `n ≥ 1` there is no `LevSub` at level `n` (Koenig's lemma).
-/

set_option autoImplicit false

namespace RamanujanPetersson.FourierC

open CategoryTheory

variable {O : Type*} [CommRing O] {T : Type*} [AddCommGroup T] [Module O T]

/-- `U + ϖ ^ n T`. -/
def upL (ϖ : O) (n : ℕ) (U : Submodule O T) : Submodule O T := U ⊔ LinearMap.range (ϖ ^ n • (LinearMap.id : T →ₗ[O] T))

variable (ϖ : O)

theorem mem_upL {n : ℕ} {U : Submodule O T} {x : T} : x ∈ upL ϖ n U ↔ ∃ y, x - ϖ ^ n • y ∈ U := by
  rw [upL, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, by simpa using hu⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, hy, _, ⟨y, rfl⟩, by simp⟩

theorem le_upL (n : ℕ) (U : Submodule O T) : U ≤ upL ϖ n U := le_sup_left

theorem smul_mem_upL (n : ℕ) (U : Submodule O T) (t : T) : ϖ ^ n • t ∈ upL ϖ n U :=
  (mem_upL ϖ).2 ⟨t, by simp⟩

theorem upL_anti {n m : ℕ} (h : n ≤ m) (U : Submodule O T) : upL ϖ m U ≤ upL ϖ n U := fun x hx => by
  obtain ⟨y, hy⟩ := (mem_upL ϖ).1 hx
  refine (mem_upL ϖ).2 ⟨ϖ ^ (m - n) • y, ?_⟩
  rwa [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

theorem upL_mono {n : ℕ} {U U' : Submodule O T} (h : U ≤ U') : upL ϖ n U ≤ upL ϖ n U' := sup_le_sup_right h _

theorem upL_eq_self {n : ℕ} {U : Submodule O T} (h : ∀ t, ϖ ^ n • t ∈ U) : upL ϖ n U = U :=
  le_antisymm (fun x hx => by
    obtain ⟨y, hy⟩ := (mem_upL ϖ).1 hx
    simpa using U.add_mem hy (h y)) (le_upL ϖ n U)

theorem upL_upL {n m : ℕ} (h : n ≤ m) (U : Submodule O T) : upL ϖ n (upL ϖ m U) = upL ϖ n U := by
  refine le_antisymm (fun x hx => ?_) (upL_mono ϖ (le_upL ϖ m U))
  obtain ⟨y, hy⟩ := (mem_upL ϖ).1 hx
  have h1 := (upL ϖ n U).add_mem (upL_anti ϖ h U hy) (smul_mem_upL ϖ n U y)
  simpa using h1

variable {Γ : Type*} [Monoid Γ] (ρ : Representation O Γ T)

/-- The only stable saturated submodules are `0` and `T`. -/
def IsIrrLat : Prop :=
  ∀ W : Submodule O T, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → (∀ t, ϖ • t ∈ W → t ∈ W) → W = ⊥ ∨ W = ⊤

/-- The preimage in `T` of a stable proper nonzero submodule of `T / ϖ ^ n T` with free quotient. -/
structure LevSub (n : ℕ) (U : Submodule O T) : Prop where
  stable : ∀ g, ∀ v ∈ U, ρ g v ∈ U
  smul_mem : ∀ t, ϖ ^ n • t ∈ U
  not_le : ∃ u ∈ U, u ∉ upL ϖ 1 (⊥ : Submodule O T)
  ne_top : upL ϖ 1 U ≠ ⊤
  pure : ∀ j ≤ n, ∀ x, ϖ ^ j • x ∈ U → x ∈ upL ϖ (n - j) U

variable {ϖ ρ}

/-- Reduction from level `m` to level `n ≤ m`. -/
theorem LevSub.up {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) {U : Submodule O T} (hU : LevSub ϖ ρ m U) :
    LevSub ϖ ρ n (upL ϖ n U) where
  stable g v hv := by
    obtain ⟨y, hy⟩ := (mem_upL ϖ).1 hv
    refine (mem_upL ϖ).2 ⟨ρ g y, ?_⟩
    have := hU.stable g _ hy
    rwa [map_sub, map_smul] at this
  smul_mem := smul_mem_upL ϖ n U
  not_le := by
    obtain ⟨u, hu, hu'⟩ := hU.not_le
    exact ⟨u, le_upL ϖ n U hu, hu'⟩
  ne_top := by
    rw [upL_upL ϖ hn]
    exact hU.ne_top
  pure j hj x hx := by
    obtain ⟨y, hy⟩ := (mem_upL ϖ).1 hx
    have h1 : ϖ ^ j • (x - ϖ ^ (n - j) • y) ∈ U := by
      rwa [smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' hj]
    have h2 := upL_anti ϖ (show n - j ≤ m - j by omega) U (hU.pure j (hj.trans h) _ h1)
    have h3 := (upL ϖ (n - j) U).add_mem h2 (smul_mem_upL ϖ (n - j) U y)
    rw [sub_add_cancel] at h3
    exact upL_mono ϖ (le_upL ϖ n U) h3

theorem finite_levSub (n : ℕ) (hfin : Finite (T ⧸ upL ϖ n (⊥ : Submodule O T))) :
    Finite {U : Submodule O T // LevSub ϖ ρ n U} := by
  have h1 : Finite (Submodule O (T ⧸ upL ϖ n (⊥ : Submodule O T))) :=
    Finite.of_injective (fun U => (U : Set (T ⧸ upL ϖ n (⊥ : Submodule O T)))) SetLike.coe_injective
  refine Finite.of_injective (fun U : {U : Submodule O T // LevSub ϖ ρ n U} =>
    U.1.map (upL ϖ n (⊥ : Submodule O T)).mkQ) fun U U' h => Subtype.ext ?_
  have hle : ∀ V : {U : Submodule O T // LevSub ϖ ρ n U}, upL ϖ n (⊥ : Submodule O T) ≤ V.1 := fun V x hx => by
    obtain ⟨y, hy⟩ := (mem_upL ϖ).1 hx
    rw [Submodule.mem_bot, sub_eq_zero] at hy
    rw [hy]
    exact V.2.smul_mem y
  have h2 := congrArg (Submodule.comap (upL ϖ n (⊥ : Submodule O T)).mkQ) h
  simp only [Submodule.comap_map_mkQ] at h2
  rwa [sup_eq_right.2 (hle U), sup_eq_right.2 (hle U')] at h2

variable (ϖ ρ) in
/-- The inverse system of the `LevSub`s at the levels `n + 1`. -/
def levFun : ℕᵒᵖ ⥤ Type _ where
  obj n := {U : Submodule O T // LevSub ϖ ρ (n.unop + 1) U}
  map {_ m} f := ↾ fun U => ⟨upL ϖ (m.unop + 1) U.1, U.2.up (by omega) (by have := f.unop.le; omega)⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro U
    exact Subtype.ext (upL_eq_self ϖ U.2.smul_mem)
  map_comp {_ _ _} f g := by
    apply ConcreteCategory.hom_ext
    intro U
    exact Subtype.ext (upL_upL ϖ (by have := g.unop.le; omega) U.1).symm

/-- A compatible system of `LevSub`s gives a nonzero proper stable saturated submodule. -/
theorem not_isIrrLat_of_system [IsPrecomplete (Ideal.span {ϖ}) T] (U : ℕ → Submodule O T)
    (hU : ∀ n, LevSub ϖ ρ (n + 1) (U n)) (hc : ∀ n, upL ϖ (n + 1) (U (n + 1)) = U n) : ¬ IsIrrLat ϖ ρ := by
  intro hirr
  have hsucc : ∀ n, U (n + 1) ≤ U n := fun n => (le_upL ϖ (n + 1) _).trans (hc n).le
  have hanti : Antitone U := antitone_nat_of_succ_le hsucc
  have hst : ∀ g, ∀ v ∈ ⨅ n, U n, ρ g v ∈ ⨅ n, U n := fun g v hv => by
    rw [Submodule.mem_iInf] at hv ⊢
    exact fun n => (hU n).stable g v (hv n)
  have hsat : ∀ t, ϖ • t ∈ ⨅ n, U n → t ∈ ⨅ n, U n := fun t ht => by
    rw [Submodule.mem_iInf] at ht ⊢
    intro n
    have h1 := (hU (n + 1)).pure 1 (by omega) t (by rw [pow_one]; exact ht (n + 1))
    rw [Nat.add_sub_cancel, hc n] at h1
    exact h1
  rcases hirr (⨅ n, U n) hst hsat with h | h
  · -- a nonzero element of the limit
    obtain ⟨u₀, hu₀, hu₀'⟩ := (hU 0).not_le
    have hstep : ∀ n, ∀ u : U n, ∃ u' : U (n + 1), ∃ y, (u : T) - u' = ϖ ^ (n + 1) • y := fun n u => by
      obtain ⟨y, hy⟩ := (mem_upL ϖ).1 ((hc n).ge u.2)
      exact ⟨⟨_, hy⟩, y, by simp⟩
    choose nx hnx using hstep
    let f : ∀ n, U n := fun n => Nat.rec (motive := fun n => U n) ⟨u₀, hu₀⟩ (fun n u => nx n u) n
    have hf : ∀ n, ∃ y, ((f n).1 : T) - (f (n + 1)).1 = ϖ ^ (n + 1) • y := fun n => hnx n (f n)
    have hI : ∀ (n : ℕ) (x : T), x ∈ (Ideal.span {ϖ} ^ n • ⊤ : Submodule O T) ↔ ∃ y, x = ϖ ^ n • y := by
      intro n x
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy.symm⟩⟩
    have hf' : ∀ k n, ∃ y, (f n : T) - f (n + k) = ϖ ^ (n + 1) • y := by
      intro k
      induction k with
      | zero => exact fun n => ⟨0, by simp⟩
      | succ k ih =>
        intro n
        obtain ⟨y, hy⟩ := ih n
        obtain ⟨z, hz⟩ := hf (n + k)
        refine ⟨y + ϖ ^ k • z, ?_⟩
        have e : (f n : T) - f (n + (k + 1)) = ((f n : T) - f (n + k)) + ((f (n + k) : T) - f (n + k + 1)) := by
          rw [sub_add_sub_cancel]; rfl
        rw [e, hy, hz, smul_add, smul_smul, ← pow_add]
        congr 3
        omega
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {ϖ}) (M := T) inferInstance (f := fun n => (f n : T))
      (fun {a b} hab => by
        rw [SModEq.sub_mem, hI]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        obtain ⟨y, hy⟩ := hf' k a
        exact ⟨ϖ • y, by rw [hy, smul_smul, ← pow_succ]⟩)
    have hL' : ∀ n, ∃ y, (f n : T) - L = ϖ ^ n • y := fun n => (hI n _).1 (SModEq.sub_mem.1 (hL n))
    have hLU : ∀ n, L ∈ U n := fun n => by
      obtain ⟨y, hy⟩ := hL' (n + 1)
      have h1 := (U n).sub_mem (hsucc n (f (n + 1)).2) ((hU n).smul_mem y)
      rwa [← hy, sub_sub_cancel] at h1
    have hL0 : L = 0 := by
      have h1 : L ∈ ⨅ n, U n := (Submodule.mem_iInf _).2 hLU
      rwa [h, Submodule.mem_bot] at h1
    apply hu₀'
    obtain ⟨y, hy⟩ := hL' 1
    obtain ⟨z, hz⟩ := hf 0
    refine (mem_upL ϖ).2 ⟨y + z, ?_⟩
    rw [Submodule.mem_bot, sub_eq_zero]
    rw [hL0, sub_zero] at hy
    have hz' : u₀ - (f 1).1 = ϖ ^ 1 • z := hz
    rw [hy, sub_eq_iff_eq_add] at hz'
    rw [hz', smul_add, add_comm]
  · refine (hU 0).ne_top ?_
    rw [eq_top_iff, ← h]
    exact (iInf_le _ 0).trans (le_upL ϖ 1 _)

/-- **Compactness**: if `T` has no nonzero proper stable saturated submodule, then at some finite level `n ≥ 1` there
is no nonzero proper stable submodule of `T / ϖ ^ n T` with free quotient. -/
theorem exists_level [IsPrecomplete (Ideal.span {ϖ}) T] (hfin : ∀ n, Finite (T ⧸ upL ϖ (n + 1) (⊥ : Submodule O T)))
    (h : IsIrrLat ϖ ρ) : ∃ n, 1 ≤ n ∧ ∀ U, ¬ LevSub ϖ ρ n U := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ j : ℕᵒᵖ, Finite ((levFun ϖ ρ).obj j) := fun j => finite_levSub _ (hfin _)
  have h2 : ∀ j : ℕᵒᵖ, Nonempty ((levFun ϖ ρ).obj j) := fun j => by
    obtain ⟨U, hU⟩ := hcon (j.unop + 1) (by omega)
    exact ⟨⟨U, hU⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system (levFun ϖ ρ)
  refine not_isIrrLat_of_system (ρ := ρ) (fun n => (s (Opposite.op n)).1) (fun n => (s (Opposite.op n)).2) (fun n => ?_) h
  exact congrArg Subtype.val (hs (homOfLE (Nat.le_succ n)).op)

end RamanujanPetersson.FourierC


end

-- ===== S4.Def_RP_FourierC_LatR =====
section

/-!
# S4-FourierC, part 35: irreducibility over `E_λ` and at a finite level

`O` a local ring with maximal ideal `(ϖ)`, `T` a finite `ϖ`-adically complete `O`-module, `ρ` a representation of `Γ` on
`T`; `Λ` a local ring with maximal ideal `(φ ϖ)`, `(φ ϖ) ^ n = 0` (`n` minimal), `φ : O → Λ` onto (`Λ = O / ϖ ^ n`).
* `IsIrrFreeRep ρ'`: the only stable submodules of the `Λ`-module `V` with free quotient are `0` and `V`;
* `IsRed φ ϖ n ρ ρ' r`: `r : T → V` is the reduction modulo `ϖ ^ n`, equivariant;
* **`isIrrFreeRep_of_level`**, **`isIrrLat_of_isIrrFreeRep`**: `T` is irreducible (`IsIrrLat`) iff its reductions are
  `IsIrrFreeRep`, for the level `n` of `exists_level` in one direction and for any one level in the other;
* **`isIrrLat_iff_field`**: `IsIrrLat` is irreducibility of `T ⊗ E`, `E` the fraction field of `O`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.FourierC

/-- The only stable submodules with free quotient are `0` and everything. -/
def IsIrrFreeRep {Λ : Type*} [CommRing Λ] {V : Type*} [AddCommGroup V] [Module Λ V] {Γ : Type*} [Monoid Γ]
    (ρ : Representation Λ Γ V) : Prop :=
  ∀ U : Submodule Λ V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → Module.Free Λ (V ⧸ U) → U = ⊥ ∨ U = ⊤

section Red

variable {O : Type*} [CommRing O] {T : Type*} [AddCommGroup T] [Module O T] {Γ : Type*} [Monoid Γ]
  {Λ : Type} [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V] (φ : O →+* Λ) (ϖ : O) (n : ℕ)
  (ρ : Representation O Γ T) (ρ' : Representation Λ Γ V) (r : T →ₛₗ[φ] V)

/-- `r : T → V` is the reduction modulo `ϖ ^ n`, compatibly with the group actions. -/
structure IsRed : Prop where
  surj : Function.Surjective r
  ker : ∀ t, r t = 0 → ∃ s, t = ϖ ^ n • s
  zero : ∀ s, r (ϖ ^ n • s) = 0
  equi : ∀ g t, r (ρ g t) = ρ' g (r t)

variable {φ ϖ n ρ ρ' r}

/-- `T / ϖ ^ n T` is finite if `V` is. -/
theorem finite_quot_of_isRed (hr : IsRed φ ϖ n ρ ρ' r) [Finite V] : Finite (T ⧸ upL ϖ n (⊥ : Submodule O T)) := by
  have hle : upL ϖ n (⊥ : Submodule O T) ≤ LinearMap.ker r := fun x hx => by
    obtain ⟨y, hy⟩ := (mem_upL ϖ).1 hx
    rw [Submodule.mem_bot, sub_eq_zero] at hy
    rw [LinearMap.mem_ker, hy, hr.zero]
  refine Finite.of_injective ((upL ϖ n (⊥ : Submodule O T)).liftQ r hle) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, eq_bot_iff, Submodule.map_le_iff_le_comap]
  intro x hx
  obtain ⟨s, rfl⟩ := hr.ker x hx
  rw [Submodule.mem_comap, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact smul_mem_upL ϖ n ⊥ s

/-- A stable proper nonzero submodule of `V` with free quotient gives a `LevSub`. -/
theorem levSub_comap [RingHomSurjective φ] [IsLocalRing Λ] (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {φ ϖ})
    (hn' : ∀ m < n, φ ϖ ^ m ≠ 0) (hr : IsRed φ ϖ n ρ ρ' r) [Module.Finite Λ V] {U : Submodule Λ V}
    (hU : ∀ g, ∀ v ∈ U, ρ' g v ∈ U) (hf : Module.Free Λ (V ⧸ U)) (h0 : U ≠ ⊥) (h1 : U ≠ ⊤) :
    LevSub ϖ ρ n (U.comap r) := by
  have hker : ∀ t, ϖ ^ n • t ∈ U.comap r := fun t => by
    rw [Submodule.mem_comap, hr.zero]
    exact U.zero_mem
  have hpure : ∀ j ≤ n, ∀ x, ϖ ^ j • x ∈ U.comap r → x ∈ upL ϖ (n - j) (U.comap r) := fun j hj x hx => by
    rw [Submodule.mem_comap, LinearMap.map_smulₛₗ, map_pow] at hx
    have h2 : φ ϖ ^ (n - (n - j)) • (U.mkQ (r x)) = 0 := by
      rw [Nat.sub_sub_self hj, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
    obtain ⟨y, hy⟩ := EtArithC2.pure_free hϖ hn' (n - j) (by omega) _ h2
    obtain ⟨v, rfl⟩ := U.mkQ_surjective y
    obtain ⟨t, rfl⟩ := hr.surj v
    refine (mem_upL ϖ).2 ⟨t, ?_⟩
    rw [Submodule.mem_comap, map_sub, LinearMap.map_smulₛₗ, map_pow, ← Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hy
  refine ⟨fun g v hv => ?_, hker, ?_, fun htop => h1 ?_, hpure⟩
  · rw [Submodule.mem_comap] at hv ⊢
    rw [hr.equi]
    exact hU g _ hv
  · by_contra hcon
    push Not at hcon
    have h2 : ∀ k ≤ n, ∀ u ∈ U.comap r, ∃ s, u = ϖ ^ k • s := by
      intro k
      induction k with
      | zero => exact fun _ u _ => ⟨u, by simp⟩
      | succ k ih =>
        intro hk u hu
        obtain ⟨s, rfl⟩ := ih (by omega) u hu
        obtain ⟨y, hy⟩ := (mem_upL ϖ).1 (hpure k (by omega) s hu)
        obtain ⟨z, hz⟩ := (mem_upL ϖ).1 (hcon _ hy)
        rw [Submodule.mem_bot, sub_eq_zero, sub_eq_iff_eq_add] at hz
        refine ⟨z + ϖ ^ (n - k - 1) • y, ?_⟩
        have e : ϖ ^ (n - k) = ϖ * ϖ ^ (n - k - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hz, e, pow_one, mul_smul, ← smul_add, smul_smul, ← pow_succ]
    refine h0 (eq_bot_iff.2 fun v hv => ?_)
    obtain ⟨t, rfl⟩ := hr.surj v
    obtain ⟨s, rfl⟩ := h2 n le_rfl t hv
    rw [Submodule.mem_bot, hr.zero]
  · have h2 : ∀ k, ∀ x, x ∈ upL ϖ k (U.comap r) := by
      intro k
      induction k with
      | zero => exact fun x => (mem_upL ϖ).2 ⟨x, by simp⟩
      | succ k ih =>
        intro x
        obtain ⟨y, hy⟩ := (mem_upL ϖ).1 (ih x)
        obtain ⟨z, hz⟩ := (mem_upL ϖ).1 (htop.ge (Submodule.mem_top (x := y)))
        refine (mem_upL ϖ).2 ⟨z, ?_⟩
        have h3 := (U.comap r).add_mem hy ((U.comap r).smul_mem (ϖ ^ k) hz)
        rwa [smul_sub, smul_smul, pow_one, ← pow_succ, sub_add_sub_cancel] at h3
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨t, rfl⟩ := hr.surj v
    have h3 := h2 n t
    rwa [upL_eq_self ϖ hker] at h3

/-- Without `LevSub`s at level `n`, the reduction at level `n` is irreducible relative to free quotients. -/
theorem isIrrFreeRep_of_level [RingHomSurjective φ] [IsLocalRing Λ]
    (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {φ ϖ})
    (hn' : ∀ m < n, φ ϖ ^ m ≠ 0) (hr : IsRed φ ϖ n ρ ρ' r) [Module.Finite Λ V]
    (h : ∀ U, ¬ LevSub ϖ ρ n U) : IsIrrFreeRep ρ' := fun U hU hf => by
  by_contra hcon
  rw [not_or] at hcon
  exact h _ (levSub_comap hϖ hn' hr hU hf hcon.1 hcon.2)

/-- If one reduction (level `n ≥ 1`) is irreducible relative to free quotients, then `T` is irreducible. -/
theorem isIrrLat_of_isIrrFreeRep [IsLocalRing O] (hϖO : ϖ ∈ IsLocalRing.maximalIdeal O) [Module.Finite O T]
    [IsHausdorff (Ideal.span {ϖ}) T]
    [RingHomSurjective φ] [IsLocalRing Λ] (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {φ ϖ})
    (hn : φ ϖ ^ n = 0) (h1n : 1 ≤ n) (hr : IsRed φ ϖ n ρ ρ' r) (h : IsIrrFreeRep ρ') : IsIrrLat ϖ ρ := by
  intro W hW hsat
  have hsat' : ∀ k t, ϖ ^ k • t ∈ W → t ∈ W := by
    intro k
    induction k with
    | zero => exact fun t ht => by simpa using ht
    | succ k ih => exact fun t ht => ih t (hsat _ (by rwa [smul_smul, ← pow_succ']))
  have hfin : Module.Finite Λ V := Module.Finite.of_surjective r hr.surj
  have hmem : ∀ t, r t ∈ W.map r → ∃ y, t - ϖ ^ n • y ∈ W := by
    rintro t ⟨w, hw, hwt⟩
    obtain ⟨s, hs⟩ := hr.ker (t - w) (by rw [map_sub, hwt, sub_self])
    exact ⟨s, by rw [← hs, sub_sub_cancel]; exact hw⟩
  have hst : ∀ g, ∀ v ∈ W.map r, ρ' g v ∈ W.map r := by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨ρ g w, hW g w hw, hr.equi g w⟩
  have hfree : Module.Free Λ (V ⧸ W.map r) := by
    refine PerfectCx.free_of_torsion hϖ hn fun m hm z hz => ?_
    obtain ⟨v, rfl⟩ := (W.map r).mkQ_surjective z
    obtain ⟨t, rfl⟩ := hr.surj v
    have h3 : r (ϖ ^ m • t) ∈ W.map r := by
      rw [← Submodule.Quotient.mk_eq_zero, LinearMap.map_smulₛₗ, map_pow, Submodule.Quotient.mk_smul]
      exact hz
    obtain ⟨y, hy⟩ := hmem _ h3
    have h4 : t - ϖ ^ (n - m) • y ∈ W := by
      refine hsat' m _ ?_
      rwa [smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' hm.le]
    refine ⟨(W.map r).mkQ (r (ϖ ^ (n - m - 1) • y)), ?_⟩
    rw [← map_smul, ← LinearMap.map_smulₛₗ, smul_smul, ← pow_succ', show n - m - 1 + 1 = n - m by omega,
      ← sub_eq_zero, ← map_sub, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_, h4, rfl⟩
  rcases h (W.map r) hst hfree with hb | ht
  · left
    have h2 : ∀ k, ∀ w ∈ W, ∃ s ∈ W, w = ϖ ^ k • s := by
      intro k
      induction k with
      | zero => exact fun w hw => ⟨w, hw, by simp⟩
      | succ k ih =>
        intro w hw
        obtain ⟨s, hs, rfl⟩ := ih w hw
        have h3 : r s = 0 := by
          have : r s ∈ W.map r := ⟨s, hs, rfl⟩
          rwa [hb, Submodule.mem_bot] at this
        obtain ⟨z, hz⟩ := hr.ker s h3
        refine ⟨ϖ ^ (n - 1) • z, hsat' 1 _ ?_, ?_⟩
        · rwa [smul_smul, ← pow_add, Nat.add_sub_cancel' h1n, ← hz]
        · rw [hz, smul_smul, smul_smul, ← pow_add, ← pow_add]
          congr 2
          omega
    refine eq_bot_iff.2 fun w hw => ?_
    rw [Submodule.mem_bot]
    refine IsHausdorff.haus (I := Ideal.span {ϖ}) inferInstance w fun k => ?_
    obtain ⟨s, -, hs⟩ := h2 k w hw
    rw [SModEq.zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨s, Submodule.mem_top, hs.symm⟩
  · right
    refine eq_top_iff.2 (Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal O)
      (Module.Finite.fg_top (R := O) (M := T)) (IsLocalRing.maximalIdeal_le_jacobson _) ?_)
    intro t _
    obtain ⟨y, hy⟩ := hmem t (by rw [ht]; exact Submodule.mem_top)
    rw [← sub_add_cancel t (ϖ ^ n • y)]
    refine Submodule.add_mem_sup hy (Submodule.smul_mem_smul ?_ Submodule.mem_top)
    exact Ideal.pow_mem_of_mem _ hϖO n h1n

end Red

section Field

variable {O : Type*} [CommRing O] [IsDomain O] {T : Type*} [AddCommGroup T] [Module O T] {Γ : Type*} [Monoid Γ]
  (E : Type*) [Field E] [Algebra O E] [IsFractionRing O E] {VE : Type*} [AddCommGroup VE] [Module O VE] [Module E VE]
  [IsScalarTower O E VE] (j : T →ₗ[O] VE) (hj : Function.Injective j) (hspan : Submodule.span E (Set.range j) = ⊤)
  (ϖ : O) (hϖ0 : ϖ ≠ 0) (hϖ : ∀ a : O, a ≠ 0 → ∃ (u : Oˣ) (k : ℕ), a = u * ϖ ^ k)
  (ρ : Representation O Γ T) (ρE : Representation E Γ VE) (hρ : ∀ g t, ρE g (j t) = j (ρ g t))

include hspan in
omit [IsDomain O] in
theorem exists_smul_mem_range (v : VE) : ∃ a : O, a ≠ 0 ∧ ∃ t, a • v = j t := by
  have hv : v ∈ Submodule.span E (Set.range j) := by rw [hspan]; exact Submodule.mem_top
  have hdom : IsDomain O := (IsFractionRing.injective O E).isDomain _
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨t, rfl⟩ := hx; exact ⟨1, one_ne_zero, t, one_smul _ _⟩
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, t, ht⟩ := hx
    obtain ⟨b, hb, s, hs⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, b • t + a • s, ?_⟩
    rw [smul_add, map_add, map_smul, map_smul, ← ht, ← hs, smul_smul, smul_smul, mul_comm b a]
  | smul e x _ hx =>
    obtain ⟨a, ha, t, ht⟩ := hx
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := O) e
    have hd0 : algebraMap O E d ≠ 0 :=
      fun h => nonZeroDivisors.ne_zero hd ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective O E) d h)
    refine ⟨d * a, mul_ne_zero (nonZeroDivisors.ne_zero hd) ha, c • t, ?_⟩
    rw [map_smul, ← ht, ← algebraMap_smul E (d * a), ← algebraMap_smul E c, ← algebraMap_smul E a, smul_smul, smul_smul,
      map_mul]
    congr 1
    field_simp

include hj hspan hϖ0 hϖ hρ in
/-- **`IsIrrLat` is irreducibility over the fraction field** (`T ⊂ VE` a lattice, `O` a discrete valuation ring). -/
theorem isIrrLat_iff_field : IsIrrLat ϖ ρ ↔
    ∀ X : Submodule E VE, (∀ g, ∀ v ∈ X, ρE g v ∈ X) → X = ⊥ ∨ X = ⊤ := by
  have hinj := IsFractionRing.injective O E
  have hne : ∀ a : O, a ≠ 0 → algebraMap O E a ≠ 0 := fun a ha h => ha ((injective_iff_map_eq_zero _).1 hinj a h)
  have hmem : ∀ (X : Submodule E VE) (a : O), a ≠ 0 → ∀ v, a • v ∈ X → v ∈ X := fun X a ha v hv => by
    have h := X.smul_mem (algebraMap O E a)⁻¹ hv
    rwa [← algebraMap_smul E a, smul_smul, inv_mul_cancel₀ (hne a ha), one_smul] at h
  constructor
  · intro h X hX
    let W : Submodule O T := (X.restrictScalars O).comap j
    have hWm : ∀ t, t ∈ W ↔ j t ∈ X := fun t => Iff.rfl
    have hst : ∀ g, ∀ v ∈ W, ρ g v ∈ W := fun g v hv => by
      rw [hWm] at hv ⊢
      rw [← hρ]
      exact hX g _ hv
    have hsat : ∀ t, ϖ • t ∈ W → t ∈ W := fun t ht => by
      rw [hWm, map_smul] at ht
      exact hmem X ϖ hϖ0 _ ht
    rcases h W hst hsat with hb | ht
    · refine Or.inl (eq_bot_iff.2 fun v hv => ?_)
      obtain ⟨a, ha, t, ht⟩ := exists_smul_mem_range E j hspan v
      have h1 : t ∈ W := by
        rw [hWm, ← ht, ← algebraMap_smul E a]
        exact X.smul_mem _ hv
      rw [hb, Submodule.mem_bot] at h1
      rw [h1, map_zero] at ht
      exact hmem ⊥ a ha v (by rw [ht]; exact Submodule.zero_mem _)
    · refine Or.inr (eq_top_iff.2 ?_)
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact (hWm t).1 (by rw [ht]; exact Submodule.mem_top)
  · intro h W hW hsat
    have hsat' : ∀ a : O, a ≠ 0 → ∀ t, a • t ∈ W → t ∈ W := fun a ha t ht => by
      obtain ⟨u, k, rfl⟩ := hϖ a ha
      have h1 : ∀ k t, ϖ ^ k • t ∈ W → t ∈ W := by
        intro k
        induction k with
        | zero => exact fun t ht => by simpa using ht
        | succ k ih => exact fun t ht => ih t (hsat _ (by rwa [smul_smul, ← pow_succ']))
      refine h1 k t ?_
      have h2 := W.smul_mem ((u⁻¹ : Oˣ) : O) ht
      rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h2
    let X : Submodule E VE := Submodule.span E (W.map j : Set VE)
    have hXW : ∀ v ∈ X, ∃ a : O, a ≠ 0 ∧ ∃ w ∈ W, a • v = j w := fun v hv => by
      induction hv using Submodule.span_induction with
      | mem x hx => obtain ⟨t, ht, rfl⟩ := hx; exact ⟨1, one_ne_zero, t, ht, one_smul _ _⟩
      | zero => exact ⟨1, one_ne_zero, 0, W.zero_mem, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, t, htW, ht⟩ := hx
        obtain ⟨b, hb, s, hsW, hs⟩ := hy
        refine ⟨a * b, mul_ne_zero ha hb, b • t + a • s, W.add_mem (W.smul_mem _ htW) (W.smul_mem _ hsW), ?_⟩
        rw [smul_add, map_add, map_smul, map_smul, ← ht, ← hs, smul_smul, smul_smul, mul_comm b a]
      | smul e x _ hx =>
        obtain ⟨a, ha, t, htW, ht⟩ := hx
        obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := O) e
        have hd0 := hne d (nonZeroDivisors.ne_zero hd)
        refine ⟨d * a, mul_ne_zero (nonZeroDivisors.ne_zero hd) ha, c • t, W.smul_mem _ htW, ?_⟩
        rw [map_smul, ← ht, ← algebraMap_smul E (d * a), ← algebraMap_smul E c, ← algebraMap_smul E a, smul_smul,
          smul_smul, map_mul]
        congr 1
        field_simp
    have hst : ∀ g, ∀ v ∈ X, ρE g v ∈ X := fun g v hv => by
      have h1 : X ≤ X.comap (ρE g) := by
        rw [Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        show ρE g (j w) ∈ X
        rw [hρ]
        exact Submodule.subset_span ⟨_, hW g w hw, rfl⟩
      exact h1 hv
    rcases h X hst with hb | ht
    · refine Or.inl (eq_bot_iff.2 fun w hw => ?_)
      have h1 : j w ∈ X := Submodule.subset_span ⟨w, hw, rfl⟩
      rw [hb, Submodule.mem_bot] at h1
      rw [Submodule.mem_bot]
      exact hj (by rw [h1, map_zero])
    · refine Or.inr (eq_top_iff.2 fun t _ => ?_)
      obtain ⟨a, ha, w, hw, hwt⟩ := hXW (j t) (by rw [ht]; exact Submodule.mem_top)
      rw [← map_smul] at hwt
      exact hsat' a ha t (by rw [hj hwt]; exact hw)

end Field

end RamanujanPetersson.FourierC


end

-- ===== S4.Def_RP_FourierC_IrrRep =====
section

/-!
# S4-FourierC, part 36: irreducibility of a lisse sheaf relative to free quotients, on the generic stalk

`A` a normal finitely generated domain over an algebraically closed field `k`, `G` a lisse sheaf on `Spec A`:
* `exists_closedPt`, **`free_gen_of_closed`**: the generic stalk is finite free if the closed stalks are;
* **`isIrrFreeRep_of_isIrrFree`**, **`isIrrFree_of_isIrrFreeRep`**: `G` is `IsIrrFree` iff `G ≠ 0` and the `π₁`-action on the generic
  stalk is `IsIrrFreeRep`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtSpecial

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [IsIntegrallyClosed A] [Algebra.FiniteType k A] (FK : Type) [Field FK] [Algebra A FK] [IsFractionRing A FK]
  {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ]

omit [IsDomain A] in
theorem exists_closedPt [Nontrivial A] : ∃ y : Spec (CommRingCat.of A), IsClosed ({y} : Set (Spec (CommRingCat.of A))) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  exact ⟨(⟨M, hM.isPrime⟩ : PrimeSpectrum A), (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hM⟩

include k in
/-- The generic stalk of a lisse sheaf with free closed stalks is free. -/
theorem free_gen_of_closed {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (hf : C4.FreeClosedStalks Λ G) :
    Module.Free Λ (stalk Λ G (genPt A)) ∧ Module.Finite Λ (stalk Λ G (genPt A)) := by
  obtain ⟨y, hy⟩ := exists_closedPt A
  obtain ⟨h1, h2⟩ := hf y hy
  let e := LinearEquiv.ofBijective (spMap k A y hy G).hom (spMap_bijective k A y hy (hG.lisseAt y))
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

include k in
/-- The closed stalks of a lisse sheaf with free generic stalk are free. -/
theorem freeClosed_of_gen {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    (hf : Module.Free Λ (stalk Λ G (genPt A))) : C4.FreeClosedStalks Λ G := fun y hy => by
  have h2 : Module.Finite Λ (stalk Λ G (genPt A)) := hG.finite_stalkF _
  let e := LinearEquiv.ofBijective (spMap k A y hy G).hom (spMap_bijective k A y hy (hG.lisseAt y))
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

theorem gs_surjective {F G : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ G) (hφ : Epi φ) :
    Function.Surjective (gs A φ) :=
  (ModuleCat.epi_iff_surjective _).1 ((epi_iff_stalk Λ φ).1 hφ (genPt A))

theorem gs_zero {F G : EtSh Λ (Spec (CommRingCat.of A))} : gs A (0 : F ⟶ G) = 0 := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (0 : F ⟶ G)).hom = 0
  rw [Functor.map_zero]
  rfl

include k in
/-- **Sheaf to representation.** -/
theorem isIrrFreeRep_of_isIrrFree {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (h : IsIrrFree Λ G) :
    IsIrrFreeRep (EssSurj.fibRep A FK G hG) := by
  intro U hU hf
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨H, Q, i, π, w, hS, hH, hQ, hi, hπ⟩ := exists_ses_of_stable A FK hG U hU
  have hepi : Epi π := hS.epi_g
  have hmono : Mono i := hS.mono_f
  have hf' : Module.Free Λ (stalk Λ G (genPt A) ⧸ LinearMap.ker (gs A π)) := by rw [hπ]; exact hf
  have hQf : Module.Free Λ (stalk Λ Q (genPt A)) :=
    Module.Free.of_equiv (LinearMap.quotKerEquivOfSurjective (gs A π) (gs_surjective A π hepi))
  have e : cokernel i ≅ Q := (cokernelIsCokernel i).coconePointUniqueUpToIso hS.gIsCokernel
  rcases h.2.2 H i hmono hH (hQ.of_iso e.symm)
    (EtCupA.freeClosedStalks_of_iso e.symm (freeClosed_of_gen k A hQ hQf)) with h0 | h1
  · left
    rw [← hi, h0.eq_of_src i 0, gs_zero, LinearMap.range_zero]
  · right
    have hπ0 : π = 0 := by rw [← cancel_epi i, w, Limits.comp_zero]
    rw [← hπ, hπ0, gs_zero, LinearMap.ker_zero]

include k in
/-- **Representation to sheaf.** -/
theorem isIrrFree_of_isIrrFreeRep {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (h0 : ¬ IsZero G)
    (h : IsIrrFreeRep (EssSurj.fibRep A FK G hG)) : IsIrrFree Λ G := by
  refine ⟨hG, h0, fun H i hi hH hQ hQf => ?_⟩
  have hepi : Epi (cokernel.π i) := inferInstance
  have hex : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)
  have hr : LinearMap.range (gs A i) = LinearMap.ker (gs A (cokernel.π i)) :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 ((exact_iff_stalk Λ _).1 hex (genPt A))
  have hf := (free_gen_of_closed k A hQ hQf).1
  have hf' : Module.Free Λ (stalk Λ G (genPt A) ⧸ LinearMap.range (gs A i)) := by
    rw [hr]
    exact Module.Free.of_equiv
      (LinearMap.quotKerEquivOfSurjective (gs A (cokernel.π i)) (gs_surjective A _ hepi)).symm
  rcases h (LinearMap.range (gs A i)) (by
      rintro g _ ⟨v, rfl⟩
      exact ⟨EssSurj.fibRep A FK H hH g v, fibRep_natural A FK hH hG i g v⟩) hf' with hb | ht
  · left
    have hi0 : i = 0 := eq_zero_of_gs k A hG i (LinearMap.range_eq_bot.1 hb)
    exact IsZero.of_mono_eq_zero i hi0
  · right
    have hp0 : cokernel.π i = 0 := eq_zero_of_gs k A hQ _ (LinearMap.ker_eq_top.1 (hr.symm.trans ht))
    have : Epi i := Preadditive.epi_of_isZero_cokernel i (IsZero.of_epi_eq_zero _ hp0)
    exact isIso_of_mono_of_epi i

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_LatE =====
section

/-!
# S4-FourierC, part 35b: irreducibility of `T ⊗ E`

`O` a discrete valuation ring with uniformizer `ϖ` and fraction field `E`, `T` a free `O`-module with a representation `ρ`:
* `IrrOver E ρ`: the representation `E ⊗ T` is irreducible (no proper nonzero stable subspace);
* **`isIrrLat_iff_irrOver`**: this is `IsIrrLat ϖ ρ`.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.FourierC

variable {O : Type*} [CommRing O] {T : Type*} [AddCommGroup T] [Module O T] {Γ : Type*} [Monoid Γ]
  (E : Type*) [Field E] [Algebra O E]

/-- The only stable `E`-subspaces of `E ⊗ T` are `0` and everything. -/
def IrrOver (ρ : Representation O Γ T) : Prop :=
  ∀ X : Submodule E (E ⊗[O] T), (∀ g, ∀ v ∈ X, (ρ g).baseChange E v ∈ X) → X = ⊥ ∨ X = ⊤

/-- The representation `E ⊗ T`. -/
noncomputable def repE (ρ : Representation O Γ T) : Representation E Γ (E ⊗[O] T) where
  toFun g := (ρ g).baseChange E
  map_one' := by rw [map_one]; exact LinearMap.baseChange_id
  map_mul' g h := by rw [map_mul]; exact LinearMap.baseChange_comp _ _

/-- **`T ⊗ E` is irreducible iff `T` has no nonzero proper stable saturated submodule.** -/
theorem isIrrLat_iff_irrOver [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O E] {ϖ : O} (hϖ : Irreducible ϖ)
    [Module.Free O T] (ρ : Representation O Γ T) : IsIrrLat ϖ ρ ↔ IrrOver E ρ := by
  refine isIrrLat_iff_field E (TensorProduct.mk O E T 1) ?_ ?_ ϖ hϖ.ne_zero (fun a ha => ?_) ρ (repE E ρ) fun g t => ?_
  · have h1 : Function.Injective (LinearMap.rTensor T (Algebra.linearMap O E)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective O E)
    intro t t' h
    have h2 := @h1 (1 ⊗ₜ t) (1 ⊗ₜ t') (by
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
      exact h)
    exact (TensorProduct.lid O T).symm.injective (by simpa using h2)
  · rw [eq_top_iff]
    rintro v -
    induction v using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul e t =>
      have h1 : e ⊗ₜ[O] t = e • ((1 : E) ⊗ₜ[O] t) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    exact ⟨u, n, h⟩
  · rfl

end RamanujanPetersson.FourierC


end

-- ===== S4.Def_RP_FourierC_IrrE =====
section

/-!
# S4-FourierC, part 37 (K11 over `E_λ`): `G₁` is geometrically irreducible

`O` a complete discrete valuation ring with uniformizer `ϖ` (e.g. `O_λ`), `TF`, `TG` finite free `O`-modules with actions
of `π₁(A¹_K)` and `π₁(A²_K)` (`K` an algebraic closure of `F_q`).  `KatzLevel n` is the level-`n` datum: a finite local
ring `Λ = O / ϖ ^ n`, a character `ψ : F_q → Λˣ`, a lisse `F` on `A¹_K` with the hypotheses of Katz's construction
(free stalks, `∞`-breaks `< N`, the count `K4C`), and equivariant reductions `TF → (L_ψ(T^N) ⊗ F)_η̄`, `TG → (G₁)_η̄`.
* `twSh_not_isZero`;
* `KatzLevel.isIrrFreeRep`: irreducibility relative to free quotients passes from `L_ψ(T^N) ⊗ F` to `G₁` at level `n`;
* **`isIrrLat_auxR`** (Katz pp. 26-27): if `TF` is irreducible over `E_λ = Frac O`, so is `TG`;
* **`irrOver_auxR`**: the same for the representations `TF ⊗ E` and `TG ⊗ E`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.AuxSheaf

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K]

/-- `L_ψ(T^N) ⊗ F ≠ 0` if the closed stalks of `F` have positive rank. -/
theorem twSh_not_isZero {Λ : Type} [CommRing Λ] [Nontrivial Λ] (ψ : AddChar Fq Λ) (N : ℕ) (F : EtSh Λ (A1 K))
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F))) :
    ¬ IsZero (twSh Fq K Λ ψ N F) := fun h0 => by
  obtain ⟨y, hy⟩ := exists_closedPt K[X]
  obtain ⟨r, ⟨b⟩⟩ := hF y hy
  have h1 : IsZero (stalk Λ (twSh Fq K Λ ψ N F) y) := Functor.map_isZero ((geomPtAt y).stalkF Λ) h0
  have h2 : Subsingleton (stalk Λ (twSh Fq K Λ ψ N F) y) := ModuleCat.isZero_iff_subsingleton.1 h1
  let e := tensOneLeft (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N))) F y
    (EtLpsi.stalkIso Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N)) (geomPtAt y))
  have h3 : Subsingleton (stalk Λ F y) := e.symm.toEquiv.subsingleton
  have h4 : Subsingleton (Fin (r + 1) → Λ) := b.equivFun.symm.toEquiv.subsingleton
  exact one_ne_zero (congrFun (h4.elim (fun _ => (1 : Λ)) 0) 0)

/-- `π₁(A¹_K)`. -/
abbrev P1K : Type := Pi1 K[X] (FractionRing K[X])

/-- `π₁(A²_K)`. -/
abbrev P2K : Type := Pi1 (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))

variable (l : ℕ) (N e r : ℕ) {O : Type*} [CommRing O] (ϖ : O)
  {TF : Type*} [AddCommGroup TF] [Module O TF] {TG : Type*} [AddCommGroup TG] [Module O TG]

/-- **The level-`n` datum of Katz's construction** for lattices `TF` (the Katz input `L_ψ(T^N) ⊗ F`) and `TG` (`G₁`). -/
structure KatzLevel (ρF : Representation O (P1K K) TF)
    (ρG : Representation O (P2K K) TG) (n : ℕ) where
  Λ : Type
  [ring : CommRing Λ]
  [loc : IsLocalRing Λ]
  [fin : Finite Λ]
  φ : O →+* Λ
  surj : Function.Surjective φ
  max : IsLocalRing.maximalIdeal Λ = Ideal.span {φ ϖ}
  ker : RingHom.ker φ = Ideal.span {ϖ ^ n}
  min : ∀ m < n, φ ϖ ^ m ≠ 0
  m : ℕ
  lpow : ((l ^ m : ℕ) : Λ) = 0
  ψ : AddChar Fq Λ
  hψ : ∃ a, IsUnit (ψ a - 1)
  F : EtSh Λ (A1 K)
  lisse : IsLisse Λ F
  basis : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
    ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F))
  brk : EtH2W.UpperTriv K F (N : ℚ)
  count : K4C Fq K Λ ψ F N e r
  rF : TF →ₛₗ[φ] stalk Λ (twSh Fq K Λ ψ N F) (GenBr.genPt K[X])
  redF : IsRed φ ϖ n ρF (EssSurj.fibRep K[X] (FractionRing K[X]) (twSh Fq K Λ ψ N F) (isLisse_twSh Fq K Λ ψ N F lisse)) rF
  lisG : IsLisse Λ (auxR Fq K Λ ψ F N e 1)
  rG : TG →ₛₗ[φ] stalk Λ (auxR Fq K Λ ψ F N e 1) (GenBr.genPt (MvPolynomial (Fin 2) K))
  redG : IsRed φ ϖ n ρG (EssSurj.fibRep (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (auxR Fq K Λ ψ F N e 1) lisG) rG

attribute [instance] KatzLevel.ring KatzLevel.loc KatzLevel.fin

variable {Fq K l N e r ϖ} {ρF : Representation O (P1K K) TF}
  {ρG : Representation O (P2K K) TG}

theorem KatzLevel.pow {n : ℕ} (L : KatzLevel Fq K l N e r ϖ ρF ρG n) : L.φ ϖ ^ n = 0 := by
  rw [← map_pow, ← RingHom.mem_ker, L.ker]
  exact Ideal.mem_span_singleton_self _

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_DetE =====
section

/-!
# S4-FourierC, part 38a: determinants of a lattice and of its reductions

`O` a commutative ring, `T` a free `O`-module of finite rank, `r : T → V` the reduction modulo `ϖ ^ n` (`IsRed`).
* `redBasis`: the image of a basis of `T` is a basis of `V`;
* **`det_red`**: `det (ρ' g) = φ (det (ρ g))`;
* **`det_pow_eq_one_of_levels`**: if `det (ρ_n g) ^ c = 1` at every level `n ≥ 1`, then `det (ρ g) ^ c = 1` in `O`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.FourierC

variable {O : Type*} [CommRing O] {T : Type*} [AddCommGroup T] [Module O T] {Γ : Type*} [Monoid Γ]
  {Λ : Type} [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V] {φ : O →+* Λ} {ϖ : O} {n : ℕ}
  {ρ : Representation O Γ T} {ρ' : Representation Λ Γ V} {r : T →ₛₗ[φ] V}

/-- The image of a basis of `T` in the reduction is a basis. -/
noncomputable def redBasis {ι : Type*} [Fintype ι] (b : Module.Basis ι O T) (hφ : Function.Surjective φ)
    (hn : φ ϖ ^ n = 0) (hr : IsRed φ ϖ n ρ ρ' r) : Module.Basis ι Λ V :=
  Module.Basis.mk (v := fun i => r (b i))
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      choose a ha using fun i => hφ (c i)
      have h1 : r (∑ i, a i • b i) = 0 := by
        rw [map_sum, ← hc]
        exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smulₛₗ, ha]
      obtain ⟨s, hs⟩ := hr.ker _ h1
      have h2 := congrArg (fun t => b.repr t i) hs
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_sum_self] at h2
      rw [← ha i, h2, map_mul, map_pow, hn, zero_mul])
    (by
      rintro v -
      obtain ⟨t, rfl⟩ := hr.surj v
      rw [← b.sum_repr t, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [LinearMap.map_smulₛₗ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem redBasis_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι O T) (hφ : Function.Surjective φ)
    (hn : φ ϖ ^ n = 0) (hr : IsRed φ ϖ n ρ ρ' r) (i : ι) : redBasis b hφ hn hr i = r (b i) := by
  rw [redBasis, Module.Basis.mk_apply]

/-- **The determinant of the reduction is the reduction of the determinant.** -/
theorem det_red [Module.Free O T] [Module.Finite O T] (hφ : Function.Surjective φ)
    (hn : φ ϖ ^ n = 0) (hr : IsRed φ ϖ n ρ ρ' r) (g : Γ) :
    LinearMap.det (ρ' g) = φ (LinearMap.det (ρ g)) := by
  classical
  let b := Module.Free.chooseBasis O T
  let b' := redBasis b hφ hn hr
  have hrepr : ∀ t i, b'.repr (r t) i = φ (b.repr t i) := fun t i => by
    have h1 : r t = ∑ j, φ (b.repr t j) • b' j := by
      conv_lhs => rw [← b.sum_repr t, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.map_smulₛₗ, redBasis_apply]
    rw [h1, b'.repr_sum_self]
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b', RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    redBasis_apply, ← hr.equi, hrepr]

/-- **A determinant that is killed by `c` at every finite level is killed by `c`.** -/
theorem det_pow_eq_one_of_levels [IsHausdorff (Ideal.span {ϖ}) O] (c : ℕ) (d : O)
    (h : ∀ n, 1 ≤ n → ∃ (Λ : Type) (_ : CommRing Λ) (φ : O →+* Λ), (∀ a, φ a = 0 → ∃ b, a = ϖ ^ n * b) ∧ φ d ^ c = 1) :
    d ^ c = 1 := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := Ideal.span {ϖ}) inferInstance _ fun k => ?_
  obtain ⟨Λ, _, φ, hker, hd⟩ := h (k + 1) (by omega)
  obtain ⟨b, hb⟩ := hker (d ^ c - 1) (by rw [map_sub, map_pow, hd, map_one, sub_self])
  rw [SModEq.zero, hb, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨ϖ * b, Submodule.mem_top, by rw [smul_eq_mul, ← mul_assoc, ← pow_succ]⟩

end RamanujanPetersson.FourierC


end


