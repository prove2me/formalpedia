-- Prove2me | Definitions.hex_f7.hex_86.Def_RPLib_FX_EtH2W_001
-- name    : RPLib_FX_EtH2W_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:31:59.23542+00:00
-- url     : https://prove2.me/theorems/f786d322-00bc-5607-a2e5-851c7f160912
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 001
-- statement:
--   File 001 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
--   * `S4.Def_RP_EtSheaves_PullComp`: S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves
--   * `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
--   * `S4.Def_RP_EtSheaves_Lsh`: S4-EtSheaves, part 12: extension by zero `j_!`
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
--   * `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
--   * `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
--   * `S4.Def_RP_EtSheaves_StalkRes`: S4-EtSheaves, part 38: stalks of a restriction, on germs
--   * `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
--   * `S4.Def_RP_EtSheaves_LiftRing`: S4-EtSheaves, part 17: lifting standard etale algebras along a surjection
--   * `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
--   * `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
--   * `S4.Def_RP_EtSheaves_ClosedFF`: S4-EtSheaves, part 15: the cut sequence `0 → j_! j^* F → F → i_* i^* F → 0`
--   * `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
--   * `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
--   * `S4.Def_RP_EtCompact_MVSplit`: S4-EtCompact, part 32: `H^1` vanishes when it vanishes on two affine charts (O8b, file 2)
--   * `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
--   * `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
--   * `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
--   * `S4.Def_RP_EtCompact_ExtInj`: S4-EtCompact, E1a (O7b): extending sections of point-supported sheaves along injective étale arrows
--   * `S4.Def_RP_EtCompact_P1Cl`: S4-EtCompact, E0 (O7b): closed points of `P¹`
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
--   * `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
--   * `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_f8.hex_07.Def_RPLib_FX_EtArtinVan_013
import Definitions.hex_8a.hex_b5.Def_RPLib_FX_EtArtinVan_014
import Definitions.hex_40.hex_59.Def_RPLib_FX_GOSC_04

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 001

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
* `S4.Def_RP_EtSheaves_PullComp`: S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves
* `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
* `S4.Def_RP_EtSheaves_Lsh`: S4-EtSheaves, part 12: extension by zero `j_!`
* `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
* `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
* `S4.Def_RP_EtSheaves_LshFF`: S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`
* `S4.Def_RP_EtSheaves_Closed`: S4-EtSheaves, part 14: `i_*` vanishes off `Z`
* `S4.Def_RP_EtSheaves_StalkRes`: S4-EtSheaves, part 38: stalks of a restriction, on germs
* `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
* `S4.Def_RP_EtSheaves_LiftRing`: S4-EtSheaves, part 17: lifting standard etale algebras along a surjection
* `S4.Def_RP_EtSheaves_LiftFull`: S4-EtSheaves, part 16: base change along a closed immersion is locally full
* `S4.Def_RP_EtSheaves_LiftSch`: S4-EtSheaves, part 18: base change along a closed immersion is cover dense
* `S4.Def_RP_EtSheaves_ClosedFF`: S4-EtSheaves, part 15: the cut sequence `0 → j_! j^* F → F → i_* i^* F → 0`
* `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
* `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
* `S4.Def_RP_EtCompact_MVSplit`: S4-EtCompact, part 32: `H^1` vanishes when it vanishes on two affine charts (O8b, file 2)
* `S4.Def_RP_EtCompact_MV`: S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)
* `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
* `S4.Def_RP_EtCompact_LerayG2`: S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)
* `S4.Def_RP_EtCompact_ExtInj`: S4-EtCompact, E1a (O7b): extending sections of point-supported sheaves along injective étale arrows
* `S4.Def_RP_EtCompact_P1Cl`: S4-EtCompact, E0 (O7b): closed points of `P¹`
* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
* `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
* `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_Const =====
section

/-!
# S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves

`constSh Λ X M` is the constant sheaf with value `M` (Mathlib's `constantSheaf`: sheafification of the
constant presheaf), `unitSh Λ X = Λ_X`. Its stalk at every geometric point is `M` (`constStalkIso`), and
`f^*` of a constant sheaf is constant (`pullConstIso`: both are left adjoint to global sections).
`F` is locally constant (`IsLocConst`) if every point of `X` is in the image of an etale `U → X` with
`F|_U` constant; lisse (`IsLisse`, = locally constant constructible) if moreover the values are finite
`Λ`-modules. A lisse sheaf has finite stalks, and conversely a locally constant sheaf with finite stalks
is lisse (`isLisse_iff`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section PullConst

end PullConst

variable {X : Scheme.{u}}

variable {Λ}

theorem IsLisse.of_iso {F G : EtSh Λ X} (e : F ≅ G) (hF : IsLisse Λ F) : IsLisse Λ G :=
  fun x => by
    obtain ⟨U, v, hv, M, hM, ⟨e'⟩⟩ := hF x
    exact ⟨U, v, hv, M, hM, ⟨(pull U.hom Λ).mapIso e.symm ≪≫ e'⟩⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_PullComp =====
section

/-!
# S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves

`pullCompIso g f : (g ≫ f)^* ≅ f^* ⋙ g^*` (from base change along a composite and uniqueness of left
adjoints), `pullCongr` (equal maps give isomorphic pullbacks). Consequently `f^*` preserves locally
constant and lisse sheaves (`IsLocConst.pull`, `IsLisse.pull`): if `F|_U` is constant then
`(f^*F)|_(U ×_Y X)` is constant.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section Comp

end Comp

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Λ}

/-- **`f^*` preserves lisse sheaves.** -/
theorem IsLisse.pull {F : EtSh Λ Y} (hF : IsLisse Λ F) :
    IsLisse Λ ((EtSheaves.pull f Λ).obj F) := by
  intro x
  obtain ⟨U, v, hv, M, hM, ⟨e⟩⟩ := hF (f x)
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback v x hv
  exact ⟨(etPull f).obj U, z, hz, M, hM, ⟨pullLocalIso f U M e⟩⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Tensor =====
section

/-!
# S4-EtSheaves, part 5: tensor products of etale sheaves

`EtSh Λ X` carries Mathlib's monoidal structure on sheaves (localisation of the pointwise tensor
product of presheaves; the small etale site has enough points, so sheafification is monoidal).
* stalks: `(F ⊗ G)_s ≅ F_s ⊗ G_s` (`stalkTensIso`);
* constant sheaves: `M_X ⊗ N_X ≅ (M ⊗ N)_X` (`constTensIso`);
* for an etale `g : U ⟶ X`, `g^*` is restriction along `etComp g : U.Etale ⥤ X.Etale`
  (`sheafifyPullIso`: `g^* ∘ sheafify ≅ sheafify ∘ restriction`, from uniqueness of left adjoints),
  hence `g^*(F ⊗ G) ≅ g^*F ⊗ g^*G` (`pullTensIso`);
* `IsLisse.tens`: lisse ⊗ lisse is lisse; `IsLocConst.tens` likewise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section Etale

end Etale

variable {X : Scheme.{u}} {Λ}

/-- If `F|_U ≅ M` then `F|_T ≅ M` for every `T ⟶ U`. -/
def restrictLocalIso {F : EtSh Λ X} (U : X.Etale) (M : ModuleCat.{u} Λ)
    (e : (pull U.hom Λ).obj F ≅ constSh Λ U.left M) {T : Scheme.{u}} (h : T ⟶ U.left) :
    (pull (h ≫ U.hom) Λ).obj F ≅ constSh Λ T M :=
  (pullCompIso Λ h U.hom).app F ≪≫ (pull h Λ).mapIso e ≪≫ pullConst Λ h M

/-- A common etale refinement of two etale neighbourhoods `U`, `V` of `x`. -/
theorem exists_common_refinement (U V : X.Etale) (u : U.left) (v : V.left)
    (h : V.hom v = U.hom u) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = U.hom u ∧
      ∃ (a : W.left ⟶ U.left) (b : W.left ⟶ V.left), W.hom = a ≫ U.hom ∧ W.hom = b ≫ V.hom := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback v u h
  refine ⟨(etComp U.hom).obj ((etPull U.hom).obj V), z, ?_, pullback.snd V.hom U.hom,
    pullback.fst V.hom U.hom, rfl, (pullback.condition (f := V.hom) (g := U.hom)).symm⟩
  change U.hom (pullback.snd V.hom U.hom z) = _
  rw [hz2]

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Lsh =====
section

/-!
# S4-EtSheaves, part 12: extension by zero `j_!`

For an etale `j : U ⟶ X`, `lsh j Λ = j_!` is the left adjoint of restriction `res j ≅ j^*`
(`Functor.sheafPullback` along `etComp j`, with the universe trick used for `push`).
Stalks: `(j_! G)_(t ≫ j) ≅ G_t` when `j` is a monomorphism (an open immersion), and
`(j_! G)_s = 0` when the centre of `s` is not in the image of `j`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

section Lsh

variable (Λ : Type u) [CommRing Λ]

/-- `etComp j` restricted to affine etale `U`-schemes. -/
def affComp : U.AffineEtale ⥤ X.Etale := Scheme.AffineEtale.Spec U ⋙ etComp j

end Lsh

section Stalks

/-- For a monomorphism `j`, `X`-maps `Spec Ω ⟶ W` (with `W` over `U`) are the `U`-maps. -/
def lshFiberIso [Mono j] (t : GeomPt U) :
    t.point.fiber ≅ etComp j ⋙ (t.map j).point.fiber :=
  NatIso.ofComponents (fun W => Equiv.toIso
    { toFun := fun (a : Over.mk t.pt ⟶ (Scheme.Etale.forget U).obj W) =>
        (Over.homMk a.left ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (Over.w a))) :
          Over.mk (t.pt ≫ j) ⟶ (Scheme.Etale.forget X).obj ((etComp j).obj W))
      invFun := fun (b : Over.mk (t.pt ≫ j) ⟶ (Scheme.Etale.forget X).obj ((etComp j).obj W)) =>
        (Over.homMk b.left ((cancel_mono j).1 ((Category.assoc _ _ _).trans (Over.w b))) :
          Over.mk t.pt ⟶ (Scheme.Etale.forget U).obj W)
      left_inv := fun _ => Over.OverMorphism.ext rfl
      right_inv := fun _ => Over.OverMorphism.ext rfl })
    (fun _ => ConcreteCategory.hom_ext _ _ fun _ => Over.OverMorphism.ext rfl)

end Stalks

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Hom =====
section

/-!
# S4-EtSheaves, part 7: the internal Hom of etale sheaves

For etale sheaves `F`, `G` of `Λ`-modules on `X`, `homSh F G` is the sheaf `V ↦ Hom(F|_V, G|_V)`
(Mathlib's `presheafHom`: morphisms of the restrictions to `Over V`), shrunk to `Type u`. These hom
sets are small because `Over V ≌ V.left.Etale` (`overOf`) and etale sheaves on `V.left` form a
Grothendieck abelian category. `dualSh F = Hom(F, Λ_X)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

/-- Whiskering along an equivalence `Φ : D ⥤ Over V` identifies `Hom(P|_V, Q|_V)` with natural
transformations between the restrictions along `Φ ⋙ Over.forget V`. -/
def presheafHomEquiv {C D A : Type*} [Category* C] [Category* D] [Category* A] (P Q : Cᵒᵖ ⥤ A)
    {V : C} (Φ : D ⥤ Over V) [Φ.IsEquivalence] :
    ((Over.forget V).op ⋙ P ⟶ (Over.forget V).op ⋙ Q) ≃
      ((Φ ⋙ Over.forget V).op ⋙ P ⟶ (Φ ⋙ Over.forget V).op ⋙ Q) :=
  (Φ.asEquivalence.op.congrLeft (E := A)).fullyFaithfulInverse.homEquiv

variable {X : Scheme.{u}}

/-- An etale `V.left`-scheme, viewed as an object of `X.Etale` over `V`. -/
def overOf (V : X.Etale) : V.left.Etale ⥤ Over V where
  obj W := Over.mk (MorphismProperty.Over.homMk W.hom rfl trivial : (etComp V.hom).obj W ⟶ V)
  map φ := Over.homMk ((etComp V.hom).map φ)
    (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w φ))
  map_id W := Over.OverMorphism.ext ((etComp V.hom).map_id W)
  map_comp φ ψ := Over.OverMorphism.ext ((etComp V.hom).map_comp φ ψ)

variable {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

/-- Sections of `Hom(F, G)` over `V`: morphisms of the restrictions of `F`, `G` to `Over V`. -/
abbrev HomOver (V : X.Etale) := (Over.forget V).op ⋙ F.obj ⟶ (Over.forget V).op ⋙ G.obj

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_HomLoc =====
section

/-!
# S4-EtSheaves, part 10: the internal Hom is local

For an etale `g : U ⟶ X`, `Over.post (etComp g) : Over V ⥤ Over (etComp g V)` is an equivalence, so
restricting `Hom(F, G)` to `U` gives `Hom(F|_U, G|_U)` (`resHomIso`, `pullHomIso`); in particular
`g^*(F^∨) ≅ (g^*F)^∨` (`pullDualIso`). `homShCongr` transports `Hom(-, -)` along isomorphisms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Post

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

instance etComp_faithful : (etComp g).Faithful where
  map_injective {_ _} _ _ h := MorphismProperty.Over.Hom.ext (congrArg (fun f => f.left) h)

instance (V : U.Etale) : (Over.post (X := V) (etComp g)).Full where
  map_surjective {A B} ψ := by
    have h2 : ψ.left.left ≫ B.hom.left = A.hom.left := congrArg (fun f => f.left) (Over.w ψ)
    have h1 : ψ.left.left ≫ B.left.hom = A.left.hom :=
      calc ψ.left.left ≫ B.left.hom = ψ.left.left ≫ (B.hom.left ≫ V.hom) :=
            congrArg (ψ.left.left ≫ ·) (MorphismProperty.Over.w B.hom).symm
        _ = (ψ.left.left ≫ B.hom.left) ≫ V.hom := (Category.assoc _ _ _).symm
        _ = A.hom.left ≫ V.hom := congrArg (· ≫ V.hom) h2
        _ = A.left.hom := MorphismProperty.Over.w A.hom
    exact ⟨Over.homMk (MorphismProperty.Over.homMk ψ.left.left h1 trivial)
      (MorphismProperty.Over.Hom.ext h2), Over.OverMorphism.ext (MorphismProperty.Over.Hom.ext rfl)⟩

instance (V : U.Etale) : (Over.post (X := V) (etComp g)).EssSurj where
  mem_essImage T := by
    have ha : T.hom.left ≫ V.hom ≫ g = T.left.hom := MorphismProperty.Over.w T.hom
    refine ⟨Over.mk (MorphismProperty.Over.homMk T.hom.left rfl trivial :
      etLift g (W := V) T.left T.hom.left ha ⟶ V), ⟨Over.isoMk
        (MorphismProperty.Over.isoMk (Iso.refl _) ?_) ?_⟩⟩
    · exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans ha).symm
    · exact MorphismProperty.Over.Hom.ext (Category.id_comp _)

end Post

section Congr

end Congr

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LshFF =====
section

/-!
# S4-EtSheaves, part 13: `j_!` is fully faithful for a monomorphism `j`

For an etale monomorphism `j : U ⟶ X` (an open immersion), `etComp j` is fully faithful, so the
counit of `res j ⊣ j_*` is an isomorphism; by the adjoint triple `j_! ⊣ j^* ⊣ j_*` the unit
`G ⟶ j^* j_! G` is an isomorphism. Hence `j^*` of the counit `j_! j^* F ⟶ F` is an isomorphism,
and so is its stalk at every geometric point over `U`; the counit is a monomorphism when `j` is
an open immersion (its stalks off `U` vanish).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

section Mono

variable [Mono j]

instance etComp_full : (etComp j).Full where
  map_surjective {W W'} φ := by
    have h : (φ.left ≫ W'.hom) ≫ j = W.hom ≫ j :=
      (Category.assoc _ _ _).trans (MorphismProperty.Over.w φ)
    exact ⟨MorphismProperty.Over.homMk φ.left ((cancel_mono j).1 h) trivial,
      MorphismProperty.Over.Hom.ext rfl⟩

variable (Λ : Type u) [CommRing Λ]

/-- Stalks of restriction: `(res j F)_t ≅ F_(t ≫ j)`, naturally in `F`. -/
def resStalkIso (t : GeomPt U) : res j Λ ⋙ t.stalkF Λ ≅ (t.map j).stalkF Λ :=
  Functor.isoWhiskerRight (pullIsoRes j Λ).symm _ ≪≫ pullStalkIso j Λ t

end Mono

section OpenImm

variable [IsOpenImmersion j]

/-- A geometric point whose centre lies in the open `U` comes from `U`. -/
theorem exists_map_eq (s : GeomPt X) (hs : s.center ∈ Set.range j) :
    ∃ t : GeomPt U, t.map j = s := by
  obtain ⟨Ω, pt⟩ := s
  have h : Set.range pt ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  exact ⟨⟨Ω, IsOpenImmersion.lift j pt h⟩, by
    simp only [GeomPt.map, IsOpenImmersion.lift_fac]⟩

end OpenImm

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Closed =====
section

/-!
# S4-EtSheaves, part 14: `i_*` vanishes off `Z`

For `i : Z ⟶ X` and an etale `j : U ⟶ X` whose image misses the image of `i`, the restriction
`j^* i_* G` is the zero sheaf: its values are those of `G` on the empty schemes `W ×_X Z`.
Hence the stalks of `i_* G` vanish at geometric points outside the (closed) image of `i`, every
map `j_! G' ⟶ i_* G` is zero, and `j_! j^* F ⟶ F ⟶ i_* i^* F` is a complex.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

/-- A sheaf all of whose values are zero is zero. -/
theorem isZero_of_isZero_obj {Y : Scheme.{u}} (G : EtSh Λ Y)
    (h : ∀ V : Y.Etale, IsZero (G.obj.obj (op V))) : IsZero G := by
  rw [IsZero.iff_id_eq_zero]
  exact Sheaf.hom_ext (NatTrans.ext (funext fun V => (h V.unop).eq_of_src _ _))

variable {Z U X : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X) [Etale j]

/-- `W ×_X Z` is empty when the images of `W ⟶ U ⟶ X` and `i` are disjoint. -/
theorem isEmpty_etPull_etComp (h : Disjoint (Set.range j) (Set.range i)) (W : U.Etale) :
    IsEmpty ((etPull i).obj ((etComp j).obj W)).left := by
  refine ⟨fun z => ?_⟩
  have hz : (pullback.fst ((etComp j).obj W).hom i ≫ W.hom ≫ j) z =
      (pullback.snd ((etComp j).obj W).hom i ≫ i) z :=
    congrArg (fun φ : pullback ((etComp j).obj W).hom i ⟶ X => φ z) pullback.condition
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hz
  exact Set.disjoint_left.1 h ⟨_, rfl⟩ ⟨_, hz.symm⟩

/-- The open complement of a closed immersion. -/
def complOpens [IsClosedImmersion i] : X.Opens :=
  ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem range_complOpens_ι [IsClosedImmersion i] :
    Set.range (complOpens i).ι = (Set.range i)ᶜ := Scheme.Opens.range_ι _

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_StalkRes =====
section

/-!
# S4-EtSheaves, part 38: stalks of a restriction, on germs

For an etale `g : U ⟶ X` and a geometric point `t` of `U`, `resFib g t Λ F : (res g F)_t ⟶ F_(t ≫ g)` sends the germ of
`z ∈ F(W → U → X)` at a lift `b : Spec Ω ⟶ W` (over `U`) to the germ of `z` at `b` viewed as a lift over `X`
(`liftX`). It is bijective (`resFib_surjective`: every neighbourhood of `t ≫ g` is refined by one of the form
`W ×_X U`; `resFib_injective`: a neighbourhood over `X` of a lift over `U` is again etale over `U`, `etLift`), so it is
an isomorphism `resFibIso` with an explicit germ formula (`resFib_germ`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] (t : GeomPt U)

variable (Λ : Type u) [CommRing Λ]

/-- `resFib` is natural in the sheaf. -/
@[reassoc]
theorem resFib_natural {F G : EtSh Λ X} (φ : F ⟶ G) :
    (t.stalkF Λ).map ((res g Λ).map φ) ≫ resFib g t Λ G = resFib g t Λ F ≫ ((t.map g).stalkF Λ).map φ := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ (fun W b => ?_)
  change t.point.toPresheafFiber W b _ ≫ t.point.presheafFiber.map ((res g Λ).map φ).hom ≫ resFib g t Λ G =
    t.point.toPresheafFiber W b _ ≫ resFib g t Λ F ≫ (t.map g).point.presheafFiber.map φ.hom
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc, germ_resFib, germ_resFib_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_HomConst =====
section

/-!
# S4-EtSheaves, part 8: the internal Hom out of a constant sheaf

`Hom(M_X, G) ≅ Hom_Λ(M, G(-))` (`homConstIso`): over `V`, a map `M_V → G|_V` is the same as a map
from the constant presheaf (the sheafification unit restricts to a `J.W`-map on `V`, because
`etComp` is cocontinuous), and a map out of a constant presheaf on `Over V` is its value at the
terminal object `V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- `etComp g` is cocontinuous: it is left adjoint to the cover-preserving `etPull g`. -/
instance etComp_isCocontinuous {U : Scheme.{u}} (g : U ⟶ X) [Etale g] :
    (etComp g).IsCocontinuous U.smallEtaleTopology X.smallEtaleTopology :=
  (Adjunction.isCocontinuous_iff_coverPreserving U.smallEtaleTopology X.smallEtaleTopology
    (etCompAdj g)).2 (etPull_coverPreserving g)

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LiftRing =====
section

/-!
# S4-EtSheaves, part 17: lifting standard etale algebras along a surjection

If `A → R` is surjective and `S` is a standard etale `R`-algebra, there is a standard etale
`A`-algebra `P.Ring` with `S ≃ₐ[R] R ⊗[A] P.Ring`: lift `f` to a monic `F`, lift `g` to any `G`
and use the pair `(F, G * F')`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
  (hφ : Function.Surjective (algebraMap A R)) (Q : StandardEtalePair R)

include hφ

theorem exists_monic_lift : ∃ F : A[X], F.map (algebraMap A R) = Q.f ∧ F.Monic := by
  obtain ⟨F, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective hφ Q.f) Q.monic_f
  exact ⟨F, h1, h2⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LiftFull =====
section

/-!
# S4-EtSheaves, part 16: base change along a closed immersion is locally full

Let `i : Z ⟶ X` be a closed immersion and `f : U_Z ⟶ V_Z` a morphism of etale `Z`-schemes between
base changes of etale `X`-schemes. The graph of `f` is a section of the etale map
`(U ×_X V)_Z ⟶ U_Z`, hence an open immersion. Its image is open in the closed subscheme
`(U ×_X V)_Z` of `U ×_X V`, so it is cut out by an open `O ⊆ U ×_X V`. Over `O` the two
projections to `U` and `V` restrict on `O_Z` to `τ` and `τ ≫ f`, and `τ` is surjective. Hence
`etPull i` is locally full for the small etale topology of `Z`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

instance hasOfPostcomp_isOpenImmersion :
    MorphismProperty.HasOfPostcompProperty @IsOpenImmersion
      (@LocallyOfFiniteType ⊓ @FormallyUnramified) := by
  rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
  intro X Y f ⟨hft, hfu⟩
  exact inferInstanceAs <| IsOpenImmersion (pullback.diagonal f)

theorem apply_eq_of_eq {A B : Scheme.{u}} {φ ψ : A ⟶ B} (h : φ = ψ) (a : A) : φ a = ψ a := by
  rw [h]

variable {Z X : Scheme.{u}} (i : Z ⟶ X) {U V : X.Etale}
  (f : (etPull i).obj U ⟶ (etPull i).obj V)

theorem etPull_hom_w : f.left ≫ pullback.snd V.hom i = pullback.snd U.hom i :=
  MorphismProperty.Over.w f

/-- The structure map of `U ×_X V`. -/
abbrev prodHom (U V : X.Etale) : pullback U.hom V.hom ⟶ X := pullback.fst U.hom V.hom ≫ U.hom

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LiftSch =====
section

/-!
# S4-EtSheaves, part 18: base change along a closed immersion is cover dense

Let `i : Z ⟶ X` be a closed immersion. Every etale `Z`-scheme `W` is covered by images of
base changes `V ×_X Z` of etale `X`-schemes `V`. Around a point `w` of `W`: choose an affine
chart `Spec A ⟶ X`, so `Z ∩ Spec A = Spec (A ⧸ I)`; an affine chart `Spec B` of `W` over it; a
standard etale localisation `B_g` at `w` (`Algebra.IsEtaleAt.exists_isStandardEtale`); lift it to
a standard etale `A`-algebra `P` with `B_g ≃ (A ⧸ I) ⊗[A] P` (`exists_lift_standardEtale`) and
take `V = Spec P`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Local

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  {A : Type u} [CommRing A] (e : Spec (.of A) ⟶ X) [IsOpenImmersion e]
  (I : Ideal A) (eR : pullback e i ≅ Spec (.of (A ⧸ I)))
  (hfst : pullback.fst e i =
    eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))))
  (P : StandardEtalePair A)

instance : Etale (Spec.map (CommRingCat.ofHom (algebraMap A P.Ring))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance)

/-- `V_Z ⟶ Z ∩ Spec A`. -/
def toZ0 : pullback (hP e P) i ⟶ pullback e i :=
  pullback.lift (pullback.fst _ i ≫ Spec.map (CommRingCat.ofHom (algebraMap A P.Ring)))
    (pullback.snd _ i) (by rw [Category.assoc]; exact pullback.condition)

omit [IsClosedImmersion i] [IsOpenImmersion e] in
include hfst in
theorem eR_inv_snd_i : eR.inv ≫ pullback.snd e i ≫ i =
    Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))) ≫ e := by
  rw [← pullback.condition, hfst, Category.assoc, Iso.inv_hom_id_assoc]

variable {B : Type u} [CommRing B] [Algebra (A ⧸ I) B] (W : Z.Etale)
  (b0 : Spec (.of B) ⟶ W.left)
  (hb : b0 ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) B)) ≫ eR.inv ≫
    pullback.snd e i)
  (g : B) (E : Localization.Away g ≃ₐ[A ⧸ I] (A ⧸ I) ⊗[A] P.Ring)

theorem ring_comp :
    CommRingCat.ofHom (algebraMap (A ⧸ I) B) ≫
      CommRingCat.ofHom (algebraMap B (Localization.Away g)) ≫
        CommRingCat.ofHom E.toAlgHom.toRingHom =
      CommRingCat.ofHom (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] P.Ring)) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  show E (algebraMap B (Localization.Away g) (algebraMap (A ⧸ I) B r)) = _
  rw [← IsScalarTower.algebraMap_apply, E.commutes]
  rfl

end Local

section Global

end Global

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_ClosedFF =====
section

/-!
# S4-EtSheaves, part 15: the cut sequence `0 → j_! j^* F → F → i_* i^* F → 0`

Any family of geometric points whose images cover `X` detects zero objects, exactness and
epimorphisms. If base change along `i : Z ⟶ X` is cover-dense and locally full on the small etale
site of `Z` (true for closed immersions, proved separately), then `i_*` is fully faithful, so the
counit `i^* i_* ⟶ 𝟭` is an isomorphism and the stalks of the unit `F ⟶ i_* i^* F` at points of `Z`
are isomorphisms. Checking on the points of `Z` and of the open complement `U` gives the short
exact sequence `0 → j_! j^* F → F → i_* i^* F → 0`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Family

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}} {ι : Type u} (s : ι → GeomPt X)
  (hs : ⋃ k, Set.range (s k).pt = Set.univ)

include hs

/-- A family of geometric points whose images cover `X` is conservative. -/
theorem conservative_family :
    (ObjectProperty.ofObj (fun k => (s k).point)).IsConservativeFamilyOfPoints :=
  Scheme.isConservative_pointSmallEtale (Ω := fun k => (s k).Ω) (fun k => (s k).pt) hs

/-- Zero objects are detected on a covering family of geometric points. -/
theorem isZero_of_family (F : EtSh Λ X) (h : ∀ k, IsZero (((s k).stalkF Λ).obj F)) :
    IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  refine ((conservative_family s hs).jointlyFaithful (ModuleCat.{u} Λ)).map_injective ?_
  rintro ⟨Φ, hΦ⟩
  cases hΦ with
  | mk k => exact (h k).eq_of_src _ _

/-- Exactness is detected on a covering family of geometric points. -/
theorem exact_of_family (S : ShortComplex (EtSh Λ X))
    (h : ∀ k, (S.map ((s k).stalkF Λ)).Exact) : S.Exact := by
  rw [S.exact_iff_isZero_homology]
  refine isZero_of_family Λ s hs _ (fun k => ?_)
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h k)).of_iso (S.mapHomologyIso _).symm

end Family

section Pts

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- Geometric points over `Z` and over the open complement of `Z`. -/
def cutPts : Z ⊕ (complOpens i).toScheme → GeomPt X :=
  Sum.elim (fun z => (geomPtAt z).map i) (fun y => (geomPtAt y).map (complOpens i).ι)

theorem cutPts_cover : ⋃ k, Set.range (cutPts i k).pt = Set.univ := by
  refine Set.eq_univ_of_forall (fun x => Set.mem_iUnion.2 ?_)
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    refine ⟨.inl z, default, ?_⟩
    show ((geomPtAt z).pt ≫ i) default = i z
    rw [Scheme.Hom.comp_apply]
    exact congrArg i (center_geomPtAt z)
  · have hx' : x ∈ Set.range (complOpens i).ι := by rw [range_complOpens_ι]; exact hx
    obtain ⟨y, rfl⟩ := hx'
    refine ⟨.inr y, default, ?_⟩
    show ((geomPtAt y).pt ≫ (complOpens i).ι) default = (complOpens i).ι y
    rw [Scheme.Hom.comp_apply]
    exact congrArg (complOpens i).ι (center_geomPtAt y)

end Pts

section CoverDense

variable (Λ : Type u) [CommRing Λ] {Z X : Scheme.{u}} (i : Z ⟶ X)
  [(etPull i).IsCoverDense Z.smallEtaleTopology] [(etPull i).IsLocallyFull Z.smallEtaleTopology]

instance push_full : (push i Λ).Full := inferInstance

instance push_faithful : (push i Λ).Faithful := inferInstance

/-- `i^* i_* ⟶ 𝟭` is an isomorphism. -/
instance isIso_pullAdj_counit : IsIso (pullAdj i Λ).counit := inferInstance

end CoverDense

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_Exact =====
section

/-!
# S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)

Exactness is detected on stalks (`exact_iff_stalk`, `exact_of_family`):
* `f^*` for every `f`: `(f^*F)_s ≅ F_(s ≫ f)` (`pullStalkIso`);
* `i_*` for a closed immersion `i`: at points of `Z`, `i_* ⋙ (t ≫ i)-stalk ≅ t-stalk` (counit iso),
  off `Z` the stalks vanish;
* `j_!` for an open immersion `j`: `lshStalkIso` on the image, zero stalks off it.
Each functor is additive and preserves homology, hence preserves finite limits and colimits.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

/-- If all `s`-stalks of objects in the image of `G` vanish, the image complexes are exact at `s`. -/
theorem exact_stalk_of_isZero {X Y : Scheme.{u}} {G : EtSh Λ Y ⥤ EtSh Λ X}
    [G.PreservesZeroMorphisms] (s : GeomPt X) (h : ∀ F, IsZero ((s.stalkF Λ).obj (G.obj F)))
    (S : ShortComplex (EtSh Λ Y)) : ((S.map G).map (s.stalkF Λ)).Exact :=
  ShortComplex.exact_of_isZero_X₂ _ (h S.X₂)

section Pull

end Pull

section Closed

end Closed

section Open

end Open

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_CutMap =====
section

/-!
# S4-EtCompact, part 4: maps between cut sheaves

For opens `W' ≤ W` the inclusion `j_{W'!} G|_{W'} ⟶ j_{W!} G|_W` (`openCutLe`, the lift of
`openCutι W'` through the monomorphism `openCutι W`), for opens `V ≤ V'` the quotient map
`G / j_{V!} ⟶ G / j_{V'!}` (`quotCutLe`), functoriality `openCutMap`, and their stalks.
`cutWV W V F := j_{W!}(F / j_{V!} F|_V)|_W` is `F` cut to `W ∩ Vᶜ`; its stalks are
`F_x` for `x ∈ W \ V` and `0` otherwise.
All identities are checked on stalks at the points `geomPtAt x`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- A morphism of etale sheaves whose stalk maps at all `geomPtAt x` vanish is zero. -/
theorem eq_zero_of_stalk {F G : EtSh Λ X} (φ : F ⟶ G)
    (h : ∀ x : X, ((geomPtAt x).stalkF Λ).map φ = 0) : φ = 0 :=
  hom_ext_stalk Λ (fun x => by rw [h x, Functor.map_zero])

theorem mem_center_geomPtAt {x : X} {W : Set X} (hx : x ∈ W) : (geomPtAt x).center ∈ W := by
  rw [center_geomPtAt]; exact hx

theorem not_mem_center_geomPtAt {x : X} {W : Set X} (hx : x ∉ W) : (geomPtAt x).center ∉ W := by
  rw [center_geomPtAt]; exact hx

section OpenLe

end OpenLe

section QuotLe

end QuotLe

section OpenMap

end OpenMap

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_MVSplit =====
section

/-!
# S4-EtCompact, part 32: `H^1` vanishes when it vanishes on two affine charts (O8b, file 2)

* `smulEnd_comp`, `res_map_smulEnd`: scalars commute with all maps and with restriction.
* `openCut_unitSh_ext`: on a connected nonempty open `W`, every `j_{W!}Λ|_W ⟶ Λ_X` is `ι ≫ (r • ·)`.
* `splits_of_cover`: a short exact sequence that splits over `U` and over `V` (with the overlap
  extension property) splits.
* **`subsingleton_h1_of_cover`**: if `X = U ∪ V` (open immersions `j_U, j_V`), `U ∩ V` is connected and
  nonempty, and `H^1(U, Λ) = H^1(V, Λ) = 0`, then `H^1(X, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Scal

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- `j^* Λ_X ≅ Λ_Y` for an open immersion `j : Y ⟶ X`. -/
def resUnitIsoOf {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :
    (res j Λ).obj (unitSh Λ X) ≅ unitSh Λ Y :=
  ((pullIsoRes j Λ).app _).symm ≪≫ pullConst Λ j (ModuleCat.of Λ Λ)

end Scal

section Split

end Split

section Charts

end Charts

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_MV =====
section

/-!
# S4-EtCompact: the Mayer-Vietoris sequence for a Zariski cover (O8c, file M1)

* `mvS F U V`: the short complex `j_{U⊓V!}F ⟶ j_{U!}F ⊞ j_{V!}F ⟶ F`; **`mvS_shortExact`** when `U ∪ V = X`.
* `subsingleton_ext_biprod`, **`precomp_extClass_bijective`**: `Ext` out of a biproduct; the connecting map of the
  contravariant `Ext` sequence is bijective when the middle terms vanish.
* `cutExt j G n : Ext^n(j_{U!}Λ_U, G) ≃ H^n(U, G|_U)`, `cutH j n`, `cutHOpen W n`.
* **`P1.h2Equiv`**: `H^2(P^1, Λ) ≃ H^1(U ⊓ V, Λ)` for the two standard charts, when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe w v u

section ExtGen

variable {C : Type v} [Category.{w} C] [Abelian C] [HasExt.{u} C]

/-- `Ext^n(A ⊞ B, Y) = 0` when `Ext^n(A, Y) = Ext^n(B, Y) = 0`. -/
theorem subsingleton_ext_biprod {A B Y : C} {n : ℕ} (hA : Subsingleton (Ext A Y n))
    (hB : Subsingleton (Ext B Y n)) : Subsingleton (Ext (A ⊞ B) Y n) := by
  have key : ∀ z : Ext (A ⊞ B) Y n, z = 0 := fun z => by
    rw [← Ext.mk₀_id_comp z, ← biprod.total, Ext.mk₀_add, Ext.add_comp, ← Ext.mk₀_comp_mk₀_assoc,
      ← Ext.mk₀_comp_mk₀_assoc, Subsingleton.elim ((Ext.mk₀ biprod.inl).comp z (zero_add n)) 0,
      Subsingleton.elim ((Ext.mk₀ biprod.inr).comp z (zero_add n)) 0, Ext.comp_zero, Ext.comp_zero, add_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

end ExtGen

section MV

end MV

section Cut

end Cut

section CutOpen

end CutOpen

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Gm =====
section

/-!
# S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)

* `LX k = k[X]_X`: a domain, a principal ideal ring; `Algebra (LX k) k(X)` with `IsScalarTower` and
  `IsFractionRing`; **`LX.unit_eq`**: every unit of `k[X]_X` is `c X^m` in `k(X)`.
* `chartGm k : Spec k[X]_X ⟶ P^1_k` (open immersion), **`P1.opensRange_chartGm`**: its range is the overlap
  `range chartA1 ⊓ range chartA1'`.
* **`P1.h2EquivGm`**: `H^2(P^1, Λ) ≃ H^1(G_m, Λ)` when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section LX

variable (k : Type u) [Field k]

/-- `k[X, X⁻¹] = k[X]_X`. -/
abbrev LX : Type u := Localization.Away (X : k[X])

end LX

section Chart

end Chart

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_LerayG2 =====
section

/-!
# S4-EtCompact, part 41: the Leray step for `g_*` without `R²g_* = 0` (CC4, degrees 1-3)

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`):
* **`H_push_one_eq_zero`**: `Ext¹(A, R F) = 0` when `Ext¹(B, F) = 0` (the edge `H¹(X, g_*F) ↪ H¹(Y, F)`);
* **`H_push_two_eq_zero'`**: `Ext²(A, R N) = 0` when `Ext²(B, -) = 0` and every `A`-section of `R¹R N` lifts to
  `R (I/N)` (no `R²R = 0` needed);
* **`H_push_three_eq_zero`**: `Ext³(A, R N) = 0` when moreover `Ext¹(A, R¹R N) = 0` and the sections of
  `R¹R (I/N)` lift.
Specialised to `pull g ⊣ push g` (étale cohomology `H Λ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

end LerayG

open RamanujanPetersson.EtSheaves

universe u

variable {X Y : Scheme.{u}} {g : Y ⟶ X} {Λ : Type u} [CommRing Λ]

/-- **`H¹(X, g_*F) = 0`** when `H¹(Y, F) = 0`. -/
theorem H_push_one_eq_zero (F : EtSh Λ Y) (h1 : ∀ e : H Λ F 1, e = 0) (e : H Λ ((push g Λ).obj F) 1) :
    e = 0 := by
  have := LerayG.pzm (pullAdj g Λ)
  exact LerayG.H_push_one_eq_zero (pullAdj g Λ) (pullConst Λ g (ModuleCat.of Λ Λ)) F h1 e

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_ExtInj =====
section

/-!
# S4-EtCompact, E1a (O7b): extending sections of point-supported sheaves along injective étale arrows

Hypotheses as in `Cech.exists_delta`: `Y` locally noetherian, the stalks of `F` vanish at non-closed points (`hF`),
`Gal y` is trivial at closed points (`hG`).

* **`ext_of_inj`**: for `h : W ⟶ T` with `h.left` injective and `W` affine, every section of `F` over `W` is the
  restriction of a section over `T`;
* `opnLE`, `opnLE_comp`: inclusions of open étale sub-objects; **`exists_factor`**: arrows into `opn T U` and `opn T V`
  agreeing over `T` factor through `opn T (U ⊓ V)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- Germs over a fibre point match after restriction along the fibre map. -/
theorem germ_restrict_eq {W T : Y.Etale} (h : W ⟶ T)
    (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y))
    (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y))
    (z : F.obj.obj (op W)) (x : Y) (c : (geomPtAt x).point.fiber.obj W) (hc : fpt x c ∈ supp F z)
    (y : Y) (b : (geomPtAt y).point.fiber.obj W) (sw : F.obj.obj (op T))
    (h1 : ((geomPtAt y).point.toPresheafFiber T ((geomPtAt y).point.fiber.map h b) F.obj).hom sw =
      ((geomPtAt y).point.toPresheafFiber W b F.obj).hom z)
    (h2 : fpt y b = fpt x c) :
    ((geomPtAt x).point.toPresheafFiber T ((geomPtAt x).point.fiber.map h c) F.obj).hom sw =
      ((geomPtAt x).point.toPresheafFiber W c F.obj).hom z := by
  have hy : y = x := (fib_over y b).symm.trans ((congrArg W.hom h2).trans (fib_over x c))
  subst hy
  have hcl : IsClosed ({y} : Set Y) := by
    have := isClosed_of_mem_supp F hF z hc
    rwa [fib_over] at this
  have := hG y hcl
  have hbc : b = c := fiber_eq_of_pt y b c h2
  subst hbc
  exact h1

section Opn

end Opn

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_P1Cl =====
section

/-!
# S4-EtCompact, E0 (O7b): closed points of `P¹`

* `isGenericPoint_bot`, **`map_genPt`**: an open immersion `Spec A ⟶ P¹` (`A` a domain) sends the generic point of
  `Spec A` to the generic point of `P¹`;
* **`P1.isClosed_of_ne_genPt`**: every point of `P¹` other than the generic point is closed;
* **`P1.gal_closed`**: closed points of `P¹` (over `k = k̄`) have trivial Galois groups.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

theorem isGenericPoint_bot (A : Type) [CommRing A] [IsDomain A] :
    IsGenericPoint (GenBr.genPt A) (Set.univ : Set (Spec (CommRingCat.of A))) :=
  isGenericPoint_iff_specializes.2 fun _ =>
    ⟨fun _ => Set.mem_univ _, fun _ => (PrimeSpectrum.le_iff_specializes _ _).1 bot_le⟩

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_AbsWild_Fin =====
section

/-!
# S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure

Generic setting: `A` a Dedekind domain with fraction field `K`, `Ω ⊇ K` a field with `A → K → Ω`
(later `K = κ0 A`, `Ω = SeparableClosure K = (GenPt.genS A).Ω`). For a finite Galois intermediate field
`L : FiniteGaloisIntermediateField K Ω`:

* `S_L := integralClosure A L` is a Dedekind domain, finite over `A`, with fraction field `L`, and
  `Gal(L/K)` is a Galois group of `S_L / A` (`IsGaloisGroup`);
* `iota L : S_L →ₐ[A] integralClosure A Ω` is the inclusion, `QL Q L := Q.comap (iota L)` for a prime `Q` of
  `integralClosure A Ω`: prime, over the same prime of `A`, maximal when `Q ∩ A ≠ ⊥` (`QLh`: as a
  `HeightOneSpectrum`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Fin

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

instance isFractionRing_SL (L : FiniteGaloisIntermediateField K Ω) :
    IsFractionRing (integralClosure A L) L :=
  integralClosure.isFractionRing_of_finite_extension (A := A) K L

instance isDedekindDomain_SL (L : FiniteGaloisIntermediateField K Ω) :
    IsDedekindDomain (integralClosure A L) :=
  integralClosure.isDedekindDomain (A := A) (K := K) (L := L)

instance finite_SL (L : FiniteGaloisIntermediateField K Ω) : Module.Finite A (integralClosure A L) :=
  IsIntegralClosure.finite A K L (integralClosure A L)

theorem algebraMap_L_injective (L : FiniteGaloisIntermediateField K Ω) :
    Function.Injective (algebraMap A L) := by
  rw [IsScalarTower.algebraMap_eq A K L]
  exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)

/-- The `Gal(L/K)`-action on `S_L` is the action on `L`. -/
theorem smul_SL_coe (L : FiniteGaloisIntermediateField K Ω) (σ : L ≃ₐ[K] L) (s : integralClosure A L) :
    ((σ • s : integralClosure A L) : L) = σ (s : L) := rfl

/-- The inclusion `S_L → integralClosure A Ω`. -/
def iota (L : FiniteGaloisIntermediateField K Ω) : integralClosure A L →ₐ[A] integralClosure A Ω :=
  (L.val.restrictScalars A).mapIntegralClosure

variable (Q : Ideal (integralClosure A Ω))

variable {Q}

theorem under_isMaximal [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥) :
    (Q.comap (algebraMap A (integralClosure A Ω))).IsMaximal :=
  Ideal.IsPrime.isMaximal inferInstance h0

end Fin

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Res =====
section

/-!
# S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`

Setting of `Fin`, plus `k` algebraically closed with `k → A`, a prime `Q` of `integralClosure A Ω` with
`p = Q ∩ A ≠ ⊥` and residue field `k` (`hk : ∀ a, ∃ c : k, a - c ∈ p`).

* `res_Q`, `res_QL`: every element of `integralClosure A Ω` (of `S_L`) is congruent mod `Q` (mod `Q_L`) to an
  element of `A` (the residue ring is integral over `A/p ≅ k`, which is algebraically closed);
* `mem_inertia_of_smul_eq`: the decomposition group of `Q_L` in `Gal(L/K)` is its inertia group
  (`smul_mem_iff_of_mem_inertia`: inertia elements preserve the ideal);
* `perfectField_of_res`: residue fields that are images of `k` are perfect (`perfectField_under`, `_QL`);
* K-model copies of `Swan.GlobE` with `[PerfectField]` in place of a finite residue field:
  `ramificationIdx'_under_eq_card'`, `intValuation_algebraMap_eq_pow'`, `adicAdd_algebraMap_eq'`
  (`|inertia Q| = e(Q | Q ∩ A)`, via Mathlib's `card_inertia_eq_ramificationIdxIn`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain WithZero
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Perfect

end Perfect

section Fix

/-- Inertia elements preserve membership in the ideal. -/
theorem smul_mem_iff_of_mem_inertia {G R : Type*} [Group G] [Ring R] [MulSemiringAction G R] (I : Ideal R)
    {σ : G} (hσ : σ ∈ I.inertia G) (s : R) : σ • s ∈ I ↔ s ∈ I :=
  ⟨fun h => by simpa using I.sub_mem h (hσ s), fun h => by simpa using I.add_mem (hσ s) h⟩

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- `Gal(L/K)` fixes `A ⊆ S_L`. -/
theorem smul_algebraMap_SL (L : FiniteGaloisIntermediateField K Ω) (σ : L ≃ₐ[K] L) (a : A) :
    σ • algebraMap A (integralClosure A L) a = algebraMap A (integralClosure A L) a := by
  apply Subtype.ext
  show σ (algebraMap A L a) = algebraMap A L a
  rw [IsScalarTower.algebraMap_apply A K L, AlgEquiv.commutes]

end Fix

section ResQ

end ResQ

section GlobE'

end GlobE'

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Loc =====
section

/-!
# S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`

* `resLocData`: the inertia group of a height-one prime `Q` with the `Q`-adic valuation is `Swan.LocData`
  as soon as every element is congruent mod `Q` to an inertia-fixed one (no finiteness of the residue field:
  a copy of `Swan.inertiaLocData` with that hypothesis `hres`);
* `locData k h0 hk L`: the case `Q_L` of `S_L / A`, `res` from constants (`res_QL`);
* `W k h0 hk L := (G_1 of locData).map subtype ⊆ inertia Q_L ⊆ Gal(L/K)`, with `not_dvd_card_W` (`l ∤ |W|` for
  primes `l ≠ p = char K`) and `conj_mem_W` (`W` is normalised by the inertia group of `Q_L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section GenLoc

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S] [Algebra R S] {G : Type*}
  [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (Q : HeightOneSpectrum S)
  (hres : ∀ b : S, ∃ a : S, (∀ σ ∈ Q.asIdeal.inertia G, σ • a = a) ∧ b - a ∈ Q.asIdeal)

include R hc hres in
/-- The inertia group of `Q` with the `Q`-adic valuation is local data, given inertia-fixed approximants
mod `Q` (copy of `Swan.inertiaLocData` without a finite residue field). -/
def resLocData : Swan.LocData (Q.asIdeal.inertia G) L where
  v := Swan.adicAdd Q
  v_smul σ x := Swan.adicAdd_smul Q hc (σ : G)
    (MulAction.mem_stabilizer_iff.1 (Ideal.inertia_le_stabilizer Q.asIdeal σ.2)) x
  faithful σ hσ := by
    have : FaithfulSMul G S := IsGaloisGroup.faithful R
    apply Subtype.ext
    show (σ : G) = 1
    apply eq_of_smul_eq_smul (α := S)
    intro s
    apply IsFractionRing.injective S L
    rw [one_smul, ← hc]
    exact hσ (algebraMap S L s)
  ϖ := Classical.choose (Swan.exists_adicAdd_eq_one L Q)
  v_ϖ := Classical.choose_spec (Swan.exists_adicAdd_eq_one L Q)
  res x hx := by
    obtain ⟨r, hr⟩ := Swan.exists_one_le_adicAdd_sub Q hx
    obtain ⟨a, ha, hra⟩ := hres r
    refine ⟨algebraMap S L a, fun σ => ?_, ?_⟩
    · show (σ : G) • algebraMap S L a = _
      rw [hc, ha σ σ.2]
    · have h2 : (1 : WithTop ℤ) ≤ Swan.adicAdd Q (algebraMap S L r - algebraMap S L a) := by
        rw [← map_sub]
        exact (Swan.one_le_adicAdd_algebraMap_iff Q (r - a)).2 hra
      have e : x - algebraMap S L a =
          (x - algebraMap S L r) + (algebraMap S L r - algebraMap S L a) := by ring
      rw [e]
      exact le_trans (le_min hr h2) ((Swan.adicAdd Q).map_add _ _)

end GenLoc

section Spec

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Rst =====
section

/-!
# S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels

* `rst L : Gal(Ω/K) →* Gal(L/K)` (`restrictNormalHom`), `iota_rst_smul`: `iota (rst σ • s) = σ • iota s`;
* `inclS h : S_L1 → S_L2` for `L1 ≤ L2`, `rst_eq_of_le`: `rst L1 σ` only depends on `rst L2 σ`;
* `rst_mem_inertia_iff`: `rst L σ` is in the inertia group of `Q_L` iff `σ • y - y ∈ Q` for `y ∈ S_L`;
  `rst_mem_inertia_of_le`, and (`W` = `p`-elements of inertia, `PEl`) `rst_mem_W_of_le`: if `rst L2 σ ∈ W L2`
  then `rst L1 σ ∈ W L1`;
* `mem_inertia_of_forall`: the elementwise form of `mem_inertia_of_smul_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Rst

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- Restriction `Gal(Ω/K) → Gal(L/K)`. -/
abbrev rst (L : FiniteGaloisIntermediateField K Ω) : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L) :=
  AlgEquiv.restrictNormalHom L

end Rst

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_LocVan =====
section

/-!
# S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants

`G` a profinite group, `ρ : G → End_Λ(M)`, `I ≤ G` a subgroup and `P ≤ I` a subgroup normalised by `I` which is
*pro-(unit in `Λ`)*: every open normal subgroup of `G` meets `P` in a subgroup whose index is a unit of `Λ`
(`ProUnit`; a pro-`p` group with `p` invertible in `Λ` is an example). Hypothesis W: `M^P = 0`.

* `exists_cobdry_on`: a cocycle vanishing on an open normal subgroup is a coboundary on `P` (averaging over the
  finite quotient `P/(P ∩ N)`, whose order is a unit of `Λ`);
* **`cobdry_of_wild`**: under W every locally constant cocycle is a coboundary on `I`
  (`c(πg) = c(g(g⁻¹πg))` puts `c(g) - (gm - m)` into `M^P = 0`);
* **`exists_fixed_lift_of_wild`**: an extension `0 → M → E → Λ → 0` of representations with open kernel on `E`
  has an `I`-fixed lift of `1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtCompact

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable (Λ) in
/-- `P` is *pro-(unit in `Λ`)*: every open normal subgroup of `G` meets `P` in a subgroup whose index is a unit of
`Λ`. -/
def ProUnit [TopologicalSpace G] (P : Subgroup G) : Prop :=
  ∀ N : Subgroup G, IsOpen (N : Set G) → N.Normal → IsUnit (((N.subgroupOf P).index : ℕ) : Λ)

variable {ρ}

/-- A cocycle vanishing on a normal subgroup `N` with `(P : P ∩ N)` a unit of `Λ` is a coboundary on `P`. -/
theorem exists_cobdry_on (P N : Subgroup G) (hd : IsUnit (((N.subgroupOf P).index : ℕ) : Λ)) {c : G → M}
    (hc : IsCocycle ρ c) (hcN : ∀ n ∈ N, c n = 0) : ∃ m : M, ∀ π ∈ P, c π = ρ π m - m := by
  by_cases h0 : (N.subgroupOf P).index = 0
  · rw [h0, Nat.cast_zero, isUnit_zero_iff] at hd
    have : Subsingleton Λ := subsingleton_of_zero_eq_one hd
    have : Subsingleton M := Module.subsingleton Λ M
    exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  have : (N.subgroupOf P).FiniteIndex := ⟨h0⟩
  set H := N.subgroupOf P
  have : Fintype (↥P ⧸ H) := Fintype.ofFinite _
  have hwd : ∀ a b : ↥P, QuotientGroup.leftRel H a b → c a = c b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hb : (b : G) = a * ((a⁻¹ * b : ↥P) : G) := by simp
    rw [hb, hc, hcN _ (Subgroup.mem_subgroupOf.1 hab), map_zero, add_zero]
  let f : ↥P ⧸ H → M := Quotient.lift (fun a : ↥P => c a) hwd
  have hf : ∀ a : ↥P, f (QuotientGroup.mk a) = c a := fun a => rfl
  have hfs : ∀ (π : ↥P) (q : ↥P ⧸ H), f (π • q) = c π + ρ π (f q) := by
    intro π q
    induction q using QuotientGroup.induction_on with
    | H a => rw [MulAction.Quotient.smul_mk, hf, hf, smul_eq_mul, Subgroup.coe_mul, hc]
  set S : M := ∑ q, f q
  have hS : ∀ π : ↥P, (H.index : Λ) • c π = S - ρ π S := by
    intro π
    have h1 : ∑ q, f (π • q) = S := Equiv.sum_comp (MulAction.toPerm π) f
    simp only [hfs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum] at h1
    have hcard : Fintype.card (↥P ⧸ H) = H.index := by rw [Subgroup.index, Nat.card_eq_fintype_card]
    rw [hcard] at h1
    rw [Nat.cast_smul_eq_nsmul, eq_sub_iff_add_eq]
    exact h1
  refine ⟨-(((hd.unit⁻¹ : Λˣ) : Λ) • S), fun π hπ => ?_⟩
  have h2 := congrArg (fun x : M => ((hd.unit⁻¹ : Λˣ) : Λ) • x) (hS ⟨π, hπ⟩)
  simp only [smul_smul] at h2
  rw [IsUnit.val_inv_mul, one_smul] at h2
  rw [h2, map_neg, map_smul]
  simp only [smul_sub]
  abel

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AbsWild_Onto =====
section

/-!
# S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)

* `exists_pw0_rst`: every `τ ∈ W L` is `rst L σ` for some `σ ∈ Pw0` (finite-intersection property in the
  compact group `Gal(Ω/K)`; the closed sets `{σ | rst L' σ ∈ W L' ∧ rst L σ = τ}` are nonempty by
  `exists_rst_W` and decrease along `⊔` by `rst_mem_W_of_le`);
* `proUnit_pw0`: for `N` open normal, `N = ker (rst L)` for a finite Galois `L` (infinite Galois theory), so
  `(Pw0 : Pw0 ∩ N) = |rst L (Pw0)|` divides `|W L|`, which is prime to `l`; with `l ^ m = 0` in `Λ` it is a unit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

/-- `l ∤ n` and `l ^ m = 0` in `Λ` make `n` a unit of `Λ`. -/
theorem isUnit_natCast_of_not_dvd {Λ : Type*} [CommRing Λ] {l m n : ℕ} (hl : l.Prime)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) (hn : ¬ l ∣ n) : IsUnit (n : Λ) := by
  have hc : Nat.Coprime n (l ^ m) :=
    Nat.Coprime.pow_right m (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hn))
  have h1 : IsCoprime (n : ℤ) ((l ^ m : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  have h2 := h1.map (Int.castRingHom Λ)
  simp only [eq_intCast, Int.cast_natCast] at h2
  rw [hΛ] at h2
  exact isCoprime_zero_right.1 h2

section Onto

end Onto

end RamanujanPetersson.AbsWild

end

end


