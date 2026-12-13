-- Prove2me | Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001
-- name    : RPLib_FX_EtCupA_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:30:05.849195+00:00
-- url     : https://prove2.me/theorems/0260b0f2-e044-5192-8faf-cefaba9e2544
-- title:
--   The relative cup pairing of an open curve over a base, library file 001
-- statement:
--   File 001 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
--   * `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
--   * `S4.Def_RP_EtSheaves_Dual`: S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value
--   * `S4.Def_RP_EtLpsi_Curry`: S4-EtLpsi, part 9: currying a pairing into the internal Hom
--   * `S4.Def_RP_EtArith_B2T_DualG`: S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--   * `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
--   * `S4.Def_RP_EtCupA_Pair`: S4-EtCup-A, part 3: the cup pairing of a tower compactification (EXT, PAIR, A4map), generic form
--   * `S4.Def_RP_EtCupA_PairPull`: S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change
--   * `S4.Def_RP_EtCupA_KSw`: S4-EtCup-A, STALK (K4): the pullback comparison `pullTensMap` commutes with the symmetry
--   * `S4.Def_RP_EtCupA_K5a`: S4-EtCup-A, STALK (K5): the Künneth row under base change, algebra and the relative term
--   * `S4.Def_RP_EtCupA_Nc`: S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**
--   * `S4.Def_RP_EtCupA_Fb`: S4-EtCup-A, STALK (F): the comparison `k^*(F^∨) ⟶ (k^*F)^∨`
--   * `S4.Def_RP_EtCupA_Ga`: S4-EtCup-A, STALK (G): a section of `Hom(F, G)` whose pairings with all germs vanish is zero near the point
--   * `S4.Def_RP_EtCupA_Gb`: S4-EtCup-A, STALK (G): nondegeneracy of `Hom(F, G) ⊗ F ⟶ G` in the first variable for `F` lisse
--   * `S4.Def_RP_EtCupA_Gc`: S4-EtCup-A, STALK (G): the evaluation of `dualCmp` on pulled back sections
--   * `S4.Def_RP_EtCupA_Gd`: S4-EtCup-A, STALK (G): **`dualCmp : k^*(F^∨) ⟶ (k^*F)^∨` is an isomorphism for `F` lisse**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_21.hex_f0.Def_RPLib_FX_FourB_002

/-!
# The relative cup pairing of an open curve over a base, library file 001

Declarations of the formalization of the cup product pairing
R^1 f_! F tensor R^1 f_! (F^dual) -> Lambda(-1) for f : U -> S, U open in A^1 x S (cupRel: Kuenneth
isomorphism, restriction to the diagonal, evaluation, trace), of its adjoint map (a4map), of the absolute
pairing on the affine line (cupAbs) and of the compatibility of all the pieces with base change to a
rational point of S (cupRel_stalk_lisse),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth and Frobenius structure libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_Degen_* and
RPLib_FX_FourB_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
* `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
* `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
* `S4.Def_RP_EtSheaves_Dual`: S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value
* `S4.Def_RP_EtLpsi_Curry`: S4-EtLpsi, part 9: currying a pairing into the internal Hom
* `S4.Def_RP_EtArith_B2T_DualG`: S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves
* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
* `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
* `S4.Def_RP_EtCupA_Pair`: S4-EtCup-A, part 3: the cup pairing of a tower compactification (EXT, PAIR, A4map), generic form
* `S4.Def_RP_EtCupA_PairPull`: S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change
* `S4.Def_RP_EtCupA_KSw`: S4-EtCup-A, STALK (K4): the pullback comparison `pullTensMap` commutes with the symmetry
* `S4.Def_RP_EtCupA_K5a`: S4-EtCup-A, STALK (K5): the Künneth row under base change, algebra and the relative term
* `S4.Def_RP_EtCupA_Nc`: S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**
* `S4.Def_RP_EtCupA_Fb`: S4-EtCup-A, STALK (F): the comparison `k^*(F^∨) ⟶ (k^*F)^∨`
* `S4.Def_RP_EtCupA_Ga`: S4-EtCup-A, STALK (G): a section of `Hom(F, G)` whose pairings with all germs vanish is zero near the point
* `S4.Def_RP_EtCupA_Gb`: S4-EtCup-A, STALK (G): nondegeneracy of `Hom(F, G) ⊗ F ⟶ G` in the first variable for `F` lisse
* `S4.Def_RP_EtCupA_Gc`: S4-EtCup-A, STALK (G): the evaluation of `dualCmp` on pulled back sections
* `S4.Def_RP_EtCupA_Gd`: S4-EtCup-A, STALK (G): **`dualCmp : k^*(F^∨) ⟶ (k^*F)^∨` is an isomorphism for `F` lisse**
-/

set_option autoImplicit false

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

variable {X : Scheme.{u}}

variable {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

/-- Restriction of `HomOver` along `f : V' ⟶ V` (the map of `presheafHom`), as a linear map. -/
def homOverMap {V V' : X.Etale} (f : V' ⟶ V) : HomOver F G V →ₗ[Λ] HomOver F G V' where
  toFun α := Functor.whiskerLeft (Over.map f).op α
  map_add' _ _ := NatTrans.ext (funext fun _ => rfl)
  map_smul' _ _ := NatTrans.ext (funext fun _ => rfl)

theorem homOverMap_id (V : X.Etale) (α : HomOver F G V) : homOverMap F G (𝟙 V) α = α :=
  ConcreteCategory.congr_hom ((presheafHom F.obj G.obj).map_id (op V)) α

theorem homOverMap_comp {V V' V'' : X.Etale} (f : V' ⟶ V) (g : V'' ⟶ V') (α : HomOver F G V) :
    homOverMap F G (g ≫ f) α = homOverMap F G g (homOverMap F G f α) :=
  ConcreteCategory.congr_hom ((presheafHom F.obj G.obj).map_comp f.op g.op) α

/-- A linear map transported to the `Shrink`s. -/
def shrinkMap {A B : Type*} [AddCommGroup A] [Module Λ A] [Small.{u} A] [AddCommGroup B]
    [Module Λ B] [Small.{u} B] (φ : A →ₗ[Λ] B) : Shrink.{u} A →ₗ[Λ] Shrink.{u} B :=
  (Shrink.linearEquiv Λ B).symm.toLinearMap ∘ₗ φ ∘ₗ (Shrink.linearEquiv Λ A).toLinearMap

theorem shrinkMap_apply {A B : Type*} [AddCommGroup A] [Module Λ A] [Small.{u} A] [AddCommGroup B]
    [Module Λ B] [Small.{u} B] (φ : A →ₗ[Λ] B) (x : Shrink.{u} A) :
    shrinkMap φ x = (Shrink.linearEquiv Λ B).symm (φ (Shrink.linearEquiv Λ A x)) := rfl

/-- The internal Hom presheaf, with values shrunk to `Type u`. -/
def homPre : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj V := ModuleCat.of Λ (Shrink.{u} (HomOver F G V.unop))
  map f := ModuleCat.ofHom (shrinkMap (homOverMap F G f.unop))
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun x => by
    change shrinkMap (homOverMap F G (𝟙 V.unop)) x = x
    rw [shrinkMap_apply, homOverMap_id]
    exact (Shrink.linearEquiv Λ _).symm_apply_apply x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => by
    change shrinkMap (homOverMap F G (g.unop ≫ f.unop)) x =
      shrinkMap (homOverMap F G g.unop) (shrinkMap (homOverMap F G f.unop) x)
    rw [shrinkMap_apply, shrinkMap_apply, shrinkMap_apply, homOverMap_comp,
      LinearEquiv.apply_symm_apply])

theorem isSheaf_homPre : Presheaf.IsSheaf X.smallEtaleTopology (homPre F G) := by
  have key : Presieve.IsSheaf X.smallEtaleTopology
      (homPre F G ⋙ forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u}) := by
    refine (Presieve.isSheaf_iff_of_nat_equiv (P₂ := presheafHom F.obj G.obj)
      (fun ⦃V⦄ => (Equiv.ulift.trans (equivShrink (HomOver F G V)).symm)) ?_).2
      ((isSheaf_iff_isSheaf_of_type (J := X.smallEtaleTopology)
        (P := presheafHom F.obj G.obj)).1 (Presheaf.IsSheaf.hom F.obj G.obj G.property))
    intro V V' f x
    change (equivShrink (HomOver F G V)).symm (equivShrink (HomOver F G V)
      (homOverMap F G f ((equivShrink (HomOver F G V')).symm x.down))) =
        homOverMap F G f ((equivShrink (HomOver F G V')).symm x.down)
    exact Equiv.symm_apply_apply _ _
  exact Presheaf.isSheaf_of_isSheaf_comp X.smallEtaleTopology (homPre F G)
    (forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u})
    ((isSheaf_iff_isSheaf_of_type (J := X.smallEtaleTopology)
      (P := homPre F G ⋙ forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u})).2 key)

/-- **The internal Hom** `Hom(F, G)` of etale sheaves: its sections over `V` are `Hom(F|_V, G|_V)`. -/
def homSh : EtSh Λ X := ⟨homPre F G, isSheaf_homPre F G⟩

/-- **The dual** `F^∨ = Hom(F, Λ_X)`. -/
abbrev dualSh : EtSh Λ X := homSh F (unitSh Λ X)

/-- Sections of `Hom(F, G)` over `V` are `Hom(F|_V, G|_V)`. -/
def homShSec (V : X.Etale) : (homSh F G).obj.obj (op V) ≃ₗ[Λ] HomOver F G V :=
  Shrink.linearEquiv Λ _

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

variable {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

/-- `Hom(F, G)(g V) ≃ Hom(F|_U, G|_U)(V)`: whiskering along `Over.post (etComp g)`. -/
def resHomEquiv (V : U.Etale) :
    HomOver F G ((etComp g).obj V) ≃ₗ[Λ] HomOver ((res g Λ).obj F) ((res g Λ).obj G) V :=
  { presheafHomEquiv F.obj G.obj (Over.post (X := V) (etComp g)) with
    map_add' := fun _ _ => NatTrans.ext (funext fun _ => rfl)
    map_smul' := fun _ _ => NatTrans.ext (funext fun _ => rfl) }

theorem resHomEquiv_natural {V V' : U.Etale} (f : V' ⟶ V) (α : HomOver F G ((etComp g).obj V)) :
    resHomEquiv g F G V' (homOverMap F G ((etComp g).map f) α) =
      homOverMap _ _ f (resHomEquiv g F G V α) :=
  NatTrans.ext (funext fun _ => rfl)

/-- **`Hom(F, G)|_U ≅ Hom(F|_U, G|_U)`** for an etale `g : U ⟶ X`. -/
def resHomIso : (res g Λ).obj (homSh F G) ≅ homSh ((res g Λ).obj F) ((res g Λ).obj G) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun V => ((Shrink.linearEquiv Λ _).trans ((resHomEquiv g F G V.unop).trans
      (Shrink.linearEquiv Λ _).symm)).toModuleIso) (by
      intro V V' f
      ext x
      change (Shrink.linearEquiv Λ _).symm (resHomEquiv g F G V'.unop (Shrink.linearEquiv Λ _
          (shrinkMap (homOverMap F G ((etComp g).map f.unop)) x))) =
        shrinkMap (homOverMap ((res g Λ).obj F) ((res g Λ).obj G) f.unop)
          ((Shrink.linearEquiv Λ _).symm (resHomEquiv g F G V.unop (Shrink.linearEquiv Λ _ x)))
      rw [shrinkMap_apply, shrinkMap_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, resHomEquiv_natural]))

end Post

section Congr

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ] {F F' G G' : EtSh Λ X} (e : F ≅ F') (e' : G ≅ G')

/-- Transport of sections of `Hom(F, G)` along isomorphisms `F ≅ F'`, `G ≅ G'`. -/
def homOverCongr (V : X.Etale) : HomOver F G V ≃ₗ[Λ] HomOver F' G' V :=
  Linear.homCongr Λ (Functor.isoWhiskerLeft (Over.forget V).op
    ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso e))
    (Functor.isoWhiskerLeft (Over.forget V).op
      ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso e'))

theorem homOverCongr_natural {V V' : X.Etale} (f : V' ⟶ V) (α : HomOver F G V) :
    homOverCongr e e' V' (homOverMap F G f α) = homOverMap F' G' f (homOverCongr e e' V α) :=
  NatTrans.ext (funext fun _ => rfl)

/-- **`Hom(F, G) ≅ Hom(F', G')`** for `F ≅ F'`, `G ≅ G'`. -/
def homShCongr : homSh F G ≅ homSh F' G' :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun V => ((Shrink.linearEquiv Λ _).trans ((homOverCongr e e' V.unop).trans
      (Shrink.linearEquiv Λ _).symm)).toModuleIso) (by
      intro V V' f
      ext x
      change (Shrink.linearEquiv Λ _).symm (homOverCongr e e' V'.unop (Shrink.linearEquiv Λ _
          (shrinkMap (homOverMap F G f.unop) x))) =
        shrinkMap (homOverMap F' G' f.unop)
          ((Shrink.linearEquiv Λ _).symm (homOverCongr e e' V.unop (Shrink.linearEquiv Λ _ x)))
      rw [shrinkMap_apply, shrinkMap_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, homOverCongr_natural]))

end Congr

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

/-- **`g^* Hom(F, G) ≅ Hom(g^*F, g^*G)`** for an etale `g`. -/
def pullHomIso : (pull g Λ).obj (homSh F G) ≅ homSh ((pull g Λ).obj F) ((pull g Λ).obj G) :=
  (pullIsoRes g Λ).app (homSh F G) ≪≫ resHomIso g F G ≪≫
    homShCongr ((pullIsoRes g Λ).app F).symm ((pullIsoRes g Λ).app G).symm

/-- **`g^*(F^∨) ≅ (g^*F)^∨`** for an etale `g`. -/
def pullDualIso : (pull g Λ).obj (dualSh F) ≅ dualSh ((pull g Λ).obj F) :=
  pullHomIso g F (unitSh Λ X) ≪≫ homShCongr (Iso.refl _) (pullConst Λ g (ModuleCat.of Λ Λ))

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

variable (M : ModuleCat.{u} Λ) (G : EtSh Λ X)

theorem homConstEquiv_natural {V V' : X.Etale} (f : V' ⟶ V) (α : HomOver (constSh Λ X M) G V) :
    homConstEquiv M G V' (homOverMap _ _ f α) = homConstEquiv M G V α ≫ G.obj.map f.op := by
  rw [homConstEquiv_apply, homConstEquiv_apply]
  have h1 := α.naturality (Over.homMk f (by simp) :
    (Over.map f).obj (Over.mk (𝟙 V')) ⟶ Over.mk (𝟙 V)).op
  have h2 := (toSheafify X.smallEtaleTopology (constPre M)).naturality f.op
  change (constSh Λ X M).obj.map f.op ≫ α.app (op ((Over.map f).obj (Over.mk (𝟙 V')))) =
    α.app (op (Over.mk (𝟙 V))) ≫ G.obj.map f.op at h1
  change 𝟙 M ≫ constUnit M V' = constUnit M V ≫ (constSh Λ X M).obj.map f.op at h2
  refine Eq.symm ?_
  calc (constUnit M V ≫ α.app (op (Over.mk (𝟙 V)))) ≫ G.obj.map f.op
      = constUnit M V ≫ (α.app (op (Over.mk (𝟙 V))) ≫ G.obj.map f.op) := Category.assoc _ _ _
    _ = constUnit M V ≫ ((constSh Λ X M).obj.map f.op ≫
          α.app (op ((Over.map f).obj (Over.mk (𝟙 V'))))) := congrArg (constUnit M V ≫ ·) h1.symm
    _ = (constUnit M V ≫ (constSh Λ X M).obj.map f.op) ≫
          α.app (op ((Over.map f).obj (Over.mk (𝟙 V')))) := (Category.assoc _ _ _).symm
    _ = (𝟙 M ≫ constUnit M V') ≫ α.app (op ((Over.map f).obj (Over.mk (𝟙 V')))) :=
          congrArg (· ≫ α.app (op ((Over.map f).obj (Over.mk (𝟙 V'))))) h2.symm
    _ = constUnit M V' ≫ α.app (op ((Over.map f).obj (Over.mk (𝟙 V')))) :=
          congrArg (· ≫ α.app (op ((Over.map f).obj (Over.mk (𝟙 V'))))) (Category.id_comp _)

/-- **`Hom(M_X, G) ≅ Hom_Λ(M, G)`**: the internal Hom out of a constant sheaf is `G` followed by
`Hom_Λ(M, -)`. -/
def homConstIso : homSh (constSh Λ X M) G ≅ (sheafCompose X.smallEtaleTopology (ihom M)).obj G :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun V => ((Shrink.linearEquiv Λ _).trans (homConstEquiv M G V.unop)).toModuleIso) (by
      intro V V' f
      ext x
      change homConstEquiv M G V'.unop (Shrink.linearEquiv Λ _ (shrinkMap (homOverMap _ _ f.unop) x)) =
        homConstEquiv M G V.unop (Shrink.linearEquiv Λ _ x) ≫ G.obj.map f
      rw [shrinkMap_apply, LinearEquiv.apply_symm_apply, homConstEquiv_natural]
      rfl))

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Dual =====
section

/-!
# S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value

For a finite projective `Λ`-module `M`, `Hom_Λ(M, -) ≅ M^∨ ⊗ -` (`dualTensorHomEquiv`), so
`Hom_Λ(M, -)` is a left adjoint and commutes with sheafification. Hence
`Hom(M_X, N_X) ≅ Hom_Λ(M, N)_X` (`homConstConstIso`) and `(M_X)^∨ ≅ (M^∨)_X` (`dualConstIso`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] (M : ModuleCat.{u} Λ)

/-- `M^∨ ⊗ - ≅ Hom_Λ(M, -)` for `M` finite projective. -/
def dualTensorIhomIso [Module.Finite Λ M] [Module.Projective Λ M] :
    tensorLeft (ModuleCat.of Λ (Module.Dual Λ M)) ≅ ihom M :=
  NatIso.ofComponents (fun N => ((dualTensorHomEquiv Λ M N).trans
      (ModuleCat.homLinearEquiv (S := Λ)).symm).toModuleIso) (by
    intro N N' f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change φ m • f n = f (φ m • n)
    exact (map_smul f.hom (φ m) n).symm)

/-- `Hom_Λ(M, -)` is a left adjoint for `M` finite projective. -/
theorem ihom_isLeftAdjoint [Module.Finite Λ M] [Module.Projective Λ M] : (ihom M).IsLeftAdjoint := by
  have : (tensorLeft (ModuleCat.of Λ (Module.Dual Λ M))).IsLeftAdjoint :=
    (ihom.adjunction (ModuleCat.of Λ (Module.Dual Λ M))).isLeftAdjoint
  exact Functor.isLeftAdjoint_of_iso (dualTensorIhomIso M)

variable {X : Scheme.{u}}

/-- `Hom_Λ(M, -)` applied to a constant sheaf is constant (`M` finite projective). -/
def ihomConstIso [Module.Finite Λ M] [Module.Projective Λ M] (N : ModuleCat.{u} Λ) :
    (sheafCompose X.smallEtaleTopology (ihom M)).obj (constSh Λ X N) ≅
      constSh Λ X ((ihom M).obj N) :=
  have := ihom_isLeftAdjoint M
  (constantCommuteCompose X.smallEtaleTopology (ihom M)).app N

/-- **`Hom(M_X, N_X) ≅ Hom_Λ(M, N)_X`** for `M` finite projective. -/
def homConstConstIso [Module.Finite Λ M] [Module.Projective Λ M] (N : ModuleCat.{u} Λ) :
    homSh (constSh Λ X M) (constSh Λ X N) ≅ constSh Λ X ((ihom M).obj N) :=
  homConstIso M (constSh Λ X N) ≪≫ ihomConstIso M N

/-- **The dual of a constant sheaf**: `(M_X)^∨ ≅ (M^∨)_X` for `M` finite projective. -/
def dualConstIso [Module.Finite Λ M] [Module.Projective Λ M] :
    dualSh (constSh Λ X M) ≅ constSh Λ X (ModuleCat.of Λ (Module.Dual Λ M)) :=
  homConstConstIso M (ModuleCat.of Λ Λ) ≪≫
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso
      (ModuleCat.homLinearEquiv (S := Λ)).toModuleIso

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtLpsi_Curry =====
section

/-!
# S4-EtLpsi, part 9: currying a pairing into the internal Hom

For etale sheaves `P`, `F`, `G` and a pairing of presheaves `m : P ⊗ F ⟶ G`, **`curryPre m : P ⟶ Hom(F, G)`**
sends `p ∈ P(V)` to the morphism `z ↦ m(p|_W ⊗ z)` of the restrictions to `V`; **`evPre : Hom(F, G) ⊗ F ⟶ G`**
evaluates at `𝟙 V`, and **`curryPre_ev : (curryPre m ▷ F) ≫ evPre = m`**. For a morphism of sheaves
`μ : P ⊗ F ⟶ G`, **`curry μ : P ⟶ homSh F G`** is `curryPre (tensPre ≫ μ)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Pre

variable (P F G : EtSh Λ X) (m : P.obj ⊗ F.obj ⟶ G.obj)

/-- `m` as a bilinear map on sections over `U`. -/
def pairAt (U : X.Etaleᵒᵖ) : P.obj.obj U →ₗ[Λ] F.obj.obj U →ₗ[Λ] G.obj.obj U :=
  (TensorProduct.mk Λ (P.obj.obj U) (F.obj.obj U)).compr₂ (m.app U).hom

theorem pairAt_apply (U : X.Etaleᵒᵖ) (p : P.obj.obj U) (z : F.obj.obj U) :
    pairAt P F G m U p z = (m.app U).hom (p ⊗ₜ z) := rfl

theorem pairAt_natural {U U' : X.Etaleᵒᵖ} (k : U ⟶ U') (p : P.obj.obj U) (z : F.obj.obj U) :
    pairAt P F G m U' ((P.obj.map k).hom p) ((F.obj.map k).hom z) =
      (G.obj.map k).hom (pairAt P F G m U p z) :=
  ConcreteCategory.congr_hom (m.naturality k) (p ⊗ₜ z)

omit [CommRing Λ] in
theorem map_map_apply {Λ : Type u} [CommRing Λ] (Q : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) {U U' U'' : X.Etaleᵒᵖ}
    (a : U ⟶ U') (b : U' ⟶ U'') (x : Q.obj U) :
    (Q.map b).hom ((Q.map a).hom x) = (Q.map (a ≫ b)).hom x := by
  rw [Functor.map_comp]; rfl

/-- The section of `Hom(F, G)` over `V` attached to `p ∈ P(V)`: on `W → V` it is `z ↦ m(p|_W ⊗ z)`. -/
def curryOver (V : X.Etale) (p : P.obj.obj (op V)) : HomOver F G V where
  app W := ModuleCat.ofHom (pairAt P F G m (op W.unop.left) ((P.obj.map W.unop.hom.op).hom p))
  naturality W W' k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (z : F.obj.obj (op W.unop.left)) => ?_)
    change pairAt P F G m (op W'.unop.left) ((P.obj.map W'.unop.hom.op).hom p) ((F.obj.map k.unop.left.op).hom z) =
      (G.obj.map k.unop.left.op).hom (pairAt P F G m (op W.unop.left) ((P.obj.map W.unop.hom.op).hom p) z)
    rw [← pairAt_natural, map_map_apply, ← op_comp, Over.w k.unop]

/-- `curryOver` is linear in `p`. -/
def curryLin (V : X.Etale) : P.obj.obj (op V) →ₗ[Λ] HomOver F G V where
  toFun := curryOver P F G m V
  map_add' p p' := NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun (z : F.obj.obj (op W.unop.left)) => by
    change pairAt P F G m _ ((P.obj.map W.unop.hom.op).hom (p + p')) z =
      pairAt P F G m _ ((P.obj.map W.unop.hom.op).hom p) z + pairAt P F G m _ ((P.obj.map W.unop.hom.op).hom p') z
    rw [map_add, LinearMap.map_add₂]))
  map_smul' r p := NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun (z : F.obj.obj (op W.unop.left)) => by
    change pairAt P F G m _ ((P.obj.map W.unop.hom.op).hom (r • p)) z =
      r • pairAt P F G m _ ((P.obj.map W.unop.hom.op).hom p) z
    rw [map_smul, LinearMap.map_smul₂]))

theorem curryLin_map {V V' : X.Etale} (f : V' ⟶ V) (p : P.obj.obj (op V)) :
    curryLin P F G m V' ((P.obj.map f.op).hom p) = homOverMap F G f (curryLin P F G m V p) :=
  NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun (z : F.obj.obj (op W.unop.left)) => by
    change pairAt P F G m _ ((P.obj.map W.unop.hom.op).hom ((P.obj.map f.op).hom p)) z =
      pairAt P F G m _ ((P.obj.map (W.unop.hom ≫ f).op).hom p) z
    rw [map_map_apply, ← op_comp]))

/-- **Currying** `m : P ⊗ F ⟶ G` into `P ⟶ Hom(F, G)`. -/
def curryPre : P.obj ⟶ homPre F G where
  app V := ModuleCat.ofHom ((Shrink.linearEquiv Λ (HomOver F G V.unop)).symm.toLinearMap ∘ₗ
    curryLin P F G m V.unop)
  naturality V V' f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
    change (Shrink.linearEquiv Λ _).symm (curryLin P F G m V'.unop ((P.obj.map f.unop.op).hom p)) =
      shrinkMap (homOverMap F G f.unop) ((Shrink.linearEquiv Λ _).symm (curryLin P F G m V.unop p))
    rw [shrinkMap_apply, LinearEquiv.apply_symm_apply, curryLin_map]

/-- Evaluation at `𝟙 V`. -/
def evAt (V : X.Etale) : HomOver F G V →ₗ[Λ] F.obj.obj (op V) →ₗ[Λ] G.obj.obj (op V) where
  toFun α := (α.app (op (Over.mk (𝟙 V)))).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evAt_natural {V V' : X.Etale} (f : V' ⟶ V) (α : HomOver F G V) (z : F.obj.obj (op V)) :
    evAt F G V' (homOverMap F G f α) ((F.obj.map f.op).hom z) = (G.obj.map f.op).hom (evAt F G V α z) :=
  ConcreteCategory.congr_hom
    (α.naturality (Over.homMk (U := Over.mk (𝟙 V' ≫ f)) (V := Over.mk (𝟙 V)) f (by simp)).op) z

/-- **Evaluation** `Hom(F, G) ⊗ F ⟶ G`. -/
def evPre : homPre F G ⊗ F.obj ⟶ G.obj where
  app V := ModuleCat.ofHom (TensorProduct.lift
    (evAt F G V.unop ∘ₗ (Shrink.linearEquiv Λ (HomOver F G V.unop)).toLinearMap))
  naturality V V' f := by
    refine ModuleCat.MonoidalCategory.tensor_ext (M₁ := (homPre F G).obj V) (M₂ := F.obj.obj V)
      (fun (x : Shrink.{u} (HomOver F G V.unop)) (z : F.obj.obj V) => ?_)
    change evAt F G V'.unop (Shrink.linearEquiv Λ _ (shrinkMap (homOverMap F G f.unop) x))
        ((F.obj.map f.unop.op).hom z) =
      (G.obj.map f.unop.op).hom (evAt F G V.unop (Shrink.linearEquiv Λ _ x) z)
    rw [shrinkMap_apply, LinearEquiv.apply_symm_apply, evAt_natural]

/-- **`ev ∘ (curry m ⊗ 1) = m`.** -/
theorem curryPre_ev : curryPre P F G m ▷ F.obj ≫ evPre F G = m := by
  refine NatTrans.ext (funext fun V => ?_)
  refine ModuleCat.MonoidalCategory.tensor_ext (M₁ := P.obj.obj V) (M₂ := F.obj.obj V) (fun p z => ?_)
  change evAt F G V.unop (Shrink.linearEquiv Λ _ ((Shrink.linearEquiv Λ _).symm (curryLin P F G m V.unop p))) z =
    (m.app V).hom (p ⊗ₜ z)
  rw [LinearEquiv.apply_symm_apply]
  change pairAt P F G m _ ((P.obj.map (𝟙 V.unop).op).hom p) z = _
  rw [op_id, P.obj.map_id]
  rfl

end Pre

/-- **Currying a pairing of sheaves** `μ : P ⊗ F ⟶ G` into `P ⟶ Hom(F, G)`. -/
def curry {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) : P ⟶ homSh F G :=
  ObjectProperty.homMk (curryPre P F G (tensPre Λ P F ≫ μ.hom))

theorem curry_ev {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) :
    (curry μ).hom ▷ F.obj ≫ evPre F G = tensPre Λ P F ≫ μ.hom :=
  curryPre_ev P F G _

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtArith_B2T_DualG =====
section

/-!
# S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves

All statements are generic (over variables):

* **`evSh`**: the sheaf-level evaluation `Hom(F, G) ⊗ F ⟶ G` (sheafification lift of `evPre`), with
  **`curry_evSh`**: `curry μ ▷ F ≫ evSh = μ`;
* **`transW`**: the Weil structure transported along a sheaf iso `e : W.G ≅ G'`, and **`transWHom`**: `e` is a
  Weil map `W ⟶ transW W e`;
* **`evW`**: if `μ : P ⊗ F ⟶ G` is a Weil map and `e : P.G ≅ Hom(F.G, G.G)` is its curry, then on
  `transW P e` (a Weil structure on `Hom(F, G)`) the evaluation `evSh` is a Weil map `Hom(F, G) ⊗ F ⟶ G`.
  So `transW P e` is the dual (internal-hom) Weil structure: the one for which evaluation is Frobenius-equivariant.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **Evaluation** `Hom(F, G) ⊗ F ⟶ G` of sheaves. -/
def evSh (F G : EtSh Λ X) : homSh F G ⊗ F ⟶ G :=
  (tensIso Λ (homSh F G) F).hom ≫
    ObjectProperty.homMk (sheafifyLift X.smallEtaleTopology (evPre F G) G.property)

theorem tensPre_evSh (F G : EtSh Λ X) : tensPre Λ (homSh F G) F ≫ (evSh F G).hom = evPre F G := by
  have H1 : (tensIso Λ (homSh F G) F).inv.hom ≫ (tensIso Λ (homSh F G) F).hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom) (tensIso Λ (homSh F G) F).inv_hom_id
  change (toSheafify X.smallEtaleTopology ((homSh F G).obj ⊗ F.obj) ≫ (tensIso Λ (homSh F G) F).inv.hom) ≫
    ((tensIso Λ (homSh F G) F).hom.hom ≫ sheafifyLift X.smallEtaleTopology (evPre F G) G.property) = evPre F G
  rw [Category.assoc, ← Category.assoc (tensIso Λ (homSh F G) F).inv.hom, H1, Category.id_comp]
  exact toSheafify_sheafifyLift _ _ _

/-- **`ev ∘ (curry μ ⊗ 1) = μ`** for sheaves. -/
theorem curry_evSh {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) : curry μ ▷ F ≫ evSh F G = μ := by
  apply tens_hom_ext
  have e1 : (curry μ ▷ F ≫ evSh F G).hom = (curry μ ▷ F).hom ≫ (evSh F G).hom := rfl
  have hT := tensPre_natural Λ (curry μ) (𝟙 F)
  rw [tensorHom_id] at hT
  have e2 : (𝟙 F : F ⟶ F).hom = 𝟙 F.obj := rfl
  rw [e2, tensorHom_id] at hT
  rw [e1, ← Category.assoc, hT, Category.assoc, tensPre_evSh]
  exact curry_ev μ

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_P_H0Sq =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)

* germ formulas: `pullStalkIso_inv_germ`, `trPt` (the fibre element a stalk transport attaches) and `stalkTr_germ`,
  `stalkF_map_germ`, `germ_map`, `sqN_pbSec1` (`sqN` on a double pull-back section);
* fibre elements: `liftOf_fMI_hom_fst`, `liftOf_ptMor`, `liftOf_trPt`, `fib2_ext` (over a double pull-back an element
  is determined by its `W`-component), `sqA_left`, `fibL`, `fibR`;
* **`stalkTr_sqQ`** (A1): for a square `h' ≫ ιY = ιX ≫ h` and geometric points `t₂ ⟶ t₁` (`σ`, `wX`), the stalk
  transport along `ιY` followed by `pullStalkIso h'` and the stalk of `sqQ` equals `pullStalkIso h` followed by the
  stalk transport along `ιX`.
Rule used throughout: terms like `ptMor s (s₂.map e) m.σ _` are ill-typed at `instances` transparency (`(s.map e).Ω`
is `s.Ω` only after unfolding `GeomPt.map`), so `rw`/`simp`/`erw` fail or time out on such goals; the proofs are
term-mode chains of instantiated lemmas.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Sq

variable {Λ : Type u} [CommRing Λ]

/-- The stalk map of a sheaf morphism on germs. -/
theorem stalkF_map_germ {S : Scheme.{u}} (s : GeomPt S) {F G : EtSh Λ S} (φ : F ⟶ G) (V : S.Etale)
    (b : s.point.fiber.obj V) (z : F.obj.obj (op V)) :
    ((s.stalkF Λ).map φ).hom ((s.point.toPresheafFiber V b F.obj).hom z) =
      (s.point.toPresheafFiber V b G.obj).hom ((φ.hom.app (op V)).hom z) := by
  have n := congrArg (fun k => k.hom z)
    (GrothendieckTopology.Point.toPresheafFiber_naturality (Φ := s.point) φ.hom V b)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n
  exact n

/-- Germs move along restrictions. -/
theorem germ_map {S : Scheme.{u}} (s : GeomPt S) (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) {V V' : S.Etale}
    (a : V ⟶ V') (b : s.point.fiber.obj V) (y : P.obj (op V')) :
    (s.point.toPresheafFiber V b P).hom ((P.map a.op).hom y) =
      (s.point.toPresheafFiber V' (s.point.fiber.map a b) P).hom y := by
  have n := congrArg (fun k => k.hom y) (GrothendieckTopology.Point.toPresheafFiber_w (Φ := s.point) a b P)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n
  exact n

theorem shc_apply {S : Scheme.{u}} {F G K : EtSh Λ S} (f : F ⟶ G) (g : G ⟶ K) (V : S.Etaleᵒᵖ)
    (y : F.obj.obj V) : ((f ≫ g).hom.app V).hom y = (g.hom.app V).hom ((f.hom.app V).hom y) :=
  rfl

theorem liftOf_ptMor {S : Scheme.{u}} (s t : GeomPt S) (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω))
    (hσ : σ ≫ s.pt = t.pt) (U : S.Etale) (a : s.point.fiber.obj U) :
    (t.liftOf ((ptMor s t σ hσ).hom.app U a)).left = σ ≫ (s.liftOf a).left :=
  rfl

end Sq

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B2T_Unit =====
section

/-!
# S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf

* `constUnit_res`: the constant sections `constUnit` restrict to constant sections;
* `pullConst_constUnit`: `pullConst g M` sends the pulled-back constant section `m` to the constant section `m`;
* **`pullConst_unit`**: `(pullConst g Λ).hom = (pullUnit g).inv` (so `pullUnit_comp_inv` gives its coherence);
* **`fixWUnit`**: `pullConst c Λ` is a Weil map `fixW c Λ_B ⟶ unitW`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

/-- Restriction of the constant sections. -/
theorem constUnit_res {X : Scheme.{u}} (M : ModuleCat.{u} Λ) {W W' : X.Etale} (g : W' ⟶ W) (n : M) :
    ((constSh Λ X M).obj.map g.op).hom ((constUnit M W).hom n) = (constUnit M W').hom n := by
  have hn := (toSheafify X.smallEtaleTopology (constPre M)).naturality g.op
  have hn' := congrArg (fun q => q.hom n) hn
  simp only [Functor.const_obj_map, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.id_apply] at hn'
  exact hn'.symm

/-- A sheaf map commutes with restriction (elementwise). -/
theorem sec_natural {X : Scheme.{u}} {F G : EtSh Λ X} (φ : F ⟶ G) {W Z : X.Etale} (b : Z ⟶ W)
    (y : F.obj.obj (op W)) :
    (φ.hom.app (op Z)).hom ((F.obj.map b.op).hom y) = (G.obj.map b.op).hom ((φ.hom.app (op W)).hom y) :=
  congrArg (fun q => q.hom y) (φ.hom.naturality b.op)

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtCupA_Pair =====
section

/-!
# S4-EtCup-A, part 3: the cup pairing of a tower compactification (EXT, PAIR, A4map), generic form

* `diagTens F G : Δ^*(pr1^*F ⊗ pr2^*G) ⟶ F ⊗ G` (`pullTensMap` and `Δ ≫ pr_i = 𝟙`);
* `evD F : F^∨ ⊗ F ⟶ Λ` (evaluation, sheafified `EtLpsi.evPre`), `evU F : F ⊗ F^∨ ⟶ Λ` (after the symmetry);
* for a tower compactification `c` of `f : X ⟶ S` (`hc : C2.IsTower K gS c.fbar`):
  `ext11 = (kunnethIso … 1 … 1).inv : R^1 f_! F ⊗ R^1 f_! G ⟶ R^2 (f ×_S f)_!(F ⊠ G)` (`isIso_ext11`);
* **`cupG … tr F … : R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ T`** `:= tr ∘ R^2 f_!(evU ∘ diagTens) ∘ diagRes ∘ ext11` for a
  trace `tr : R^2 f_! Λ ⟶ T`; **`a4G`** its adjoint `R^1 f_!(F^∨) ⟶ Hom(R^1 f_! F, T)` (`EtLpsi.curry`), `a4G_spec`.
Stated for a generic `c` (the kernel check of the `openCpt` instance directly took ~90 s; see part 4).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtLpsi

section Gen

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B}

/-- **Evaluation** `F^∨ ⊗ F ⟶ Λ` (the sheafification of `EtLpsi.evPre`). -/
def evD (F : EtSh Λ X) : dualSh F ⊗ F ⟶ unitSh Λ X :=
  (tensIso Λ (homSh F (unitSh Λ X)) F).hom ≫
    ObjectProperty.homMk (sheafifyLift X.smallEtaleTopology (evPre F (unitSh Λ X)) (unitSh Λ X).property)

/-- **The pairing** `F ⊗ F^∨ ⟶ Λ`. -/
def evU (F : EtSh Λ X) : F ⊗ dualSh F ⟶ unitSh Λ X :=
  (tensSwap F (dualSh F)).hom ≫ evD F

end Gen

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_PairPull =====
section

/-!
# S4-EtCup-A, STALK (P3): pulling the diagonal pairing back along a base change

For `gX : X' ⟶ X` over `gB : B' ⟶ B` (`hX : f' ≫ gB = gX ≫ f`), with `gXX : X' ×_{B'} X' ⟶ X ×_B X`:
* `pci'_congr_right` (`pci'_congr_left` and the `pullCongr_refl_*` lemmas are in `PairPullA`);
* `diagCoh`: the generic coherence for `Δ^* pr^*` (sections `d ≫ p = 𝟙`) under a base change square;
* `diagCoh'`: the same in the exact shape of the unfolded `fstCoh` goal (proofs implicit, plain objects);
* `pairPullGen`: generic P3 with all isos as variables (the instance abstracts `pullCompIso`/`pullCongr`);
* for any `γ` over `gX` (square proofs as arguments): `fstPull`, `sndPull`, `boxPull γ h1 h2 F G : γ^*(F ⊠ G) ⟶
  gX^*F ⊠ gX^*G`, `diagPull γ h E : gX^*Δ^*E ⟶ Δ'^*γ^*E` (plain components), `fstCoh`, `sndCoh`;
* **`pairPull`**: `gX^*(diagTens F G) ≫ pullTensMap = diagPull ≫ Δ'^*(boxPull) ≫ diagTens (gX^*F) (gX^*G)`;
* `pullPair e`: the pulled-back pairing `gX^*F ⊗ gX^*G ⟶ Λ`, and `pairPull_e` (the form STALK uses).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithB2T RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

section Coh

end Coh

section PairGen

variable (Λ : Type) [CommRing Λ]

/-- **Generic P3** (all isos are variables): the shape of the unfolded `pairPull` goal. -/
theorem pairPullGen {X' X P P' : Scheme.{0}} {a : X' ⟶ X} {d : X ⟶ P} {d' : X' ⟶ P'} {G : P' ⟶ P}
    {A1 A2 : EtSh Λ P} {F1 F2 : EtSh Λ X} {F1' F2' : EtSh Λ P'}
    (Pa : pull (a ≫ d) Λ ≅ pull d Λ ⋙ pull a Λ) (Pd : pull (d' ≫ G) Λ ≅ pull G Λ ⋙ pull d' Λ)
    (K : pull (a ≫ d) Λ ≅ pull (d' ≫ G) Λ)
    (δ1 : (pull d Λ).obj A1 ⟶ F1) (δ2 : (pull d Λ).obj A2 ⟶ F2)
    (φ1 : (pull G Λ).obj A1 ⟶ F1') (φ2 : (pull G Λ).obj A2 ⟶ F2')
    (δ1' : (pull d' Λ).obj F1' ⟶ (pull a Λ).obj F1) (δ2' : (pull d' Λ).obj F2' ⟶ (pull a Λ).obj F2)
    (hPa : Pa.hom.app (A1 ⊗ A2) ≫ (pull a Λ).map (pullTensMap Λ d A1 A2) ≫
        pullTensMap Λ a ((pull d Λ).obj A1) ((pull d Λ).obj A2) =
      pullTensMap Λ (a ≫ d) A1 A2 ≫ (Pa.hom.app A1 ⊗ₘ Pa.hom.app A2))
    (hPd : Pd.hom.app (A1 ⊗ A2) ≫ (pull d' Λ).map (pullTensMap Λ G A1 A2) ≫
        pullTensMap Λ d' ((pull G Λ).obj A1) ((pull G Λ).obj A2) =
      pullTensMap Λ (d' ≫ G) A1 A2 ≫ (Pd.hom.app A1 ⊗ₘ Pd.hom.app A2))
    (hK : K.hom.app (A1 ⊗ A2) ≫ pullTensMap Λ (d' ≫ G) A1 A2 =
      pullTensMap Λ (a ≫ d) A1 A2 ≫ (K.hom.app A1 ⊗ₘ K.hom.app A2))
    (c1 : Pa.hom.app A1 ≫ (pull a Λ).map δ1 = K.hom.app A1 ≫ Pd.hom.app A1 ≫ (pull d' Λ).map φ1 ≫ δ1')
    (c2 : Pa.hom.app A2 ≫ (pull a Λ).map δ2 = K.hom.app A2 ≫ Pd.hom.app A2 ≫ (pull d' Λ).map φ2 ≫ δ2') :
    (pull a Λ).map (pullTensMap Λ d A1 A2 ≫ (δ1 ⊗ₘ δ2)) ≫ pullTensMap Λ a F1 F2 =
      (Pa.inv.app (A1 ⊗ A2) ≫ K.hom.app (A1 ⊗ A2) ≫ Pd.hom.app (A1 ⊗ A2)) ≫
        (pull d' Λ).map (pullTensMap Λ G A1 A2 ≫ (φ1 ⊗ₘ φ2)) ≫
          (pullTensMap Λ d' F1' F2' ≫ (δ1' ⊗ₘ δ2')) := by
  rw [← cancel_epi (Pa.hom.app (A1 ⊗ A2))]
  have hL := pullTensMap_natural Λ a δ1 δ2
  have hR := pullTensMap_natural Λ d' φ1 φ2
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [hL, reassoc_of% hPa, reassoc_of% hR, reassoc_of% hPd, reassoc_of% hK]
  simp only [tensorHom_comp_tensorHom]
  rw [c1, c2]

end PairGen

section Gen

end Gen

section Par

/-! The pulled-back structure for any `γ : X' ×_{B'} X' ⟶ X ×_B X` over `gX` (e.g. `gXX` or `(q.prod q).gX`);
the square proofs are arguments, so that they stay syntactic (no abstracted nested proofs). -/

variable (Λ : Type) [CommRing Λ] {X B X' B' : Scheme.{0}} {f : X ⟶ B} {f' : X' ⟶ B'}
  (gX : X' ⟶ X) (γ : pullback f' f' ⟶ pullback f f)

/-- The pulled-back pairing `gX^*F ⊗ gX^*G ⟶ Λ`. -/
def pullPair {F G : EtSh Λ X} (e : F ⊗ G ⟶ unitSh Λ X) :
    (pull gX Λ).obj F ⊗ (pull gX Λ).obj G ⟶ unitSh Λ X' :=
  inv (pullTensMap Λ gX F G) ≫ (pull gX Λ).map e ≫ (pullUnit Λ gX).inv

end Par

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_KSw =====
section

/-!
# S4-EtCup-A, STALK (K4): the pullback comparison `pullTensMap` commutes with the symmetry

With Mathlib's braiding on etale sheaves (`Sheaf.braidedCategory`, the symmetry used by `C4.tensSwap`):
* `tensIso_braid`, `tensPre_braid`: `tensIso`/`tensPre` (presheaf tensor to sheaf tensor) intertwine the presheaf
  and the sheaf braidings;
* `tensUnit_braid`: `β ≫ tensUnit g B A = tensUnit g A B ≫ g_*(β)`;
* **`pullTensMap_braid`**: `g^*(β_{A,B}) ≫ pullTensMap g B A = pullTensMap g A B ≫ β_{g^*A, g^*B}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C4

universe u

variable (Λ : Type u) [CommRing Λ]

attribute [local instance] Sheaf.braidedCategory

theorem tensIso_braid {Z : Scheme.{u}} (F G : EtSh Λ Z) :
    (β_ F G).hom ≫ (tensIso Λ G F).hom =
      (tensIso Λ F G).hom ≫
        (presheafToSheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)).map (β_ F.obj G.obj).hom := by
  simp only [tensIso, Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom]
  rw [← BraidedCategory.braiding_naturality_assoc, Category.assoc, Functor.LaxBraided.braided]

theorem tensPre_braid {Z : Scheme.{u}} (F G : EtSh Λ Z) :
    tensPre Λ F G ≫ (β_ F G).hom.hom = (β_ F.obj G.obj).hom ≫ tensPre Λ G F := by
  have e : (tensIso Λ F G).inv ≫ (β_ F G).hom =
      (presheafToSheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)).map (β_ F.obj G.obj).hom ≫
        (tensIso Λ G F).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← tensIso_braid, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have e' := congrArg (fun a => a.hom) e
  rw [tensPre, Category.assoc]
  change CategoryTheory.toSheafify _ _ ≫ ((tensIso Λ F G).inv ≫ (β_ F G).hom).hom = _
  rw [e']
  change CategoryTheory.toSheafify _ _ ≫ sheafifyMap _ (β_ F.obj G.obj).hom ≫ (tensIso Λ G F).inv.hom = _
  rw [← Category.assoc, ← CategoryTheory.toSheafify_naturality, Category.assoc]
  rfl

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

theorem tensUnitPre_braid (A B : EtSh Λ Y) :
    (β_ A.obj B.obj).hom ≫ tensUnitPre Λ g B A =
      tensUnitPre Λ g A B ≫ ((push g Λ).map (β_ ((pull g Λ).obj A) ((pull g Λ).obj B)).hom).hom := by
  refine NatTrans.ext (funext fun V => ?_)
  obtain ⟨V⟩ := V
  have hT := congrArg (fun a => a.app (op ((etPull g).obj V)))
    (tensPre_braid Λ ((pull g Λ).obj A) ((pull g Λ).obj B))
  simp only [NatTrans.comp_app] at hT
  simp only [NatTrans.comp_app, tensUnitPre_app]
  have e2 : ((push g Λ).map (β_ ((pull g Λ).obj A) ((pull g Λ).obj B)).hom).hom.app (op V) =
      (β_ ((pull g Λ).obj A) ((pull g Λ).obj B)).hom.hom.app (op ((etPull g).obj V)) := rfl
  rw [e2, Category.assoc, hT]
  exact (BraidedCategory.braiding_naturality_assoc _ _ _).symm

theorem tensUnit_braid (A B : EtSh Λ Y) :
    (β_ A B).hom ≫ tensUnit Λ g B A =
      tensUnit Λ g A B ≫ (push g Λ).map (β_ ((pull g Λ).obj A) ((pull g Λ).obj B)).hom := by
  apply tens_hom_ext
  have e1 : ((β_ A B).hom ≫ tensUnit Λ g B A).hom = (β_ A B).hom.hom ≫ (tensUnit Λ g B A).hom := rfl
  have e2 : (tensUnit Λ g A B ≫ (push g Λ).map (β_ ((pull g Λ).obj A) ((pull g Λ).obj B)).hom).hom =
      (tensUnit Λ g A B).hom ≫
        ((push g Λ).map (β_ ((pull g Λ).obj A) ((pull g Λ).obj B)).hom).hom := rfl
  rw [e1, e2, ← Category.assoc, tensPre_braid, Category.assoc, tensPre_tensUnit,
    ← Category.assoc, tensPre_tensUnit]
  exact tensUnitPre_braid Λ g A B

/-- **`pullTensMap` commutes with the symmetry**. -/
theorem pullTensMap_braid (A B : EtSh Λ Y) :
    (pull g Λ).map (β_ A B).hom ≫ pullTensMap Λ g B A =
      pullTensMap Λ g A B ≫ (β_ ((pull g Λ).obj A) ((pull g Λ).obj B)).hom := by
  unfold pullTensMap
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm,
    tensUnit_braid]

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K5a =====
section

/-!
# S4-EtCup-A, STALK (K5): the Künneth row under base change, algebra and the relative term

* `kunIso_alg`, `kunRow_alg`: the two diagram chases;
* `tensSwap_pull`, `tensSwap_nat`: `tensSwap` under pullback and its naturality;
* `boxSq_congr`: `boxSq` does not depend on the spelling of the map of fibre products.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

/-- The chase for `kunIso = rl ≫ R(u) ≫ pI` under a functor `H` with a cell `bc`. -/
theorem kunIso_alg {C C' Y Y' : Type*} [Category C] [Category C'] [Category Y] [Category Y'] (H : C ⥤ C')
    (P : Y ⥤ Y') (R : Y ⥤ C) (R' : Y' ⥤ C') (bc : R ⋙ H ⟶ P ⋙ R') {X0 T : C} {W W1 : Y} (rl : X0 ⟶ R.obj W)
    (u : W ⟶ W1) (pI : R.obj W1 ⟶ T) {X0' T' : C'} {W' W1' : Y'} (rl' : X0' ⟶ R'.obj W') (u' : W' ⟶ W1')
    (pI' : R'.obj W1' ⟶ T') (sT : H.obj X0 ⟶ X0') (v : P.obj W ⟶ W') (w : P.obj W1 ⟶ W1') (z : H.obj T ⟶ T')
    (H1 : H.map rl ≫ bc.app W ≫ R'.map v = sT ≫ rl') (H2 : P.map u ≫ w = v ≫ u')
    (H3 : H.map pI ≫ z = bc.app W1 ≫ R'.map w ≫ pI') :
    H.map (rl ≫ R.map u ≫ pI) ≫ z = sT ≫ rl' ≫ R'.map u' ≫ pI' := by
  have hn : H.map (R.map u) ≫ bc.app W1 = bc.app W ≫ R'.map (P.map u) := bc.naturality u
  rw [H.map_comp, H.map_comp, Category.assoc, Category.assoc, H3, reassoc_of% hn, ← R'.map_comp_assoc, H2,
    R'.map_comp, Category.assoc, reassoc_of% H1]

/-- The chase for the relative term `k ≫ s` (`s` the symmetry). -/
theorem kunRow_alg {Y Y' : Type*} [Category Y] [Category Y'] (P : Y ⥤ Y') {B A A1 : Y} (k : B ⟶ A) (s : A ⟶ A1)
    {B1 B3 A' A1' D D1 : Y'} (b : P.obj B ⟶ B1) (ψ ψ0 : B1 ⟶ B3) (hc : ψ = ψ0)
    (k' : B3 ⟶ D) (t : P.obj A ⟶ A') (rw1 : A' ⟶ D) (hk : P.map k ≫ t ≫ rw1 = b ≫ ψ0 ≫ k') (t' : P.obj A1 ⟶ A1')
    (s1 : A' ⟶ A1') (hs : P.map s ≫ t' = t ≫ s1) (lw : A1' ⟶ D1) (s' : D ⟶ D1) (hn : s1 ≫ lw = rw1 ≫ s') :
    P.map (k ≫ s) ≫ t' ≫ lw = (b ≫ ψ) ≫ k' ≫ s' := by
  rw [hc, P.map_comp, Category.assoc, reassoc_of% hs, hn, reassoc_of% hk, Category.assoc]

section Swap

variable (Λ : Type) [CommRing Λ]

/-- **`tensSwap` under pullback.** -/
theorem tensSwap_pull {X Y : Scheme.{0}} (g : X ⟶ Y) (A B : EtSh Λ Y) :
    (pull g Λ).map (tensSwap A B).hom ≫ pullTensMap Λ g B A =
      pullTensMap Λ g A B ≫ (tensSwap ((pull g Λ).obj A) ((pull g Λ).obj B)).hom :=
  pullTensMap_braid Λ g A B

/-- **Naturality of `tensSwap`.** -/
theorem tensSwap_nat {Y : Scheme.{0}} {A A' B B' : EtSh Λ Y} (a : A ⟶ A') (b : B ⟶ B') :
    (tensSwap A B).hom ≫ (b ⊗ₘ a) = (a ⊗ₘ b) ≫ (tensSwap A' B').hom :=
  letI := Sheaf.braidedCategory Y.smallEtaleTopology (ModuleCat.{0} Λ)
  (BraidedCategory.braiding_naturality a b).symm

theorem tensSwap_nat_right {Y : Scheme.{0}} {A A' : EtSh Λ Y} (a : A ⟶ A') (B : EtSh Λ Y) :
    (tensSwap A B).hom ≫ (B ◁ a) = (a ▷ B) ≫ (tensSwap A' B).hom := by
  have h := tensSwap_nat Λ a (𝟙 B)
  rwa [id_tensorHom, tensorHom_id] at h

end Swap

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Nc =====
section

/-!
# S4-EtCup-A, STALK (N): **the Künneth isomorphism is natural in the second sheaf**

* `boxMapR φ : K1 ⊠ K2 ⟶ K1 ⊠ K2'`;
* `kunRelIso_natR`, `kunIso_natR`, **`kunnethIso_natR`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

theorem kunRelNat_alg {C : Type*} [Category C] [MonoidalCategory C] {B B' E M N N' : C} (P : M ⊗ N ≅ B)
    (P' : M ⊗ N' ≅ B') (φ : N ⟶ N') (z : B ⟶ B') (h : (M ◁ φ) ≫ P'.hom = P.hom ≫ z) (β : M ≅ E) :
    z ≫ (P'.symm ≪≫ whiskerRightIso β N').hom = (P.symm ≪≫ whiskerRightIso β N).hom ≫ (E ◁ φ) := by
  have h' : z ≫ P'.inv = P.inv ≫ (M ◁ φ) := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% h', whisker_exchange]

theorem kunNat_alg {X Y : Type*} [Category X] [Category Y] (G : X ⥤ Y) {A A' B B' : Y} {M M' L L' N N' : X}
    (a : A ⟶ A') (x : M ⟶ M') (y : L ⟶ L') (z : N ⟶ N') (b : B ⟶ B') (u : A ≅ G.obj M) (u' : A' ≅ G.obj M')
    (k : M ≅ L) (k' : M' ≅ L') (s : L ≅ N) (s' : L' ≅ N') (pI : B ≅ G.obj N) (pI' : B' ≅ G.obj N')
    (h1 : a ≫ u'.hom = u.hom ≫ G.map x) (h2 : x ≫ k'.hom = k.hom ≫ y) (h3 : y ≫ s'.hom = s.hom ≫ z)
    (h4 : b ≫ pI'.hom = pI.hom ≫ G.map z) :
    a ≫ (u' ≪≫ G.mapIso (k' ≪≫ s') ≪≫ pI'.symm).hom = (u ≪≫ G.mapIso (k ≪≫ s) ≪≫ pI.symm).hom ≫ b := by
  have h4' : G.map z ≫ pI'.inv = pI.inv ≫ b := by
    rw [Iso.comp_inv_eq, Category.assoc, h4, Iso.inv_hom_id_assoc]
  have e : x ≫ k'.hom ≫ s'.hom = k.hom ≫ s.hom ≫ z := by rw [reassoc_of% h2, h3]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h1, ← G.map_comp_assoc, e, G.map_comp, G.map_comp, Category.assoc, Category.assoc, h4',
    G.map_comp, Category.assoc]

variable (Λ : Type) [CommRing Λ]

section Box

variable {S X1 X2 : Scheme.{0}} {f1 : X1 ⟶ S} {f2 : X2 ⟶ S}

theorem swap_whisker {Y : Scheme.{0}} (A : EtSh Λ Y) {B B' : EtSh Λ Y} (b : B ⟶ B') :
    (A ◁ b) ≫ (tensSwap A B').hom = (tensSwap A B).hom ≫ (b ▷ A) := by
  have h := tensSwap_nat Λ (𝟙 A) b
  rw [id_tensorHom, tensorHom_id] at h
  exact h.symm

theorem swap_whiskerR {Y : Scheme.{0}} (A : EtSh Λ Y) {B B' : EtSh Λ Y} (b : B ⟶ B') :
    (b ▷ A) ≫ (tensSwap B' A).hom = (tensSwap B A).hom ≫ (A ◁ b) := by
  have h := tensSwap_nat Λ b (𝟙 A)
  rw [id_tensorHom, tensorHom_id] at h
  exact h.symm

end Box

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Fb =====
section

/-!
# S4-EtCup-A, STALK (F): the comparison `k^*(F^∨) ⟶ (k^*F)^∨`

* `tensSwap_symm`: the symmetry `tensSwap` is involutive;
* **`dualCmp k F : k^*(F^∨) ⟶ (k^*F)^∨`**, the adjoint of the pulled back evaluation;
* **`dualCmp_ev`**: `(k^*F ◁ dualCmp) ≫ ev = k^*(ev)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtArithB2T

theorem dualCmp_alg {C : Type*} [Category C] [MonoidalCategory C] {A B B' L : C} (d : B ⟶ B')
    (s' : A ⊗ B' ⟶ B' ⊗ A) (s : A ⊗ B ⟶ B ⊗ A) (t : B ⊗ A ⟶ A ⊗ B) (h1 : (A ◁ d) ≫ s' = s ≫ (d ▷ A))
    (h2 : s ≫ t = 𝟙 _) (e' : B' ⊗ A ⟶ L) (e : A ⊗ B ⟶ L) (h3 : (d ▷ A) ≫ e' = t ≫ e) :
    (A ◁ d) ≫ s' ≫ e' = e := by
  rw [reassoc_of% h1, h3, reassoc_of% h2]

variable {Λ : Type} [CommRing Λ]

theorem tensSwap_symm {Y : Scheme.{0}} (A B : EtSh Λ Y) : (tensSwap A B).hom ≫ (tensSwap B A).hom = 𝟙 (A ⊗ B) :=
  letI := Sheaf.symmetricCategory Y.smallEtaleTopology (ModuleCat.{0} Λ)
  SymmetricCategory.symmetry A B

variable (Λ) in
/-- **The comparison** `k^*(F^∨) ⟶ (k^*F)^∨`: the adjoint of `k^*(ev)`. -/
def dualCmp {X' X : Scheme.{0}} (k : X' ⟶ X) (F : EtSh Λ X) :
    (pull k Λ).obj (dualSh F) ⟶ dualSh ((pull k Λ).obj F) :=
  curry ((tensSwap _ _).hom ≫ pullPair Λ k (evU F))

/-- **`dualCmp` is characterised by the evaluations.** -/
theorem dualCmp_ev {X' X : Scheme.{0}} (k : X' ⟶ X) (F : EtSh Λ X) :
    ((pull k Λ).obj F ◁ dualCmp Λ k F) ≫ evU ((pull k Λ).obj F) = pullPair Λ k (evU F) :=
  dualCmp_alg (dualCmp Λ k F) _ _ _ (swap_whisker Λ _ _) (tensSwap_symm _ _) _ _ (curry_evSh _)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Ga =====
section

/-!
# S4-EtCup-A, STALK (G): a section of `Hom(F, G)` whose pairings with all germs vanish is zero near the point

* `const_hom_zero`: a morphism out of a constant sheaf which kills the constants over `T` is zero over `T`;
* `exists_kill`: finitely many sections with zero germs vanish on a common neighbourhood;
* **`homOver_nondeg`**: for `F` lisse and `x ∈ Hom(F, G)(W)` with `ev(x, c)_t = 0` for all sections `c` of `F` near `t`,
  `x` vanishes near `t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtArithB2T

variable {Λ : Type} [CommRing Λ]

theorem germ_map {X : Scheme.{0}} (t : GeomPt X) (P : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) {V V' : X.Etale} (f : V' ⟶ V)
    (a : t.point.fiber.obj V') (s : P.obj (op V)) :
    (t.point.toPresheafFiber V' a P).hom ((P.map f.op).hom s) =
      (t.point.toPresheafFiber V (t.point.fiber.map f a) P).hom s :=
  ConcreteCategory.congr_hom (t.point.toPresheafFiber_w f a P) s

theorem map_map_op {X : Scheme.{0}} (P : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) {V V' V'' : X.Etale} (f : V' ⟶ V) (g : V'' ⟶ V')
    (s : P.obj (op V)) : (P.map g.op).hom ((P.map f.op).hom s) = (P.map (g ≫ f).op).hom s :=
  (ConcreteCategory.congr_hom (P.map_comp f.op g.op) s).symm

section Const

variable {Y : Scheme.{0}} {M : ModuleCat.{0} Λ}

/-- **A morphism out of a constant sheaf which kills the constants over `T` is zero over every `T' ⟶ T`.** -/
theorem const_hom_zero {G : EtSh Λ Y} (β : constSh Λ Y M ⟶ G) {T : Y.Etale}
    (h : ∀ m : M, (β.hom.app (op T)).hom ((constUnit M T).hom m) = 0) {T' : Y.Etale} (g : T' ⟶ T)
    (z : (constSh Λ Y M).obj.obj (op T')) : (β.hom.app (op T')).hom z = 0 := by
  refine eq_of_germs G _ _ fun x a => ?_
  obtain ⟨m, V, f, v, hv, hz⟩ := exists_locRep z (fpt x a)
  obtain ⟨b, hb, -⟩ := exists_lift_fib f x a v hv
  rw [← hb, ← germ_map, ← germ_map, map_zero]
  refine congrArg (fun s => ((geomPtAt x).point.toPresheafFiber V b G.obj).hom s) ?_
  have n1 : (G.obj.map f.op).hom ((β.hom.app (op T')).hom z) =
      (β.hom.app (op V)).hom (((constSh Λ Y M).obj.map f.op).hom z) :=
    (ConcreteCategory.congr_hom (β.hom.naturality f.op) z).symm
  have n2 : (G.obj.map (f ≫ g).op).hom ((β.hom.app (op T)).hom ((constUnit M T).hom m)) =
      (β.hom.app (op V)).hom (((constSh Λ Y M).obj.map (f ≫ g).op).hom ((constUnit M T).hom m)) :=
    (ConcreteCategory.congr_hom (β.hom.naturality (f ≫ g).op) _).symm
  rw [n1, hz, ← constUnit_res M (f ≫ g) m, ← n2, h m, map_zero]

end Const

section Kill

variable {X : Scheme.{0}} (t : GeomPt X) {P : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ}

/-- **Finitely many sections with zero germs vanish on a common neighbourhood.** -/
theorem exists_kill {ι : Type*} [Finite ι] {V : X.Etale} (a : t.point.fiber.obj V) (y : ι → P.obj (op V))
    (h : ∀ i, (t.point.toPresheafFiber V a P).hom (y i) = 0) :
    ∃ (V' : X.Etale) (f : V' ⟶ V) (a' : t.point.fiber.obj V'), t.point.fiber.map f a' = a ∧
      ∀ i, (P.map f.op).hom (y i) = 0 := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ (V' : X.Etale) (f : V' ⟶ V) (a' : t.point.fiber.obj V'),
      t.point.fiber.map f a' = a ∧ ∀ i ∈ s, (P.map f.op).hom (y i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨V, 𝟙 V, a, ConcreteCategory.congr_hom (t.point.fiber.map_id V) a,
        fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert j s hj ih =>
      obtain ⟨V', f, a', ha, hs⟩ := ih
      have hg : (t.point.toPresheafFiber V' a' P).hom ((P.map f.op).hom (y j)) =
          (t.point.toPresheafFiber V' a' P).hom 0 := by
        rw [germ_map, ha, h j, map_zero]
      obtain ⟨V'', g, b, hb, hz⟩ := (t.point.toPresheafFiber_eq_iff' V' a' _ _).1 hg
      refine ⟨V'', g ≫ f, b, ?_, fun i hi => ?_⟩
      · rw [← ha, ← hb]
        exact ConcreteCategory.congr_hom (t.point.fiber.map_comp g f) b
      · rw [← map_map_op]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hz.trans (map_zero _)
        · rw [hs i hi, map_zero]
  obtain ⟨V', f, a', ha, hs⟩ := key Finset.univ
  exact ⟨V', f, a', ha, fun i => hs i (Finset.mem_univ i)⟩

end Kill

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Gb =====
section

/-!
# S4-EtCup-A, STALK (G): nondegeneracy of `Hom(F, G) ⊗ F ⟶ G` in the first variable for `F` lisse

* `homOver_zero`: a section of `Hom(F, G)` over `V` killing the generators of `F|_V ≅ M_V` over `T` is zero on `T`;
* **`homOver_nondeg`**: for `F` lisse and `x ∈ Hom(F, G)(W)` with `ev(x, c)_t = 0` for all sections `c` of `F` near `t`,
  `x` vanishes near `t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtArithB2T

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}} {F G : EtSh Λ X}

/-- A section of `Hom(F, G)` over `V` is natural on `Over V`. -/
theorem homOver_nat {V : X.Etale} (x : HomOver F G V) {S S' : Over V} (f : S' ⟶ S) (z : F.obj.obj (op S.left)) :
    (x.app (op S')).hom ((F.obj.map f.left.op).hom z) = (G.obj.map f.left.op).hom ((x.app (op S)).hom z) :=
  ConcreteCategory.congr_hom (x.naturality f.op) z

/-- A section of `Hom(F, G)` zero at `S'` is zero at every `S ≅ S'`. -/
theorem homOver_zero_iso {V : X.Etale} (x : HomOver F G V) {S S' : Over V} (u : S' ≅ S)
    (h : ∀ z : F.obj.obj (op S'.left), (x.app (op S')).hom z = 0) (z : F.obj.obj (op S.left)) :
    (x.app (op S)).hom z = 0 := by
  have h1 := h ((F.obj.map u.hom.left.op).hom z)
  rw [homOver_nat] at h1
  have h2 := congrArg (fun s => (G.obj.map u.inv.left.op).hom s) h1
  simp only [map_zero] at h2
  rw [map_map_op, ← Over.comp_left, u.inv_hom_id, Over.id_left, op_id, G.obj.map_id] at h2
  exact h2

theorem homOver_zero {V : X.Etale} {M : ModuleCat.{0} Λ} (x : HomOver F G V)
    (e : (res V.hom Λ).obj F ≅ constSh Λ V.left M) (T : V.left.Etale)
    (h : ∀ m : M, (x.app (op ((overOf V).obj T))).hom ((e.inv.hom.app (op T)).hom ((constUnit M T).hom m)) = 0) :
    homOverMap F G ((overOf V).obj T).hom x = 0 := by
  have hz : ∀ {T' : V.left.Etale} (_ : T' ⟶ T) (z : F.obj.obj (op ((overOf V).obj T').left)),
      (x.app (op ((overOf V).obj T'))).hom z = 0 := by
    intro T' g z
    have h1 := const_hom_zero (e.inv ≫ homOverEquiv F G V x) (T := T) h g ((e.hom.hom.app (op T')).hom z)
    have h2 : (e.inv.hom.app (op T')).hom ((e.hom.hom.app (op T')).hom z) = z :=
      ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op T')) e.hom_inv_id) z
    have h3 : (x.app (op ((overOf V).obj T'))).hom
        ((e.inv.hom.app (op T')).hom ((e.hom.hom.app (op T')).hom z)) = 0 := h1
    rwa [h2] at h3
  refine NatTrans.ext (funext fun S => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  let S1 : Over V := (Over.map ((overOf V).obj T).hom).obj S.unop
  let q : S1 ⟶ (overOf V).obj T := Over.homMk S.unop.hom rfl
  let u : (overOf V).obj ((overOf V).objPreimage S1) ≅ S1 := (overOf V).objObjPreimageIso S1
  exact homOver_zero_iso x u (hz ((overOf V).preimage (u.hom ≫ q))) z

/-- Composition on fibres. -/
theorem fib_comp (t : GeomPt X) {V V' V'' : X.Etale} (f : V ⟶ V') (g : V' ⟶ V'') {a : t.point.fiber.obj V}
    {b : t.point.fiber.obj V'} {c : t.point.fiber.obj V''} (h1 : t.point.fiber.map f a = b)
    (h2 : t.point.fiber.map g b = c) : t.point.fiber.map (f ≫ g) a = c := by
  subst h1 h2
  exact ConcreteCategory.congr_hom (t.point.fiber.map_comp f g) a

theorem fib_over (t : GeomPt X) {V : X.Etale} {S S' : Over V} (u : S' ⟶ S) {a : t.point.fiber.obj S'.left}
    {c : t.point.fiber.obj V} (h : t.point.fiber.map S'.hom a = c) :
    t.point.fiber.map S.hom (t.point.fiber.map u.left a) = c := by
  have h1 := ConcreteCategory.congr_hom (t.point.fiber.map_comp u.left S.hom) a
  have h2 : t.point.fiber.map (u.left ≫ S.hom) a = t.point.fiber.map S'.hom a :=
    congrArg (fun r => t.point.fiber.map r a) (Over.w u)
  exact h1.symm.trans (h2.trans h)

/-- The terminal section: evaluation of `x|_{S}` at `S.left`. -/
theorem evAt_homOverMap {V : X.Etale} (x : HomOver F G V) (S : Over V) (z : F.obj.obj (op S.left)) :
    evAt F G S.left (homOverMap F G S.hom x) z = (x.app (op S)).hom z := by
  have h := homOver_nat x (S := S) (S' := Over.mk (𝟙 S.left ≫ S.hom)) (Over.homMk (𝟙 S.left) rfl) z
  have e1 : (F.obj.map (𝟙 S.left).op).hom z = z := by rw [op_id, F.obj.map_id]; rfl
  have e2 : (G.obj.map (𝟙 S.left).op).hom ((x.app (op S)).hom z) = (x.app (op S)).hom z := by
    rw [op_id, G.obj.map_id]; rfl
  exact (congrArg (fun s => (x.app (op (Over.mk (𝟙 S.left ≫ S.hom)))).hom s) e1.symm).trans (h.trans e2)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Gc =====
section

/-!
# S4-EtCup-A, STALK (G): the evaluation of `dualCmp` on pulled back sections

* `dualCmp_pair_sh`: `k^*(F^∨ ⊗ F) ⟶ k^*F^∨ ⊗ k^*F ⟶ Λ` is `k^*(ev)`;
* **`dualCmp_sec`**: `ev(dualCmp(k^*y), k^*c) = k^*(ev(y, c))` for sections `y` of `F^∨` and `c` of `F` over `V`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtArithB2T

theorem pairSh_alg {X Y : Type*} [Category X] [Category Y] (R : X ⥤ Y) {a b u : X} {a' b' u' : Y} (sw : a ⟶ b)
    (T1 : R.obj a ⟶ a') (T2 : R.obj b ⟶ b') [IsIso T2] (sw' : a' ⟶ b') (h : R.map sw ≫ T2 = T1 ≫ sw') (e : b ⟶ u)
    (d : a ⟶ u) (h2 : sw ≫ e = d) (w : R.obj u ⟶ u') : T1 ≫ sw' ≫ inv T2 ≫ R.map e ≫ w = R.map d ≫ w := by
  rw [← reassoc_of% h, IsIso.hom_inv_id_assoc, ← h2, R.map_comp, Category.assoc]

theorem unitPair_alg {X Y : Type*} [Category X] [Category Y] {L : X ⥤ Y} {R : Y ⥤ X} (adj : L ⊣ R) {a u : X} {a' u' : Y}
    (T : L.obj a ⟶ a') (γ : a ⟶ R.obj a') (hγ : adj.unit.app a ≫ R.map T = γ) (μ : a' ⟶ u') (d : a ⟶ u)
    (w : L.obj u ⟶ u') (h : T ≫ μ = L.map d ≫ w) : γ ≫ R.map μ = d ≫ adj.unit.app u ≫ R.map w := by
  rw [← hγ, Category.assoc, ← R.map_comp, h, R.map_comp]
  exact adj.unit_naturality_assoc d _

variable {Λ : Type} [CommRing Λ] {X' X : Scheme.{0}} (k : X' ⟶ X) (F : EtSh Λ X)

theorem dualCmp_pair_sh : pullTensMap Λ k (dualSh F) F ≫ (tensSwap _ _).hom ≫ pullPair Λ k (evU F) =
    (pull k Λ).map (evD F) ≫ (pullUnit Λ k).inv :=
  pairSh_alg (pull k Λ) (tensSwap (dualSh F) F).hom _ _ _ (tensSwap_pull Λ k (dualSh F) F) (evU F) (evD F)
    (by rw [evU, ← Category.assoc, tensSwap_symm, Category.id_comp]) _

theorem unitPair : tensUnit Λ k (dualSh F) F ≫ (push k Λ).map ((tensSwap _ _).hom ≫ pullPair Λ k (evU F)) =
    evD F ≫ (pullAdj k Λ).unit.app (unitSh Λ X) ≫ (push k Λ).map (pullUnit Λ k).inv :=
  unitPair_alg (pullAdj k Λ) _ _ (unit_pullTensMap Λ k (dualSh F) F) _ _ _ (dualCmp_pair_sh k F)

theorem secPair_alg {C : Type*} [Category C] {A B A' Q L L' : C} (η : A ⟶ B) (tP : B ⟶ Q) (tQ : A ⟶ A')
    (γ : A' ⟶ Q) (h1 : tQ ≫ γ = η ≫ tP) (μ : Q ⟶ L) (d : A' ⟶ L') (w : L' ⟶ L) (h2 : γ ≫ μ = d ≫ w) (ev : A ⟶ L')
    (h3 : tQ ≫ d = ev) (ev' : B ⟶ L) (h4 : ev' = tP ≫ μ) : η ≫ ev' = ev ≫ w := by
  rw [h4, ← reassoc_of% h1, h2, ← h3, Category.assoc]

/-- The section form of the evaluation of `dualCmp`, as an identity of linear maps. -/
theorem dualCmp_sec_hom (V : X.Etale) :
    (((pullAdj k Λ).unit.app (dualSh F)).hom.app (op V) ⊗ₘ ((pullAdj k Λ).unit.app F).hom.app (op V)) ≫
        ((dualCmp Λ k F).hom ▷ ((pull k Λ).obj F).obj ≫ evPre ((pull k Λ).obj F) (unitSh Λ X')).app
          (op ((etPull k).obj V)) =
      (evPre F (unitSh Λ X)).app (op V) ≫
        ((pullAdj k Λ).unit.app (unitSh Λ X) ≫ (push k Λ).map (pullUnit Λ k).inv).hom.app (op V) :=
  secPair_alg _ _ _ _ (tensPre_tensUnit_app Λ k (dualSh F) F V) _ _ _
    (congrArg (fun φ => φ.hom.app (op V)) (unitPair k F)) _
    (congrArg (fun φ => φ.app (op V)) (tensPre_evSh F (unitSh Λ X))) _
    (congrArg (fun φ => φ.app (op ((etPull k).obj V))) (curry_ev ((tensSwap _ _).hom ≫ pullPair Λ k (evU F))))

/-- **`ev(dualCmp(k^*y), k^*c) = k^*(ev(y, c))`** on sections. -/
theorem dualCmp_sec (V : X.Etale) (y : (dualSh F).obj.obj (op V)) (c : F.obj.obj (op V)) :
    ((evPre ((pull k Λ).obj F) (unitSh Λ X')).app (op ((etPull k).obj V))).hom
        (((dualCmp Λ k F).hom.app (op ((etPull k).obj V))).hom
          ((((pullAdj k Λ).unit.app (dualSh F)).hom.app (op V)).hom y) ⊗ₜ
          (((pullAdj k Λ).unit.app F).hom.app (op V)).hom c) =
      ((pullUnit Λ k).inv.hom.app (op ((etPull k).obj V))).hom
        ((((pullAdj k Λ).unit.app (unitSh Λ X)).hom.app (op V)).hom
          (((evPre F (unitSh Λ X)).app (op V)).hom (y ⊗ₜ c))) :=
  ConcreteCategory.congr_hom (dualCmp_sec_hom k F V) (y ⊗ₜ[Λ] c)

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Gd =====
section

/-!
# S4-EtCup-A, STALK (G): **`dualCmp : k^*(F^∨) ⟶ (k^*F)^∨` is an isomorphism for `F` lisse**

* `germ_ev_zero`: the evaluation of a section with zero germ has zero germ;
* `injective_dualCmp`: `dualCmp` is injective on stalks for `F` lisse (finite `Λ`);
* **`isIso_dualCmp`**: `dualCmp` is an isomorphism for `F` lisse with projective stalks (equal finite cardinalities).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtArithB2T RamanujanPetersson.EtArithP

variable {Λ : Type} [CommRing Λ]

/-- The evaluation of sections. -/
theorem evPre_tmul {X : Scheme.{0}} (F G : EtSh Λ X) (V : X.Etale) (y : (homSh F G).obj.obj (op V))
    (c : F.obj.obj (op V)) :
    ((evPre F G).app (op V)).hom (y ⊗ₜ c) = evAt F G V (homShSec F G V y) c := rfl

theorem homShSec_map {X : Scheme.{0}} (F G : EtSh Λ X) {V W : X.Etale} (f : V ⟶ W) (y : (homSh F G).obj.obj (op W)) :
    homShSec F G V (((homSh F G).obj.map f.op).hom y) = homOverMap F G f (homShSec F G W y) :=
  (Shrink.linearEquiv Λ (HomOver F G V)).apply_symm_apply _

/-- The evaluation at a section of `Hom(F, G)` with zero germ has zero germ. -/
theorem germ_ev_zero {X : Scheme.{0}} (F G : EtSh Λ X) (t : GeomPt X) {V : X.Etale} (b : t.point.fiber.obj V)
    (y : (homSh F G).obj.obj (op V)) (c : F.obj.obj (op V))
    (h : (t.point.toPresheafFiber V b (homSh F G).obj).hom y = 0) :
    (t.point.toPresheafFiber V b G.obj).hom (((evPre F G).app (op V)).hom (y ⊗ₜ c)) = 0 := by
  obtain ⟨V', f, b', hb, hz⟩ := exists_kill t b (fun _ : Unit => y) (fun _ => h)
  rw [← hb, ← germ_map]
  have e : (G.obj.map f.op).hom (((evPre F G).app (op V)).hom (y ⊗ₜ c)) = 0 := by
    rw [evPre_tmul, ← evAt_natural, ← homShSec_map, hz (), map_zero]
    rfl
  rw [e, map_zero]

variable {X' X : Scheme.{0}} (k : X' ⟶ X) {F : EtSh Λ X}

theorem finite_stalk [Finite Λ] (hF : IsLisse Λ F) (t : GeomPt X) : Finite ((t.stalkF Λ).obj F) := by
  obtain ⟨U, v, hv, M, hM, ⟨e⟩⟩ := hF t.center
  obtain ⟨i⟩ := nonempty_stalk_iso U v M e t hv
  have : Finite M := Module.finite_of_finite Λ
  exact Finite.of_equiv _ i.toLinearEquiv.symm.toEquiv

end RamanujanPetersson.EtCupA

end

end


