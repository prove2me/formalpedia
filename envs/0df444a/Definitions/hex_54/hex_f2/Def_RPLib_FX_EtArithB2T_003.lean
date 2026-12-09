-- Prove2me | Definitions.hex_54.hex_f2.Def_RPLib_FX_EtArithB2T_003
-- name    : RPLib_FX_EtArithB2T_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:39:34.030886+00:00
-- url     : https://prove2.me/theorems/54f2b245-b182-5401-a1c1-3c9a87ba5316
-- title:
--   Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 003
-- statement:
--   File 003 of the library for Weil structures and Frobenius traces of the Artin-Schreier sheaves L_psi(f): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
--   * `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
--   * `S4.Def_RP_EtSheaves_Dual`: S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value
--   * `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
--   * `S4.Def_RP_EtArith_A_BcW`: S4-EtArith-A, part (A2-FROB): the base change `bcMor` is a Weil map
--   * `S4.Def_RP_EtArith_B2T_Fix0`: S4-EtArith-B2T, part 1a (row A1T, T1 core): Weil sheaves pulled back along `σ`-fixed maps
--   * `S4.Def_RP_EtArith_B2T_Comp`: S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtLpsi_Curry`: S4-EtLpsi, part 9: currying a pairing into the internal Hom
--   * `S4.Def_RP_EtArith_B2T_DualG`: S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves
--   * `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
--   * `S4.Def_RP_EtArith_B2T_LuAut`: S4-EtArith-B2T, part 3a (row A1T, T3 core): the Galois action on a stalk of `L_ψ` over `A^1`
--   * `S4.Def_RP_EtArith_B2T_Orb`: S4-EtArith-B2T, part 2 (row A1T, T3 core): the Frobenius of `fixW` at a closed point
--   * `S4.Def_RP_EtArith_B2T_Tr`: S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces
--   * `S4.Def_RP_EtLpsi_AddU`: S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`
--   * `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtLpsi_DualBij`: S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism
--   * `S4.Def_RP_EtLpsi_Dual`: S4-EtLpsi, part 11: `L_ψ(-f) ≅ L_ψ(f)^∨`
--
--   **Formalization note.** One file of a library formalizing Weil structures on the Artin-Schreier sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): for a scheme $Y$ with an automorphism $\sigma$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y)$ and $f \in \Gamma(Y)$ fixed by $\sigma$, the Weil sheaf `LpsiW` ($\mathcal L_\psi(f) = \mathrm{cls}(f)^*\mathcal L_\psi$ with the Frobenius structure $\sigma^*\mathcal L_\psi(f) \cong \mathcal L_\psi(f)$ coming from $\mathrm{cls}(f) \circ \sigma = \mathrm{cls}(f)$, `fixW`), the Weil compatibility of the isomorphisms `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` (`pullLpsiIsoW`, `sumIsoW`, `zeroIsoW`, `dualLW_ev`), and the Frobenius at a point over $\mathbb F_{q^r}$, which acts on the stalk by $\psi(a)$ with $a = \sum_{i<r} \tau^i(f(s))$ (`frobPt_LpsiW`, `trace_frobPtL_LpsiW`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtLpsi_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f) and their Frobenius traces); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib
import Definitions.hex_e1.hex_0e.Def_RPLib_FX_EtArithB2T_001
import Definitions.hex_aa.hex_41.Def_RPLib_FX_EtArithB2T_002

/-!
# Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 003

Declarations of the formalization of the Weil (Frobenius) structure LpsiW on the Artin-Schreier sheaf
L_psi(f) = (cls f)^* L_psi of a function f fixed by an automorphism sigma (fixW: pull-back of a sheaf along
a sigma-invariant map), the Weil compatibility of its canonical isomorphisms (pull-back, L_psi(f + g) =
L_psi(f) (x) L_psi(g), L_psi(0) = Lambda, the duality L_psi(f)^v = L_psi(-f) with its evaluation map) and
the Frobenius action on its stalks at points over F_(q^r) (frobPt_LpsiW, trace_frobPtL_LpsiW: trace psi(a)
with a the trace of f(s)), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtLpsi_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
* `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
* `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
* `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
* `S4.Def_RP_EtSheaves_Dual`: S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value
* `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
* `S4.Def_RP_EtArith_A_BcW`: S4-EtArith-A, part (A2-FROB): the base change `bcMor` is a Weil map
* `S4.Def_RP_EtArith_B2T_Fix0`: S4-EtArith-B2T, part 1a (row A1T, T1 core): Weil sheaves pulled back along `σ`-fixed maps
* `S4.Def_RP_EtArith_B2T_Comp`: S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`
* `S4.Def_RP_EtLpsi_Curry`: S4-EtLpsi, part 9: currying a pairing into the internal Hom
* `S4.Def_RP_EtArith_B2T_DualG`: S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves
* `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
* `S4.Def_RP_EtArith_B2T_LuAut`: S4-EtArith-B2T, part 3a (row A1T, T3 core): the Galois action on a stalk of `L_ψ` over `A^1`
* `S4.Def_RP_EtArith_B2T_Orb`: S4-EtArith-B2T, part 2 (row A1T, T3 core): the Frobenius of `fixW` at a closed point
* `S4.Def_RP_EtArith_B2T_Tr`: S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces
* `S4.Def_RP_EtLpsi_AddU`: S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`
* `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
* `S4.Def_RP_EtLpsi_DualBij`: S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism
* `S4.Def_RP_EtLpsi_Dual`: S4-EtLpsi, part 11: `L_ψ(-f) ≅ L_ψ(f)^∨`
-/

set_option autoImplicit false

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

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

/-- **For etale `g`, `g^*` is restriction**: `g^* ∘ sheafify ≅ sheafify ∘ (· ∘ etComp g)`. -/
def sheafifyPullIso :
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙ pull g Λ ≅
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj (etComp g).op ⋙
        presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ) :=
  ((sheafificationAdjunction _ _).comp (pullAdj g Λ)).leftAdjointUniq
    (((presheafResAdj Λ g).comp (sheafificationAdjunction _ _)).ofNatIsoRight
      ((etPull g).sheafPushforwardContinuousCompSheafToPresheafIso (ModuleCat.{u} Λ)
        X.smallEtaleTopology U.smallEtaleTopology).symm)

/-- `g^* F ≅ sheafify (F ∘ etComp g)` for a sheaf `F`. -/
def pullResIso (F : EtSh Λ X) :
    (pull g Λ).obj F ≅
      (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ)).obj ((etComp g).op ⋙ F.obj) :=
  (pull g Λ).mapIso (sheafificationIso F) ≪≫ (sheafifyPullIso Λ g).app F.obj

/-- **`g^*` is monoidal for etale `g`**: `g^*(F ⊗ G) ≅ g^*F ⊗ g^*G`. -/
def pullTensIso (F G : EtSh Λ X) :
    (pull g Λ).obj (F ⊗ G) ≅ (pull g Λ).obj F ⊗ (pull g Λ).obj G :=
  (pull g Λ).mapIso (tensIso Λ F G) ≪≫ (sheafifyPullIso Λ g).app (F.obj ⊗ G.obj) ≪≫
    (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso
      (compTensIso Λ (etComp g).op F.obj G.obj) ≪≫
    (Functor.Monoidal.μIso (presheafToSheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) _ _).symm ≪≫
    tensorIso (pullResIso Λ g F).symm (pullResIso Λ g G).symm

end Etale

variable {X : Scheme.{u}} {Λ}

/-- **Lisse ⊗ lisse is lisse.** -/
theorem IsLisse.tens {F G : EtSh Λ X} (hF : IsLisse Λ F) (hG : IsLisse Λ G) :
    IsLisse Λ (F ⊗ G) := by
  intro x
  obtain ⟨U, u, hu, M, hM, ⟨e⟩⟩ := hF x
  obtain ⟨V, v, hv, N, hN, ⟨e'⟩⟩ := hG x
  obtain ⟨W, w, hw, a, b, ha, hb⟩ := exists_common_refinement U V u v (hv.trans hu.symm)
  have : Etale W.hom := W.prop
  refine ⟨W, w, hw.trans hu, M ⊗ N, ?_, ⟨pullTensIso Λ W.hom F G ≪≫ tensorIso
    ((pullCongr Λ ha).app F ≪≫ restrictLocalIso U M e a)
    ((pullCongr Λ hb).app G ≪≫ restrictLocalIso V N e' b) ≪≫ constTensIso Λ W.left M N⟩⟩
  change Module.Finite Λ (TensorProduct Λ M N)
  infer_instance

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

variable {X : Scheme.{u}}

variable {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

theorem homOverMap_id (V : X.Etale) (α : HomOver F G V) : homOverMap F G (𝟙 V) α = α :=
  ConcreteCategory.congr_hom ((presheafHom F.obj G.obj).map_id (op V)) α

theorem homOverMap_comp {V V' V'' : X.Etale} (f : V' ⟶ V) (g : V'' ⟶ V') (α : HomOver F G V) :
    homOverMap F G (g ≫ f) α = homOverMap F G g (homOverMap F G f α) :=
  ConcreteCategory.congr_hom ((presheafHom F.obj G.obj).map_comp f.op g.op) α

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

theorem resHomEquiv_natural {V V' : U.Etale} (f : V' ⟶ V) (α : HomOver F G ((etComp g).obj V)) :
    resHomEquiv g F G V' (homOverMap F G ((etComp g).map f) α) =
      homOverMap _ _ f (resHomEquiv g F G V α) :=
  NatTrans.ext (funext fun _ => rfl)

end Post

section Congr

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ] {F F' G G' : EtSh Λ X} (e : F ≅ F') (e' : G ≅ G')

theorem homOverCongr_natural {V V' : X.Etale} (f : V' ⟶ V) (α : HomOver F G V) :
    homOverCongr e e' V' (homOverMap F G f α) = homOverMap F' G' f (homOverCongr e e' V α) :=
  NatTrans.ext (funext fun _ => rfl)

end Congr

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

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtLpsi_Def =====
section

/-!
# S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)

The universal sheaf lives over `F_q`: `Lu = F_V` (S4-EtSheaves' FV construction) for the Artin-Schreier cover
`K0.asCover Fq` (`y ↦ y^q - y`, deck group `F_q` acting by translations) and the character `c ↦ ψ(-c)`
(**`asRep`**; the sign makes the generic monodromy equal to `ArtinSchreier.lpsi`). For a scheme `X`, a ring map
`ι : F_q → Γ(X)` and `f ∈ Γ(X)`, **`cls ι f : X ⟶ Spec(F_q[y]^{F_q})`** classifies `y^q - y ↦ f`, and
**`Lpsi X ι f := (cls ι f)^* Lu`** (so `f` may have coefficients in any `F_q`-algebra, e.g. `K` algebraically
closed). `isLisse_Lpsi`; **`pullLpsiIso`**: `φ^* L_ψ(f) ≅ L_ψ(f ∘ φ)`; **`stalkIso`**: every stalk is `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

theorem isLisse_Lpsi (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    IsLisse Λ (Lpsi Fq Λ ψ X ι f) :=
  (isLisse_Lu Fq Λ ψ).pull (cls Fq X ι f)

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtArith_A_BcW =====
section

/-!
# S4-EtArith-A, part (A2-FROB): the base change `bcMor` is a Weil map

For `d : CptIso c c` (the Frobenius of the compactification `c` of `f : X ⟶ B`), `g : B' ⟶ B` and
`σ_B' : B' ≅ B'` with `g ≫ σ_B = σ_B' ≫ g`, the base change `bcMor c g q G : g^* R^q f_! G ⟶ R^q f'_! gX^* G`
(S4-EtPBC-C1) commutes with the Frobenius structures of `pullW g (rshriekW d q W)` and of
`rshriekW d' q (pullW gX W)`, `d' = itCptIso d σ_B' hg`: **`bcMorW`**. The square is the core square
`coreSq` (with `c₂ = c₁ = c`), the naturality `bcMor_natural` in `φ`, and `pullSq = κ₁⁻¹ ≫ κ₂`
(`pullSq_hom_app_pci`); the chase is the pure-category lemma `bcW_chase`, applied after the big terms are
abstracted by `obtain ⟨T, hT⟩ : ∃ T, T = _` (kernel cheap).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

section Chase

end Chase

variable {Λ : Type u} [CommRing Λ]

section PullSq

variable {X Y : Scheme.{u}} {σX : X ≅ X} {σY : Y ≅ Y}

/-- `pullSq` at an object, as `κ₁⁻¹ ≫ κ₂`. -/
theorem pullSq_hom_app_pci (f : X ⟶ Y) (hf : f ≫ σY.hom = σX.hom ≫ f) (G : EtSh Λ Y) :
    (pullSq (Λ := Λ) f hf).hom.app G = (pullCompIso' Λ σX.hom f (f ≫ σY.hom) hf).inv.app G ≫
      (pullCompIso' Λ f σY.hom (f ≫ σY.hom) rfl).hom.app G := by
  rw [pullSq_eq_pci]
  rfl

end PullSq

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_B2T_Fix0 =====
section

/-!
# S4-EtArith-B2T, part 1a (row A1T, T1 core): Weil sheaves pulled back along `σ`-fixed maps

For a scheme `Y` with `σ : Y ≅ Y` and a map `c : Y ⟶ B` fixed by `σ` (`σ ≫ c = c`), **`fixW σ c hc Q`** is the Weil
sheaf `c^* Q` with `φ : σ^* c^* Q ≅ (σ ≫ c)^* Q = c^* Q` (`pullCompIso`, `pullCongr`). **`gT σ W t₁ t₂ σK w`** is the
Weil stalk transport `W_(t₁) ⟶ W_(t₂)` along a square `t₂ ≫ σ = σK ≫ t₁` of geometric points (`stalkTr`, then `φ`);
`EtArithP.stkT` is `gT` at `K`-points (**`stkT_eq_gT`**). **`gT_fixW`**: conjugated by `pullStalkIso c`, the transport
of `fixW` is the stalk map `stalkMor` of `Q` along `σK` between the image points (proved in part 1b; here the fibre
element `fixW_fib` of its germ chase).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ] {Y B : Scheme.{u}} (σ : Y ≅ Y)

theorem fixW_G (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q : EtSh Λ B) : (fixW σ c hc Q).G = (pull c Λ).obj Q := rfl

theorem fixW_φ_hom (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q : EtSh Λ B) :
    (fixW σ c hc Q).φ.hom = (pullCompIso Λ σ.hom c).inv.app Q ≫ (pullCongr Λ hc).hom.app Q := rfl

/-- `EtArithP.stkT` is `gT` at `K`-points. -/
theorem stkT_eq_gT {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) (W : WeilSh Λ σ)
    (s : Spec (CommRingCat.of K) ⟶ Y) :
    EtArithP.stkT τ σ W s =
      gT σ W (kPt s) (kPt (EtArithP.movePt (sigK τ) σ s)) (sigK τ).hom (EtArithP.movePt_sq _ σ s) := rfl

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_Comp =====
section

/-!
# S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`

* **`weilInv`**: a Weil map whose sheaf map has a two-sided inverse `b` gives the Weil map `b`;
* **`fixWComp`**: for `c = c' ≫ d`, `pullCompIso'` is a Weil map `fixW c Q ⟶ fixW c' (d^* Q)` (`fixWCompInv`: back);
* **`tensWMap`**: the tensor product of two Weil maps; `weilOfEq`: change the sheaf map to an equal one.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C4

universe u

variable {Λ : Type u} [CommRing Λ] {Y B : Scheme.{u}} (σ : Y ≅ Y)

theorem weilInv_a {W W' : WeilSh Λ σ} (a : WeilHom Λ W W') (b : W'.G ⟶ W.G) (hab : a.a ≫ b = 𝟙 _)
    (hba : b ≫ a.a = 𝟙 _) : (weilInv σ a b hab hba).a = b := rfl

theorem weilOfEq_a {W W' : WeilSh Λ σ} (w : WeilHom Λ W W') (m : W.G ⟶ W'.G) (h : w.a = m) :
    (weilOfEq σ w m h).a = m := rfl

theorem tensWMap_a {W₁ W₂ W₁' W₂' : WeilSh Λ σ} (a : WeilHom Λ W₁ W₁') (b : WeilHom Λ W₂ W₂') :
    (tensWMap σ a b).a = a.a ⊗ₘ b.a := rfl

/-- `pullCompIso'` along `pc = p ≫ c` through `pullCompIso` and `pullCongr`. -/
theorem pciInv {A A' C : Scheme.{u}} (p : A ⟶ A') (c : A' ⟶ C) (pc : A ⟶ C) (h : p ≫ c = pc) (Q : EtSh Λ C) :
    (pullCompIso' Λ p c pc h.symm).inv.app Q = (pullCompIso Λ p c).inv.app Q ≫ (pullCongr Λ h).hom.app Q := by
  rw [pullCompIso']
  exact pci_gl (pullCompIso Λ p c) (pullCongr Λ h) (pullCongr Λ h.symm) (pullCongr_symm_inv h) Q

end RamanujanPetersson.EtArithB2T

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

theorem pairAt_apply (U : X.Etaleᵒᵖ) (p : P.obj.obj U) (z : F.obj.obj U) :
    pairAt P F G m U p z = (m.app U).hom (p ⊗ₜ z) := rfl

theorem pairAt_natural {U U' : X.Etaleᵒᵖ} (k : U ⟶ U') (p : P.obj.obj U) (z : F.obj.obj U) :
    pairAt P F G m U' ((P.obj.map k).hom p) ((F.obj.map k).hom z) =
      (G.obj.map k).hom (pairAt P F G m U p z) :=
  ConcreteCategory.congr_hom (m.naturality k) (p ⊗ₜ z)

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

variable (σ : X ≅ X)

theorem transW_φ_hom (W : WeilSh Λ σ) {G' : EtSh Λ X} (e : W.G ≅ G') :
    (transW σ W e).φ.hom = (pull σ.hom Λ).map e.inv ≫ W.φ.hom ≫ e.hom := rfl

end RamanujanPetersson.EtArithB2T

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

/-- **`pullConst` on constant sections**: `pullConst g M` sends (a restriction of) the pullback of the
constant section `m` to the constant section `m`. -/
theorem pullConst_constUnit {X Y : Scheme.{u}} (g : X ⟶ Y) (M : ModuleCat.{u} Λ) {V : Y.Etale} {Z : X.Etale}
    (a : Z ⟶ (etPull g).obj V) (m : M) :
    ((pullConst Λ g M).hom.hom.app (op Z)).hom
      ((((pull g Λ).obj (constSh Λ Y M)).obj.map a.op).hom (pbSec g ((constUnit M V).hom m))) =
      (constUnit M Z).hom m := by
  rw [← constUnit_res M (terminal.from V) m, pbSec_restrict]
  have e : ∀ y, (((pull g Λ).obj (constSh Λ Y M)).obj.map a.op).hom
      ((((pull g Λ).obj (constSh Λ Y M)).obj.map ((etPull g).map (terminal.from V)).op).hom y) =
      (((pull g Λ).obj (constSh Λ Y M)).obj.map (a ≫ (etPull g).map (terminal.from V)).op).hom y := by
    intro y
    rw [op_comp, Functor.map_comp]
    rfl
  rw [e, sec_natural, pullConst_constUnit_top, constUnit_res]

/-- `pullUnit g` followed by `pullConst g Λ` is the identity. -/
theorem pullUnit_pullConst {X Y : Scheme.{u}} (g : X ⟶ Y) :
    (pullUnit Λ g).hom ≫ (pullConst Λ g (ModuleCat.of Λ Λ)).hom = 𝟙 _ := by
  apply unit_hom_ext
  show ((pullConst Λ g _).hom.hom.app (op (etId X))).hom
      (((pullUnit Λ g).hom.hom.app (op (etId X))).hom (oneSec Λ X)) = oneSec Λ X
  rw [pullUnit_one]
  unfold oneSec
  rw [pullConst_constUnit]

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_LuAut =====
section

/-!
# S4-EtArith-B2T, part 3a (row A1T, T3 core): the Galois action on a stalk of `L_ψ` over `A^1`

* **`stalkAut_FV_scalar`**: if `ρ` acts on `Λ` by the scalar `c` at the deck transformation `actOfL .. τ'`, then
  `τ'` acts on the stalk of `FV C ρ` by `c`.
* **`stalkAut_Lu_gen`**: at a geometric point `t` of `A^1_(F_q)`, an automorphism `τ'` of `Spec t.Ω` over `t` acts on
  the stalk of `L_ψ` by `ψ(-a)` when it moves a root `y` of `y^q - y = t` by the deck transformation `a`.

The passage from `FV (asCover Fq) Λ (asRep Fq Λ ψ)` to `Lu Fq Λ ψ` goes through a transport along the equation
`FV_eq_Lu` (one top-level unfolding of `Lu`): unifying `.app (FV ..)` with `.app (Lu ..)` inside the stalk terms
makes the elaborator unfold the stalk colimits instead (over 11 GB, s2 probes).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtLpsi

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **The action of `τ'` on `(L_ψ)_t` is `ψ(-a)`** when `τ'` moves the root `y` by `a`. -/
theorem stalkAut_Lu_gen (t : GeomPt (SX (asBase Fq))) {y : t.Ω}
    (hy : y ^ Fintype.card Fq - y = ptHom Fq t.pt (asPA Fq))
    (τ' : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω)) (hτ' : τ' ≫ t.pt = t.pt) (a : Fq)
    (hact : actOfL t (liftAt Fq t.pt y) (liftAt_pr Fq hy) τ' hτ' = Multiplicative.ofAdd a)
    (x : (t.stalkF Λ).obj (Lu Fq Λ ψ)) :
    ((t.stalkAut Λ τ' hτ').app (Lu Fq Λ ψ)).hom x = ψ (-a) • x := by
  have hc : ∀ v : Λ, asRep Fq Λ ψ (actOfL t (liftAt Fq t.pt y) (liftAt_pr Fq hy) τ' hτ') v = ψ (-a) * v :=
    fun v => by rw [hact, asRep_apply]; rfl
  have key : ∀ Q : EtSh Λ (SX (asBase Fq)), FV (asCover Fq) Λ (asRep Fq Λ ψ) = Q →
      ∀ x : (t.stalkF Λ).obj Q, ((t.stalkAut Λ τ' hτ').app Q).hom x = ψ (-a) • x := by
    rintro Q rfl x
    exact stalkAut_FV_scalar Λ (asRep Fq Λ ψ) t _ _ τ' hτ' (ψ (-a)) hc x
  exact key (Lu Fq Λ ψ) (FV_eq_Lu Fq Λ ψ) x

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_Orb =====
section

/-!
# S4-EtArith-B2T, part 2 (row A1T, T3 core): the Frobenius of `fixW` at a closed point

For `fixW σ c hc Q` (`σ ≫ c = c`) and a `K`-point `s`, conjugated by `pullStalkIso c`:
* **`orbT_fixW`**: the orbit transport `orbT i s` is `stalkMor` of `Q` along `σ_K^i` (`sigPow`);
* **`stkEq_fixW`**: the transport between equal points is `stalkMor` along `𝟙`;
* **`arithPt_fixW`**: for `s` over `F_(q^r)`, `arithPt r s` is the Galois action `stalkAut` of `σ_K^r` on the stalk of
  `Q` at `s ≫ c` (`σ_K^r` fixes `s ≫ c` because `σ` fixes `c`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K)
  {Y B : Scheme.{u}} (σ : Y ≅ Y) (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q : EtSh Λ B)

include hc in
theorem sigPow_fix (i : ℕ) : (sigPow σ i).hom ≫ c = c := by
  induction i with
  | zero => exact Category.id_comp c
  | succ i ih => rw [sigPow_succ_hom', Category.assoc, hc, ih]

include hc in
theorem orbit_w (i : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) :
    (sigPow (sigK τ) i).hom ≫ s ≫ c = orbitPt (sigK τ) σ s i ≫ c := by
  rw [← Category.assoc, ← movePt_iterate_sq (sigK τ) σ i s, Category.assoc, sigPow_fix σ c hc i]
  rfl

/-- **The transport between equal points is `stalkMor` along `𝟙`.** -/
theorem stkEq_fixW {t t' : Spec (CommRingCat.of K) ⟶ Y} (h : t = t') :
    (pullStalkIso c Λ (kPt t)).inv.app Q ≫ stkEq σ (fixW σ c hc Q) h ≫ (pullStalkIso c Λ (kPt t')).hom.app Q =
      (stalkMor ((kPt t).map c) ((kPt t').map c) (𝟙 _) (by subst h; exact Category.id_comp _) Λ).app Q := by
  subst h
  rw [stkEq_rfl]
  erw [Category.id_comp]
  refine (Iso.inv_hom_id_app (pullStalkIso c Λ (kPt t)) Q).trans ?_
  exact (congrArg (fun φ => φ.app Q) (stalkMor_id ((kPt t).map c) Λ)).symm

include hc in
theorem arith_w (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    (sigPow (sigK τ) r).hom ≫ ((kPt s).map c).pt = ((kPt s).map c).pt := by
  change (sigPow (sigK τ) r).hom ≫ s ≫ c = s ≫ c
  rw [orbit_w τ σ c hc r s]
  exact congrArg (· ≫ c) h

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_Tr =====
section

/-!
# S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces

For `Y` with `σ : Y ≅ Y` (covering `σ_K = Spec τ`), `ι : F_q → Γ(Y)` and `f ∈ Γ(Y)` fixed by `σ` (**`cls_fix`**),
**`LpsiW σ ι f hσ`** is `L_ψ(f) = (cls ι f)^* L_ψ` with the Frobenius structure of `fixW`. If `τ` is the `q`-power
map of `K` and `s` is a `K`-point over `F_(q^r)` (`IsPtOver r s`), then for every `a ∈ F_q` with
`a = Σ_(i<r) τ^i (f(s))` (the trace of `f(s)` from `F_(q^r)` to `F_q`):
* **`arithPt_LpsiW`**: the arithmetic Frobenius acts on `L_ψ(f)_s` by `ψ(-a)`;
* **`frobPt_LpsiW`**: the geometric Frobenius acts by `ψ(a)`;
* **`trace_frobPtL_LpsiW`**: `Tr(Frob_s | L_ψ(f)_s) = ψ(a)` (rank one free stalk).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtLpsi RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Pow

variable {K : Type} [Field K] (τ : K ≃+* K)

/-- `σ_K^r = Spec (τ^r)`. -/
theorem sigPow_sigK_hom (r : ℕ) :
    (sigPow (sigK τ) r).hom = Spec.map (CommRingCat.ofHom ((τ : K →+* K) ^ r)) := by
  induction r with
  | zero => rw [pow_zero]; exact (Spec.map_id _).symm
  | succ r ih =>
    rw [sigPow_succ_hom', ih, specAut_hom, ← Spec.map_comp, pow_succ]
    rfl

theorem autHom_sigPow (r : ℕ) : autHom ((sigPow (sigK τ) r).hom) = (τ : K →+* K) ^ r := by
  rw [autHom, sigPow_sigK_hom, Spec.preimage_map]
  rfl

end Pow

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {K : Type} [Field K] [IsSepClosed K] (τ : K ≃+* K) {Y : Scheme.{0}} (σ : Y ≅ Y)

/-- **`L_ψ(f)` as a Weil sheaf** on `(Y, σ)` for `f` fixed by `σ`. -/
def LpsiW (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤)) (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) : WeilSh Λ σ :=
  fixW σ (cls Fq Y ι f) hσ (Lu Fq Λ ψ)

/-- The action of `σ_K^r` on the stalk of `L_ψ` at `s ≫ cls` is `ψ(-a)`. -/
theorem stalkAut_Lu (hτq : ∀ x : K, τ x = x ^ Fintype.card Fq) (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤))
    (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y)
    (hr : (sigPow (sigK τ) r).hom ≫ ((kPt s).map (cls Fq Y ι f)).pt = ((kPt s).map (cls Fq Y ι f)).pt) (a : Fq)
    (ha : topHom s (ι a) = ∑ i ∈ Finset.range r, ((τ : K →+* K) ^ i) (topHom s f))
    (x : (((kPt s).map (cls Fq Y ι f)).stalkF Λ).obj (Lu Fq Λ ψ)) :
    ((((kPt s).map (cls Fq Y ι f)).stalkAut Λ (sigPow (sigK τ) r).hom hr).app (Lu Fq Λ ψ)).hom x =
      ψ (-a) • x := by
  obtain ⟨y, hy⟩ : ∃ y : K, y ^ Fintype.card Fq - y = ptHom Fq ((kPt s).map (cls Fq Y ι f)).pt (asPA Fq) :=
    ⟨yOf Fq (liftOf Fq ((kPt s).map (cls Fq Y ι f))), yOf_root Fq _ (liftOf_spec Fq _)⟩
  have hyf : y ^ Fintype.card Fq - y = topHom s f := hy.trans (ptHom_cls_asPA Fq s ι f)
  have hτy : (τ : K →+* K) y - y = topHom s f := (congrArg (· - y) (hτq y)).trans hyf
  have hact : actOfL ((kPt s).map (cls Fq Y ι f)) (liftAt Fq ((kPt s).map (cls Fq Y ι f)).pt y)
      (liftAt_pr Fq hy) (sigPow (sigK τ) r).hom hr = (show Multiplicative Fq from Multiplicative.ofAdd a) := by
    refine (actOfL_liftAt_iff Fq ((kPt s).map (cls Fq Y ι f)) hy _ hr _).2 ?_
    have e1 : ptι Fq ((kPt s).map (cls Fq Y ι f)).pt
        (deckVal Fq (show Multiplicative Fq from Multiplicative.ofAdd a)) = topHom s (ι a) := by
      rw [show ((kPt s).map (cls Fq Y ι f)).pt = s ≫ cls Fq Y ι f from rfl, ptι_cls]
      rfl
    rw [e1, ha, autHom_sigPow, pow_apply_telescope]
    exact congrArg (y + ·) (Finset.sum_congr rfl fun i _ => congrArg ((τ : K →+* K) ^ i) hτy)
  exact stalkAut_Lu_gen Fq Λ ψ ((kPt s).map (cls Fq Y ι f)) hy (sigPow (sigK τ) r).hom hr a hact x

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtLpsi_AddU =====
section

/-!
# S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`

On `A^2 = Spec F_q[T₀, T₁]` (**`X2`**, coordinates **`T2 i`**): **`addIsoU : L_ψ(T₀ + T₁) ≅ L_ψ(T₀) ⊗ L_ψ(T₁)`**,
i.e. `add^* L_ψ ≅ pr₁^* L_ψ ⊗ pr₂^* L_ψ`. It is `isoOfGen` of the generic stalk isomorphism **`addGen`**
`Λ ≅ Λ ⊗ Λ`, `a ↦ 1 ⊗ a`, read through the lifts at `y₀`, `y₁` and `y₀ + y₁` (`stalkL`, `tensStalk`); it is
equivariant because the deck transformations add (`actOfL_liftAt_add`) and `ψ` is a character.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

section Gen

end Gen

/-- `isoOfGen` with the equivariance stated through `stalkAut` (generic in `e`, so that the kernel never has to
unfold a concrete `e` when matching `genEquiv_of_stalkAut` against `isoOfGen`). -/
def isoOfGenAut (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (τ : Spec (CommRingCat.of (geomPtAt (genPt A)).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (genPt A)).Ω))
      (hτ : τ ≫ (geomPtAt (genPt A)).pt = (geomPtAt (genPt A)).pt),
      ((geomPtAt (genPt A)).stalkAut Λ τ hτ).app F ≫ e.hom = e.hom ≫ ((geomPtAt (genPt A)).stalkAut Λ τ hτ).app G) :
    F ≅ G :=
  isoOfGen A hF hG e (genEquiv_of_stalkAut A e he)

/-- **The universal sum isomorphism** `add^* L_ψ ≅ pr₁^* L_ψ ⊗ pr₂^* L_ψ` on `A^2_{F_q}`: `isoOfGen` of `addGen`
at the generic point. -/
def addIsoU :
    Lpsi Fq Λ ψ (X2 Fq) (ι2 Fq) (T2 Fq 0 + T2 Fq 1) ≅
      Lpsi Fq Λ ψ (X2 Fq) (ι2 Fq) (T2 Fq 0) ⊗ Lpsi Fq Λ ψ (X2 Fq) (ι2 Fq) (T2 Fq 1) :=
  isoOfGenAut Λ (R2 Fq) (F := (pull (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0 + T2 Fq 1)) Λ).obj (Lu Fq Λ ψ))
    (G := (pull (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0)) Λ).obj (Lu Fq Λ ψ) ⊗
      (pull (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 1)) Λ).obj (Lu Fq Λ ψ))
    (isLisse_Lpsi Fq Λ ψ _ _ _) ((isLisse_Lpsi Fq Λ ψ _ _ _).tens (isLisse_Lpsi Fq Λ ψ _ _ _))
    (addGen Fq Λ ψ (eta2 Fq) _ _ _ (y2_root Fq 0) (y2_root Fq 1) (y2_root_add Fq))
    (addGen_equiv Fq Λ ψ (eta2 Fq) _ _ _ (hι2 Fq 0) (hι2 Fq 1) (y2_root Fq 0) (y2_root Fq 1) (y2_root_add Fq))

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtArith_B2T_PullFix =====
section

/-!
# S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`

* **`pullFixW`**: for an equivariant `p : Y' ⟶ Y`, the inverse of `pullCompIso'` is a Weil map
  `p^* (fixW c Q) ⟶ fixW pc Q` (`pullW` of `EtArithA`), for `pc = p ≫ c`;
* **`pullFixWG`**: the same map written as the iso `((pullCompIso p c).app Q).symm ≪≫ (pullCongr h).app Q`
  (the shape of `pullLpsiIso`);
* **`fixWCongrI`**: `fixWCongr` with the sheaf map written as `((pullCongr h).app Q).hom` (the shape of `lpsiCongr`).

Kernel note: the Weil square is stated in the unfolded shape of the structure maps (`pullFixW_lit3`), so the
kernel never has to reduce `pullCongr` (an `eqToHom`) when it checks the structure field.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C4

universe u

variable {Λ : Type u} [CommRing Λ] {Y B : Scheme.{u}} (σ : Y ≅ Y) {Y' : Scheme.{u}} (σ' : Y' ≅ Y')

/-- The iso `((pullCompIso p c).app Q).symm ≪≫ (pullCongr h).app Q` in `pullCompIso'` form. -/
theorem pciIso_hom {A A' C : Scheme.{u}} (p : A ⟶ A') (c : A' ⟶ C) (pc : A ⟶ C) (h : p ≫ c = pc) (Q : EtSh Λ C) :
    (((pullCompIso Λ p c).app Q).symm ≪≫ (pullCongr Λ h).app Q).hom = (pullCompIso' Λ p c pc h.symm).inv.app Q := by
  rw [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom]
  exact (pciInv p c pc h Q).symm

/-- The `fixW` structure map in `pullCompIso'` form, stated on the unfolded iso. -/
theorem fixPhi_pci (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q : EtSh Λ B) :
    (((pullCompIso Λ σ.hom c).app Q).symm ≪≫ (pullCongr Λ hc).app Q).hom =
      (pullCompIso' Λ σ.hom c c hc.symm).inv.app Q :=
  pciIso_hom σ.hom c c hc Q

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtLpsi_DualBij =====
section

/-!
# S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism

**`bijective_of_pair`** (algebra): for `A ≅ C ≅ D ≅ Λ` (free of rank one), `c : A → C` and `ev : C ⊗ B → D`, if
`ev ∘ (c ⊗ 1)` is surjective then `c` is bijective. **`isIso_of_pair`** is its `ModuleCat` form, and
**`isIso_curry`**: for an isomorphism `μ : P ⊗ F ≅ G` of etale sheaves whose stalks `P_s`, `Hom(F, G)_s`, `G_s` are
free of rank one, `curry μ : P ⟶ Hom(F, G)` is an isomorphism (stalks: `ev_s ∘ (curry_s ⊗ 1)` is the stalk of
`tensPre ≫ μ`, read through `δ`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves

section Alg

end Alg

universe u

variable {Λ : Type u} [CommRing Λ]

/-- **`bijective_of_pair` in `ModuleCat`.** -/
theorem isIso_of_pair {A B C D : ModuleCat.{u} Λ} (eA : A ≅ ModuleCat.of Λ Λ) (eC : C ≅ ModuleCat.of Λ Λ)
    (eD : D ≅ ModuleCat.of Λ Λ) (c : A ⟶ C) (ev : C ⊗ B ⟶ D) [IsIso ((c ▷ B) ≫ ev)] : IsIso c := by
  have hb := (ConcreteCategory.bijective_of_isIso ((c ▷ B) ≫ ev)).2
  have hc := bijective_of_pair eA.toLinearEquiv eC.toLinearEquiv eD.toLinearEquiv c.hom ev.hom hb
  exact (ConcreteCategory.isIso_iff_bijective c).2 hc

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_Dual =====
section

/-!
# S4-EtLpsi, part 11: `L_ψ(-f) ≅ L_ψ(f)^∨`

`L_ψ` is lisse with projective stalks (**`isLisseProj_Lu`**, **`isLisseProj_Lpsi`**), so the stalks of
`L_ψ(f)^∨` are free of rank one (**`dual_stalk_rank1`**). The pairing **`dualPair : L_ψ(-f) ⊗ L_ψ(f) ⟶ Λ_X`**
(`sumIso`, `L_ψ(-f + f) = L_ψ(0)`, `zeroIso`) is an isomorphism, hence its curry is: **`dualIso : L_ψ(-f) ≅
L_ψ(f)^∨`** (`isIso_curry`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **`L_ψ` is lisse with projective stalks.** -/
theorem isLisseProj_Lu : IsLisseProj Λ (Lu Fq Λ ψ) := fun x => by
  obtain ⟨y, hy⟩ := pr_surjective (asCover Fq) x
  exact ⟨MorphismProperty.Over.mk ⊤ (pr (asCover Fq)) inferInstance, y, hy, ModuleCat.of Λ Λ,
    inferInstanceAs (Module.Finite Λ Λ), inferInstanceAs (Module.Projective Λ Λ), ⟨pullIso Λ (asRep Fq Λ ψ)⟩⟩

theorem isLisseProj_Lpsi (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    IsLisseProj Λ (Lpsi Fq Λ ψ X ι f) :=
  IsLisseProj.pull (cls Fq X ι f) (isLisseProj_Lu Fq Λ ψ)

end RamanujanPetersson.EtLpsi

end

end


