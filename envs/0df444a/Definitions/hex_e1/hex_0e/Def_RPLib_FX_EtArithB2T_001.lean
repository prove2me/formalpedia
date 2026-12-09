-- Prove2me | Definitions.hex_e1.hex_0e.Def_RPLib_FX_EtArithB2T_001
-- name    : RPLib_FX_EtArithB2T_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:35:40.575301+00:00
-- url     : https://prove2.me/theorems/e10ea56e-14dc-545d-a383-4d950b1d62fa
-- title:
--   Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 001
-- statement:
--   File 001 of the library for Weil structures and Frobenius traces of the Artin-Schreier sheaves L_psi(f): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
--   * `S4.Def_RP_EtSheaves_Hom`: S4-EtSheaves, part 7: the internal Hom of etale sheaves
--   * `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
--   * `S4.Def_RP_EtSheaves_Dual`: S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value
--   * `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
--   * `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
--   * `S4.Def_RP_EtArith_A_Weil`: S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`
--   * `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
--   * `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
--   * `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
--   * `S4.Def_RP_EtArith_A_BcW`: S4-EtArith-A, part (A2-FROB): the base change `bcMor` is a Weil map
--   * `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
--   * `S4.Def_RP_EtArith_B2T_Fix0`: S4-EtArith-B2T, part 1a (row A1T, T1 core): Weil sheaves pulled back along `σ`-fixed maps
--   * `S4.Def_RP_EtArith_B2T_Comp`: S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtLpsi_Curry`: S4-EtLpsi, part 9: currying a pairing into the internal Hom
--   * `S4.Def_RP_EtArith_B2T_DualG`: S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves
--   * `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
--
--   **Formalization note.** One file of a library formalizing Weil structures on the Artin-Schreier sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): for a scheme $Y$ with an automorphism $\sigma$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y)$ and $f \in \Gamma(Y)$ fixed by $\sigma$, the Weil sheaf `LpsiW` ($\mathcal L_\psi(f) = \mathrm{cls}(f)^*\mathcal L_\psi$ with the Frobenius structure $\sigma^*\mathcal L_\psi(f) \cong \mathcal L_\psi(f)$ coming from $\mathrm{cls}(f) \circ \sigma = \mathrm{cls}(f)$, `fixW`), the Weil compatibility of the isomorphisms `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` (`pullLpsiIsoW`, `sumIsoW`, `zeroIsoW`, `dualLW_ev`), and the Frobenius at a point over $\mathbb F_{q^r}$, which acts on the stalk by $\psi(a)$ with $a = \sum_{i<r} \tau^i(f(s))$ (`frobPt_LpsiW`, `trace_frobPtL_LpsiW`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtLpsi_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f) and their Frobenius traces); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib
import Definitions.hex_b5.hex_e5.Def_RPLib_FX_EtArithB1_005
import Definitions.hex_ff.hex_ab.Def_RPLib_FX_EtPBCC4_005

/-!
# Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 001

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
* `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
* `S4.Def_RP_EtSheaves_Dual`: S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value
* `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
* `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
* `S4.Def_RP_EtArith_A_Weil`: S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`
* `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
* `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
* `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
* `S4.Def_RP_EtArith_A_BcW`: S4-EtArith-A, part (A2-FROB): the base change `bcMor` is a Weil map
* `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
* `S4.Def_RP_EtArith_B2T_Fix0`: S4-EtArith-B2T, part 1a (row A1T, T1 core): Weil sheaves pulled back along `σ`-fixed maps
* `S4.Def_RP_EtArith_B2T_Comp`: S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`
* `S4.Def_RP_EtLpsi_Curry`: S4-EtLpsi, part 9: currying a pairing into the internal Hom
* `S4.Def_RP_EtArith_B2T_DualG`: S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves
* `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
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

/-- **Constant sheaves**: `M_X ⊗ N_X ≅ (M ⊗ N)_X`. -/
def constTensIso (X : Scheme.{u}) (M N : ModuleCat.{u} Λ) :
    constSh Λ X M ⊗ constSh Λ X N ≅ constSh Λ X (M ⊗ N) :=
  Functor.Monoidal.μIso (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) _ _ ≪≫
    (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso
      (NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro V W φ
        simp))

section Etale

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

/-- Restriction of presheaves along `etComp g` is left adjoint to restriction along `etPull g`. -/
def presheafResAdj :
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj (etComp g).op ⊣
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj (etPull g).op :=
  Adjunction.whiskerLeft (ModuleCat.{u} Λ) (Adjunction.op (etCompAdj g))

end Etale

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

/-- Restriction of `HomOver` along `f : V' ⟶ V` (the map of `presheafHom`), as a linear map. -/
def homOverMap {V V' : X.Etale} (f : V' ⟶ V) : HomOver F G V →ₗ[Λ] HomOver F G V' where
  toFun α := Functor.whiskerLeft (Over.map f).op α
  map_add' _ _ := NatTrans.ext (funext fun _ => rfl)
  map_smul' _ _ := NatTrans.ext (funext fun _ => rfl)

/-- A linear map transported to the `Shrink`s. -/
def shrinkMap {A B : Type*} [AddCommGroup A] [Module Λ A] [Small.{u} A] [AddCommGroup B]
    [Module Λ B] [Small.{u} B] (φ : A →ₗ[Λ] B) : Shrink.{u} A →ₗ[Λ] Shrink.{u} B :=
  (Shrink.linearEquiv Λ B).symm.toLinearMap ∘ₗ φ ∘ₗ (Shrink.linearEquiv Λ A).toLinearMap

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

end Post

section Congr

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ] {F F' G G' : EtSh Λ X} (e : F ≅ F') (e' : G ≅ G')

/-- Transport of sections of `Hom(F, G)` along isomorphisms `F ≅ F'`, `G ≅ G'`. -/
def homOverCongr (V : X.Etale) : HomOver F G V ≃ₗ[Λ] HomOver F' G' V :=
  Linear.homCongr Λ (Functor.isoWhiskerLeft (Over.forget V).op
    ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso e))
    (Functor.isoWhiskerLeft (Over.forget V).op
      ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso e'))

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

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LisseDual =====
section

/-!
# S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual

`IsLisseProj Λ F`: `F` is locally constant with finite projective values (over a local ring such as
`Λ = O/λ^n` these are the lisse sheaves with free values). The class is stable under `f^*`, `⊗`,
`Hom` and the dual (`IsLisseProj.pull/tens/hom/dual`), and the stalk of `F^∨` at every geometric
point is the dual of the stalk of `F` (`IsLisseProj.stalk_dual`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

variable (Λ) in
/-- `F` is lisse with finite projective local values. -/
def IsLisseProj (F : EtSh Λ X) : Prop :=
  ∀ x : X, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧
    ∃ M : ModuleCat.{u} Λ, Module.Finite Λ M ∧ Module.Projective Λ M ∧
      Nonempty ((pull U.hom Λ).obj F ≅ constSh Λ U.left M)

/-- **`f^*` preserves `IsLisseProj`.** -/
theorem IsLisseProj.pull {Y : Scheme.{u}} (f : X ⟶ Y) {F : EtSh Λ Y} (hF : IsLisseProj Λ F) :
    IsLisseProj Λ ((EtSheaves.pull f Λ).obj F) := by
  intro x
  obtain ⟨U, v, hv, M, hM, hP, ⟨e⟩⟩ := hF (f x)
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback v x hv
  exact ⟨(etPull f).obj U, z, hz, M, hM, hP, ⟨pullLocalIso f U M e⟩⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_PullTens =====
section

/-!
# S4-EtSheaves, part 27: pullback is monoidal along every morphism

For any `f : X ⟶ Y` and etale sheaves `F G` on `Y`: `f^*(F ⊗ G) ≅ f^*F ⊗ f^*G` (`pullTensIsoGen`),
and the `Core` form `IsEt.pullTensAny`.

Route: the comparison map `δ : f^*(F ⊗ G) ⟶ f^*F ⊗ f^*G` (`pullTensMap`) is the adjoint transpose of
`γ : F ⊗ G ⟶ f_*(f^*F ⊗ f^*G)` (`tensUnit`: sheafified `η_F ⊗ η_G`). It is an isomorphism on stalks:
the base-change map `ρ_A : (f_*A)_{s ≫ f} ⟶ A_s` (`pushFib`, on germs `A(V ×_Y X)` at `b`) satisfies
`β_F = ψ(η_F) ≫ ρ_{f^*F}` for Mathlib's stalk isomorphism `β = sheafFiberComapIso` (`comapIso_hom_app`),
and `ψ(γ) ≫ ρ` is computed on germs of `z₁ ⊗ z₂` (`fib_tensUnitPre`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Gen

variable (Λ : Type u) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X)

/-- **Pullback is monoidal** along every morphism: `f^*(F ⊗ G) ≅ f^*F ⊗ f^*G`. -/
def pullTensIsoGen (F G : EtSh Λ Y) :
    (pull f Λ).obj (F ⊗ G) ≅ (pull f Λ).obj F ⊗ (pull f Λ).obj G :=
  asIso (pullTensMap Λ f F G)

end Gen

namespace IsEt

end IsEt

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtArith_A_Weil =====
section

/-!
# S4-EtArith-A, part 4 (rows WEIL, FROB-HC): Weil sheaves and the geometric Frobenius on `H_c`

For a scheme `X` with an automorphism `σ : X ≅ X` (an `F_q`-structure: `σ` covers `Spec (Frob_K)`):
* **`WeilSh Λ σ`**: an étale sheaf `G` with `φ : σ^* G ≅ G`; `WeilHom` (maps commuting with `φ`);
* operations: `pullW f hf` (pullback along `f` with `f ≫ σ_Y = σ_X ≫ f`, twisting iso `pullSq f hf`),
  `constW M` / `unitW`
  (canonical `φ` on constant sheaves), `tensW` (`⊗`), `rshriekW d q` (`R^q f_!` along a
  `d : CptIso c c`, with `φ` from S4-EtPBC-C1's `cptTr`);
* **`arithHc d W n`**: `H^n_c(X, G) ≃+ H^n_c(X, G)` (C2 `hcTr d` then `hcIso c φ`) and the geometric Frobenius
  **`frobHc d W n := (arithHc d W n).symm`** (convention of Def_RP_Kummer_Frob / review R4: `F = φ⁻¹`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2

universe u

variable (Λ : Type u) [CommRing Λ]

/-- A map of Weil sheaves: a sheaf map commuting with the Frobenius structures. -/
structure WeilHom {X : Scheme.{u}} {σ : X ≅ X} (W W' : WeilSh Λ σ) where
  /-- the underlying sheaf map -/
  a : W.G ⟶ W'.G
  comm : (pull σ.hom Λ).map a ≫ W'.φ.hom = W.φ.hom ≫ a

variable {Λ}

/-- The identity Weil map. -/
def WeilHom.id {X : Scheme.{u}} {σ : X ≅ X} (W : WeilSh Λ σ) : WeilHom Λ W W where
  a := 𝟙 _
  comm := by simp

/-- Composition of Weil maps. -/
def WeilHom.comp {X : Scheme.{u}} {σ : X ≅ X} {W W' W'' : WeilSh Λ σ} (a : WeilHom Λ W W')
    (b : WeilHom Λ W' W'') : WeilHom Λ W W'' where
  a := a.a ≫ b.a
  comm := by simp only [Functor.map_comp, Category.assoc, b.comm, reassoc_of% a.comm]

section Pull

variable {X Y : Scheme.{u}} {σX : X ≅ X} {σY : Y ≅ Y}

/-- The twisting iso of an equivariant map `f` (`f ≫ σ_Y = σ_X ≫ f`):
`f^* ⋙ σ_X^* ≅ (σ_X ≫ f)^* = (f ≫ σ_Y)^* ≅ σ_Y^* ⋙ f^*`. -/
def pullSq (f : X ⟶ Y) (hf : f ≫ σY.hom = σX.hom ≫ f) :
    pull f Λ ⋙ pull σX.hom Λ ≅ pull σY.hom Λ ⋙ pull f Λ :=
  (pullCompIso Λ σX.hom f).symm ≪≫ pullCongr Λ hf.symm ≪≫ pullCompIso Λ f σY.hom

/-- The Frobenius structure on a pullback along an equivariant map `f`:
`σ_X^* f^* G ≅ f^* σ_Y^* G ≅ f^* G` (`pullSq`, then `f^* φ`). -/
def pullPhi (f : X ⟶ Y) (hf : f ≫ σY.hom = σX.hom ≫ f) (G : EtSh Λ Y)
    (φ : (pull σY.hom Λ).obj G ≅ G) : (pull σX.hom Λ).obj ((pull f Λ).obj G) ≅ (pull f Λ).obj G :=
  (pullSq (Λ := Λ) f hf).app G ≪≫ (pull f Λ).mapIso φ

/-- **Pullback of a Weil sheaf** along an equivariant map. -/
def pullW (f : X ⟶ Y) (hf : f ≫ σY.hom = σX.hom ≫ f) (W : WeilSh Λ σY) : WeilSh Λ σX where
  G := (pull f Λ).obj W.G
  φ := pullPhi f hf W.G W.φ

theorem pullW_G (f : X ⟶ Y) (hf : f ≫ σY.hom = σX.hom ≫ f) (W : WeilSh Λ σY) :
    (pullW f hf W).G = (pull f Λ).obj W.G := rfl

/-- `φ` of `pullW` at the level of isos (for propositional rewriting; avoids kernel unfolding of `.hom`). -/
theorem pullW_φ (f : X ⟶ Y) (hf : f ≫ σY.hom = σX.hom ≫ f) (W : WeilSh Λ σY) :
    (pullW f hf W).φ = (pullSq (Λ := Λ) f hf).app W.G ≪≫ (pull f Λ).mapIso W.φ := rfl

end Pull

section Const

variable {X : Scheme.{u}} (σ : X ≅ X)

variable (Λ) in
/-- **The constant Weil sheaf** `M_X` with its canonical `φ` (`σ^* M_X ≅ M_X`). -/
def constW (M : ModuleCat.{u} Λ) : WeilSh Λ σ where
  G := constSh Λ X M
  φ := pullConst Λ σ.hom M

variable (Λ) in
/-- The unit Weil sheaf `Λ_X`. -/
abbrev unitW : WeilSh Λ σ := constW Λ σ (ModuleCat.of Λ Λ)

/-- **Tensor product of Weil sheaves.** -/
def tensW (W W' : WeilSh Λ σ) : WeilSh Λ σ where
  G := W.G ⊗ W'.G
  φ := pullTensIsoGen Λ σ.hom W.G W'.G ≪≫ tensorIso W.φ W'.φ

theorem tensW_φ (W W' : WeilSh Λ σ) :
    (tensW σ W W').φ = pullTensIsoGen Λ σ.hom W.G W'.G ≪≫ tensorIso W.φ W'.φ := rfl

end Const

section Rshriek

end Rshriek

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_P_Pt =====
section

/-!
# S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`

For a scheme `Y` with an automorphism `σ : Y ≅ Y` covering an automorphism `e` of `Spec K` (in the application
`e = sigK τ`, `τ` the `q`-power Frobenius of `K`), a `K`-point `s : Spec K ⟶ Y` is moved to
`movePt e σ s := e.hom ≫ s ≫ σ.inv`, the unique `s'` with `s' ≫ σ.hom = e.hom ≫ s` (the relation of
`EtArithA.sigSqMor`). Then:

* `movePt` is a bijection (`movePtEquiv`) and preserves sections of a structure map `g` that `σ` covers;
* its iterates are the moved points for the powers: `(movePt e σ)^[r] = movePt (sigPow e r) (sigPow σ r)`;
* `IsPtOver e σ r s` (`s` is a point over `F_(q^r)`): `s` is fixed by the `r`-th iterate, i.e.
  `s ≫ (σ^r).hom = (e^r).hom ≫ s`;
* `ptDeg e σ s`: the minimal period, the degree of the closed point through `s`; a closed point of degree `d`
  is the orbit `orbitPt e σ s i` (`i < d`) of a point of minimal period `d`, with `d` distinct points, and `s`
  lies over `F_(q^r)` iff `ptDeg ∣ r`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithP

universe u

section Pow

variable {C : Type*} [Category C] {Y : C}

/-- **Powers of an automorphism**: `sigPow σ 0 = 𝟙`, `sigPow σ (r + 1) = σ ≪≫ sigPow σ r`. -/
def sigPow (σ : Y ≅ Y) : ℕ → (Y ≅ Y)
  | 0 => Iso.refl Y
  | r + 1 => σ ≪≫ sigPow σ r

theorem sigPow_zero (σ : Y ≅ Y) : sigPow σ 0 = Iso.refl Y := rfl

theorem sigPow_succ (σ : Y ≅ Y) (r : ℕ) : sigPow σ (r + 1) = σ ≪≫ sigPow σ r := rfl

theorem sigPow_succ_hom' (σ : Y ≅ Y) (r : ℕ) : (sigPow σ (r + 1)).hom = (sigPow σ r).hom ≫ σ.hom := by
  induction r with
  | zero => simp [sigPow]
  | succ r ih =>
    change σ.hom ≫ (sigPow σ (r + 1)).hom = (σ.hom ≫ (sigPow σ r).hom) ≫ σ.hom
    rw [ih, Category.assoc]

end Pow

variable {K : Type u} [Field K] {Y : Scheme.{u}}

section Move

variable (e : Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of K)) (σ : Y ≅ Y)

/-- **Iterates of the move** are the moves for the powers. -/
theorem movePt_iterate (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) :
    (movePt e σ)^[r] s = movePt (sigPow e r) (sigPow σ r) s := by
  induction r with
  | zero => simp [movePt, sigPow]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [movePt, sigPow_succ, Iso.trans_hom, Iso.trans_inv, Category.assoc]

theorem movePt_iterate_sq (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) :
    (movePt e σ)^[r] s ≫ (sigPow σ r).hom = (sigPow e r).hom ≫ s := by
  rw [movePt_iterate]
  exact movePt_sq _ _ s

end Move

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_StkFrob =====
section

/-!
# S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point

For a Weil sheaf `W = (G, φ : σ^* G ≅ G)` on `(Y, σ)` (`σ` covering `σ_K(τ)`) and a `K`-point `s`:

* `stalkTr_natural`: `SqMor.stalkTr` is natural in the sheaf;
* `mvSq τ σ s`: the morphism of `(𝟙_Y, ·)`-squares moving `s` to `movePt s` (`EtArithA.sigSqMor`);
* **`stkT W s : W_s ⟶ W_(movePt s)`**: stalk transport along `σ`, then `φ` (an isomorphism, natural in `W`);
* **`orbT W i s : W_s ⟶ W_(orbitPt s i)`**: the composite of the `stkT` along the orbit;
* **`arithPt W r s h : W_s ⟶ W_s`** for `s` over `F_(q^r)` (`h : IsPtOver r s`): the `r`-th iterate through
  `φ`, the arithmetic Frobenius of the closed point through `s` when `r = ptDeg s` (its inverse **`frobPt`** is the
  geometric one), with `Λ`-linear forms `arithPtL` / `frobPtL`;
* **`stkT_arithPt`**: moving `s` along the orbit conjugates `arithPt` (so its characteristic polynomial is that
  of the closed point, independent of the `K`-point chosen over it).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA

universe u

section Nat

end Nat

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K)
  {Y : Scheme.{u}} (σ : Y ≅ Y)

variable (W : WeilSh Λ σ)

/-- **The geometric Frobenius at a point over `F_(q^r)`** (inverse of `arithPt`). -/
def frobPt (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    ((kPt s).stalkF Λ).obj W.G ⟶ ((kPt s).stalkF Λ).obj W.G :=
  inv (arithPt τ σ W r s h)

theorem arithPt_frobPt (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    arithPt τ σ W r s h ≫ frobPt τ σ W r s h = 𝟙 _ := IsIso.hom_inv_id _

/-- **`Λ`-linear geometric Frobenius** at a point over `F_(q^r)`. -/
def frobPtL (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    ((kPt s).stalkF Λ).obj W.G ≃ₗ[Λ] ((kPt s).stalkF Λ).obj W.G :=
  (arithPtL τ σ W r s h).symm

end RamanujanPetersson.EtArithP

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

theorem isLisse_Lu : IsLisse Λ (Lu Fq Λ ψ) := isLisse_FV Λ (asRep Fq Λ ψ)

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

/-- `pullSq` is `κ₁⁻¹ ≪≫ κ₂` for the two `pullCompIso'` faces. -/
theorem pullSq_eq_pci (f : X ⟶ Y) (hf : f ≫ σY.hom = σX.hom ≫ f) :
    pullSq (Λ := Λ) f hf = (pullCompIso' Λ σX.hom f (f ≫ σY.hom) hf).symm ≪≫
      pullCompIso' Λ f σY.hom (f ≫ σY.hom) rfl := by
  have h : pullCongr Λ hf.symm = (pullCongr Λ hf).symm ≪≫
      pullCongr Λ (rfl : f ≫ σY.hom = f ≫ σY.hom) := by
    ext : 2
    simp [pullCongr]
  simp only [pullSq, pullCompIso', h, Iso.trans_symm, Iso.trans_assoc]

end PullSq

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_B2T_Assoc =====
section

/-!
# S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`

For `g : A ⟶ B`, `f : B ⟶ C`, `e : C ⟶ D` and flexible composites `gf`, `fe`, `gfe`:
* **`etPullCompHom'_assoc`**: the site identity (maps into the triple pullback `g⁻¹ f⁻¹ e⁻¹ V`);
* **`pullCompIso'_assoc`**: `gfe^* Q ⟶ g^* fe^* Q ⟶ g^* f^* e^* Q` equals `gfe^* Q ⟶ gf^* e^* Q ⟶ g^* f^* e^* Q`
  (germ chase on the sections `pbSec`, `pull_hom_ext`); **`pullCompIso'_assoc_inv`**: the same for the inverses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (e : C ⟶ D)
  (gf : A ⟶ C) (fe : B ⟶ D) (gfe : A ⟶ D) (h1 : gfe = g ≫ fe) (h2 : fe = f ≫ e) (h3 : gfe = gf ≫ e)
  (h4 : gf = g ≫ f)

/-- The site identity behind `pullCompIso'_assoc`. -/
theorem etPullCompHom'_assoc (V : D.Etale) :
    etPullCompHom' g fe gfe h1 V ≫ (etPull g).map (etPullCompHom' f e fe h2 V) =
      etPullCompHom' gf e gfe h3 V ≫ etPullCompHom' g f gf h4 ((etPull e).obj V) := by
  refine etPull3_hom_ext g f e ?_
  simp only [etLeft_comp, Category.assoc, EtPBC.etPull_map_left_fst_r, etPullCompHom'_fst_r,
    etPullCompHom'_fst]

/-- `pullCompIso` is `pullCompIso'` along the literal composite. -/
theorem pullCompIso_eq' {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    pullCompIso Λ a b = pullCompIso' Λ a b (a ≫ b) rfl := by
  ext Q
  simp [pullCompIso', pullCongr]

end RamanujanPetersson.EtArithB2T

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

/-- **The Weil sheaf `c^* Q`** for a map `c` fixed by `σ`: `φ : σ^* c^* Q ≅ (σ ≫ c)^* Q = c^* Q`. -/
def fixW (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q : EtSh Λ B) : WeilSh Λ σ where
  G := (pull c Λ).obj Q
  φ := ((pullCompIso Λ σ.hom c).app Q).symm ≪≫ (pullCongr Λ hc).app Q

/-- **The Weil stalk transport** along a square `t₂ ≫ σ = σK ≫ t₁` of geometric points: `stalkTr`, then `φ`. -/
def gT (W : WeilSh Λ σ) (t₁ t₂ : GeomPt Y) (σK : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω))
    (w : t₂.pt ≫ σ.hom = σK ≫ t₁.pt) : (t₁.stalkF Λ).obj W.G ⟶ (t₂.stalkF Λ).obj W.G :=
  (EtArithP.ptSq σ.hom t₁ t₂ σK w).stalkTr W.G ≫ (t₂.stalkF Λ).map W.φ.hom

theorem fixW_w {c : Y ⟶ B} (hc : σ.hom ≫ c = c) {t₁ t₂ : GeomPt Y}
    {σK : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)} (w : t₂.pt ≫ σ.hom = σK ≫ t₁.pt) :
    EtArithP.mapσ c c σK ≫ (t₁.map c).pt = (t₂.map c).pt := by
  change σK ≫ t₁.pt ≫ c = t₂.pt ≫ c
  rw [← Category.assoc, ← w, Category.assoc, hc]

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

/-- A Weil map with an inverse sheaf map gives the inverse Weil map. -/
def weilInv {W W' : WeilSh Λ σ} (a : WeilHom Λ W W') (b : W'.G ⟶ W.G) (hab : a.a ≫ b = 𝟙 _)
    (hba : b ≫ a.a = 𝟙 _) : WeilHom Λ W' W where
  a := b
  comm := by
    calc (pull σ.hom Λ).map b ≫ W.φ.hom = (pull σ.hom Λ).map b ≫ W.φ.hom ≫ a.a ≫ b := by
          rw [hab, Category.comp_id]
      _ = (pull σ.hom Λ).map b ≫ (pull σ.hom Λ).map a.a ≫ W'.φ.hom ≫ b := by
          rw [← reassoc_of% a.comm]
      _ = W'.φ.hom ≫ b := by
          rw [← Functor.map_comp_assoc, hba, CategoryTheory.Functor.map_id, Category.id_comp]

theorem weilComp_a {W W' W'' : WeilSh Λ σ} (a : WeilHom Λ W W') (b : WeilHom Λ W' W'') :
    (WeilHom.comp a b).a = a.a ≫ b.a := rfl

/-- Replace the sheaf map of a Weil map by an equal one. -/
def weilOfEq {W W' : WeilSh Λ σ} (w : WeilHom Λ W W') (m : W.G ⟶ W'.G) (h : w.a = m) : WeilHom Λ W W' where
  a := m
  comm := by rw [← h]; exact w.comm

/-- **The tensor product of two Weil maps.** -/
def tensWMap {W₁ W₂ W₁' W₂' : WeilSh Λ σ} (a : WeilHom Λ W₁ W₁') (b : WeilHom Λ W₂ W₂') :
    WeilHom Λ (tensW σ W₁ W₂) (tensW σ W₁' W₂') where
  a := a.a ⊗ₘ b.a
  comm := by
    rw [tensW_φ, tensW_φ, Iso.trans_hom, Iso.trans_hom, tensorIso_hom, tensorIso_hom,
      show (pullTensIsoGen Λ σ.hom W₁'.G W₂'.G).hom = pullTensMap Λ σ.hom W₁'.G W₂'.G from rfl,
      show (pullTensIsoGen Λ σ.hom W₁.G W₂.G).hom = pullTensMap Λ σ.hom W₁.G W₂.G from rfl,
      reassoc_of% (pullTensMap_natural Λ σ.hom a.a b.a), tensorHom_comp_tensorHom, a.comm, b.comm, Category.assoc]
    erw [tensorHom_comp_tensorHom]

theorem pullCongr_symm_inv {X Z : Scheme.{u}} {f f' : X ⟶ Z} (h : f = f') :
    (pullCongr Λ h.symm).inv = (pullCongr Λ h).hom := by
  subst h
  rfl

/-- Generic form of `pciInv` (over functor isos; kernel-cheap). -/
theorem pci_gl {D E : Type*} [Category D] [Category E] {F G H : D ⥤ E} (α : F ≅ G) (β : F ≅ H) (β' : H ≅ F)
    (hb : β'.inv = β.hom) (Q : D) : (β' ≪≫ α).inv.app Q = α.inv.app Q ≫ β.hom.app Q := by
  rw [Iso.trans_inv, NatTrans.comp_app, hb]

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

/-- `m` as a bilinear map on sections over `U`. -/
def pairAt (U : X.Etaleᵒᵖ) : P.obj.obj U →ₗ[Λ] F.obj.obj U →ₗ[Λ] G.obj.obj U :=
  (TensorProduct.mk Λ (P.obj.obj U) (F.obj.obj U)).compr₂ (m.app U).hom

omit [CommRing Λ] in
theorem map_map_apply {Λ : Type u} [CommRing Λ] (Q : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) {U U' U'' : X.Etaleᵒᵖ}
    (a : U ⟶ U') (b : U' ⟶ U'') (x : Q.obj U) :
    (Q.map b).hom ((Q.map a).hom x) = (Q.map (a ≫ b)).hom x := by
  rw [Functor.map_comp]; rfl

/-- Evaluation at `𝟙 V`. -/
def evAt (V : X.Etale) : HomOver F G V →ₗ[Λ] F.obj.obj (op V) →ₗ[Λ] G.obj.obj (op V) where
  toFun α := (α.app (op (Over.mk (𝟙 V)))).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Pre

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

/-- **Transport of a Weil structure** along a sheaf iso `e : W.G ≅ G'`. -/
def transW (W : WeilSh Λ σ) {G' : EtSh Λ X} (e : W.G ≅ G') : WeilSh Λ σ where
  G := G'
  φ := (pull σ.hom Λ).mapIso e.symm ≪≫ W.φ ≪≫ e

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

/-- Restriction of the constant sections. -/
theorem constUnit_res {X : Scheme.{u}} (M : ModuleCat.{u} Λ) {W W' : X.Etale} (g : W' ⟶ W) (n : M) :
    ((constSh Λ X M).obj.map g.op).hom ((constUnit M W).hom n) = (constUnit M W').hom n := by
  have hn := (toSheafify X.smallEtaleTopology (constPre M)).naturality g.op
  have hn' := congrArg (fun q => q.hom n) hn
  simp only [Functor.const_obj_map, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.id_apply] at hn'
  exact hn'.symm

end RamanujanPetersson.EtArithB2T

end

end


