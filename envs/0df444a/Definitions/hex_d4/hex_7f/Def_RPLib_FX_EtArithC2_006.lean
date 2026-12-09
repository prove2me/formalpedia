-- Prove2me | Definitions.hex_d4.hex_7f.Def_RPLib_FX_EtArithC2_006
-- name    : RPLib_FX_EtArithC2_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:15:06.745979+00:00
-- url     : https://prove2.me/theorems/d47fab3d-4264-5a76-8776-a98bba387f01
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 006
-- statement:
--   File 006 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
--   * `S4.Def_RP_EtArith_B1_Sig`: S4-EtArith-B1 (7), PI1-SIGMA (i): `σ`-compatibility of `cmp` (generic, any `A'` in EtPi1Geo (1)'s scope)
--   * `S4.Def_RP_EtArith_B1_ExtG`: S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)
--   * `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
--   * `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
--   * `S4.Def_RP_Lefschetz_LBC1`: S4-Lefschetz, L7f1: the perfect complex under FREE base change `Λ → Λ'`
--   * `S4.Def_RP_Lefschetz_LBC2`: S4-Lefschetz, L7f2: Lefschetz numbers of the Frobenius under free base change
--   * `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_77.hex_03.Def_RPLib_FX_Lisse2D_054
import Definitions.hex_a7.hex_a5.Def_RPLib_FX_Lisse2D_063

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 006

Declarations of the formalization of the trace formula for a lisse Weil sheaf G of Λ-modules on
U = A^1 minus the zeros of a polynomial over the algebraic closure of a finite field, in fundamental-group
(cone complex) form: the sum over U(F_{q^m}) of the traces of Frobenius on the stalks of G equals the
alternating trace of Frobenius on the compactly supported cochain complex of the monodromy representation
(trace_formula_U), and of the Frobenius-equivariant identification of the stalk of j_* G at a puncture with
the inertia invariants of the generic stalk (kEquivH_arithPt), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Weil sheaf and
closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_*,
RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB2_*, RPLib_FX_EtArithB3_* and RPLib_FX_EtArithC1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
* `S4.Def_RP_EtArith_B1_Sig`: S4-EtArith-B1 (7), PI1-SIGMA (i): `σ`-compatibility of `cmp` (generic, any `A'` in EtPi1Geo (1)'s scope)
* `S4.Def_RP_EtArith_B1_ExtG`: S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)
* `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
* `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
* `S4.Def_RP_Lefschetz_LBC1`: S4-Lefschetz, L7f1: the perfect complex under FREE base change `Λ → Λ'`
* `S4.Def_RP_Lefschetz_LBC2`: S4-Lefschetz, L7f2: Lefschetz numbers of the Frobenius under free base change
* `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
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

/-- An isomorphism of modules is bijective on elements. -/
theorem bijective_of_iso {A B : ModuleCat.{u} Λ} (i : A ≅ B) : Function.Bijective i.hom.hom := by
  have h1 : ∀ x, i.inv.hom (i.hom.hom x) = x := fun x => by
    change (i.hom ≫ i.inv).hom x = x
    rw [i.hom_inv_id]
    rfl
  have h2 : ∀ y, i.hom.hom (i.inv.hom y) = y := fun y => by
    change (i.inv ≫ i.hom).hom y = y
    rw [i.inv_hom_id]
    rfl
  exact ⟨fun x y hxy => (h1 x).symm.trans ((congrArg i.inv.hom hxy).trans (h1 y)), fun y => ⟨_, h2 y⟩⟩

section Chart

variable {X Y : Scheme.{u}} (h : Y ⟶ X) [Etale h] (F : EtSh Λ X) (M : ModuleCat.{u} Λ)
  (e : (pull h Λ).obj F ≅ constSh Λ Y M)

/-- The chart `Y → X` as an object of `X.Etale`. -/
abbrev chartV : X.Etale := (etComp h).obj (etId Y)

/-- The trivialisation `M_Y ≅ h^* F` in the restriction model. -/
def chartE : constSh Λ Y M ≅ (res h Λ).obj F := e.symm ≪≫ (pullIsoRes h Λ).app F

/-- The section of `F` over the chart given by the constant `n ∈ M`. -/
def chartSec : M →ₗ[Λ] F.obj.obj (op (chartV h)) :=
  (constUnit M (etId Y) ≫ (chartE h F M e).hom.hom.app (op (etId Y))).hom

theorem chartSec_germ (t : GeomPt Y) (n : M) :
    ((t.map h).point.toPresheafFiber (chartV h) (liftX h t t.top) F.obj).hom (chartSec h F M e n) =
      ((constStalkIso Λ t M).symm ≪≫ (t.stalkF Λ).mapIso (chartE h F M e) ≪≫ resFibIso h t Λ F).hom.hom n := by
  have h1 := stalkMap_constGerm (chartE h F M e).hom t n
  have h2 := resFib_germ h t Λ F (etId Y) t.top (chartSec h F M e n)
  change _ = (resFib h t Λ F).hom (((t.stalkF Λ).map (chartE h F M e).hom).hom ((constStalkIso Λ t M).inv.hom n))
  rw [h1]
  exact h2.symm

theorem chartSec_germ_bijective (t : GeomPt Y) :
    Function.Bijective (fun n : M =>
      ((t.map h).point.toPresheafFiber (chartV h) (liftX h t t.top) F.obj).hom (chartSec h F M e n)) := by
  have : (fun n : M =>
      ((t.map h).point.toPresheafFiber (chartV h) (liftX h t t.top) F.obj).hom (chartSec h F M e n)) =
      ((constStalkIso Λ t M).symm ≪≫ (t.stalkF Λ).mapIso (chartE h F M e) ≪≫ resFibIso h t Λ F).hom.hom :=
    funext (chartSec_germ h F M e t)
  rw [this]
  exact bijective_of_iso _

/-- The bijection at a fibre point whose underlying morphism is `l` with `l ≫ h = p`. -/
theorem germ_bijective_aux (Ω : Type u) [Field Ω] [IsSepClosed Ω] (l : Spec (CommRingCat.of Ω) ⟶ Y)
    (p : Spec (CommRingCat.of Ω) ⟶ X) (hp : l ≫ h = p) (b : (GeomPt.mk Ω p).point.fiber.obj (chartV h))
    (hb : ((GeomPt.mk Ω p).liftOf b).left = l) :
    Function.Bijective (fun n : M =>
      ((GeomPt.mk Ω p).point.toPresheafFiber (chartV h) b F.obj).hom (chartSec h F M e n)) := by
  subst hp
  have hb' : b = liftX h (GeomPt.mk Ω l) (GeomPt.mk Ω l).top := Over.OverMorphism.ext hb
  subst hb'
  exact chartSec_germ_bijective h F M e (GeomPt.mk Ω l)

/-- **Germs over a chart**: at every lift `b` of any geometric point into the chart, the germs of the constant
sections `chartSec n` give a bijection `M → F_P`. -/
theorem germ_bijective (P : GeomPt X) (b : P.point.fiber.obj (chartV h)) :
    Function.Bijective (fun n : M => (P.point.toPresheafFiber (chartV h) b F.obj).hom (chartSec h F M e n)) := by
  have hw : (P.liftOf b).left ≫ (𝟙 Y ≫ h) = P.pt := Over.w (P.liftOf b)
  have hw' : (P.liftOf b).left ≫ h = P.pt :=
    (congrArg (fun z : Y ⟶ X => (P.liftOf b).left ≫ z) (Category.id_comp h).symm).trans hw
  cases P
  exact germ_bijective_aux h F M e _ _ _ hw' b rfl

end Chart

section Fiber

end Fiber

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_EtArith_B1_Sig =====
section

/-!
# S4-EtArith-B1 (7), PI1-SIGMA (i): `σ`-compatibility of `cmp` (generic, any `A'` in EtPi1Geo (1)'s scope)

In S4-EtPi1Geo's `Cmp` setting (`A' ⊆ F`, `AK ⊆ FK`, `hgen`, `hcl`), for `φ ∈ π₁(A')`:
* **`sigT φ`** `:= ι⁻¹ ∘ φ ∘ ι` (EtPi1Geo's `conjAlg`), an `F`-automorphism of `maxUnram AK FK`; `sigT_apply`,
  `sigT_symm_eq` (`(sigT φ)⁻¹ = sigT φ⁻¹`);
* `sigT_algebraMap_mem`: `σ̃` maps `FK` into `FK` (constants go to constants; `hgen`, `hcl`);
* **`adSig φ : π₁(AK) ≃ₜ* π₁(AK)`**, `g ↦ σ̃ g σ̃⁻¹` (`σ̃` normalizes `π₁(AK)`), `adSig_apply`;
* **`cmp_adSig`**: `cmp (σ̃ g σ̃⁻¹) = φ · cmp g · φ⁻¹`;
* **`sigT_algebraMap_of_frob`** (restriction): if `φ` acts on the constants as `x ↦ x^Q` and `θ : FK →ₐ[F] FK`
  acts so on the constants of `FK`, then `σ̃` extends `θ`.
This covers `k'[T]_g` (curves, the one-variable row PI1-SIGMA-CURVE) and `k'[T1, T2]` alike.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz

noncomputable section

section Sig

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

/-- **`σ̃ := ι⁻¹ ∘ φ ∘ ι`** for `φ ∈ π₁(A')` (EtPi1Geo's `conjAlg`). -/
abbrev sigT (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F) :
    maxUnram AK FK ≃ₐ[F] maxUnram AK FK :=
  conjAlg p A' F FK AK hgen φ

theorem sigT_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F) (y : maxUnram AK FK) :
    sigT p A' F FK AK hgen φ y = (iota p A' F FK AK hgen).symm (φ (iota p A' F FK AK hgen y)) := rfl

theorem sigT_symm_eq (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F) (y : maxUnram AK FK) :
    (sigT p A' F FK AK hgen φ).symm y = sigT p A' F FK AK hgen φ⁻¹ y := rfl

theorem sigT_inv_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F)
    (y : maxUnram AK FK) : sigT p A' F FK AK hgen φ⁻¹ (sigT p A' F FK AK hgen φ y) = y := by
  rw [← sigT_symm_eq, AlgEquiv.symm_apply_apply]

theorem sigT_apply_inv (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (φ : Pi1 A' F)
    (y : maxUnram AK FK) : sigT p A' F FK AK hgen φ (sigT p A' F FK AK hgen φ⁻¹ y) = y := by
  rw [← sigT_symm_eq, AlgEquiv.apply_symm_apply]

/-- **`σ̃` maps `FK` into `FK`.** -/
theorem sigT_algebraMap_mem (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F) (c : FK) :
    ∃ c' : FK, sigT p A' F FK AK hgen φ (algebraMap FK (maxUnram AK FK) c) = algebraMap FK (maxUnram AK FK) c' := by
  let E : IntermediateField F (maxUnram AK FK) := (IsScalarTower.toAlgHom F FK (maxUnram AK FK)).fieldRange
  let P : IntermediateField F FK :=
    (E.comap (sigT p A' F FK AK hgen φ).toAlgHom).comap (IsScalarTower.toAlgHom F FK (maxUnram AK FK))
  have hP : adjoin F {x : FK | IsConst p x} ≤ P := by
    rw [adjoin_le_iff]
    intro x hx
    have hc : IsConst p ((sigT p A' F FK AK hgen φ (algebraMap FK (maxUnram AK FK) x) : maxUnram AK FK) :
        AlgebraicClosure FK) :=
      (((show IsConst p x from hx).map (algebraMap FK (maxUnram AK FK))).map
        (sigT p A' F FK AK hgen φ)).map (maxUnram AK FK).val
    obtain ⟨c', hc'⟩ := hcl _ hc
    exact ⟨c', Subtype.ext hc'⟩
  obtain ⟨c', hc'⟩ := hP (hgen c)
  exact ⟨c', hc'.symm⟩

/-- `g ↦ σ̃ g σ̃⁻¹` on `π₁(AK)` (underlying function). -/
def adSigFun (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) : Pi1 AK FK :=
  AlgEquiv.ofRingEquiv (f := (sigT p A' F FK AK hgen φ).symm.toRingEquiv.trans
      (g.toRingEquiv.trans (sigT p A' F FK AK hgen φ).toRingEquiv)) (fun c => by
    obtain ⟨c', hc'⟩ := sigT_algebraMap_mem p A' F FK AK hgen hcl φ⁻¹ c
    show sigT p A' F FK AK hgen φ (g ((sigT p A' F FK AK hgen φ).symm (algebraMap FK _ c))) = algebraMap FK _ c
    rw [sigT_symm_eq, hc', g.commutes, ← hc', sigT_apply_inv])

theorem adSigFun_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) (y : maxUnram AK FK) :
    adSigFun p A' F FK AK hgen hcl φ g y =
      sigT p A' F FK AK hgen φ (g (sigT p A' F FK AK hgen φ⁻¹ y)) := rfl

/-- **`Ad(σ̃)`** as a group automorphism of `π₁(AK)`: `σ̃` normalizes `π₁(AK)`. -/
def adSigEquiv (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F) :
    Pi1 AK FK ≃* Pi1 AK FK where
  toFun := adSigFun p A' F FK AK hgen hcl φ
  invFun := adSigFun p A' F FK AK hgen hcl φ⁻¹
  left_inv g := AlgEquiv.ext fun y => by
    rw [adSigFun_apply, adSigFun_apply, inv_inv, sigT_inv_apply, sigT_inv_apply]
  right_inv g := AlgEquiv.ext fun y => by
    rw [adSigFun_apply, adSigFun_apply, inv_inv, sigT_apply_inv, sigT_apply_inv]
  map_mul' g h := AlgEquiv.ext fun y => by
    rw [AlgEquiv.mul_apply, adSigFun_apply, adSigFun_apply, adSigFun_apply, sigT_inv_apply]
    rfl

theorem adSigEquiv_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) (y : maxUnram AK FK) :
    adSigEquiv p A' F FK AK hgen hcl φ g y =
      sigT p A' F FK AK hgen φ (g (sigT p A' F FK AK hgen φ⁻¹ y)) := rfl

variable (q : ℕ)

/-- **PI1-SIGMA (i)**: `cmp (σ̃ g σ̃⁻¹) = φ · cmp g · φ⁻¹`. -/
theorem cmp_adSig (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) :
    (cmp p A' F FK AK q hgen hq hcl (adSigEquiv p A' F FK AK hgen hcl φ g) : Pi1 A' F) =
      φ * (cmp p A' F FK AK q hgen hq hcl g : Pi1 A' F) * φ⁻¹ := by
  refine AlgEquiv.ext fun x => ?_
  rw [cmp_apply, adSigEquiv_apply, sigT_apply, sigT_apply, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, cmp_apply]

theorem continuous_adSig (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F) :
    Continuous (adSigEquiv p A' F FK AK hgen hcl φ) := by
  have h1 : Continuous fun g : Pi1 AK FK => cmp p A' F FK AK q hgen hq hcl (adSigEquiv p A' F FK AK hgen hcl φ g) := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ fun g : Pi1 AK FK => cmp p A' F FK AK q hgen hq hcl (adSigEquiv p A' F FK AK hgen hcl φ g)) =
        fun g => φ * (cmp p A' F FK AK q hgen hq hcl g : Pi1 A' F) * φ⁻¹ :=
      funext fun g => cmp_adSig p A' F FK AK q hgen hq hcl φ g
    rw [this]
    exact (continuous_const.mul (continuous_subtype_val.comp (cmp p A' F FK AK q hgen hq hcl).continuous)).mul
      continuous_const
  have h2 := (cmp p A' F FK AK q hgen hq hcl).symm.continuous.comp h1
  convert h2 using 1
  funext g
  exact ((cmp p A' F FK AK q hgen hq hcl).symm_apply_apply _).symm

/-- **`Ad(σ̃)`** as a topological group automorphism of `π₁(AK)`. -/
def adSig (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F) :
    Pi1 AK FK ≃ₜ* Pi1 AK FK :=
  { adSigEquiv p A' F FK AK hgen hcl φ with
    continuous_toFun := continuous_adSig p A' F FK AK q hgen hq hcl φ
    continuous_invFun := continuous_adSig p A' F FK AK q hgen hq hcl φ⁻¹ }

theorem adSig_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) (y : maxUnram AK FK) :
    adSig p A' F FK AK q hgen hq hcl φ g y =
      sigT p A' F FK AK hgen φ (g (sigT p A' F FK AK hgen φ⁻¹ y)) := rfl

theorem adSig_eq (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) : adSig p A' F FK AK q hgen hq hcl φ g = adSigEquiv p A' F FK AK hgen hcl φ g := rfl

/-- **PI1-SIGMA (i)**, homeomorphism form. -/
theorem cmp_adSig' (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) :
    (cmp p A' F FK AK q hgen hq hcl (adSig p A' F FK AK q hgen hq hcl φ g) : Pi1 A' F) =
      φ * (cmp p A' F FK AK q hgen hq hcl g : Pi1 A' F) * φ⁻¹ :=
  cmp_adSig p A' F FK AK q hgen hq hcl φ g

end Sig

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_ExtG =====
section

/-!
# S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)

`Ar` a profinite group, `H0 ≤ Ar` with a topological isomorphism `cmp : P ≃ₜ* H0`, `φ ∈ Ar` with
`cmp ∘ ad = Ad(φ) ∘ cmp`, a finite group `U`, `ρ0 : P →* U` with open kernel and `Φ ∈ U` with
`Φ ρ0(g) Φ⁻¹ = ρ0(ad g)`. Given open subgroups `O M ⊇ H0` detecting the degree mod `M`
(`φ^n ∈ O M → M ∣ n`) and density of `H0 ⊔ ⟨φ⟩`, there is a unique `ρ : Ar →* U` with open kernel,
`ρ ∘ cmp = ρ0` and `ρ φ = Φ`:
* `map_zpow_conj`, `iotaS` / `rhoS` (the semidirect product `P ⋊ ℤ` mapped to `Ar` and to `U`);
* `exists_V` (an open normal `V` with `ι⁻¹ V ⊆ ker ρS`), `surj_mk` (`P ⋊ ℤ ↠ Ar ⧸ V`);
* `exists_ext`, `extRep`, `extRep_cmp`, `extRep_phi`, `isOpen_ker_extRep`, `ext_unique`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB1.ExtG

section Conj

variable {P X : Type} [Group P] [Group X]

/-- If `f ∘ ad = Ad(c) ∘ f` then `f ∘ ad^n = Ad(c^n) ∘ f`. -/
theorem map_zpow_conj (ad : P ≃* P) (f : P →* X) (c : X) (hf : ∀ g, f (ad g) = c * f g * c⁻¹)
    (n : ℤ) (g : P) : f ((ad ^ n) g) = c ^ n * f g * (c ^ n)⁻¹ := by
  induction n using Int.induction_on generalizing g with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one ad, MulAut.mul_apply, ih, hf, zpow_add_one c]; group
  | pred n ih =>
    have h1 : f (ad⁻¹ g) = c⁻¹ * f g * c := by
      have := hf (ad⁻¹ g)
      rw [MulAut.apply_inv_self] at this
      rw [this]; group
    rw [zpow_sub_one ad, MulAut.mul_apply, ih, h1, zpow_sub_one c]; group

end Conj

section Ext

variable {Ar P U : Type} [Group Ar] [TopologicalSpace Ar] [IsTopologicalGroup Ar] [CompactSpace Ar]
  [TotallyDisconnectedSpace Ar] [Group P] [TopologicalSpace P] [Group U] [Finite U]
  {H0 : Subgroup Ar} (cmp : P ≃ₜ* H0) (φ : Ar) (ad : P ≃* P)
  (hcmp : ∀ g, (cmp (ad g) : Ar) = φ * cmp g * φ⁻¹)
  (ρ0 : P →* U) (Φ : U) (hΦ : ∀ g, Φ * ρ0 g = ρ0 (ad g) * Φ)

/-- `ℤ` acting on `P` through powers of `ad`. -/
abbrev act : Multiplicative ℤ →* MulAut P := zpowersHom (MulAut P) ad

/-- `P ⋊ ℤ → Ar`, `(g, n) ↦ cmp g · φ^n`. -/
def iotaS : P ⋊[act ad] Multiplicative ℤ →* Ar :=
  SemidirectProduct.lift (H0.subtype.comp cmp.toMulEquiv.toMonoidHom) (zpowersHom Ar φ) fun n =>
    MonoidHom.ext fun g => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, zpowersHom_apply, MulAut.conj_apply]
      exact map_zpow_conj ad (H0.subtype.comp cmp.toMulEquiv.toMonoidHom) φ hcmp _ g

theorem iotaS_apply (x : P ⋊[act ad] Multiplicative ℤ) :
    iotaS cmp φ ad hcmp x = (cmp x.left : Ar) * φ ^ (Multiplicative.toAdd x.right) := rfl

include hΦ in
theorem rho0_ad (g : P) : ρ0 (ad g) = Φ * ρ0 g * Φ⁻¹ := by rw [hΦ, mul_inv_cancel_right]

/-- `P ⋊ ℤ → U`, `(g, n) ↦ ρ0 g · Φ^n`. -/
def rhoS : P ⋊[act ad] Multiplicative ℤ →* U :=
  SemidirectProduct.lift ρ0 (zpowersHom U Φ) fun n => MonoidHom.ext fun g => by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, zpowersHom_apply, MulAut.conj_apply]
    exact map_zpow_conj ad ρ0 Φ (rho0_ad ad ρ0 Φ hΦ) _ g

theorem rhoS_apply (x : P ⋊[act ad] Multiplicative ℤ) :
    rhoS ad ρ0 Φ hΦ x = ρ0 x.left * Φ ^ (Multiplicative.toAdd x.right) := rfl

/-- An open normal `V` with `ι(x) ∈ V → ρS(x) = 1`. -/
theorem exists_V (hρ0 : IsOpen (ρ0.ker : Set P)) (O : ℕ → Subgroup Ar)
    (hO : ∀ M, 0 < M → IsOpen (O M : Set Ar)) (hgeoO : ∀ M, 0 < M → H0 ≤ O M)
    (hdeg : ∀ M (n : ℤ), 0 < M → φ ^ n ∈ O M → (M : ℤ) ∣ n) :
    ∃ V : Subgroup Ar, V.Normal ∧ IsOpen (V : Set Ar) ∧
      ∀ x, iotaS cmp φ ad hcmp x ∈ V → rhoS ad ρ0 Φ hΦ x = 1 := by
  obtain ⟨O1, hO1, hO1e⟩ := isOpen_induced_iff.mp (hρ0.preimage (map_continuous cmp.symm))
  have h1 : (1 : Ar) ∈ O1 := by
    have : (1 : H0) ∈ (Subtype.val ⁻¹' O1 : Set H0) := by
      rw [hO1e]; simp
    exact this
  obtain ⟨V1, hV1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO1 h1
  have : Finite (Ar ⧸ V1.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V1.isOpen'
  have hr0 : 0 < orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) :=
    (isOfFinOrder_of_finite _).orderOf_pos
  have hM : 0 < orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * Nat.card U :=
    Nat.mul_pos hr0 Nat.card_pos
  obtain ⟨V2, hV2⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (V1.isOpen'.inter (hO _ hM)) ⟨V1.toSubgroup.one_mem, (O _).one_mem⟩
  refine ⟨V2.toSubgroup, inferInstance, V2.isOpen', fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := hV2 hx
  rw [iotaS_apply] at hx1 hx2
  have hg : (cmp x.left : Ar) ∈ O _ := hgeoO (orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * Nat.card U)
    hM (cmp x.left).2
  have hφn : φ ^ (Multiplicative.toAdd x.right) ∈
      O (orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * Nat.card U) := by
    have := (O _).mul_mem ((O _).inv_mem hg) hx2
    rwa [inv_mul_cancel_left] at this
  obtain ⟨k, hk⟩ := hdeg _ _ hM hφn
  have hV1n : φ ^ (Multiplicative.toAdd x.right) ∈ V1.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, ← orderOf_dvd_iff_zpow_eq_one]
    exact ⟨Nat.card U * k, by rw [hk]; push_cast; ring⟩
  have hΦn : Φ ^ (Multiplicative.toAdd x.right) = 1 := by
    rw [hk, show ((orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * Nat.card U : ℕ) : ℤ) * k =
      ((Nat.card U : ℕ) : ℤ) * (orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * k) by push_cast; ring,
      zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  have hgV1 : (cmp x.left : Ar) ∈ O1 := by
    have := V1.toSubgroup.mul_mem hx1 (V1.toSubgroup.inv_mem hV1n)
    rw [mul_inv_cancel_right] at this
    exact hV1 this
  have hker : ρ0 x.left = 1 := by
    have : (cmp x.left) ∈ (Subtype.val ⁻¹' O1 : Set H0) := hgV1
    rw [hO1e] at this
    simpa using this
  rw [rhoS_apply, hker, hΦn, mul_one]

theorem range_iotaS : H0 ⊔ Subgroup.zpowers φ ≤ (iotaS cmp φ ad hcmp).range := by
  refine sup_le (fun h hh => ⟨SemidirectProduct.inl (cmp.symm ⟨h, hh⟩), ?_⟩) ?_
  · rw [iotaS_apply]; simp
  · rw [Subgroup.zpowers_le]
    exact ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), by rw [iotaS_apply]; simp⟩

/-- Density makes `P ⋊ ℤ → Ar ⧸ V` onto for every open normal `V`. -/
theorem surj_mk (hdense : (H0 ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤)
    (V : Subgroup Ar) [V.Normal] (hV : IsOpen (V : Set Ar)) :
    Function.Surjective ((QuotientGroup.mk' V).comp (iotaS cmp φ ad hcmp)) := by
  have hRV : IsOpen (((iotaS cmp φ ad hcmp).range ⊔ V : Subgroup Ar) : Set Ar) :=
    Subgroup.isOpen_mono le_sup_right hV
  have htop : (iotaS cmp φ ad hcmp).range ⊔ V = ⊤ := by
    rw [eq_top_iff, ← hdense]
    exact Subgroup.topologicalClosure_minimal _ ((range_iotaS cmp φ ad hcmp).trans le_sup_left)
      (Subgroup.isClosed_of_isOpen _ hRV)
  intro y
  induction y using QuotientGroup.induction_on with | H σ => ?_
  have hσ : σ ∈ (((iotaS cmp φ ad hcmp).range ⊔ V : Subgroup Ar) : Set Ar) := by
    rw [htop]; exact Subgroup.mem_top σ
  rw [Subgroup.mul_normal] at hσ
  obtain ⟨a, ⟨x, rfl⟩, v, hv, rfl⟩ := Set.mem_mul.mp hσ
  refine ⟨x, ?_⟩
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  exact QuotientGroup.eq.mpr (by simpa using hv)

include hcmp hΦ in
/-- **Existence** of the continuous extension. -/
theorem exists_ext (hρ0 : IsOpen (ρ0.ker : Set P)) (O : ℕ → Subgroup Ar)
    (hO : ∀ M, 0 < M → IsOpen (O M : Set Ar)) (hgeoO : ∀ M, 0 < M → H0 ≤ O M)
    (hdeg : ∀ M (n : ℤ), 0 < M → φ ^ n ∈ O M → (M : ℤ) ∣ n)
    (hdense : (H0 ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤) :
    ∃ ρ : Ar →* U, IsOpen (ρ.ker : Set Ar) ∧ (∀ g, ρ (cmp g) = ρ0 g) ∧ ρ φ = Φ := by
  obtain ⟨V, hVn, hVo, hV⟩ := exists_V cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg
  have hs := surj_mk cmp φ ad hcmp hdense V hVo
  have hk : ((QuotientGroup.mk' V).comp (iotaS cmp φ ad hcmp)).ker ≤ (rhoS ad ρ0 Φ hΦ).ker :=
    fun x hx => hV x ((QuotientGroup.eq_one_iff _).mp hx)
  set ρb := ((QuotientGroup.mk' V).comp (iotaS cmp φ ad hcmp)).liftOfRightInverse (Function.surjInv hs)
    (Function.rightInverse_surjInv hs) ⟨rhoS ad ρ0 Φ hΦ, hk⟩ with hρb
  have hc : ∀ x, ρb (QuotientGroup.mk' V (iotaS cmp φ ad hcmp x)) = rhoS ad ρ0 Φ hΦ x := fun x =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨rhoS ad ρ0 Φ hΦ, hk⟩ x
  refine ⟨ρb.comp (QuotientGroup.mk' V), ?_, fun g => ?_, ?_⟩
  · refine Subgroup.isOpen_mono (fun v hv => ?_) hVo
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff v).mpr hv, map_one]
  · have := hc (SemidirectProduct.inl g)
    rw [iotaS_apply, rhoS_apply] at this
    simpa using this
  · have := hc (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    rw [iotaS_apply, rhoS_apply] at this
    simpa using this

/-- The extension `ρ : Ar →* U` of `ρ0 ∘ cmp⁻¹` with `ρ φ = Φ`. -/
def extRep (hρ0 : IsOpen (ρ0.ker : Set P)) (O : ℕ → Subgroup Ar)
    (hO : ∀ M, 0 < M → IsOpen (O M : Set Ar)) (hgeoO : ∀ M, 0 < M → H0 ≤ O M)
    (hdeg : ∀ M (n : ℤ), 0 < M → φ ^ n ∈ O M → (M : ℤ) ∣ n)
    (hdense : (H0 ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤) : Ar →* U :=
  Classical.choose (exists_ext cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense)

variable (hρ0 : IsOpen (ρ0.ker : Set P)) (O : ℕ → Subgroup Ar)
  (hO : ∀ M, 0 < M → IsOpen (O M : Set Ar)) (hgeoO : ∀ M, 0 < M → H0 ≤ O M)
  (hdeg : ∀ M (n : ℤ), 0 < M → φ ^ n ∈ O M → (M : ℤ) ∣ n)
  (hdense : (H0 ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤)

theorem isOpen_ker_extRep :
    IsOpen ((extRep cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense).ker : Set Ar) :=
  (Classical.choose_spec (exists_ext cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense)).1

theorem extRep_cmp (g : P) : extRep cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense (cmp g) = ρ0 g :=
  (Classical.choose_spec (exists_ext cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense)).2.1 g

theorem extRep_phi : extRep cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense φ = Φ :=
  (Classical.choose_spec (exists_ext cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense)).2.2

end Ext

end RamanujanPetersson.EtArithB1.ExtG

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtF =====
section

/-!
# S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`

For `K` an `𝔽_q`-algebra and `φ ∈ π₁(A)` a Frobenius lift (`IsFrobLift A K q φ`, `q = #𝔽_q`):
* `SM M = {y ∈ K_U | y^(q^M) = y}` (`mem_SM`, finite: `finite_SM`); every `σ ∈ π₁` acts on it as a power of
  Frobenius (`exists_pow_on_SM`, from Mathlib's `bijective_frobeniusAlgHom_pow`);
* `frobLift_pow_apply`: `φ^j y = y^(q^j)` on constants;
* **`dense_geo_frob`**: `closure (π₁^geo ⊔ ⟨φ⟩) = π₁` (infinite Galois correspondence);
* `OM M = Fix(K(SM M))`: open (`isOpen_OM`), contains `π₁^geo` (`geo_le_OM`), and **`deg_dvd`**:
  `φ^n ∈ OM M → M ∣ n` (a primitive `(q^M - 1)`-th root of unity in `K_U`, `Kummer.exists_zeta`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB1.ExtF

open RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer Polynomial

section Gen

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {q : ℕ}

theorem isConst_pow_q {L : Type} [Field L] {y : L} (hy : IsConst q y) : IsConst q (y ^ q) := by
  obtain ⟨n, hn, h⟩ := hy
  exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

theorem pow_pow_mul_eq {L : Type} [Monoid L] {x : L} {Q n : ℕ} (h : x ^ Q ^ n = x) (k : ℕ) :
    x ^ Q ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

/-- `φ^j y = y^(q^j)` on constants. -/
theorem frobLift_pow_apply {φ : Pi1 A K} (hφ : IsFrobLift A K q φ) (j : ℕ) (y : maxUnram A K)
    (hy : IsConst q y) : (φ ^ j) y = y ^ q ^ j := by
  induction j generalizing y with
  | zero => simp
  | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, hφ y hy, ih (y ^ q) (isConst_pow_q hy), ← pow_mul,
      ← pow_succ']

end Gen

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (Fq : Type) [Field Fq] [Fintype Fq]
  [Algebra Fq K]

theorem frob_pow_apply (M : ℕ) (y : maxUnram A K) :
    (FiniteField.frobeniusAlgHom Fq (maxUnram A K) ^ M) y = y ^ Fintype.card Fq ^ M := by
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- The constants of level `M`: `{y ∈ K_U | y^(q^M) = y}`. -/
def SM (M : ℕ) : IntermediateField Fq (maxUnram A K) :=
  Subalgebra.toIntermediateField
    (AlgHom.equalizer (FiniteField.frobeniusAlgHom Fq (maxUnram A K) ^ M) (AlgHom.id Fq _))
    fun x hx => by
      rw [AlgHom.mem_equalizer] at hx ⊢
      rw [map_inv₀, hx, AlgHom.id_apply, AlgHom.id_apply]

theorem mem_SM (M : ℕ) (y : maxUnram A K) : y ∈ SM A K Fq M ↔ y ^ Fintype.card Fq ^ M = y := by
  show (FiniteField.frobeniusAlgHom Fq (maxUnram A K) ^ M) y = AlgHom.id Fq _ y ↔ _
  rw [frob_pow_apply, AlgHom.id_apply]

theorem finite_SM {M : ℕ} (hM : 0 < M) : Finite (SM A K Fq M) := by
  classical
  have hne : (X ^ Fintype.card Fq ^ M - X : (maxUnram A K)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero (maxUnram A K) hM.ne' Fintype.one_lt_card
  have hfin : ((SM A K Fq M : Set (maxUnram A K))).Finite :=
    (X ^ Fintype.card Fq ^ M - X : (maxUnram A K)[X]).roots.toFinset.finite_toSet.subset fun y hy => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X,
        sub_eq_zero]
      exact (mem_SM A K Fq M y).1 hy
  exact hfin.to_subtype

/-- Restriction of `σ ∈ π₁` to `SM M`. -/
def resSM (M : ℕ) (σ : Pi1 A K) : SM A K Fq M →ₐ[Fq] SM A K Fq M where
  toFun y := ⟨σ y, (mem_SM A K Fq M _).2 (by rw [← map_pow, (mem_SM A K Fq M y).1 y.2])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by
    show σ (algebraMap Fq (maxUnram A K) c) = algebraMap Fq (maxUnram A K) c
    exact (σ.toAlgHom.restrictScalars Fq).commutes c)

/-- Every `σ ∈ π₁` acts on `SM M` as a power of the `q`-Frobenius. -/
theorem exists_pow_on_SM {M : ℕ} (hM : 0 < M) (σ : Pi1 A K) :
    ∃ j : ℕ, ∀ y ∈ SM A K Fq M, σ y = y ^ Fintype.card Fq ^ j := by
  have := finite_SM A K Fq hM
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgHom_pow Fq (SM A K Fq M)).2 (resSM A K Fq M σ)
  refine ⟨j.1, fun y hy => ?_⟩
  have h := congrArg (fun f : SM A K Fq M →ₐ[Fq] SM A K Fq M => ((f ⟨y, hy⟩ : SM A K Fq M) : maxUnram A K)) hj
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, IntermediateField.coe_pow] at h
  exact h.symm

/-- The equalizer of two elements of `π₁` (an intermediate field). -/
def eqField (σ τ : Pi1 A K) : IntermediateField K (maxUnram A K) :=
  Subalgebra.toIntermediateField (AlgHom.equalizer σ.toAlgHom τ.toAlgHom) fun x hx => by
    rw [AlgHom.mem_equalizer] at hx ⊢
    rw [map_inv₀, map_inv₀, hx]

/-- **Density**: `closure (π₁^geo ⊔ ⟨φ⟩) = π₁` for a Frobenius lift `φ`. -/
theorem dense_geo_frob {φ : Pi1 A K} (hφ : IsFrobLift A K (Fintype.card Fq) φ) :
    (pi1geo A K (Fintype.card Fq) ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤ := by
  set C : ClosedSubgroup (Pi1 A K) :=
    ⟨(pi1geo A K (Fintype.card Fq) ⊔ Subgroup.zpowers φ).topologicalClosure,
      Subgroup.isClosed_topologicalClosure _⟩ with hC
  have hfix : IntermediateField.fixedField C.toSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hgeo : x ∈ constFieldU A K (Fintype.card Fq) := by
      have hmem : x ∈ IntermediateField.fixedField (constFieldU A K (Fintype.card Fq)).fixingSubgroup := by
        rw [IntermediateField.mem_fixedField_iff]
        intro σ hσ
        rw [fixingSubgroup_constFieldU] at hσ
        exact hx σ (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left hσ))
      rwa [InfiniteGalois.fixedField_fixingSubgroup] at hmem
    have hCφ : φ ∈ C.toSubgroup :=
      Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers φ))
    obtain ⟨T, hT, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hgeo
    have hc : ∀ y ∈ T, IsConst (Fintype.card Fq) y := fun y hy => hT hy
    choose! n hn hpow using hc
    have hM : 0 < ∏ y ∈ T, n y := Finset.prod_pos fun y hy => hn y hy
    have hTM : (T : Set (maxUnram A K)) ⊆ SM A K Fq (∏ y ∈ T, n y) := fun y hy => by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hy
      rw [SetLike.mem_coe, mem_SM, hk]
      exact pow_pow_mul_eq (hpow y hy) k
    have hxM : x ∈ IntermediateField.adjoin K (SM A K Fq (∏ y ∈ T, n y) : Set (maxUnram A K)) :=
      IntermediateField.adjoin.mono K _ _ hTM hxT
    have hall : ∀ σ : Pi1 A K, σ x = x := by
      intro σ
      obtain ⟨j, hj⟩ := exists_pow_on_SM A K Fq hM σ
      have hle : IntermediateField.adjoin K (SM A K Fq (∏ y ∈ T, n y) : Set (maxUnram A K)) ≤
          eqField A K σ (φ ^ j) := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        show σ y = (φ ^ j) y
        rw [hj y hy, frobLift_pow_apply hφ j y ⟨_, hM, (mem_SM A K Fq _ y).1 hy⟩]
      have h1 : σ x = (φ ^ j) x := hle hxM
      rw [h1]
      exact hx _ (C.toSubgroup.pow_mem hCφ j)
    have : x ∈ IntermediateField.fixedField (⊥ : IntermediateField K (maxUnram A K)).fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      exact hall σ
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
  have h := InfiniteGalois.fixingSubgroup_fixedField C
  rw [hfix, IntermediateField.fixingSubgroup_bot] at h
  exact h.symm

/-- `OM M = Fix(K(SM M))`, the elements of degree `≡ 0 mod M`. -/
def OM (M : ℕ) : Subgroup (Pi1 A K) :=
  (IntermediateField.adjoin K (SM A K Fq M : Set (maxUnram A K))).fixingSubgroup

theorem isOpen_OM {M : ℕ} (hM : 0 < M) : IsOpen (OM A K Fq M : Set (Pi1 A K)) := by
  have : Finite (SM A K Fq M : Set (maxUnram A K)) := finite_SM A K Fq hM
  have : FiniteDimensional K (IntermediateField.adjoin K (SM A K Fq M : Set (maxUnram A K))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact IntermediateField.fixingSubgroup_isOpen _

theorem geo_le_OM {M : ℕ} (hM : 0 < M) : pi1geo A K (Fintype.card Fq) ≤ OM A K Fq M := by
  rw [← fixingSubgroup_constFieldU]
  refine IntermediateField.fixingSubgroup_antitone (IntermediateField.adjoin_le_iff.2 fun y hy => ?_)
  exact IntermediateField.subset_adjoin K {x | IsConst (Fintype.card Fq) x} ⟨M, hM, (mem_SM A K Fq M y).1 hy⟩

/-- **Degree mod `M`**: `φ^n ∈ OM M → M ∣ n`. -/
theorem deg_dvd (p : ℕ) [Fact p.Prime] [CharP K p] {e : ℕ} (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
    {φ : Pi1 A K} (hφ : IsFrobLift A K (Fintype.card Fq) φ) (M : ℕ) (n : ℤ) (hM : 0 < M)
    (h : φ ^ n ∈ OM A K Fq M) : (M : ℤ) ∣ n := by
  have hq1 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hpos : ∀ m, 0 < Fintype.card Fq ^ m := fun m => pow_pos (by omega) m
  have hN0 : 0 < Fintype.card Fq ^ M - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hM.ne' hq1)
  have : NeZero (Fintype.card Fq ^ M - 1) := ⟨hN0.ne'⟩
  have hNK : ((Fintype.card Fq ^ M - 1 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_sub (hpos M), Nat.cast_pow, hq, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow he.ne',
      zero_pow hM.ne', zero_sub, Nat.cast_one]
    exact neg_ne_zero.2 one_ne_zero
  obtain ⟨ζ, hζ, -⟩ := Kummer.exists_zeta A K p he (Fintype.card Fq ^ M - 1) hNK
  have hζM : ζ ^ Fintype.card Fq ^ M = ζ := by
    calc ζ ^ Fintype.card Fq ^ M = ζ ^ (Fintype.card Fq ^ M - 1) * ζ := by
          rw [← pow_succ, Nat.sub_add_cancel (hpos M)]
      _ = ζ := by rw [hζ.pow_eq_one, one_mul]
  have hζmem : ζ ∈ IntermediateField.adjoin K (SM A K Fq M : Set (maxUnram A K)) :=
    IntermediateField.subset_adjoin K _ ((mem_SM A K Fq M ζ).2 hζM)
  have key : ∀ m : ℕ, φ ^ m ∈ OM A K Fq M → M ∣ m := by
    intro m hm
    have h1 : (φ ^ m) ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hm ζ hζmem
    rw [frobLift_pow_apply hφ m ζ ⟨M, hM, hζM⟩] at h1
    have h2 : ζ ^ (Fintype.card Fq ^ m - 1) = 1 := by
      have h3 : ζ ^ (Fintype.card Fq ^ m - 1) * ζ = 1 * ζ := by
        rw [← pow_succ, Nat.sub_add_cancel (hpos m), h1, one_mul]
      exact mul_right_cancel₀ (hζ.ne_zero hN0.ne') h3
    have hdvd := hζ.dvd_of_pow_eq_one _ h2
    have hg := Nat.pow_sub_one_gcd_pow_sub_one (Fintype.card Fq) M m
    rw [Nat.gcd_eq_left hdvd] at hg
    have h4 : Fintype.card Fq ^ M = Fintype.card Fq ^ (Nat.gcd M m) :=
      Nat.sub_one_cancel (hpos M) (hpos _) hg
    have h5 : M = Nat.gcd M m := Nat.pow_right_injective hq1 h4
    rw [h5]
    exact Nat.gcd_dvd_right M m
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact Int.natCast_dvd_natCast.2 (key m (by simpa using h))
  · rw [Int.dvd_neg]
    refine Int.natCast_dvd_natCast.2 (key m ?_)
    rw [zpow_neg, inv_mem_iff, zpow_natCast] at h
    exact h

end RamanujanPetersson.EtArithB1.ExtF

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtH =====
section

/-!
# S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)

For a lisse Weil sheaf `(G, φ_G)` on `A^1_k` (resp. `A^2_k`), `Λ` finite and a Frobenius lift
`φ ∈ π₁(A^1_{𝔽_q})` (resp. `A^2`), with the Weil structure taken along `σ̃ = sigTA1 φ` (resp. `sigTA2 φ`):
**`rhoArA1`** (resp. `rhoArA2`) `: π₁(A^1_{𝔽_q}) →* GL(G_η̄)` is the unique hom with open kernel with
`ρ ∘ cmp = ρ_geo` (`rhoArA1_cmp`) and `ρ(φ) = Φ_η` (`rhoArA1_phi`); `isOpen_ker_rhoArA1`,
`rhoArA1_unique`. Generic inputs: `isOpen_ker_rhoU`, `finite_units_stalk`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Geo

section Gen

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

theorem finite_units_stalk [Finite Λ] (hG : IsLisse Λ G) :
    Finite (Module.End Λ (stalk Λ G (genPt A)))ˣ := by
  have : Module.Finite Λ (stalk Λ G (genPt A)) := hG.finite_stalkF _
  have : Finite (stalk Λ G (genPt A)) := Module.finite_of_finite Λ
  have : Finite (Module.End Λ (stalk Λ G (genPt A))) := Finite.of_injective _ DFunLike.coe_injective
  infer_instance

end Gen

section A1

end A1

section A2

end A2

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_Lefschetz_LBC1 =====
section

/-!
# S4-Lefschetz, L7f1: the perfect complex under FREE base change `Λ → Λ'`

For `Λ'` free of finite rank over `Λ` with basis `b` (e.g. `ℤ/l^n → O/l^n`, `O` finite free over `ℤ_l`):
* `bij_of_coords`: `f : V → V'` has bijective `Λ'`-linear extension `Λ' ⊗ V → V'` once there are `Λ`-linear
  coordinates `cf j : V' → V` with `Σ_j b_j • f (cf j y) = y` and `cf i (r • f x) = b*_i(r) • x`;
* `cA`, `cZ`: the coordinates `Λ'[Gf] → Λ[Gf]` and `Z¹(Δ; Λ'[Gf]) → Z¹(Δ; Λ[Gf])` (coefficientwise);
* `bij_redA`, `bij_redZ1`, `bij_red1`, `bij_red2`: `Λ' ⊗ P^i_Λ ≃ P^i_Λ'` for the terms of the perfect complex
  (no cohomological hypothesis, unlike the reduction `pcRed*` of `RedPC`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh MonoidAlgebra HattoriStallings TensorProduct PerfectCx

section Coords

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {ι : Type} [Fintype ι]
  (b : Module.Basis ι Λ Λ')

/-- **Bijectivity of `Λ' ⊗ V → V'` from coordinates.** -/
theorem bij_of_coords {V V' : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Module Λ' V']
    [IsScalarTower Λ Λ' V'] (f : V →ₗ[Λ] V') (cf : ι → V' →ₗ[Λ] V)
    (h1 : ∀ y, ∑ j, b j • f (cf j y) = y) (h2 : ∀ i (r : Λ') x, cf i (r • f x) = b.repr r i • x) :
    Function.Bijective (f.liftBaseChange Λ') := by
  have hleft : ∀ u, ∑ j, b j ⊗ₜ[Λ] cf j (f.liftBaseChange Λ' u) = u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul r x =>
      rw [LinearMap.liftBaseChange_tmul]
      simp only [h2]
      simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
    | add u v hu hv =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hu, hv]
  refine ⟨fun u v huv => by rw [← hleft u, ← hleft v, huv], fun y => ⟨∑ j, b j ⊗ₜ[Λ] cf j y, ?_⟩⟩
  simp only [map_sum, LinearMap.liftBaseChange_tmul]
  exact h1 y

variable {Gf : Type} [Group Gf]

/-- The `j`-th coordinate `Λ'[Gf] → Λ[Gf]`, coefficientwise. -/
def cA (j : ι) : MonoidAlgebra Λ' Gf →ₗ[Λ] MonoidAlgebra Λ Gf where
  toFun a := ofCoeff (Finsupp.mapRange (b.coord j) (map_zero _) a.coeff)
  map_add' x y := by
    ext g
    simp only [coeff_add, Finsupp.add_apply, Finsupp.mapRange_apply, map_add]
  map_smul' r x := by
    ext g
    simp only [coeff_smul, Finsupp.smul_apply, Finsupp.mapRange_apply, map_smul,
      RingHom.id_apply]

theorem cA_coeff (j : ι) (a : MonoidAlgebra Λ' Gf) (g : Gf) : (cA b j a).coeff g = b.repr (a.coeff g) j := rfl

theorem cA_smul_redA (i : ι) (r : Λ') (a : MonoidAlgebra Λ Gf) :
    cA b i (r • redA Λ Λ' Gf a) = b.repr r i • a := by
  ext g
  rw [cA_coeff, coeff_smul_apply, redA_coeff, coeff_smul_apply, smul_eq_mul, smul_eq_mul, mul_comm,
    ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem sum_cA (y : MonoidAlgebra Λ' Gf) : ∑ j, b j • redA Λ Λ' Gf (cA b j y) = y := by
  ext g
  rw [coeff_sum, Finsupp.finsetSum_apply]
  conv_rhs => rw [← b.sum_repr (y.coeff g)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_smul_apply, redA_coeff, cA_coeff, smul_eq_mul, mul_comm, ← Algebra.smul_def]

theorem cA_single_mul (j : ι) (x : Gf) (a : MonoidAlgebra Λ' Gf) :
    cA b j (single x 1 * a) = single x 1 * cA b j a := by
  ext g
  rw [cA_coeff, coeff_single_mul_apply, coeff_single_mul_apply, cA_coeff, one_mul, one_mul]

include b in
theorem bij_redA : Function.Bijective ((redA Λ Λ' Gf).liftBaseChange Λ') :=
  bij_of_coords b (redA Λ Λ' Gf) (cA b) (sum_cA b) (cA_smul_redA b)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf)

theorem cA_regRep (j : ι) (g : G) (a : MonoidAlgebra Λ' Gf) :
    cA b j (regRep Λ' π g a) = regRep Λ π g (cA b j a) := cA_single_mul b j _ a

/-- The `j`-th coordinate on cocycles `Z¹(Δ; Λ'[Gf]) → Z¹(Δ; Λ[Gf])`. -/
def cZ (j : ι) (Δ : Subgroup G) : Z1 (regRep Λ' π) Δ →ₗ[Λ] Z1 (regRep Λ π) Δ where
  toFun c := ⟨fun g => cA b j ((c : Δ → MonoidAlgebra Λ' Gf) g), (mem_Z1 (regRep Λ π) Δ _).2
    ⟨((mem_Z1 (regRep Λ' π) Δ _).1 c.2).1.comp _, fun g g' => by
      simp only [((mem_Z1 (regRep Λ' π) Δ _).1 c.2).2 g g', map_add, cA_regRep]⟩⟩
  map_add' c d := Subtype.ext (funext fun g => by
    show cA b j ((c : Δ → MonoidAlgebra Λ' Gf) g + (d : Δ → MonoidAlgebra Λ' Gf) g) =
      cA b j ((c : Δ → MonoidAlgebra Λ' Gf) g) + cA b j ((d : Δ → MonoidAlgebra Λ' Gf) g)
    exact map_add _ _ _)
  map_smul' r c := Subtype.ext (funext fun g => by
    show cA b j (r • (c : Δ → MonoidAlgebra Λ' Gf) g) = r • cA b j ((c : Δ → MonoidAlgebra Λ' Gf) g)
    exact map_smul _ _ _)

theorem cZ_apply (j : ι) (Δ : Subgroup G) (c : Z1 (regRep Λ' π) Δ) (g : Δ) :
    (cZ b π j Δ c : Δ → MonoidAlgebra Λ Gf) g = cA b j ((c : Δ → MonoidAlgebra Λ' Gf) g) := rfl

theorem cZ_smul_redZ1 (Δ : Subgroup G) (i : ι) (r : Λ') (c : Z1 (regRep Λ π) Δ) :
    cZ b π i Δ (r • redZ1 Λ Λ' π Δ c) = b.repr r i • c :=
  Subtype.ext (funext fun g => cA_smul_redA b i r _)

theorem sum_cZ (Δ : Subgroup G) (y : Z1 (regRep Λ' π) Δ) : ∑ j, b j • redZ1 Λ Λ' π Δ (cZ b π j Δ y) = y :=
  Subtype.ext (funext fun g => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact sum_cA b _)

include b in
theorem bij_redZ1 (Δ : Subgroup G) : Function.Bijective ((redZ1 Λ Λ' π Δ).liftBaseChange Λ') :=
  bij_of_coords b (redZ1 Λ Λ' π Δ) (fun j => cZ b π j Δ) (sum_cZ b π Δ) (fun i r c => cZ_smul_redZ1 b π Δ i r c)

variable (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

include b in
theorem bij_red1 : Function.Bijective ((red1 Λ Λ' π Γ (S := S)).liftBaseChange Λ') := by
  refine bij_of_coords b (red1 Λ Λ' π Γ (S := S))
    (fun j => (cZ b π j Γ).prodMap (LinearMap.piMap fun _ => cA b j)) (fun y => ?_) (fun i r x => ?_)
  · refine Prod.ext ?_ (funext fun s => ?_)
    · simp only [Prod.fst_sum, Prod.smul_fst, red1, LinearMap.prodMap_apply]
      exact sum_cZ b π Γ y.1
    · simp only [Prod.snd_sum, Prod.smul_snd, red1, LinearMap.prodMap_apply, Finset.sum_apply, Pi.smul_apply,
        LinearMap.coe_piMap, Pi.map_apply]
      exact sum_cA b (y.2 s)
  · refine Prod.ext ?_ (funext fun s => ?_)
    · simp only [red1, LinearMap.prodMap_apply, Prod.smul_fst, Prod.smul_mk]
      exact cZ_smul_redZ1 b π Γ i r x.1
    · simp only [red1, LinearMap.prodMap_apply, Prod.smul_snd, Prod.smul_mk, Pi.smul_apply, LinearMap.coe_piMap, Pi.map_apply]
      exact cA_smul_redA b i r (x.2 s)

include b in
theorem bij_red2 : Function.Bijective ((red2 Λ Λ' π Γ I).liftBaseChange Λ') := by
  refine bij_of_coords b (red2 Λ Λ' π Γ I) (fun j => LinearMap.piMap fun s => cZ b π j (Γ ⊓ I s))
    (fun y => funext fun s => ?_) (fun i r x => funext fun s => ?_)
  · simp only [Finset.sum_apply, Pi.smul_apply, red2, LinearMap.coe_piMap, Pi.map_apply]
    exact sum_cZ b π (Γ ⊓ I s) (y s)
  · simp only [red2, Pi.smul_apply, LinearMap.coe_piMap, Pi.map_apply]
    exact cZ_smul_redZ1 b π (Γ ⊓ I s) i r (x s)

end Coords

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_LBC2 =====
section

/-!
# S4-Lefschetz, L7f2: Lefschetz numbers of the Frobenius under free base change

For `Λ'` free of finite rank over `Λ` (basis `b`):
* `hs_bc_of`: Hattori–Stallings traces commute with base change along `f : V → V'` with `Λ' ⊗ V ≃ V'`;
* `lefschetz_frob_pow_bc`: `L_{Λ'}(F^m)[c] = algebraMap (L_Λ(F^m)[c])` for the perfect complex `PC`;
* `finite_Z1_bc`: `Z¹(Δ; Λ'[Gf])` is finite over `Λ'` once `Z¹(Δ; Λ[Gf])` is finite over `Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh hiding IsEquivariant
open MonoidAlgebra HattoriStallings TensorProduct PerfectCx Representation

section HS

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ']
  {V V' : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Module Λ' V']
  [IsScalarTower Λ Λ' V'] {G : Type} [Group G] [Fintype G]

theorem liftBaseChange_comm (f : V →ₗ[Λ] V') (d : V →ₗ[Λ] V) (d' : V' →ₗ[Λ'] V')
    (hd : ∀ x, f (d x) = d' (f x)) (u : Λ' ⊗[Λ] V) :
    f.liftBaseChange Λ' (d.baseChange Λ' u) = d' (f.liftBaseChange Λ' u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, hd, map_smul]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- **Hattori–Stallings traces under base change** along `f` with `Λ' ⊗ V ≃ V'`. -/
theorem hs_bc_of [Module.Free Λ V] [Module.Finite Λ V] [Module.Free Λ' V'] [Module.Finite Λ' V']
    {ρ : Representation Λ G V} (hρ : IsProj ρ) {ρ' : Representation Λ' G V'} {φ : V →ₗ[Λ] V}
    (hφ : IsEquivariant ρ ρ φ) (φ' : V' →ₗ[Λ'] V') (f : V →ₗ[Λ] V')
    (hb : Function.Bijective (f.liftBaseChange Λ')) (hfρ : ∀ g x, f (ρ g x) = ρ' g (f x))
    (hfφ : ∀ x, f (φ x) = φ' (f x)) (c : ConjClasses G) :
    hs ρ' φ' c = algebraMap Λ Λ' (hs ρ φ c) := by
  let e := LinearEquiv.ofBijective _ hb
  have he : IsEquivariant (repBaseChange Λ' ρ) ρ' e.toLinearMap := isEquivariant_iff.2 fun g u =>
    liftBaseChange_comm f (ρ g) (ρ' g) (hfρ g) u
  have hφ' : e.toLinearMap ∘ₗ φ.baseChange Λ' ∘ₗ e.symm.toLinearMap = φ' := LinearMap.ext fun y => by
    obtain ⟨u, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact liftBaseChange_comm f φ φ' hfφ u
  rw [← hφ', hs_conj hρ.baseChange e he hφ.baseChange]
  exact hs_baseChange hρ hφ c

end HS

section BC

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {ι : Type} [Fintype ι] (b : Module.Basis ι Λ Λ')
  {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ)
  (hI : BdryCompat Γ I ψ t h) (m : ℕ)

include b in
theorem hs_bc0p [Module.Free Λ (MonoidAlgebra Λ Gf)] [Module.Finite Λ (MonoidAlgebra Λ Gf)]
    [Module.Free Λ' (MonoidAlgebra Λ' Gf)] [Module.Finite Λ' (MonoidAlgebra Λ' Gf)] (hρ : IsProj (rRep Λ Gf))
    (c : ConjClasses Gf) :
    hs (rRep Λ' Gf) (regRep Λ' π ψ ^ m) c = algebraMap Λ Λ' (hs (rRep Λ Gf) (regRep Λ π ψ ^ m) c) :=
  hs_bc_of hρ
    (isEquivariant_pow (show IsEquivariant (rRep Λ Gf) (rRep Λ Gf) (regRep Λ π ψ) from
      fun x => LinearMap.ext fun a => (mulRight_regRep π (single x⁻¹ 1) ψ a).symm) m)
    _ (redA Λ Λ' Gf) (bij_redA b) (fun x a => redA_rRep x a)
    (intertwine_pow' _ (fun a => redA_regRep π ψ a) m) c

include b in
theorem hs_bc1p [Module.Free Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf))]
    [Module.Finite Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf))]
    [Module.Free Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf))]
    [Module.Finite Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf))] (hρ : IsProj (rho1 Λ π Γ S))
    (c : ConjClasses Gf) :
    hs (rho1 Λ' π Γ S) (frob1 (regRep Λ' π) Γ ψ t h ^ m) c =
      algebraMap Λ Λ' (hs (rho1 Λ π Γ S) (frob1 (regRep Λ π) Γ ψ t h ^ m) c) :=
  hs_bc_of hρ (isEquivariant_pow (frob1_equiv (Λ := Λ) (π := π) (Γ := Γ) (ψ := ψ) (t := t) (h := h)) m) _
    (red1 Λ Λ' π Γ) (bij_red1 b π Γ) (red1_rho1 π Γ) (intertwine_pow' _ (red1_frob π Γ ψ t h) m) c

include b in
theorem hs_bc2p [Module.Free Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s))]
    [Module.Finite Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s))]
    [Module.Free Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s))]
    [Module.Finite Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s))] (hρ : IsProj (rho2 Λ π Γ I))
    (c : ConjClasses Gf) :
    hs (rho2 Λ' π Γ I) (frob2 (regRep Λ' π) Γ I ψ t h hI ^ m) c =
      algebraMap Λ Λ' (hs (rho2 Λ π Γ I) (frob2 (regRep Λ π) Γ I ψ t h hI ^ m) c) :=
  hs_bc_of hρ (isEquivariant_pow (frob2_equiv (Λ := Λ) (π := π) (Γ := Γ) (I := I) (ψ := ψ) (t := t) (h := h) hI) m) _
    (red2 Λ Λ' π Γ I) (bij_red2 b π Γ I) (red2_rho2 π Γ I) (intertwine_pow' _ (red2_frob π Γ I ψ t h hI) m) c

include b in
/-- **Lefschetz numbers of `F^m` under free base change** (`Λ' ⊗ P_Λ ≅ P_Λ'`). -/
theorem lefschetz_frob_pow_bc [hF : ∀ i, Module.Free Λ (PC Λ π Γ I i)] [hT : ∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    [hF' : ∀ i, Module.Free Λ' (PC Λ' π Γ I i)] [hT' : ∀ i, Module.Finite Λ' (PC Λ' π Γ I i)]
    (hρ : ∀ i, IsProj (ρPC Λ π Γ I i)) (c : ConjClasses Gf) :
    lefschetz (ρPC Λ' π Γ I) 2 (fun i => frobPC Λ' π Γ I ψ t h hI i ^ m) c =
      algebraMap Λ Λ' (lefschetz (ρPC Λ π Γ I) 2 (fun i => frobPC Λ π Γ I ψ t h hI i ^ m) c) := by
  have key : ∀ i ∈ Finset.range (2 + 1), hs (ρPC Λ' π Γ I i) (frobPC Λ' π Γ I ψ t h hI i ^ m) c =
      algebraMap Λ Λ' (hs (ρPC Λ π Γ I i) (frobPC Λ π Γ I ψ t h hI i ^ m) c) := by
    intro i hi
    match i, hi with
    | 0, _ =>
      have : Module.Free Λ (MonoidAlgebra Λ Gf) := hF 0
      have : Module.Finite Λ (MonoidAlgebra Λ Gf) := hT 0
      have : Module.Free Λ' (MonoidAlgebra Λ' Gf) := hF' 0
      have : Module.Finite Λ' (MonoidAlgebra Λ' Gf) := hT' 0
      exact hs_bc0p b π ψ m (hρ 0) c
    | 1, _ =>
      have : Module.Free Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) := hF 1
      have : Module.Finite Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) := hT 1
      have : Module.Free Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf)) := hF' 1
      have : Module.Finite Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf)) := hT' 1
      exact hs_bc1p b π Γ ψ t h m (hρ 1) c
    | 2, _ =>
      have : Module.Free Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) := hF 2
      have : Module.Finite Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) := hT 2
      have : Module.Free Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s)) := hF' 2
      have : Module.Finite Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s)) := hT' 2
      exact hs_bc2p b π Γ I ψ t h hI m (hρ 2) c
    | k + 3, hk3 => exact absurd (Finset.mem_range.1 hk3) (by omega)
  simp only [lefschetz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, map_neg,
    map_one]
  exact Finset.sum_congr rfl fun i hi => by rw [key i hi]

include b in
/-- Finiteness of cocycle modules under free base change. -/
theorem finite_Z1_bc (Δ : Subgroup G) [Module.Finite Λ (Z1 (regRep Λ π) Δ)] :
    Module.Finite Λ' (Z1 (regRep Λ' π) Δ) :=
  Module.Finite.equiv (LinearEquiv.ofBijective _ (bij_redZ1 b π Δ))

end BC

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_C2_PtSumU =====
section

/-!
# S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`

For C1's arithmetic representation `ρ_G = rhoRU` on `π₁(R_fin, Fg k g)` and every auxiliary degree `rr`,
`Σ_{a ∈ U(F_{q^m})} Tr(Frob_a | G_ā)` (`a ∈ K` with `τ^m a = a`, `g(a) ≠ 0`) is a valid Lefschetz point sum.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open CurveCoh EtPi1Geo Lefschetz Polynomial Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithB1

section Gen

variable {k : Type} [Field k] [Fintype k] [DecidableEq (RatFunc k)] {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K]
  [Algebra k K] (τk : K ≃+* K)

theorem map_tau_g (hτk : ∀ z, τk z = z ^ Fintype.card k) :
    (g.map (algebraMap k K)).map (τk : K →+* K) = g.map (algebraMap k K) := by
  rw [Polynomial.map_map]
  congr 1
  ext c
  rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, hτk, ← map_pow, FiniteField.pow_card]

end Gen

end RamanujanPetersson.EtArithC2

end

end


