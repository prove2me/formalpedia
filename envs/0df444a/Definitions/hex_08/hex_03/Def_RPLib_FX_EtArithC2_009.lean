-- Prove2me | Definitions.hex_08.hex_03.Def_RPLib_FX_EtArithC2_009
-- name    : RPLib_FX_EtArithC2_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:17:03.34685+00:00
-- url     : https://prove2.me/theorems/0803238f-12cf-5cf6-acba-db463e72ed31
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 009
-- statement:
--   File 009 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
--   * `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
--   * `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
--   * `S4.Def_RP_EtPi1Punct_Fg`: S4-EtPi1Punct (a): `k(T)` as a function field over `k(x)`, `x = T + 1/g`
--   * `S4.Def_RP_EtArith_B1_FrobCp`: S4-EtArith-B1 (8) FrobCp: the Frobenius element of a closed point in `Γ_G`, and its characteristic polynomial
--   * `S4.Def_RP_EtArith_C2_JG`: S4-EtArith-C2 T4b: the pro-chart of `A'` inside the generic integral closure of `AK` (generic)
--   * `S4.Def_RP_EtArith_C1_ArU`: S4-EtArith-C1, U2 (ArU): the arithmetic representation of a lisse Weil sheaf on `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_PtU`: S4-EtArith-C2 T4 (points): the `K`-points of `U = Spec K[T]_g`
--   * `S4.Def_RP_Lefschetz_LefO`: S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)
--   * `S4.Def_RP_EtArith_C2_RfU`: S4-EtArith-C2 T4a: `k[T]_g ≃ R_fin(Fg k g)` and the `R_fin`-points of `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_PtTrU`: S4-EtArith-C2 T4d (point term): the point term of the trace formula on `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_b1.hex_c1.Def_RPLib_FX_Lisse2D_167
import Definitions.hex_6b.hex_55.Def_RPLib_FX_EtArithC2_001
import Definitions.hex_7a.hex_7b.Def_RPLib_FX_EtArithC2_002
import Definitions.hex_4d.hex_f7.Def_RPLib_FX_EtArithC2_003
import Definitions.hex_d6.hex_fa.Def_RPLib_FX_EtArithC2_004
import Definitions.hex_b6.hex_2d.Def_RPLib_FX_EtArithC2_005
import Definitions.hex_d4.hex_7f.Def_RPLib_FX_EtArithC2_006
import Definitions.hex_91.hex_1f.Def_RPLib_FX_EtArithC2_007

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 009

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

* `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
* `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
* `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
* `S4.Def_RP_EtPi1Punct_Fg`: S4-EtPi1Punct (a): `k(T)` as a function field over `k(x)`, `x = T + 1/g`
* `S4.Def_RP_EtArith_B1_FrobCp`: S4-EtArith-B1 (8) FrobCp: the Frobenius element of a closed point in `Γ_G`, and its characteristic polynomial
* `S4.Def_RP_EtArith_C2_JG`: S4-EtArith-C2 T4b: the pro-chart of `A'` inside the generic integral closure of `AK` (generic)
* `S4.Def_RP_EtArith_C1_ArU`: S4-EtArith-C1, U2 (ArU): the arithmetic representation of a lisse Weil sheaf on `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_PtU`: S4-EtArith-C2 T4 (points): the `K`-points of `U = Spec K[T]_g`
* `S4.Def_RP_Lefschetz_LefO`: S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)
* `S4.Def_RP_EtArith_C2_RfU`: S4-EtArith-C2 T4a: `k[T]_g ≃ R_fin(Fg k g)` and the `R_fin`-points of `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_PtTrU`: S4-EtArith-C2 T4d (point term): the point term of the trace formula on `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
-/

set_option autoImplicit false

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

instance isIso_stkT (s : Spec (CommRingCat.of K) ⟶ Y) : IsIso (stkT τ σ W s) := by
  have := isIso_mvSq_σ τ σ s
  have := isIso_stalkTr (Λ := Λ) (mvSq τ σ s) W.G
  unfold stkT
  infer_instance

instance isIso_orbT (i : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) : IsIso (orbT τ σ W i s) := by
  induction i generalizing s with
  | zero => rw [orbT_zero]; infer_instance
  | succ i ih => rw [orbT_succ]; have := ih (movePt (sigK τ) σ s); infer_instance

instance isIso_arithPt (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    IsIso (arithPt τ σ W r s h) := by
  unfold arithPt
  infer_instance

/-- **`Λ`-linear arithmetic Frobenius** at a point over `F_(q^r)`. -/
def arithPtL (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    ((kPt s).stalkF Λ).obj W.G ≃ₗ[Λ] ((kPt s).stalkF Λ).obj W.G :=
  (asIso (arithPt τ σ W r s h)).toLinearEquiv

/-- **`Λ`-linear geometric Frobenius** at a point over `F_(q^r)`. -/
def frobPtL (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    ((kPt s).stalkF Λ).obj W.G ≃ₗ[Λ] ((kPt s).stalkF Λ).obj W.G :=
  (arithPtL τ σ W r s h).symm

theorem arithPtL_apply (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s)
    (v : ((kPt s).stalkF Λ).obj W.G) : arithPtL τ σ W r s h v = (arithPt τ σ W r s h).hom v := rfl

end RamanujanPetersson.EtArithP

end

end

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

variable {Λ}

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

section Pi1

end Pi1

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_EtPi1Punct_Fg =====
section

/-!
# S4-EtPi1Punct (a): `k(T)` as a function field over `k(x)`, `x = T + 1/g`

* `x0 g = T + 1/g` (transcendental, `ν∞(x0) = exp 1` for every `g`, including `g = 0`);
* `Fg k g`: a type synonym of `k(T)` with `Algebra (RatFunc k) (Fg k g)` given by `x ↦ x0 g`
  (`phi`), the tower `k → k[x] → k(x) → Fg`, `FunctionField k (Fg k g)` and separability over `k(x)`
  (`X` is a simple root of `g(Y)(x0 - Y) - 1`, because `g' ≠ g²`).
-/

set_option autoImplicit false

noncomputable section

open Polynomial WithZero

namespace RamanujanPetersson.EtPi1Punct

open RamanujanPetersson.EtPi1Geo Places

section X0

end X0

namespace Fg

end Fg

section Sep

variable {k : Type} [Field k]

theorem isSeparable_X_adjoin_x0 (g : k[X]) :
    IsSeparable (IntermediateField.adjoin k {x0 g}) (RatFunc.X : RatFunc k) := by
  by_cases hg : g = 0
  · have e : (RatFunc.X : RatFunc k) = algebraMap (IntermediateField.adjoin k {x0 g}) (RatFunc k)
        (IntermediateField.AdjoinSimple.gen k (x0 g)) := by
      rw [IntermediateField.AdjoinSimple.algebraMap_gen, x0, hg, map_zero, inv_zero, add_zero]
    rw [e]
    exact isSeparable_algebraMap _
  · exact isSeparable_of_aeval_derivative (aeval_polyX0 hg) (aeval_derivative_polyX0 hg)

theorem isSeparable_adjoin_x0 (g : k[X]) :
    Algebra.IsSeparable (IntermediateField.adjoin k {x0 g}) (RatFunc k) := by
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).2 (isSeparable_X_adjoin_x0 g)
  exact AlgEquiv.Algebra.isSeparable (RatFunc.IntermediateField.adjoinXEquiv _)

instance (g : k[X]) : Algebra.IsSeparable (RatFunc k) (Fg k g) := by
  have := isSeparable_adjoin_x0 g
  exact Algebra.IsSeparable.of_equiv_equiv _ _ (Fg.he k g)

end Sep

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtArith_B1_FrobCp =====
section

/-!
# S4-EtArith-B1 (8) FrobCp: the Frobenius element of a closed point in `Γ_G`, and its characteristic polynomial

For a lisse Weil sheaf `(G, φ)` on `Spec A` and a `k`-point `x` over `F_(q^r)` (orbit points separable with closed
centres), `spKL x : G_{kPt x} ≃ G_η̄` is the specialization isomorphism. Transporting EtArith-P's stalk Frobenius
along it gives the Frobenius element `Frob_x ∈ GL(G_η̄)`:
* `spKL_conj_arithPt`: `spKL.conj (arithPtL r x) = h · Φ_η^r` with `h ∈ Γ_geo` (so `Frob_x ∈ Φ_η^r Γ_geo`);
* `frobUnit_mem_GamG`: this element lies in `Γ_G`;
* `spKL_conj_frobPt`: the geometric Frobenius goes to `(h · Φ_η^r)⁻¹`;
* `charpoly_frobUnit`, `charpoly_frobUnit_inv`: the characteristic polynomials agree with those of EtArith-P's
  arithmetic / geometric stalk Frobenius (finite free stalks).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

/-- **The specialization isomorphism** `G_{kPt x} ≃ G_η̄` of a lisse sheaf. -/
def spKL (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (hx : PtSep x)
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) :
    ((EtArithA.kPt x).stalkF Λ).obj G ≃ₗ[Λ] stalk Λ G (genPt A) :=
  ((kPtStalkIso Λ x hx).app G).symm.toLinearEquiv.trans (spIso k A (ptCtr x) hc G (hG.lisseAt _))

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C2_JG =====
section

/-!
# S4-EtArith-C2 T4b: the pro-chart of `A'` inside the generic integral closure of `AK` (generic)

For B1's generic Sig layer (`A' ⊆ F`, `AK ⊆ FK` with `ι : K_U(AK) ≃ K_U(A')`, EtPi1Geo's `iota`/`cmp`):
`jG = sepE ∘ genEmb ∘ ι⁻¹ : K_U(A') → Ω_genS(AK)` and its restriction
`jBG : proChart A' → B = integralClosure AK Ω_genS`, with
* `jBG_alg`: on `A'` it is `A' → AK → B`;
* `jBG_cmp`: `jBG (cmp(g) • b) = galB (conj g) (jBG b)` for `g ∈ Gal(η)` (through `genToPi1`);
* `jBG_phi`: `jBG (φ • b) = twB (jBG b)` for any `s = ι⁻¹ ∘ φ ∘ ι` (`twB` = `τ̃⁻¹` on `B`, `τ̃ = tauS s`).
This is B1's `CurvD` (`jA1`, `jB`) for an arbitrary instance of the Sig layer (used for `U = A¹ ∖ Z(g)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithC2

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtArithB1

variable (p : ℕ) [Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK] [IsDomain AK] [IsFractionRing AK FK]
  (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})

theorem jBG_phi (φ : Pi1 A' F) (s : maxUnram AK FK ≃+* maxUnram AK FK)
    (hsφ : ∀ y, s y = (iota p A' F FK AK hgen).symm (φ (iota p A' F FK AK hgen y))) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, s (algebraMap FK (maxUnram AK FK) c) = algebraMap FK (maxUnram AK FK) (τK c))
    (τA : AK ≃+* AK) (hτ : ∀ a : AK, τK (algebraMap AK FK a) = algebraMap AK FK (τA a)) (b : proChart A' F A') :
    jBG p A' F FK AK hgen (φ • b) = twB τA (tauS AK FK s τK hs) (tauS_alg AK FK τA s τK hs hτ)
      (jBG p A' F FK AK hgen b) :=
  Subtype.ext (by rw [twB_coe]; exact jG_phi p A' F FK AK hgen φ s hsφ τK hs b)

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C1_ArU =====
section

/-!
# S4-EtArith-C1, U2 (ArU): the arithmetic representation of a lisse Weil sheaf on `U = A¹ ∖ Z(g)`

For a lisse Weil sheaf `(G, φ_G)` on `U = Spec K[T]_G` (finite `Λ`), with the Weil structure taken along
`σ̃ = sigTU φ` for a Frobenius lift `φ ∈ π₁(R_fin, Fg k g)` (B1's generic `ExtG` at `cmpG`):
* **`rhoArU`** `: π₁(R_fin, Fg k g) →* GL(G_η̄)`, `rhoArU_cmp` (`ρ ∘ cmpG = ρ_geo`), `rhoArU_phi` (`ρ(φ) = Φ_η`),
  `isOpen_ker_rhoArU`;
* **`rhoRU`** (as a `Representation`), `rhoRU_phiU`, **`rhoRU_comp`** (`rhoRU ∘ phiU = fibRep`),
  **`rhoRU_Psi`** (`rhoRU φ = Φ_η`);
* **`hα_U`**: `eTopU (Ad(σ̃)⁻¹ x) = φ⁻¹ (eTopU x) φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithB1
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.EtPi1Punct RamanujanPetersson.Lefschetz Polynomial Places

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)] {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K] (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK] [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)] (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ) (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK) (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a)) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g)))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

include p hφ in
theorem degU (M : ℕ) (n : ℤ) (hM : 0 < M) (h : φ ^ n ∈ ExtF.OM (Rfin k (Fg k g)) (Fg k g) k M) :
    (M : ℤ) ∣ n := by
  obtain ⟨e, -, he⟩ := FiniteField.card k p
  have := charP_Fg (g := g) p
  exact ExtF.deg_dvd (Rfin k (Fg k g)) (Fg k g) k p e.pos he hφ M n hM h

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C2_PtU =====
section

/-!
# S4-EtArith-C2 T4 (points): the `K`-points of `U = Spec K[T]_g`

For `a : K` with `g(a) ≠ 0`, `ptU a : Spec K ⟶ U` (evaluation at `a`) is a section of `U ⟶ Spec K`, so it is a
separable point with closed centre; for `τA` on `K[T]_g` acting coefficientwise by `τ` (`τ` fixes the coefficients of
`g`), the `σ`-move of `ptU a` is `ptU (τ a)`, hence `IsPtOver r (ptU a) ↔ τ^r a = a`. These are the side conditions
`hS`, `hC` of the Frobenius-word construction on `U`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open Polynomial RamanujanPetersson.EtPi1Punct RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K] (g : k[X])

theorem ptU_section (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) :
    ptU g a ha ≫ Spec.map (CommRingCat.ofHom (algebraMap K (AK K g))) = 𝟙 _ := by
  have h : (evU g a ha).comp (algebraMap K (AK K g)) = RingHom.id K := RingHom.ext fun c => evU_algK g a ha c
  rw [ptU, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  exact Spec.map_id _

theorem isClosed_ptCtr_ptU (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) :
    IsClosed ({(ptU g a ha).base (IsLocalRing.closedPoint K)} : Set (Spec (CommRingCat.of (AK K g)))) := by
  have hs : Function.Surjective (evU g a ha) := fun c => ⟨algebraMap K (AK K g) c, evU_algK g a ha c⟩
  have hm : (Ideal.comap (evU g a ha) (IsLocalRing.maximalIdeal K)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hs
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm

theorem ptSep_ptU [IsSepClosed K] (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) : PtSep (ptU g a ha) :=
  ptSep_of_section (ptU g a ha) _ (ptU_section g a ha)

variable (τ : K ≃+* K) (τA : AK K g ≃+* AK K g)
  (hτA : ∀ P : K[X], τA (algebraMap K[X] (AK K g) P) = algebraMap K[X] (AK K g) (P.map (τ : K →+* K)))
  (hτg : (g.map (algebraMap k K)).map (τ : K →+* K) = g.map (algebraMap k K))

include hτA hτg in
theorem movePt_iterate_ptU (n : ℕ) (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) :
    (movePt (sigK τ) (specAut τA))^[n] (ptU g a ha) = ptU g ((τ : K → K)^[n] a) (evalG_iter g τ hτg ha n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, movePt_ptU g τ τA hτA hτg]
    exact ptU_congr g (Function.iterate_succ_apply' _ n a).symm _ _

include hτA hτg in
/-- `ptU a` lies over `F_(q^r)` iff `τ^r a = a`. -/
theorem isPtOver_ptU (r : ℕ) (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) :
    IsPtOver (sigK τ) (specAut τA) r (ptU g a ha) ↔ (τ : K → K)^[r] a = a := by
  change (movePt (sigK τ) (specAut τA))^[r] (ptU g a ha) = ptU g a ha ↔ _
  rw [movePt_iterate_ptU g τ τA hτA hτg]
  exact ⟨fun h' => ptU_injective g _ ha h', fun h' => ptU_congr g h' _ _⟩

include hτA hτg in
theorem orbitPt_ptU (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) (j : ℕ) :
    orbitPt (sigK τ) (specAut τA) (ptU g a ha) j = ptU g ((τ : K → K)^[j] a) (evalG_iter g τ hτg ha j) :=
  movePt_iterate_ptU g τ τA hτA hτg j a ha

include hτA hτg in
theorem ptSep_orbit_ptU [IsSepClosed K] (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) (j : ℕ) :
    PtSep (orbitPt (sigK τ) (specAut τA) (ptU g a ha) j) := by
  rw [orbitPt_ptU g τ τA hτA hτg]
  exact ptSep_ptU g _ _

include hτA hτg in
theorem isClosed_orbit_ptU [IsSepClosed K] (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) (j : ℕ) :
    IsClosed ({ptCtr (orbitPt (sigK τ) (specAut τA) (ptU g a ha) j)} : Set (Spec (CommRingCat.of (AK K g)))) := by
  rw [orbitPt_ptU g τ τA hτA hτg]
  exact isClosed_ptCtr_ptU g _ _

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_Lefschetz_LefO =====
section

/-!
# S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)

`Λ` is a finite local ring, free of finite rank over `ℤ/l^n`, whose maximal ideal is principal, `(ϖ)` with `ϖ` of exact
nilpotency index `a` (for `O` a DVR finite free over `ℤ_l`: `Λ = O/l^n`, `a = e n`).
* `charP_residue_of_cast`: the residue field of a local ring killed by `l^N` has characteristic `l`;
* `cone_free_O`: the cone terms `K¹(M)`, `K²(M)` are free and finite over `Λ` for free finite `M`;
* **`lefschetz_main_O`**: `Tr(F^m | M) - Tr(F^m | K¹(M)) + Tr(F^m | K²(M)) = Σ_{u ∈ U(𝔽_{q^m})} Tr(τ(π F_u)⁻¹ | M)`
  over `Λ`: the Lefschetz numbers over `Λ` are those over `ℤ/l^n` (`lefschetz_frob_pow_bc`), i.e. point counts
  (`lefschetz_count_main`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue

section O

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **The trace formula over `Λ`** (`Λ` free over `ℤ/l^n`, local with principal maximal ideal; e.g. `O/l^n`). -/
theorem lefschetz_main_O (l n k : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ] [Algebra (ZMod (l ^ n)) Λ]
    [Module.Free (ZMod (l ^ n)) Λ] [Module.Finite (ZMod (l ^ n)) Λ]
    {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {a : ℕ} (ha : ϖ ^ a = 0) (ha' : ∀ b < a, ϖ ^ b ≠ 0)
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] [Fintype (ConjClasses Gf)] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
    [Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π)]
    [∀ s, Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s).map π)]
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    (hkv : (Fintype.card Gf).factorization l ≤ k)
    {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] [Module.Free Λ M] [Module.Finite Λ M]
    (τ : Representation Λ Gf M)
    {m : ℕ} (hm : 0 < m) {r : ℕ} (hmr : m * Fintype.card Gf ∣ r) (hQ : 1 < p ^ (e * r))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω) (hFr : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m))
    (ιS : kStar (Rfin Fq K) K hq r →+* Ω) (S : Finset (Rfin Fq K →+* Ω))
    (hS : ∀ u, u ∈ S ↔ (u.comp (algebraMap Fq (Rfin Fq K)) = ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq r)) ∧
      Fr.comp u = u))
    (Fu : (Rfin Fq K →+* Ω) → Pi1 (Rfin Fq K) K)
    (hFu : ∀ u ∈ S, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω,
      w.comp (algebraMap (Rfin Fq K) _) = u ∧ (∀ b, w (Fu u • b) = Fr (w b)) ∧
        ∀ x, w (incStar (Rfin Fq K) K hq r hQ x) = ιS x) :
    LinearMap.trace Λ M (τ (π φ⁻¹) ^ m) -
        LinearMap.trace Λ _ (frob1 (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq)) φ⁻¹
          (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) ^ m) +
        LinearMap.trace Λ _ (frob2 (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq))
          (bdryInf Fq K).inertia φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹)
          (trueCompat (bdryInf Fq K) φ⁻¹) ^ m) =
      ∑ u ∈ S, LinearMap.trace Λ M (τ (π (Fu u))⁻¹) := by
  classical
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : IsLocalRing (ZMod (l ^ n)) := isLocalRing_zmod_pow l n hl hn
  haveI : CharP (IsLocalRing.ResidueField (ZMod (l ^ n))) l := charP_residue_zmod l n hn
  have hΛn : ((l ^ n : ℕ) : ZMod (l ^ n)) = 0 := ZMod.natCast_self _
  have hΛ : ((l ^ n : ℕ) : Λ) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (l ^ n)) Λ), hΛn, map_zero]
  haveI : CharP (IsLocalRing.ResidueField Λ) l := charP_residue_of_cast hΛ
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  have hall' := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU
    (ZMod (l ^ n)) n
  have hallI' : ∀ s, H2All (ZMod (l ^ n)) (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l n :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s (ZMod (l ^ n)) n
  have hall := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU Λ n
  have hallI : ∀ s, H2All Λ (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l n :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s Λ n
  haveI := finite_Z1_regRep_geo Fq K hq he l n rfl hlq hM hMU π hπM
  haveI := fun s => finite_Z1_regRep_inertia Fq K hq he l n rfl hlq hM hMU π hπM s
  let b := Module.Free.chooseBasis (ZMod (l ^ n)) Λ
  haveI := finite_Z1_bc b π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
  haveI := fun s => finite_Z1_bc b π (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s)
  obtain ⟨P⟩ : Nonempty (Sylow l Gf) := inferInstance
  letI : Fintype (P : Subgroup Gf) := Fintype.ofFinite _
  have hρ0 := isProj_ρPC_of_sylow π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    (zmod_maximalIdeal_eq l n hn) (zmod_l_pow_eq_zero l n) (fun _ h => zmod_l_pow_ne_zero l n h)
    hΛn hall' hallI' hπ (P : Subgroup Gf) P.isPGroup' P.not_dvd_index
  have hρΛ := isProj_ρPC_of_sylow π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    hϖ ha ha' hΛ hall hallI hπ (P : Subgroup Gf) P.isPGroup' P.not_dvd_index
  have hPC0 := pc_free_finite π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    (zmod_maximalIdeal_eq l n hn) (zmod_l_pow_eq_zero l n) (fun _ h => zmod_l_pow_ne_zero l n h)
    hΛn hall' hallI' hπ
  have hPCΛ := pc_free_finite π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    hϖ ha ha' hΛ hall hallI hπ
  haveI := hPC0.1
  haveI := hPC0.2
  haveI := hPCΛ.1
  haveI := hPCΛ.2
  have H := lefschetz_frob_pow π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
    (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) τ hΛ hall hallI hπ m hρΛ
  refine H.trans ((sum_class_ptCount S (fun u => π (Fu u)) _ (fun γ => ?_) _).trans
    (Finset.sum_congr rfl fun u _ => ?_))
  · rw [lefschetz_frob_pow_bc b π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
      (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) m hρ0
      (ConjClasses.mk γ),
      lefschetz_count_main Fq K hq he l n k hn hlq hM hMU π hπM hπ hφ hkv hm hmr hQ Fr hFr ιS S hS Fu hFu γ,
      map_natCast]
  · rw [twChar_mk (isEquivariant_id (ρ := τ)), LinearMap.comp_id]

end O

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_C2_RfU =====
section

/-!
# S4-EtArith-C2 T4a: `k[T]_g ≃ R_fin(Fg k g)` and the `R_fin`-points of `U = A¹ ∖ Z(g)`

`rhoR hg : k[T]_g → R_fin(Fg k g)` (S4-EtPi1Punct) is bijective (`k[T]_g` is integrally closed and `R_fin` is
integral over it). Hence a ring map `u : R_fin → Ω` that is the structure map on `k` is `uU a` for
`a = u(T)` with `g(a) ≠ 0`; `iotaSU` embeds the constants `kStar` into an algebraically closed `Ω`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithC2

open Polynomial Places Lefschetz RamanujanPetersson.EtPi1Punct

variable {k : Type} [Field k] [Fintype k] [DecidableEq (RatFunc k)] {g : k[X]} (hg : g ≠ 0)

variable {Ω : Type} [Field Ω] [Algebra k Ω]

variable {p e : ℕ} [Fact p.Prime] [CharP (Fg k g) p] (hq : Fintype.card k = p ^ e) [IsAlgClosed Ω]

/-- A `k`-algebra embedding of the constants `kStar` of `Fg k g` into `Ω`. -/
def iotaSU (r : ℕ) (hQ : 1 < p ^ (e * r)) : kStar (Rfin k (Fg k g)) (Fg k g) hq r →ₐ[k] Ω :=
  haveI := finite_kStar (Rfin k (Fg k g)) (Fg k g) hq r hQ
  IsAlgClosed.lift (R := k) (S := kStar (Rfin k (Fg k g)) (Fg k g) hq r) (M := Ω)

theorem iotaSU_compat (r : ℕ) (hQ : 1 < p ^ (e * r)) :
    (iotaSU hq r hQ : kStar (Rfin k (Fg k g)) (Fg k g) hq r →ₐ[k] Ω).toRingHom.comp
      (algebraMap k (kStar (Rfin k (Fg k g)) (Fg k g) hq r)) = algebraMap k Ω :=
  (iotaSU hq r hQ).comp_algebraMap

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C2_PtTrU =====
section

/-!
# S4-EtArith-C2 T4d (point term): the point term of the trace formula on `U = A¹ ∖ Z(g)`

For `a : K` with `g(a) ≠ 0` and `τ^m a = a` (a point of `U(𝔽_{q^m})`) and any Frobenius element `F ∈ π₁(R_fin)` at
a point `u` of `R_fin` over `placeU (ptU a)`: `Tr(ρ_G(F)⁻¹ | G_η̄) = Tr(Frob_a | G_ā)` (`frobPtL`), from
`isConj_rhoArU_of_isFrobPt` with the side conditions of `PtU`. Also `placeU (ptU a)` is evaluation at `a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct
  RamanujanPetersson.EtArithC1

theorem placeU_ptU {k : Type} [Field k] [Fintype k] [DecidableEq (RatFunc k)] {g : k[X]} {K : Type} [Field K] [Algebra k K] (a : K)
    (ha : (g.map (algebraMap k K)).eval a ≠ 0) :
    placeU K (ptU g a ha) = IsLocalization.Away.lift g (isUnit_evalG ha) := by
  letI := algLA K g
  refine IsLocalization.ringHom_ext (Submonoid.powers g) (Polynomial.ringHom_ext (fun c => ?_) ?_)
  · simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
    rw [placeU, RingHom.comp_apply, algLA_algebraMap]
    simp [pre, ptU, evU_alg]
  · simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
    rw [placeU, RingHom.comp_apply, algLA_algebraMap]
    simp [pre, ptU, evU_alg]

end RamanujanPetersson.EtArithC2

end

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
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithP
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct RamanujanPetersson.EtArithC1

section Gen

end Gen

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)] {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K] (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK] [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)] (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ) (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK) (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a)) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g)))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G) (τk : K ≃+* K)

open Classical in
/-- **The point term on `U`** `Tr(Frob_a | G_ā)` at `a ∈ U(F_{q^m})` (`0` off `U(F_{q^m})`). -/
def ptTrU (m : ℕ) (a : K) : Λ :=
  if ha : (g.map (algebraMap k K)).eval a ≠ 0 then
    if h : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) m (ptU g a ha) then
      LinearMap.trace Λ _ ((frobPtL τk (EtArithA.specAut τA) ⟨G, φG⟩ m (ptU g a ha) h : _ ≃ₗ[Λ] _) :
        Module.End Λ (((EtArithA.kPt (ptU g a ha)).stalkF Λ).obj G))
    else 0
  else 0

end RamanujanPetersson.EtArithC2

end

end


