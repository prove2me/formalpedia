-- Prove2me | Definitions.hex_fb.hex_1d.Def_RPLib_FX_EtArithB1_002
-- name    : RPLib_FX_EtArithB1_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:48:40.581818+00:00
-- url     : https://prove2.me/theorems/fb1d760e-4daf-5d77-b5ab-3177817c39dd
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 002
-- statement:
--   File 002 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_StkIso`: S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares
--   * `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
--   * `S4.Def_RP_EtLpsi_PtAut`: S4-EtLpsi, part 2: stalks of a pullback are equivariant
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
--   * `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
--   * `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
--   * `S4.Def_RP_EtPi1Geo_DescH`: S4-EtPi1Geo, G3a (DescH): helpers for the descent of unramified extensions
--   * `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
--   * `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
--   * `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
--   * `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
--   * `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
--   * `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
--   * `S4.Def_RP_EtArith_B1_ExtG`: S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)
--   * `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
--   * `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
--   * `S4.Def_RP_Lefschetz_PtTorsor`: S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor
--   * `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
--   * `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
--   * `S4.Def_RP_EtArith_B1_CurvE`: S4-EtArith-B1 (8) Curve, step C5: agreement with the Frobenius elements at places (`A¹`)
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_58.hex_29.Def_RPLib_FX_EtArithP_001
import Definitions.hex_10.hex_39.Def_RPLib_FX_EtLpsi_001

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 002

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_StkIso`: S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares
* `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
* `S4.Def_RP_EtLpsi_PtAut`: S4-EtLpsi, part 2: stalks of a pullback are equivariant
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
* `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
* `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
* `S4.Def_RP_EtPi1Geo_DescH`: S4-EtPi1Geo, G3a (DescH): helpers for the descent of unramified extensions
* `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
* `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
* `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
* `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
* `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
* `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
* `S4.Def_RP_EtArith_B1_ExtG`: S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)
* `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
* `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
* `S4.Def_RP_Lefschetz_PtTorsor`: S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor
* `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
* `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
* `S4.Def_RP_EtArith_B1_CurvE`: S4-EtArith-B1 (8) Curve, step C5: agreement with the Frobenius elements at places (`A¹`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_StkIso =====
section

/-!
# S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares

S4-EtPBC-C1's `ptMor s t σ hσ : t.point ⟶ s.point` and `stalkMor s t σ hσ = (ptMor ..).sheafFiber` are
functorial in `σ`:

* `ptMor_comp`, `ptMor_id`; `stalkMor_comp`, `stalkMor_id`, `stalkMor_congr`;
* `isIso_stalkMor`: `stalkMor` is an isomorphism when `σ` is;
* `isIso_stalkTr`: the stalk transport `SqMor.stalkTr` along a morphism of squares whose `σ` is an isomorphism
  is an isomorphism (e.g. `EtArithA.sigSqMor`, where `σ = σ_K(τ)`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

section Pt

variable {S : Scheme.{u}} (s t w : GeomPt S)

theorem ptMor_id : ptMor s s (𝟙 _) (Category.id_comp _) = 𝟙 s.point := by
  apply GrothendieckTopology.Point.hom_ext
  rw [GrothendieckTopology.Point.id_hom]
  unfold ptMor
  dsimp only
  have h : (Over.homMk (𝟙 (Spec (CommRingCat.of s.Ω))) (Category.id_comp _) :
      Over.mk s.pt ⟶ Over.mk s.pt) = 𝟙 _ := Over.OverMorphism.ext rfl
  simp only [h, op_id]
  rfl

variable (Λ : Type u) [CommRing Λ]

theorem stalkMor_id : stalkMor s s (𝟙 _) (Category.id_comp _) Λ = 𝟙 _ := by
  unfold stalkMor
  rw [ptMor_id, GrothendieckTopology.Point.Hom.sheafFiber_id]
  rfl

end Pt

section Sq

end Sq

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

theorem isIso_mvSq_σ (s : Spec (CommRingCat.of K) ⟶ Y) : IsIso (mvSq τ σ s).σ := by
  change IsIso (sigK τ).hom
  infer_instance

variable (W : WeilSh Λ σ)

/-- Transport between the stalks at equal points. -/
def stkEq {s t : Spec (CommRingCat.of K) ⟶ Y} (h : s = t) :
    ((kPt s).stalkF Λ).obj W.G ⟶ ((kPt t).stalkF Λ).obj W.G :=
  eqToHom (by rw [h])

instance isIso_stkEq {s t : Spec (CommRingCat.of K) ⟶ Y} (h : s = t) : IsIso (stkEq σ W h) := by
  unfold stkEq
  infer_instance

theorem stkEq_rfl (s : Spec (CommRingCat.of K) ⟶ Y) : stkEq σ W (rfl : s = s) = 𝟙 _ := rfl

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtLpsi_PtAut =====
section

/-!
# S4-EtLpsi, part 2: stalks of a pullback are equivariant

For `f : X ⟶ Y`, a geometric point `s` of `X` and an automorphism `τ` of `Spec Ω` over `X` (hence over `Y` through
`s ≫ f`), the stalk isomorphism `pullStalkIso : (f^*F)_s ≅ F_(s ≫ f)` intertwines the two actions of `τ`
(**`stalkAut_pullStalkIso`**). Proof: on fibres, `fiberMapIso` is the adjunction bijection of
`Over.map f ⊣ Over.pullback f`, natural in the source (`fiberMapIso_hom_autHom`); on germs, `pullStalkIso_germ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X)

/-- **`pullStalkIso` is equivariant** (morphism form). -/
theorem stalkAut_pullStalkIso {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (F : EtSh Λ Y) :
    (s.stalkAut Λ τ hτ).app ((pull f Λ).obj F) ≫ (pullStalkIso f Λ s).hom.app F =
      (pullStalkIso f Λ s).hom.app F ≫ ((s.map f).stalkAut Λ τ (map_aut f s hτ)).app F :=
  ModuleCat.hom_ext (LinearMap.ext fun x => stalkAut_pullStalkIso_apply f s hτ F x)

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtArith_B1_SpTwA =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres

For `τA : A ≃+* A` with Frobenius lift `s̃` (FibSig's `sLift`) and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}` (so `σ(t̄₂) = t̄₁ ∘ Spec θ`, `σ = Spec τA`):
* `tauS`: the transport of `s̃⁻¹` to `Ω_genS` (`tauS_alg`: `τA⁻¹`-semilinear);
* `spEta_left`: the lift of a specialized fibre point is `Spec(sepE⁻¹) ≫ genL`;
* **`fib_tw`**: there is `g ∈ Gal(η)` with `sp_{t₂}(σ^*(θ ≫ a)) = σ^*(s̃ ≫ g ≫ sp_{t₁} a)` for every fibre point `a`
  of every étale `W` (the fibre form of `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.GenFrac

section Tau

end Tau

/-- Cancel `Spec e` on the left. -/
theorem specMap_cancel {Ω : Type} [CommRing Ω] (e : Ω ≃+* Ω) {Z : Scheme.{0}} {f g : Spec (CommRingCat.of Ω) ⟶ Z}
    (h : Spec.map (CommRingCat.ofHom (e : Ω →+* Ω)) ≫ f = g) :
    f = Spec.map (CommRingCat.ofHom (e.symm : Ω →+* Ω)) ≫ g := by
  have hid : CommRingCat.ofHom (e : Ω →+* Ω) ≫ CommRingCat.ofHom (e.symm : Ω →+* Ω) = 𝟙 _ := by
    ext x
    simp
  rw [← h, ← Category.assoc, ← Spec.map_comp, hid, Spec.map_id, Category.id_comp]

section Conj

end Conj

section Pts

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtPi1Geo_Gen =====
section

/-!
# S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial

* `exists_isConst_gen`: finitely many constants `x` (`IsConst p x`) of a field of characteristic `p` are `0` or
  powers of ONE constant `ζ` (the constants of a common level form a finite field, whose unit group is cyclic).
* `exists_const_of_finset`: if `FK` is generated over `F` by its constants, finitely many elements of `FK` lie in
  `F⟮ζ⟯` for one constant `ζ`.
* `eval_mem_of_coeff_mem`, `sub_mem_of_eval_map`: `τ x - x ∈ Q` for `x = f(ζ)`, `τ ζ = ζ`, `f` over a subring on
  which `τ` acts through an inertia element.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section Gen

theorem pow_pow_mul_eq_self {L : Type} [Monoid L] {x : L} {q n : ℕ} (h : x ^ q ^ n = x) (k : ℕ) :
    x ^ q ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

end Gen

section Eval

variable {B B' : Type} [CommRing B] [CommRing B']

theorem eval_mem_of_coeff_mem (I : Ideal B) (g : B[X]) (h : ∀ n, g.coeff n ∈ I) (z : B) : g.eval z ∈ I := by
  rw [eval_eq_sum, sum_def]
  exact I.sum_mem fun n _ => I.mul_mem_right _ (h n)

/-- `τ (f(z)) - f(z) ∈ Q` when `τ` fixes `z` and acts on the coefficients (through `ι'`) by an inertia element. -/
theorem sub_mem_of_eval_map (ι' : B' →+* B) (τ : B →+* B) (s : B' →+* B') (hcomm : ∀ b, τ (ι' b) = ι' (s b))
    (Q : Ideal B) (hs : ∀ b, ι' (s b - b) ∈ Q) (f : B'[X]) (z : B) (hz : τ z = z) :
    τ ((f.map ι').eval z) - (f.map ι').eval z ∈ Q := by
  have h1 : τ.comp ι' = ι'.comp s := RingHom.ext hcomm
  rw [eval_map, hom_eval₂, h1, hz, ← eval₂_map, ← eval₂_sub, ← eval_map]
  refine eval_mem_of_coeff_mem Q _ (fun n => ?_) z
  rw [coeff_map, coeff_sub, coeff_map]
  exact hs _

end Eval

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Disc =====
section

/-!
# S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures

`ζ` with `ζ ^ p ^ n = ζ` (a "constant") over a field `L'` of characteristic `p`, `R ⊆ L'` integrally closed with
fraction field `L'`: every `x ∈ L'⟮ζ⟯` integral over `R` lies in `R[ζ]` (**`mem_adjoin_of_pow_eq_self`**).
The discriminant of the power basis of `ζ` is a nonzero constant (`discr_pow_eq_self`), hence a unit of `R`, and
`Algebra.discr_mul_isIntegral_mem_adjoin` applies.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField

noncomputable section

section Disc

variable {L' Ω : Type} [Field L'] [Field Ω] [Algebra L' Ω] (p : ℕ) [hp : Fact p.Prime] [CharP L' p]

theorem isIntegral_of_pow_eq_self {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ} (hn : 0 < n)
    {ζ : S} (hζ : ζ ^ p ^ n = ζ) : IsIntegral R ζ := by
  have h1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  refine ⟨X ^ p ^ n - X, monic_X_pow_sub (lt_of_le_of_lt degree_X_le (by exact_mod_cast h1)), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_X, hζ, sub_self]

theorem discr_pow_eq_self {ζ : Ω} {n : ℕ} (hζ : ζ ^ p ^ n = ζ) (hi : IsIntegral L' ζ)
    [Algebra.IsSeparable L' L'⟮ζ⟯] :
    Algebra.discr L' (adjoin.powerBasis hi).basis ^ p ^ n = Algebra.discr L' (adjoin.powerBasis hi).basis := by
  set pb := adjoin.powerBasis hi
  have : CharP (AlgebraicClosure L') p := charP_of_injective_algebraMap (algebraMap L' _).injective p
  have : FiniteDimensional L' L'⟮ζ⟯ := adjoin.finiteDimensional hi
  have hc : Fintype.card (L'⟮ζ⟯ →ₐ[L'] AlgebraicClosure L') = pb.dim := by
    rw [AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (L'⟮ζ⟯ →ₐ[L'] AlgebraicClosure L') := (Fintype.equivFinOfCardEq hc).symm
  have hd := Algebra.discr_powerBasis_eq_prod L' (AlgebraicClosure L') pb e
  have hg : pb.gen ^ p ^ n = pb.gen := by
    apply Subtype.ext
    rw [adjoin.powerBasis_gen]
    simpa using hζ
  have hfix : ∀ i, iterateFrobenius (AlgebraicClosure L') p n (e i pb.gen) = e i pb.gen := fun i => by
    rw [iterateFrobenius_def, ← map_pow, hg]
  apply (algebraMap L' (AlgebraicClosure L')).injective
  rw [map_pow, ← iterateFrobenius_def (R := AlgebraicClosure L') p n, hd, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, map_sub, hfix, hfix]

end Disc

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrExt =====
section

/-!
# S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`

Easy direction of "`K_U` is the maximal unramified extension of `E` too": for `E ≤ M` with `M` unramified finite
Galois over `K`, `M` viewed over `E` (`IntermediateField.extendScalars h`) is unramified finite Galois over `E`
(`unrIn_extendScalars`): `Gal(M/E) → Gal(M/K)` is injective and maps inertia into inertia (`mem_inertia_comap`,
`inertia_eq_bot_of_injective`). Hence every point of `K_U` lies in an `E`-unramified finite Galois subextension
(`exists_unrIn_of_mem`), when `E ⊆ K_U` is finite over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section InertiaHom

variable {G G' B B' : Type} [Group G] [Group G'] [CommRing B] [CommRing B'] [MulSemiringAction G B]
  [MulSemiringAction G' B']

/-- A compatible pair (ring map `f`, group map `r`) maps inertia into inertia. -/
theorem mem_inertia_comap (f : B →+* B') (r : G' → G) (hf : ∀ (σ : G') (b : B), f (r σ • b) = σ • f b)
    (Q' : Ideal B') {σ : G'} (hσ : σ ∈ Q'.inertia G') : r σ ∈ (Q'.comap f).inertia G := by
  intro y
  show f (r σ • y - y) ∈ Q'
  rw [map_sub, hf]
  exact hσ (f y)

end InertiaHom

section Ext

variable (A : Type) {K Ω : Type} [CommRing A] [Field K] [Algebra A K] [Field Ω] [Algebra K Ω] [Algebra A Ω]
  [IsScalarTower A K Ω]
instance isScalarTower_A_E (E : IntermediateField K Ω) : IsScalarTower A E Ω :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end Ext

section Mem

end Mem

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrFix =====
section

/-!
# S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"

* `conj_mem_inertia`: inertia is stable under conjugation (translate the prime by the conjugating element).
* `mem_fixingSubgroup_iSup`: an automorphism fixes a compositum iff it fixes every piece.
* `exists_unramSet_ge`: a finite `E ⊆ K_U` lies in one unramified finite Galois `N`.
* `fix_of_unram`, `fix_of_unrIn`: an automorphism of `K̄` whose restriction to `M` is inertial fixes every unramified
  Galois `L ⊆ M` over `K`, and (if it fixes `E`) every unramified Galois `L' ⊆ M` over `E`.
* `le_sepCl_of_unrIn`: a Galois extension `L'` of `E ⊆ N` is separable over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Conj

variable {G B : Type} [Group G] [CommRing B] [MulSemiringAction G B]

/-- Inertia is stable under conjugation: `g⁻¹ σ g` is inertial at the prime translated by `g`. -/
theorem conj_mem_inertia (g : G) (Q : Ideal B) {σ : G} (hσ : σ ∈ Q.inertia G) :
    g⁻¹ * σ * g ∈ (Q.comap (MulSemiringAction.toRingHom G B g)).inertia G :=
  mem_inertia_comap (MulSemiringAction.toRingHom G B g) (fun τ => g⁻¹ * τ * g)
    (fun τ b => by
      rw [MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply, smul_smul, smul_smul]
      congr 1
      group) Q hσ

end Conj

theorem mem_fixingSubgroup_iSup {F E : Type} [Field F] [Field E] [Algebra F E] {ι : Type}
    (t : ι → IntermediateField F E) (σ : E ≃ₐ[F] E) :
    σ ∈ (⨆ i, t i).fixingSubgroup ↔ ∀ i, σ ∈ (t i).fixingSubgroup := by
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le, iSup_le_iff]
  simp only [IntermediateField.le_iff_le, Subgroup.zpowers_le]

section Fix

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- A finite `E ⊆ K_U` lies in one unramified finite Galois subextension. -/
theorem exists_unramSet_ge (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (hE : E ≤ maxUnram A K) : ∃ N ∈ unramSet A K, E ≤ N := by
  classical
  let b := Module.finBasis K E
  let t : Finset (AlgebraicClosure K) := Finset.univ.image (fun i => ((b i : E) : AlgebraicClosure K))
  have hs : ∀ x ∈ t, x ∈ maxUnram A K := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hE (b i).2
  obtain ⟨N, hN, hadj⟩ := exists_unramSet_of_finite A K t hs
  refine ⟨N, hN, fun x hx => hadj ?_⟩
  show ((⟨x, hx⟩ : E) : AlgebraicClosure K) ∈ IntermediateField.adjoin K (t : Set (AlgebraicClosure K))
  rw [← b.sum_repr ⟨x, hx⟩, IntermediateField.coe_sum]
  refine sum_mem (fun i _ => ?_)
  rw [IntermediateField.coe_smul]
  exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin K _
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

end Fix

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_DescH =====
section

/-!
# S4-EtPi1Geo, G3a (DescH): helpers for the descent of unramified extensions

`F = Frac A'` of characteristic `p`, `FK ⊇ F` generated by constants, `FK` acting on `F̄ = AlgebraicClosure F`.
**`mem_maxUnram_of_unrIn_const`**: every finite Galois `L/FK` inside `F̄`, unramified over `A'`, lies in
`maxUnram A' F`. (Primitive element `α`; finitely many coefficients in `F⟮ζ⟯`, `ζ` constant; `L' = E⟮α⟯` over
`E = F⟮ζ⟯` is Galois; an inertia element `σ` of `L'/E` extends to `τ ∈ Gal(L/FK)`, which is inertial because
adjoining a constant does not enlarge integral closures (G1); so `τ = 1`, `σ = 1`.)
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Helpers

variable {K W : Type} [Field K] [Field W] [Algebra K W]

theorem exists_eq_adjoin_simple (L : IntermediateField K W) [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ α : W, L = K⟮α⟯ := by
  obtain ⟨α₀, h⟩ := Field.exists_primitive_element K L
  refine ⟨(α₀ : W), ?_⟩
  have h1 : (K⟮α₀⟯).map L.val = K⟮L.val α₀⟯ := by rw [adjoin_map, Set.image_singleton]
  rw [h, ← AlgHom.fieldRange_eq_map, fieldRange_val] at h1
  exact h1

theorem exists_aeval_eq {α : W} (hα : IsIntegral K α) {y : W} (hy : y ∈ K⟮α⟯) : ∃ h : K[X], aeval α h = y := by
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hα.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  exact (AlgHom.mem_range _).1 hy

theorem aeval_mem_of_coeffs {σ : Type} [SetLike σ W] [SubsemiringClass σ W] (S : σ) {α : W} (hα : α ∈ S)
    (h : K[X]) (hc : ∀ c ∈ h.coeffs, algebraMap K W c ∈ S) : aeval α h ∈ S := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  by_cases hi : h.coeff i = 0
  · rw [hi, map_zero, zero_mul]; exact zero_mem S
  · exact mul_mem (hc _ (coeff_mem_coeffs hi)) (pow_mem hα i)

theorem exists_map_eq {F' : Type} [Field F'] [Algebra F' W] (E : IntermediateField F' W) (h : K[X])
    (hc : ∀ c ∈ h.coeffs, algebraMap K W c ∈ E) :
    ∃ h' : Polynomial E, h'.map (algebraMap E W) = h.map (algebraMap K W) := by
  have hl : h.map (algebraMap K W) ∈ lifts (algebraMap E W) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    rw [coeff_map]
    by_cases hn : h.coeff n = 0
    · rw [hn, map_zero]; exact ⟨0, map_zero _⟩
    · exact ⟨⟨_, hc _ (coeff_mem_coeffs hn)⟩, rfl⟩
  exact (mem_lifts _).1 hl

theorem algebraMap_mem_adjoin {F' : Type} [Field F'] [Algebra F' K] [Algebra F' W] [IsScalarTower F' K W]
    {ζ c : K} (hc : c ∈ F'⟮ζ⟯) : algebraMap K W c ∈ F'⟮algebraMap K W ζ⟯ := by
  have h1 : (F'⟮ζ⟯).map (IsScalarTower.toAlgHom F' K W) = F'⟮algebraMap K W ζ⟯ := by
    rw [adjoin_map, Set.image_singleton]; rfl
  rw [← h1]
  exact ⟨c, hc, rfl⟩

theorem isIntegral_coe_iff {R : Type} [CommRing R] [Algebra R K] [Algebra R W] [IsScalarTower R K W]
    (S : IntermediateField K W) (x : S) : IsIntegral R x ↔ IsIntegral R (x : W) :=
  (isIntegral_algHom_iff (S.val.restrictScalars R) S.val.toRingHom.injective).symm

end Helpers

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_DescM =====
section

/-!
# S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension

`F = Frac A'` of characteristic `p`, `FK ⊇ F` generated by constants, `FK` acting on `F̄ = AlgebraicClosure F`.
**`mem_maxUnram_of_unrIn_const`**: every finite Galois `L/FK` inside `F̄`, unramified over `A'`, lies in
`maxUnram A' F`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

theorem isIntegral_of_algebraMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] (h : ∀ r, algebraMap S T (algebraMap R S r) = algebraMap R T r) {x : T}
    (hx : IsIntegral R x) : IsIntegral S x := by
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r => (h r).symm
  exact hx.tower_top

section Descent

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra FK (AlgebraicClosure F)] [IsScalarTower F FK (AlgebraicClosure F)]

instance isScalarTower_A'_FK : IsScalarTower A' FK (AlgebraicClosure F) :=
  IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A' F FK a, ← IsScalarTower.algebraMap_apply F FK (AlgebraicClosure F),
      IsScalarTower.algebraMap_apply A' F (AlgebraicClosure F) a]

end Descent

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_FunB =====
section

/-!
# S4-EtPi1, O8 (part 2): functoriality of `π₁`

`A → A'`, `K → K'` compatible, `ι : K̄ →ₐ[K] K̄'`.

* `jι : K_U(A) →ₐ[K] K_U(A')` (`map_mem_maxUnram`);
* `pi1Fun ι : π₁(A') →* π₁(A)`, `σ ↦ σ|_{K_U(A)}` (restriction to the normal subextension `jι(K_U(A))`),
  characterized by `jι (pi1Fun ι σ y) = σ (jι y)` (`pi1Fun_apply`, `pi1Fun_eq_iff`);
* `pi1Fun_continuous`; `pi1Fun_mem_pi1geo` (geometric to geometric); `pi1Fun_isFrobLift` (Frobenius lifts to
  Frobenius lifts); `pi1Fun_comp` (composition along `A → A' → A''`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open GalCover CurveCoh

noncomputable section

section FunB

variable {A K A' K' : Type} [CommRing A] [Field K] [Algebra A K]
  [CommRing A'] [Field K'] [Algebra A' K'] [Algebra K K'] [Algebra A A'] [Algebra A K']
  [IsScalarTower A K K'] [IsScalarTower A A' K']
  (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K')

/-- `ι` restricted to `K_U(A) → K_U(A')`. -/
def jι : maxUnram A K →ₐ[K] maxUnram A' K' where
  toFun y := ⟨ι y, map_mem_maxUnram ι y.2⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' x y := Subtype.ext (map_mul ι (x : AlgebraicClosure K) y)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' x y := Subtype.ext (map_add ι (x : AlgebraicClosure K) y)
  commutes' c := Subtype.ext (ι.commutes c)

theorem jι_coe (y : maxUnram A K) : ((jι (A' := A') ι y : maxUnram A' K') : AlgebraicClosure K') = ι y := rfl

theorem jι_injective : Function.Injective (jι (A := A) (A' := A') ι) := fun _ _ h =>
  Subtype.ext (RingHom.injective (ι : AlgebraicClosure K →+* AlgebraicClosure K') (congrArg Subtype.val h))

end FunB

section Comp

end Comp

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

theorem pow_pow_mul_self {L : Type} [Monoid L] {x : L} {Q n : ℕ} (h : x ^ Q ^ n = x) (k : ℕ) :
    x ^ Q ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

end Pow

/-! ### `theta` -/

section Theta

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Cmp =====
section

/-!
# S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification

`A'` a domain with fraction field `F` (characteristic `p`), `FK ⊇ F` algebraic and generated by constants
(`hgen`), `AK` an `A'`-algebra integral over `A'` with `AK → FK` (e.g. `A'_K = K ⊗ A'`, `FK = Frac A'_K`).
* `phiFK : FK →ₐ[F] F̄`, `iotaK : F̄ ≃ₐ[F] F̄K` (`FK`-linear for `phiFK`);
* `jι` (S4-EtPi1) is bijective (`jK_surjective`, by the descent `mem_maxUnram_of_unrIn_const`);
  **`iota : maxUnram AK FK ≃ₐ[F] maxUnram A' F`** its inverse, `iota_algebraMap` (`ι` is `phiFK` on `FK`);
* **`cmp : Pi1 AK FK ≃ₜ* pi1geo A' F q`** (`q = p ^ e`, `FK` containing the constants of `F̄K`: `hcl`),
  **`cmp_apply`**: `cmp g x = iota (g (iota.symm x))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Cmp

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

/-- The chosen `F`-embedding `FK → F̄`. -/
def phiFK : FK →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift

/-- `F̄` as an `FK`-algebra through `phiFK` (not an instance). -/
def algFK : Algebra FK (AlgebraicClosure F) := (phiFK F FK).toRingHom.toAlgebra

theorem towerFK : @IsScalarTower F FK (AlgebraicClosure F) _ (algFK F FK).toSMul _ := by
  letI := algFK F FK
  exact IsScalarTower.of_algebraMap_eq fun c => ((phiFK F FK).commutes c).symm

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_InstA1 =====
section

/-!
# S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`

`k` algebraically closed and algebraic over the finite field `𝔽_q`, `FK = Frac k[X]` (any `IsFractionRing`).
The algebras `𝔽_q[X] → k[X]`, `𝔽_q[X] → FK`, `𝔽_q(X) → FK`, `k → FK` are local (`algPK`, `algPF`, `algRF`,
`algKF`); the field hypotheses of `cmp` are `hgen_A1`, `hcl_A1`, `isAlgebraic_A1`, `hq_A1`; the ring one
`isIntegral_A1`. Exports **`cmpA1`**, **`iotaA1`** (a ring isomorphism), **`cmpA1_apply`**, and the
restriction lemmas **`iotaA1_algebraMap`**, **`iotaA1_C`** (`k` goes to the constants through `kA1`),
**`iotaA1_X`** (`X ↦ X`), `kA1_surj` (every constant of `𝔽_q(X)‾` is `kA1 c`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

theorem charP_k (Fq k : Type) [Field Fq] [Field k] [Algebra Fq k] (p : ℕ) [CharP Fq p] : CharP k p :=
  charP_of_injective_algebraMap (algebraMap Fq k).injective p

theorem charP_RF (Fq : Type) [Field Fq] (p : ℕ) [CharP Fq p] : CharP (RatFunc Fq) p :=
  charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p

section A1

variable (Fq k FK : Type) [Field Fq] [Field k] [Algebra Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- `𝔽_q[X] → k[X]` coefficientwise (local use only). -/
abbrev algPK : Algebra Fq[X] k[X] := (mapRingHom (algebraMap Fq k)).toAlgebra

/-- `𝔽_q[X] → FK` through `k[X]` (local use only). -/
abbrev algPF : Algebra Fq[X] FK := ((algebraMap k[X] FK).comp (mapRingHom (algebraMap Fq k))).toAlgebra

theorem injective_PF : Function.Injective ((algebraMap k[X] FK).comp (mapRingHom (algebraMap Fq k))) :=
  (IsFractionRing.injective k[X] FK).comp (map_injective _ (algebraMap Fq k).injective)

/-- `𝔽_q(X) → FK` (local use only). -/
abbrev algRF : Algebra (RatFunc Fq) FK :=
  (IsFractionRing.lift (K := RatFunc Fq) (injective_PF Fq k FK)).toAlgebra

/-- `k → FK` (local use only). -/
abbrev algKF : Algebra k FK := ((algebraMap k[X] FK).comp C).toAlgebra

theorem tower_PRF : letI := algRF Fq k FK; letI := algPF Fq k FK; IsScalarTower Fq[X] (RatFunc Fq) FK := by
  letI := algRF Fq k FK; letI := algPF Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap _ a).symm

omit [IsFractionRing k[X] FK] in
theorem tower_PKF : letI := algPK Fq k; letI := algPF Fq k FK; IsScalarTower Fq[X] k[X] FK := by
  letI := algPK Fq k; letI := algPF Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algRF_X : letI := algRF Fq k FK
    algebraMap (RatFunc Fq) FK RatFunc.X = algebraMap k[X] FK X := by
  letI := algRF Fq k FK
  show IsFractionRing.lift (K := RatFunc Fq) (injective_PF Fq k FK) RatFunc.X = _
  rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap, RingHom.comp_apply, coe_mapRingHom, map_X]

/-- `FK = 𝔽_q(X)(k)`. -/
theorem mem_adjoin_A1 (y : FK) : letI := algRF Fq k FK; letI := algKF k FK
    y ∈ adjoin (RatFunc Fq) (Set.range (algebraMap k FK)) := by
  letI := algRF Fq k FK; letI := algKF k FK
  have hX : algebraMap k[X] FK X ∈ adjoin (RatFunc Fq) (Set.range (algebraMap k FK)) := by
    rw [← algRF_X Fq k FK]
    exact IntermediateField.algebraMap_mem _ _
  have hpoly : ∀ f : k[X], algebraMap k[X] FK f ∈ adjoin (RatFunc Fq) (Set.range (algebraMap k FK)) := by
    intro f
    rw [f.as_sum_range_C_mul_X_pow, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul, map_pow]
    exact mul_mem (subset_adjoin _ _ ⟨f.coeff i, rfl⟩) (pow_mem hX _)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) y
  exact div_mem (hpoly a) (hpoly b)

variable (p : ℕ) [Fact p.Prime] [Finite Fq] [CharP Fq p]

omit [Fact p.Prime] [Finite Fq] in
theorem hq_A1 [Fintype Fq] : ∃ e, 0 < e ∧ Fintype.card Fq = p ^ e := by
  obtain ⟨n, -, hn⟩ := FiniteField.card Fq p
  exact ⟨n, n.pos, hn⟩

end A1

section CmpA1

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_Phi =====
section

/-!
# S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`

FibSig's setting (`σ = specAut τA` on `Spec A`, `s` semilinear over `τK`, `eG : (σ^*G)_η̄ ≅ G_η̄`), and a lisse
sheaf `G` with a Weil structure `φG : σ^*G ≅ G` (the fields of EtArith-A's `WeilSh`):
* **`phiIso` / `PhiU`**: `Φ_η := φ_η̄ ∘ e_G⁻¹ ∈ GL(G_η̄)`; `rhoU = ρ_geo` (`fibRep`) with values in `GL(G_η̄)`;
* **`phi_fibRep`**: `Φ_η ρ_geo(g) = ρ_geo(s g s⁻¹) Φ_η`, i.e. `Φ ρ(g) Φ⁻¹ = ρ(Ad(σ̃) g)` (`PhiU_conj`);
* **`GamGeo = ρ_geo(π₁)`, `GamG = ⟨GamGeo, Φ_η⟩`**: `GamGeo_normal` (normal in `GamG`), `mem_GamG_iff`
  (`GamG = GamGeo · Φ_η^ℤ`), `isCyclic_GamG_quot` (`GamG / GamGeo` cyclic, generated by `Φ_η`);
* instance links: `adPi_sigTA1/2` (`Ad(s)` for `s = sigTA1/2 φ` is `adSigA1/2 φ` of PI1-SIGMA (i)).
Group theory (`supZpow`, `mem_sup_zpowers_iff`, `normal_sup_zpowers`, `isCyclic_sup_zpowers_quot`,
`mem_normalizer_range`) is generic.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Grp

end Grp

theorem modIso_inv_hom {R : Type} [Ring R] {M N : ModuleCat.{0} R} (e : M ≅ N) (x : M) :
    e.inv.hom (e.hom.hom x) = x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) x

theorem modIso_hom_inv {R : Type} [Ring R] {M N : ModuleCat.{0} R} (e : M ≅ N) (y : N) :
    e.hom.hom (e.inv.hom y) = y :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) y

section Phi

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- `ρ_geo` with values in `GL(G_η̄)`. -/
def rhoU (hG : IsLisse Λ G) : Pi1 A K →* (Module.End Λ (stalk Λ G (genPt A)))ˣ :=
  (EssSurj.fibRep A K G hG).toHomUnits

end Phi

section Links

open Polynomial

end Links

section Links2

open Polynomial

end Links2

end

end EtArithB1
end RamanujanPetersson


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

end Fiber

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_EtArith_B1_KLink =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`

For a `k`-point `x₀ : Spec k ⟶ Spec A` and `x₁ = movePt x₀` (so `x₁ ≫ σ = Spec τk ≫ x₀`), with separable residue
embeddings, the identifications `kPtStalkIso` carry EtArith-P's `stkT` to SpTwB's `stkTg` for the semilinear
`thK : Ω_{t₀} → Ω_{t₁}` read off from `Spec τk` (`kLink`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  (τk : k ≃+* k) (τA : A ≃+* A) (x₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
  (h₀ : PtSep x₀) (h₁ : PtSep (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))

/-- The identification `Spec Ω_t ≅ Spec k` over `Spec A` underlying `kPtIso`. -/
abbrev EK (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (hx : PtSep x) :
    CategoryTheory.Over.mk (EtArithA.kPt x).pt ≅ CategoryTheory.Over.mk (geomPtAt (ptCtr x)).pt :=
  EtCompact.GPtIso.overIsoGeomPtAt (ptCtr x) (EtArithA.kPt x) (ptRes x) (ptRes_spec x) hx

theorem kPtIso_hom_left (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (hx : PtSep x)
    (U : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt (ptCtr x)).point.fiber.obj U) :
    ((EtArithA.kPt x).liftOf ((kPtIso x hx).hom.hom.app U a)).left =
      (EK k A x hx).hom.left ≫ ((geomPtAt (ptCtr x)).liftOf a).left := rfl

theorem kPtIso_inv_left (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (hx : PtSep x)
    (U : (Spec (CommRingCat.of A)).Etale) (b : (EtArithA.kPt x).point.fiber.obj U) :
    ((geomPtAt (ptCtr x)).liftOf ((kPtIso x hx).inv.hom.app U b)).left =
      (EK k A x hx).inv.left ≫ ((EtArithA.kPt x).liftOf b).left := rfl

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvB =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements

`FrobW`/`FrobCp` with the Galois elements of each step kept: along the orbit `x_j` of a `k`-point there are
`g_j ∈ Gal(η)` with `g_j(𝔓_{x_j}) = τ̃(𝔓_{x_(j+1)})` (`galB (conj g_j)`, prime condition) such that
`spK x_i ∘ orbT i x = (Φ_η g_(i-1)) ⋯ (Φ_η g_0) ∘ spK x` (`spK_orbT'`), hence at a point over `F_(q^r)` the
arithmetic Frobenius is conjugate by `spKL x` to the word `wordL (Φ_η · ρ(g_j)) r` (`spKL_conj_arithPt'`,
`charpoly_word`). `wordL f n = f (n-1) ⋯ f 0`, `map_wordL`, `wordL_succ'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

/-- `wordL f n = f (n-1) * ⋯ * f 0`. -/
def wordL {M : Type*} [Monoid M] (f : ℕ → M) : ℕ → M
  | 0 => 1
  | n + 1 => f n * wordL f n

theorem wordL_zero {M : Type*} [Monoid M] (f : ℕ → M) : wordL f 0 = 1 := rfl

theorem wordL_succ {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) : wordL f (n + 1) = f n * wordL f n := rfl

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvC =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points

`B = integralClosure A Ω_genS`, `𝔓_t = PP A t` over a closed point `t` (`k` algebraically closed):
* `quot_surj`: `A → B/𝔓_t` is onto, so ring maps killing `𝔓_t` are fixed by their restriction to `A`
  (`ringHom_eq_of_PP`);
* `pre x : A →+* k` the ring map of a `k`-point, `ker_pre` (= `ker χ_{ptCtr x}`), `pre_movePt`
  (`pre (σx) ∘ τA = τk ∘ pre x`);
* **`redP x : B →+* k`**: kills `𝔓_{ptCtr x}` and restricts to `pre x` on `A` (`redP_PP`, `redP_alg`);
* **`redP_chain`**: for ring maps `γ_j` of `B` that are `τA`-semilinear on `A` and carry `𝔓_{x_j}` into
  `𝔓_{x_(j+1)}` along the orbit `x_j`, `redP x_n ∘ γ_(n-1) ∘ ⋯ ∘ γ_0 = τk^n ∘ redP x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtArithP

/-- `chainF f n = f (n-1) ∘ ⋯ ∘ f 0`. -/
def chainF {X : Type*} (f : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | n + 1 => fun b => f n (chainF f n b)

theorem chainF_zero {X : Type*} (f : ℕ → X → X) (b : X) : chainF f 0 b = b := rfl

theorem chainF_succ {X : Type*} (f : ℕ → X → X) (n : ℕ) (b : X) : chainF f (n + 1) b = f n (chainF f n b) := rfl

section Pt

variable (k : Type) [Field k] (A : Type) [CommRing A]

/-- The ring map `A → k` of a `k`-point. -/
abbrev pre (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) : A →+* k := (Spec.preimage x).hom

theorem pre_movePt (τk : k ≃+* k) (τA : A ≃+* A) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (a : A) :
    pre k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x) (τA a) = τk (pre k A x a) := by
  have h := movePt_sq (EtArithA.sigK τk) (EtArithA.specAut τA) x
  rw [EtArithA.specAut_hom, EtArithA.specAut_hom] at h
  have h2 : CommRingCat.ofHom (τA : A →+* A) ≫ Spec.preimage (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x) =
      Spec.preimage x ≫ CommRingCat.ofHom (τk : k →+* k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact h
  exact congrArg (fun f => f.hom a) h2

end Pt

section Red

end Red

end RamanujanPetersson.EtArithB1

end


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

include hΦ in
theorem rho0_ad (g : P) : ρ0 (ad g) = Φ * ρ0 g * Φ⁻¹ := by rw [hΦ, mul_inv_cancel_right]

/-- `P ⋊ ℤ → U`, `(g, n) ↦ ρ0 g · Φ^n`. -/
def rhoS : P ⋊[act ad] Multiplicative ℤ →* U :=
  SemidirectProduct.lift ρ0 (zpowersHom U Φ) fun n => MonoidHom.ext fun g => by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, zpowersHom_apply, MulAut.conj_apply]
    exact map_zpow_conj ad ρ0 Φ (rho0_ad ad ρ0 Φ hΦ) _ g

theorem rhoS_apply (x : P ⋊[act ad] Multiplicative ℤ) :
    rhoS ad ρ0 Φ hΦ x = ρ0 x.left * Φ ^ (Multiplicative.toAdd x.right) := rfl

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

/-- The equalizer of two elements of `π₁` (an intermediate field). -/
def eqField (σ τ : Pi1 A K) : IntermediateField K (maxUnram A K) :=
  Subalgebra.toIntermediateField (AlgHom.equalizer σ.toAlgHom τ.toAlgHom) fun x hx => by
    rw [AlgHom.mem_equalizer] at hx ⊢
    rw [map_inv₀, map_inv₀, hx]

/-- `OM M = Fix(K(SM M))`, the elements of degree `≡ 0 mod M`. -/
def OM (M : ℕ) : Subgroup (Pi1 A K) :=
  (IntermediateField.adjoin K (SM A K Fq M : Set (maxUnram A K))).fixingSubgroup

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

-- ===== S4.Def_RP_Lefschetz_PtTorsor =====
section

/-!
# S4-Lefschetz, L5a: points of an unramified Galois cover form a torsor

For `B / A` with a finite group `G` acting (`A = B^G`, `Algebra.IsInvariant`) and every inertia group trivial
(unramified), and a field `Ω`:
* `hom_smul_free`: `w ∘ g = w` for a ring hom `w : B → Ω` forces `g = 1`;
* `hom_smul_trans`: two ring homs `w, w' : B → Ω` that agree on `A` differ by an element of `G`
  (`w' = w ∘ g`), provided the residue ring `B / ker w'` is finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtTorsor

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]

/-- **Freeness**: an unramified Galois action has no fixed ring homs. -/
theorem hom_smul_free (hun : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (w : B →+* Ω) {g : G}
    (h : ∀ b, w (g • b) = w b) : g = 1 := by
  have hg : g ∈ (RingHom.ker w).inertia G :=
    AddSubgroup.mem_inertia.2 fun b => (RingHom.mem_ker (f := w)).2 (by rw [map_sub, h, sub_self])
  rw [hun _ (RingHom.ker_isPrime w)] at hg
  exact hg

/-- In a finite field `κ`, every image `ι' x` of a ring hom `ι' : κ → Ω` lies in the image of any other ring hom
`ι : κ → Ω`. -/
theorem mem_range_of_finite {κ : Type} [Field κ] [Fintype κ] (ι ι' : κ →+* Ω) (x : κ) :
    ∃ z, ι z = ι' x := by
  classical
  have hmon : (X ^ Fintype.card κ - X : κ[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Fintype.one_lt_card)
  have hroots := FiniteField.roots_X_pow_card_sub_X κ
  have hdeg : (X ^ Fintype.card κ - X : κ[X]).natDegree = Fintype.card κ :=
    FiniteField.X_pow_card_sub_X_natDegree_eq κ Fintype.one_lt_card
  have hprod : (Finset.univ.val.map fun a : κ => X - C a).prod = (X ^ Fintype.card κ - X : κ[X]) := by
    rw [← hroots]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hroots, hdeg]; rfl)
  have hprod' : ∏ a : κ, (X - C a) = (X ^ Fintype.card κ - X : κ[X]) := hprod
  have hev := congrArg (fun f => eval (ι' x) (f.map ι)) hprod'
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_prod, eval_sub,
    eval_pow, eval_X, eval_C] at hev
  have hx : ι' x ^ Fintype.card κ - ι' x = 0 := by rw [← map_pow, FiniteField.pow_card, sub_self]
  rw [hx, Finset.prod_eq_zero_iff] at hev
  obtain ⟨z, -, hz⟩ := hev
  exact ⟨z, (sub_eq_zero.1 hz).symm⟩

end PtTorsor

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtPro =====
section

/-!
# S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)

* `finite_setOf_pow_eq`, `finite_quot_ker`: points with values in a finite set have finite residue rings.
* `resPt`, `jPt`: restriction `π₁(U) → Gal(L/K)` and the inclusion `O_L → O_{K_U}` (the pro-chart over `A`) for a
  finite unramified Galois level `L`, with `resPt_surjective`, `jPt_smul`.
* `exists_frob_pro`: for a point `w` of the pro-chart with `Fr ∘ w = w` on `A` (finite image), some `F ∈ π₁(U)` has
  `w ∘ F = Fr ∘ w` (finite levels by `hom_smul_trans`, then compactness of `π₁(U)`).
* `IsFrobPt Fr u F` and `exists_isFrobPt`: every point `u` of `A` has a Frobenius element.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtProGen

/-- A point of a finite `A`-algebra whose restriction to `A` has finite image has a finite residue ring. -/
theorem finite_quot_ker {A B Ω : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [Field Ω]
    (w : B →+* Ω) (hu : (Set.range (w.comp (algebraMap A B))).Finite) : Finite (B ⧸ RingHom.ker w) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  have : Finite (Set.range (w.comp (algebraMap A B))) := hu.to_subtype
  let f : (s → Set.range (w.comp (algebraMap A B))) → Ω := fun c => ∑ i : s, (c i : Ω) * w i
  have hsub : Set.range w ⊆ Set.range f := by
    rintro _ ⟨b, rfl⟩
    have hb : b ∈ Submodule.span A (s : Set B) := by rw [hs]; exact Submodule.mem_top
    obtain ⟨g, hg⟩ := Submodule.mem_span_finset'.1 hb
    refine ⟨fun i => ⟨w (algebraMap A B (g i)), g i, rfl⟩, ?_⟩
    show ∑ i : s, w (algebraMap A B (g i)) * w i = w b
    rw [← hg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
  have hfin : (Set.range w).Finite := (Set.finite_range f).subset hsub
  have : Finite w.range := by
    rw [← SetLike.coe_sort_coe, RingHom.coe_range]
    exact hfin.to_subtype
  exact Finite.of_equiv _ (RingHom.quotientKerEquivRange w).symm.toEquiv

end PtProGen

section PtPro

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- Restriction `π₁(U) → Gal(L/K)` to a normal finite level `L ≤ K_U`. -/
def resPt {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L] :
    Pi1 A K →* (L ≃ₐ[K] L) :=
  letI : Algebra L (maxUnram A K) := (IntermediateField.inclusion hLU).toAlgebra
  haveI : IsScalarTower K L (maxUnram A K) := IsScalarTower.of_algHom (IntermediateField.inclusion hLU)
  AlgEquiv.restrictNormalHom L

end PtPro

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtCov =====
section

/-!
# S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points

* `exists_unramSet_fix`: a finite unramified Galois level `L` containing a finite set of `K_U`, whose fixer in
  `π₁(U)` lies in a given open subgroup; `fix_of_resPt_eq_one`, `pi_eq_of_resPt_eq`, `piBar` (`π` through
  `Gal(L/K)`), `piBar_resPt`.
* `isConj_of_isFrobPt`: two Frobenius elements at the same point are conjugate modulo an open normal subgroup.
* `kStar hq n`: the constants `x ∈ K_U` with `x ^ (q ^ n) = x` (a finite field with an `Fq`-algebra structure),
  `incStar` into the pro-chart.
* `exists_normFrob`: at every point `u` (with `Fr ∘ u = u`, finite image) there are a point `w` of the pro-chart over
  `u` and a Frobenius element `F` (`w ∘ F = Fr ∘ w`) with `w = ιS` on `kStar` (normalization by `φ ^ j`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtCovLevel

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- One unramified finite Galois level containing a finite set `s ⊆ K_U` whose fixer lies in an open subgroup. -/
theorem exists_unramSet_fix (N : Subgroup (Pi1 A K)) (hN : IsOpen (N : Set (Pi1 A K)))
    (s : Finset (AlgebraicClosure K)) (hs : ∀ x ∈ s, x ∈ maxUnram A K) :
    ∃ L ∈ unramSet A K, IntermediateField.adjoin K (s : Set (AlgebraicClosure K)) ≤ L ∧
      ∀ σ : Pi1 A K, (∀ y : maxUnram A K, (y : AlgebraicClosure K) ∈ L → σ y = y) → σ ∈ N := by
  classical
  obtain ⟨E, hE, hEN⟩ :=
    (krullTopology_mem_nhds_one_iff K (maxUnram A K) N).mp (hN.mem_nhds N.one_mem)
  have hfg : E.FG := by
    apply IntermediateField.fg_of_fg_toSubalgebra
    apply Subalgebra.fg_of_fg_toSubmodule
    exact (Submodule.fg_iff_finiteDimensional _).mpr hE
  obtain ⟨t, htfin, hadj⟩ := IntermediateField.fg_def.mp hfg
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite A K
    (s ∪ htfin.toFinset.image (fun x : maxUnram A K => (x : AlgebraicClosure K))) (by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hs x hx
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
        exact y.2)
  refine ⟨L, hL, le_trans (IntermediateField.adjoin.mono K _ _ ?_) hle, fun σ hσ => ?_⟩
  · intro x hx
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
  apply hEN
  have hgen : ∀ x ∈ t, σ x = x := by
    intro x hx
    apply hσ
    apply hle
    apply IntermediateField.subset_adjoin
    exact Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, htfin.mem_toFinset.mpr hx, rfl⟩))
  have hEfix : E ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [← hadj, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro g hg
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hgen x hx, ih (Subgroup.zpow_mem_zpowers σ _)]
    | pred n ih =>
      have hinv : σ⁻¹ x = x := by
        conv_lhs => rw [← hgen x hx]
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih (Subgroup.zpow_mem_zpowers σ _)]
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).mp (hEfix hx) σ (Subgroup.mem_zpowers σ)

variable {A K}

theorem le_maxUnram_of_mem {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K) :
    L ≤ maxUnram A K := by
  unfold maxUnram
  exact le_iSup (f := fun L : unramSet A K => (L : IntermediateField K (AlgebraicClosure K))) ⟨L, hL⟩

end PtCovLevel

section KStar

end KStar

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_CurvE =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C5: agreement with the Frobenius elements at places (`A¹`)

For a lisse Weil sheaf `(G, φ_G)` on `A¹_k` (finite `Λ`, Weil structure along `σ̃ = sigTA1 φ`) and a `k`-point `x`
over `F_(q^r)` (`IsPtOver r x`, orbit points separable with closed centres), with `u = pre x ∘ (𝔽_q[X] → k[X])`
the place of `x` and `Fr = τ_k^r`:
* **`exists_frobWord`**: the word `E = ∏ φ·cmp(g_j)` of the explicit Frobenius chain is a Frobenius element at
  `u` (`Lefschetz.IsFrobPt`), and `rhoArA1 E = spKL x ∘ arithPt x ∘ spKL x⁻¹`;
* **`isConj_rhoArA1_of_isFrobPt`**, **`charpoly_rhoArA1_of_isFrobPt`**: for EVERY Frobenius element `F` at `u`
  (S4-CurveCoh / S4-GalCover / Lefschetz), `rhoArA1 F` is conjugate to the transported stalk Frobenius and
  `charpoly (rhoArA1 F) = charpoly (arithPt x)` (EtArith-P's arithmetic Frobenius at `x`);
* `finite_range_place`: `range u` is finite when `τA` fixes `𝔽_q[X]` and `τ_k` is a `Q`-power map, `Q > 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] (φ : Pi1 Fq[X] (RatFunc Fq)) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK) (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a)) (τk : k ≃+* k) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

/-- The place `𝔽_q[X] → k` of a `k`-point `x` of `A¹_k`. -/
abbrev placeA1 (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k[X])) : Fq[X] →+* k :=
  (pre k k[X] x).comp (mapRingHom (algebraMap Fq k))

end RamanujanPetersson.EtArithB1

end


end


