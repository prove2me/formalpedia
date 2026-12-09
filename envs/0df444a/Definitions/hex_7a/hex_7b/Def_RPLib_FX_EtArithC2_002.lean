-- Prove2me | Definitions.hex_7a.hex_7b.Def_RPLib_FX_EtArithC2_002
-- name    : RPLib_FX_EtArithC2_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T21:17:28.578186+00:00
-- url     : https://prove2.me/theorems/7a7b0b77-8cde-50dd-8bb3-6d1d5f29aec4
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 002
-- statement:
--   File 002 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_SigA1`: S4-EtArith-A, part 1 (row SIGMA): `σ` on `Spec K` and on `A^1_K`
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--   * `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
--   * `S4.Def_RP_EtArith_P_H0KPt`: S4-EtArith-P, part Pa6b (row A8): stalks at a `K`-point and at its scheme point
--   * `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
--   * `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
--   * `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
--   * `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
--   * `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
--   * `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
--   * `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
--   * `S4.Def_RP_EtArith_B1_FrobW`: S4-EtArith-B1 (8) FrobW: `Frob_w ∈ Γ_geo · Φ_η^(deg w)`
--   * `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
--   * `S4.Def_RP_EtPi1Punct_Mob`: S4-EtPi1Punct (a'): substitutions and Möbius changes of coordinate on `k(T)`
--   * `S4.Def_RP_EtPi1Punct_Fg`: S4-EtPi1Punct (a): `k(T)` as a function field over `k(x)`, `x = T + 1/g`
--   * `S4.Def_RP_EtPi1Punct_RfL`: S4-EtPi1Punct (a): `A' = k[T]_g` maps into `R_fin` of `Fg k g`, and `K_U(A') = K_U(R_fin)`
--   * `S4.Def_RP_EtPi1Punct_InstG`: S4-EtPi1Punct (a): the hypotheses of `cmp` for `A' = k[T]_g`, `AK = K[T]_g`, `F = Fg k g`
--   * `S4.Def_RP_EtArith_C2_SpI`: S4-EtArith-C2 I2a: specialization into the inertia invariants
--   * `S4.Def_RP_EtArith_C2_FrPull`: S4-EtArith-C2 I1a: Frobenius at a puncture, seen on the generic stalk of the open part
--   * `S4.Def_RP_EtArith_C2_FrobU`: S4-EtArith-C2 T4c: Frobenius elements at the points of `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_PtU`: S4-EtArith-C2 T4 (points): the `K`-points of `U = Spec K[T]_g`
--   * `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 002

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

* `S4.Def_RP_EtArith_A_SigA1`: S4-EtArith-A, part 1 (row SIGMA): `σ` on `Spec K` and on `A^1_K`
* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
* `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
* `S4.Def_RP_EtArith_P_H0KPt`: S4-EtArith-P, part Pa6b (row A8): stalks at a `K`-point and at its scheme point
* `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
* `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
* `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
* `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
* `S4.Def_RP_EtSpecial_Sp`: S4-EtSpecial (COSP-LISSE), part 2: named specialization isomorphisms for lisse sheaves
* `S4.Def_RP_EtArith_B1_SpTwB`: S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`
* `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
* `S4.Def_RP_EtArith_B1_FrobW`: S4-EtArith-B1 (8) FrobW: `Frob_w ∈ Γ_geo · Φ_η^(deg w)`
* `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
* `S4.Def_RP_EtPi1Punct_Mob`: S4-EtPi1Punct (a'): substitutions and Möbius changes of coordinate on `k(T)`
* `S4.Def_RP_EtPi1Punct_Fg`: S4-EtPi1Punct (a): `k(T)` as a function field over `k(x)`, `x = T + 1/g`
* `S4.Def_RP_EtPi1Punct_RfL`: S4-EtPi1Punct (a): `A' = k[T]_g` maps into `R_fin` of `Fg k g`, and `K_U(A') = K_U(R_fin)`
* `S4.Def_RP_EtPi1Punct_InstG`: S4-EtPi1Punct (a): the hypotheses of `cmp` for `A' = k[T]_g`, `AK = K[T]_g`, `F = Fg k g`
* `S4.Def_RP_EtArith_C2_SpI`: S4-EtArith-C2 I2a: specialization into the inertia invariants
* `S4.Def_RP_EtArith_C2_FrPull`: S4-EtArith-C2 I1a: Frobenius at a puncture, seen on the generic stalk of the open part
* `S4.Def_RP_EtArith_C2_FrobU`: S4-EtArith-C2 T4c: Frobenius elements at the points of `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_PtU`: S4-EtArith-C2 T4 (points): the `K`-points of `U = Spec K[T]_g`
* `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_SigA1 =====
section

/-!
# S4-EtArith-A, part 1 (row SIGMA): `σ` on `Spec K` and on `A^1_K`

For a ring automorphism `τ` of `K` (in the application the `q`-power Frobenius `frobK`, an automorphism
when `K` is perfect, e.g. algebraic over `F_q` and algebraically closed):
* `specAut τ : Spec R ≅ Spec R`, with `hom = Spec.map τ`;
* `sigK τ` on `Spec K` and `sigA1 τ` on `A^1_K = Spec K[t]` (coefficientwise `τ`);
* `sigA1_toSpecK`: `σ_{A^1}` covers `σ_K`: `σ_{A^1} ≫ π = π ≫ σ_K`.
No base-change presentation is used: `σ` is built directly on the lib model `A1 K`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtCompact

universe u

/-- `Spec` of a ring automorphism, as a scheme automorphism (`hom = Spec.map τ`). -/
def specAut {R : Type u} [CommRing R] (τ : R ≃+* R) :
    Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of R) :=
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso τ).op

theorem specAut_hom {R : Type u} [CommRing R] (τ : R ≃+* R) :
    (specAut τ).hom = Spec.map (CommRingCat.ofHom (τ : R →+* R)) := rfl

theorem specAut_inv {R : Type u} [CommRing R] (τ : R ≃+* R) :
    (specAut τ).inv = Spec.map (CommRingCat.ofHom (τ.symm : R →+* R)) := rfl

variable {K : Type u} [Field K] (τ : K ≃+* K)

/-- **`σ_K := Spec τ` on `Spec K`.** -/
abbrev sigK : Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of K) := specAut τ

section Frob

end Frob

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_B1_FibSig =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`

`A` a domain with fraction field `K`, `τA : A ≃+* A`, `σ = specAut τA` on `Spec A`, `τK` the extension of `τA` to
`K` (`hτ`), `s : K_U ≃+* K_U` semilinear over `τK` (e.g. `σ̃ = sigT φ` of PI1-SIGMA (i)), `s̃ = sLift` its extension
to `Ω = κ(η)^sep`. Then `Spec s̃` is an isomorphism of geometric points `η̄ ≅ σ ∘ η̄` (`sigSp_comp`), and
* **`eG G : (σ^*G)_η̄ ≅ G_η̄`** (`pullStalkIso` then `stalkMor` along `Spec s̃⁻¹`), natural in `G` (`eG_natural`);
* **`galRep_eG`**: `eG (g · v) = (s̃⁻¹ g s̃) · eG v` for `g ∈ Gal(η)`;
* **`fibRep_eG`** (PI1-SIGMA (ii)): `eG (fibRep (σ^*G) h v) = fibRep G (s⁻¹ h s) (eG v)` for `h ∈ π₁(Spec A)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Pt

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

variable (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))

/-- The geometric point `σ ∘ η̄`. -/
abbrev sigPt : GeomPt (Spec (CommRingCat.of A)) := (geomPtAt (genPt A)).map (EtArithA.specAut τA).hom

end Pt

section Fib

end Fib

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_A_PbcSig =====
section

/-!
# S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points

For `f : P ⟶ Y`, σ-structures `σP`, `σY` with `f ≫ σY = σP ≫ f`, and two independent `K`-points `s, s'` of `Y`
with `s' ≫ σY = σ_K(τ) ≫ s` (`τ : K ≃+* K` arbitrary; no `s' = s`):

* `kPt s : GeomPt Y` (a `K`-point as a geometric point, `K` separably closed);
* **`sigSqMor`**: the morphism of `(f, s)`-squares `(f, s') ⟶ (f, s)` (`eP = σP`, `eS = σY`, `σ = σ_K(τ)`);
* **`pbcEquiv_sig`**: `pbcEquiv` at `s'` of the transported stalk element = `fibH` of `pbcEquiv` at `s`
  (S4-EtPBC-C1 `pbcEquiv_sqTr`);
* **`pbcEquiv_frob`**: for a Weil sheaf `W` on `(P, σP)`, the Frobenius form: after `R^q f_*(φ)`,
  `pbcEquiv` at `s'` = `(ι_{s'}^* φ)_* ∘ fibH ∘ pbcEquiv` at `s`.
The fibre `CptIso` for the compact form is `cptIsoBC` (Def_RP_EtArith_A_CptSig).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

section KPt

variable {K : Type u} [Field K] [IsSepClosed K] {Y : Scheme.{u}}

/-- **A `K`-point as a geometric point** (`K` separably closed). -/
def kPt (s : Spec (CommRingCat.of K) ⟶ Y) : GeomPt Y where
  Ω := K
  pt := s

theorem kPt_pt (s : Spec (CommRingCat.of K) ⟶ Y) : (kPt s).pt = s := rfl

end KPt

section Sig

variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {P Y : Scheme.{u}} {f : P ⟶ Y}
  (σP : P ≅ P) (σY : Y ≅ Y) (hf : f ≫ σY.hom = σP.hom ≫ f)
  (s s' : Spec (CommRingCat.of K) ⟶ Y) (hs : s' ≫ σY.hom = (sigK τ).hom ≫ s)

/-- **The σ-morphism of `(f, s)`-squares** `(f, s') ⟶ (f, s)`: `eP = σP`, `eS = σY`, `σ = σ_K(τ)`. -/
def sigSqMor : SqMor f f (kPt s) (kPt s') where
  eP := σP.hom
  eS := σY.hom
  wE := hf
  σ := (sigK τ).hom
  wσ := hs

end Sig

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_P_H0KPt =====
section

/-!
# S4-EtArith-P, part Pa6b (row A8): stalks at a `K`-point and at its scheme point

For `K` separably closed and a `K`-point `s : Spec K ⟶ Y` with point `ptCtr s` and residue field embedding
`ptRes s : κ(ptCtr s) ⟶ K` (`SpecToEquivOfField`), when `K` is separable over `κ(ptCtr s)` (`PtSep s`; e.g. `s` a
section of a `K`-scheme, `ptSep_of_bijective`):

* `kPtIso s hs : (kPt s).point ≅ (geomPtAt (ptCtr s)).point` (`overIsoGeomPtAt`);
* **`kPtStalkIso`**: `F_(ptCtr s) ≅ F_(kPt s)`, natural in `F`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {K : Type u} [Field K] [IsSepClosed K] {Y : Scheme.{u}}

/-- The point of `Y` under the `K`-point `s`. -/
abbrev ptCtr (s : Spec (CommRingCat.of K) ⟶ Y) : Y := (Scheme.SpecToEquivOfField K Y s).1

/-- The residue field embedding `κ(ptCtr s) ⟶ K` of `s`. -/
abbrev ptRes (s : Spec (CommRingCat.of K) ⟶ Y) : Y.residueField (ptCtr s) ⟶ CommRingCat.of K :=
  (Scheme.SpecToEquivOfField K Y s).2

theorem ptRes_spec (s : Spec (CommRingCat.of K) ⟶ Y) :
    (kPt s).pt = Spec.map (ptRes s) ≫ Y.fromSpecResidueField (ptCtr s) :=
  ((Scheme.SpecToEquivOfField K Y).left_inv s).symm

/-- `K` is separable over `κ(ptCtr s)` through `ptRes s`. -/
abbrev PtSep (s : Spec (CommRingCat.of K) ⟶ Y) : Prop :=
  @Algebra.IsSeparable (Y.residueField (ptCtr s)) K _ _ (ptRes s).hom.toAlgebra

omit [IsSepClosed K] in
/-- A bijective residue field embedding (a `K`-rational point) is separable. -/
theorem ptSep_of_bijective (s : Spec (CommRingCat.of K) ⟶ Y) (hb : Function.Bijective (ptRes s).hom) : PtSep s := by
  let := (ptRes s).hom.toAlgebra
  exact Algebra.IsSeparable.of_algHom _ _ (AlgEquiv.ofBijective (Algebra.ofId (Y.residueField (ptCtr s)) K) hb).symm.toAlgHom

/-- **`kPt s ≅ geomPtAt (ptCtr s)`** as points of the small etale site. -/
def kPtIso (s : Spec (CommRingCat.of K) ⟶ Y) (hs : PtSep s) : (kPt s).point ≅ (geomPtAt (ptCtr s)).point :=
  GPtIso.ptIso (GPtIso.overIsoGeomPtAt (ptCtr s) (kPt s) (ptRes s) (ptRes_spec s) hs)

variable (Λ : Type u) [CommRing Λ]

/-- **`F_(ptCtr s) ≅ F_(kPt s)`**, natural in `F`. -/
def kPtStalkIso (s : Spec (CommRingCat.of K) ⟶ Y) (hs : PtSep s) :
    (geomPtAt (ptCtr s)).stalkF Λ ≅ (kPt s).stalkF Λ :=
  ptIsoSheafFiber Λ (kPtIso s hs)

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Ev =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points

* `ptSep_of_section`: a section `s` of a `K`-scheme `g : Y ⟶ Spec K` is a separable `K`-point (`PtSep s`);
* `oneG t`: `1` in the stalk of `Λ_Y` at a geometric point `t` (`oneG_germ`, `oneG_germ'`: the germ of the constant
  section);
* **`evG G t : H^0(Y, G) →+ G_t`**, `α ↦ α_t(1)` (`h0Eval_eq_evG`: `h0Eval` is `evG` at `geomPtAt`); `evG_mk₀`.
Continued in `Def_RP_EtArith_P_H0EvB` (transport) and `Def_RP_EtArith_P_H0EvC` (`arithE`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Sec

variable {K : Type u} [Field K] [IsSepClosed K] {Y : Scheme.{u}}

/-- **A section of a `K`-scheme is a separable `K`-point** (its residue field embedding is bijective). -/
theorem ptSep_of_section (s : Spec (CommRingCat.of K) ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of K))
    (hsg : s ≫ g = 𝟙 _) : PtSep s := by
  refine ptSep_of_bijective s ⟨(ptRes s).hom.injective, fun k => ?_⟩
  have h1 : Spec.map (g.residueFieldMap (ptCtr s) ≫ ptRes s) ≫
      (Spec (CommRingCat.of K)).fromSpecResidueField (g (ptCtr s)) = 𝟙 _ := by
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc, ← ptRes_spec]
    exact hsg
  rw [← Spec.map_preimage ((Spec (CommRingCat.of K)).fromSpecResidueField (g (ptCtr s))), ← Spec.map_comp,
    ← Spec.map_id] at h1
  have h2 := Spec.map_injective h1
  refine ⟨(g.residueFieldMap (ptCtr s)).hom ((Spec.preimage
    ((Spec (CommRingCat.of K)).fromSpecResidueField (g (ptCtr s)))).hom k), ?_⟩
  have h3 := congrArg (fun φ : CommRingCat.of K ⟶ CommRingCat.of K => φ.hom k) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply] at h3
  exact h3

end Sec

section Ev

end Ev

end RamanujanPetersson.EtArithP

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

end Pow

variable {K : Type u} [Field K] {Y : Scheme.{u}}

section Move

variable (e : Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of K)) (σ : Y ≅ Y)

/-- **The `σ`-moved `K`-point** `movePt e σ s := e.hom ≫ s ≫ σ.inv`. -/
def movePt (s : Spec (CommRingCat.of K) ⟶ Y) : Spec (CommRingCat.of K) ⟶ Y :=
  e.hom ≫ s ≫ σ.inv

theorem movePt_sq (s : Spec (CommRingCat.of K) ⟶ Y) : movePt e σ s ≫ σ.hom = e.hom ≫ s := by
  simp [movePt]

/-- **`s` lies over `F_(q^r)`**: it is fixed by the `r`-th iterate of the move. -/
def IsPtOver (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) : Prop :=
  Function.IsPeriodicPt (movePt e σ) r s

/-- **The degree of the closed point through `s`**: the minimal period of the move. -/
def ptDeg (s : Spec (CommRingCat.of K) ⟶ Y) : ℕ := Function.minimalPeriod (movePt e σ) s

/-- **The orbit points** `orbitPt e σ s i = movePt^[i] s` (the `K`-points of the closed point through `s`). -/
def orbitPt (s : Spec (CommRingCat.of K) ⟶ Y) (i : ℕ) : Spec (CommRingCat.of K) ⟶ Y :=
  (movePt e σ)^[i] s

theorem orbitPt_zero (s : Spec (CommRingCat.of K) ⟶ Y) : orbitPt e σ s 0 = s := rfl

theorem movePt_orbitPt (s : Spec (CommRingCat.of K) ⟶ Y) (i : ℕ) :
    movePt e σ (orbitPt e σ s i) = orbitPt e σ s (i + 1) :=
  (Function.iterate_succ_apply' _ _ _).symm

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

/-- **The square moving `s` to `movePt s`** (`EtArithA.sigSqMor` with `f = 𝟙_Y`). -/
abbrev mvSq (s : Spec (CommRingCat.of K) ⟶ Y) :
    SqMor (𝟙 Y) (𝟙 Y) (kPt s) (kPt (movePt (sigK τ) σ s)) :=
  sigSqMor (f := 𝟙 Y) τ σ σ (by simp) s (movePt (sigK τ) σ s) (movePt_sq _ σ s)

theorem isIso_mvSq_σ (s : Spec (CommRingCat.of K) ⟶ Y) : IsIso (mvSq τ σ s).σ := by
  change IsIso (sigK τ).hom
  infer_instance

variable (W : WeilSh Λ σ)

/-- **The Weil stalk transport** `W_s ⟶ W_(movePt s)`: `stalkTr` along `σ`, then `φ`. -/
def stkT (s : Spec (CommRingCat.of K) ⟶ Y) :
    ((kPt s).stalkF Λ).obj W.G ⟶ ((kPt (movePt (sigK τ) σ s)).stalkF Λ).obj W.G :=
  (mvSq τ σ s).stalkTr W.G ≫ ((kPt (movePt (sigK τ) σ s)).stalkF Λ).map W.φ.hom

/-- Transport between the stalks at equal points. -/
def stkEq {s t : Spec (CommRingCat.of K) ⟶ Y} (h : s = t) :
    ((kPt s).stalkF Λ).obj W.G ⟶ ((kPt t).stalkF Λ).obj W.G :=
  eqToHom (by rw [h])

instance isIso_stkEq {s t : Spec (CommRingCat.of K) ⟶ Y} (h : s = t) : IsIso (stkEq σ W h) := by
  unfold stkEq
  infer_instance

theorem stkEq_rfl (s : Spec (CommRingCat.of K) ⟶ Y) : stkEq σ W (rfl : s = s) = 𝟙 _ := rfl

/-- **The orbit transport** `W_s ⟶ W_(orbitPt s i)` (composite of `stkT` along the orbit). -/
def orbT : (i : ℕ) → (s : Spec (CommRingCat.of K) ⟶ Y) →
    (((kPt s).stalkF Λ).obj W.G ⟶ ((kPt (orbitPt (sigK τ) σ s i)).stalkF Λ).obj W.G)
  | 0, _ => 𝟙 _
  | i + 1, s => stkT τ σ W s ≫ orbT i (movePt (sigK τ) σ s)

theorem orbT_zero (s : Spec (CommRingCat.of K) ⟶ Y) : orbT τ σ W 0 s = 𝟙 _ := rfl

theorem orbT_succ (i : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) :
    orbT τ σ W (i + 1) s = stkT τ σ W s ≫ orbT τ σ W i (movePt (sigK τ) σ s) := rfl

/-- **The arithmetic Frobenius at a point over `F_(q^r)`**: the `r`-th iterate through `φ`. For
`r = ptDeg s` it is the arithmetic Frobenius of the closed point through `s` acting on `W_s`. -/
def arithPt (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    ((kPt s).stalkF Λ).obj W.G ⟶ ((kPt s).stalkF Λ).obj W.G :=
  orbT τ σ W r s ≫ stkEq σ W (show orbitPt (sigK τ) σ s r = s from h)

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0EvB =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`

* `evG_comp_mk₀`: `evG` after composing with `mk₀ φ` is the stalk map of `φ`;
* `ptHom_oneG`, `evG_ptHom`: a morphism of points carries `1` to `1` and `evG` to `evG`; **`evG_kPt`**: through
  `kPtStalkIso`, `h0Eval` at `ptCtr s` is `evG` at the `K`-point `s`;
* `pullUnit_oneG`: `pullUnit` and `SqMor.stalkTr` agree on `1`;
* **`evG_pull`**: the pull-back of a degree-`0` class, evaluated at `s₂`, is the stalk transport of its value at `s₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Ev

variable (Λ : Type u) [CommRing Λ]

theorem iso_inv_hom_apply {C : Type*} [Category C] {F G : C ⥤ ModuleCat.{u} Λ} (e : F ≅ G) (X : C)
    (y : F.obj X) : (e.inv.app X).hom ((e.hom.app X).hom y) = y := by
  change (e.hom.app X ≫ e.inv.app X).hom y = y
  rw [Iso.hom_inv_id_app]
  rfl

end Ev

end RamanujanPetersson.EtArithP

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

/-- `pullStalkIso.inv` on germs. -/
theorem pullStalkIso_inv_germ {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X) (G : EtSh Λ Y) (W : Y.Etale)
    (a : (s.map f).point.fiber.obj W) (z : G.obj.obj (op W)) :
    ((pullStalkIso f Λ s).inv.app G).hom (((s.map f).point.toPresheafFiber W a G.obj).hom z) =
      (s.point.toPresheafFiber ((etPull f).obj W) ((fiberMapIso f s).hom.app W a) ((pull f Λ).obj G).obj).hom
        (pbSec f z) := by
  have hP := pullStalkIso_germ (f := f) (s := s) (Λ := Λ) G W ((fiberMapIso f s).hom.app W a) z
  rw [fiberMapIso_inv_hom, unit_pbSec] at hP
  rw [← hP]
  exact iso_inv_hom_apply Λ (pullStalkIso f Λ s) G _

/-- The stalk map of a sheaf morphism on germs. -/
theorem stalkF_map_germ {S : Scheme.{u}} (s : GeomPt S) {F G : EtSh Λ S} (φ : F ⟶ G) (V : S.Etale)
    (b : s.point.fiber.obj V) (z : F.obj.obj (op V)) :
    ((s.stalkF Λ).map φ).hom ((s.point.toPresheafFiber V b F.obj).hom z) =
      (s.point.toPresheafFiber V b G.obj).hom ((φ.hom.app (op V)).hom z) := by
  have n := congrArg (fun k => k.hom z)
    (GrothendieckTopology.Point.toPresheafFiber_naturality (Φ := s.point) φ.hom V b)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n
  exact n

theorem shc_apply {S : Scheme.{u}} {F G K : EtSh Λ S} (f : F ⟶ G) (g : G ⟶ K) (V : S.Etaleᵒᵖ)
    (y : F.obj.obj V) : ((f ≫ g).hom.app V).hom y = (g.hom.app V).hom ((f.hom.app V).hom y) :=
  rfl

theorem liftOf_fMI_hom_fst {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X) (W : Y.Etale)
    (b : (s.map f).point.fiber.obj W) :
    (s.liftOf ((fiberMapIso f s).hom.app W b)).left ≫ pullback.fst W.hom f = ((s.map f).liftOf b).left := by
  have e := left_fiberMapIso_inv f s W ((fiberMapIso f s).hom.app W b)
  rw [fiberMapIso_inv_hom] at e
  exact e.symm

theorem liftOf_ptMor {S : Scheme.{u}} (s t : GeomPt S) (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω))
    (hσ : σ ≫ s.pt = t.pt) (U : S.Etale) (a : s.point.fiber.obj U) :
    (t.liftOf ((ptMor s t σ hσ).hom.app U a)).left = σ ≫ (s.liftOf a).left :=
  rfl

end Sq

end RamanujanPetersson.EtArithP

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

section Tau

end Tau

section Conj

end Conj

section Pts

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

variable (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r))

include hθ in
/-- `Spec θ ≫ t̄₁ = σ ∘ t̄₂`. -/
theorem thS_w : Spec.map (CommRingCat.ofHom θ) ≫ (geomPtAt t₁).pt =
    ((geomPtAt t₂).map (EtArithA.specAut τA).hom).pt := by
  change _ = (geomPtAt t₂).pt ≫ Spec.map (CommRingCat.ofHom (τA : A →+* A))
  have e : chi t₁ ≫ CommRingCat.ofHom θ = CommRingCat.ofHom (τA : A →+* A) ≫ chi t₂ :=
    CommRingCat.hom_ext (RingHom.ext fun r => hθ r)
  exact (congrArg (_ ≫ ·) (Spec.map_preimage (geomPtAt t₁).pt).symm).trans ((Spec.map_comp _ _).symm.trans
    ((congrArg Spec.map e).trans ((Spec.map_comp _ _).trans
      (congrArg (· ≫ _) (Spec.map_preimage (geomPtAt t₂).pt)))))

end Pts

end RamanujanPetersson.EtArithB1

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

/-- **The specialization map** `F_t̄ ⟶ F_η̄` at a closed point `t`: the stalk map of `spEta`. -/
def spMap (F : EtSh Λ (Spec (CommRingCat.of A))) : stalk Λ F t ⟶ stalk Λ F (GenBr.genPt A) :=
  (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).app F

theorem spMap_germ (F : EtSh Λ (Spec (CommRingCat.of A))) (W : (Spec (CommRingCat.of A)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) (y : F.obj.obj (op W)) :
    (spMap k A t ht F).hom (((geomPtAt t).point.toPresheafFiber W a F.obj).hom y) =
      ((geomPtAt (GenBr.genPt A)).point.toPresheafFiber W ((spEta k A t ht).hom.app W a) F.obj).hom y :=
  sheafFiber_germ (spEta k A t ht) F W a y

/-- `spMap` is natural in the sheaf. -/
theorem spMap_natural {F F' : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ F') :
    ((geomPtAt t).stalkF Λ).map φ ≫ spMap k A t ht F' =
      spMap k A t ht F ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ :=
  (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) (spEta k A t ht)).naturality φ

section Pi1

end Pi1

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_EtArith_B1_SpTwB =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4b: specialization intertwines the stalk transport with `Φ_η`

For a Weil sheaf `(G, φ : σ^*G ≅ G)` on `Spec A` and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}`:
* `stkTg`: the Weil stalk transport `G_{t̄₁} → G_{σ t̄₂} ≅ (σ^*G)_{t̄₂} → G_{t̄₂}` (stalkMor, pullStalkIso, `φ`);
* **`sp_stkTg`**: there is `g ∈ Gal(η)` (independent of `G`) with `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial

section Inv

end Inv

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r)) (Λ : Type) [CommRing Λ]

/-- **The Weil stalk transport** `G_{t̄₁} → G_{t̄₂}` along `θ` (geometric-point form of EtArith-P's `stkT`). -/
def stkTg (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) :
    stalk Λ G t₁ ⟶ stalk Λ G t₂ :=
  (EtPBC.C1.stalkMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
      (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) Λ).app G ≫
    (pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt t₂)).inv.app G ≫ ((geomPtAt t₂).stalkF Λ).map φG.hom

/-- **Germs under `stkTg`**. -/
theorem stkTg_germ (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)
    (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t₁).point.fiber.obj W) (z : G.obj.obj (op W)) :
    (stkTg A τA t₁ t₂ θ hθ Λ G φG).hom (((geomPtAt t₁).point.toPresheafFiber W a G.obj).hom z) =
      ((geomPtAt t₂).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj W)
        ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
          ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
            (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a)) G.obj).hom
        ((φG.hom.hom.app (op ((etPull (EtArithA.specAut τA).hom).obj W))).hom
          (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z)) := by
  have h1 := EtPBC.C1.stalkMor_germ (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
    (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ) Λ G W a z
  have h2 := EtArithP.pullStalkIso_inv_germ (EtArithA.specAut τA).hom (geomPtAt t₂) G W
    ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
      (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a) z
  have h3 := EtArithP.stalkF_map_germ (geomPtAt t₂) φG.hom ((etPull (EtArithA.specAut τA).hom).obj W)
    ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt t₂)).hom.app W
      ((EtPBC.C1.ptMor (geomPtAt t₁) ((geomPtAt t₂).map (EtArithA.specAut τA).hom)
        (Spec.map (CommRingCat.ofHom θ)) (thS_w A τA t₁ t₂ θ hθ)).hom.app W a))
    (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z)
  exact (congrArg (fun v => (((geomPtAt t₂).stalkF Λ).map φG.hom).hom
    (((pullStalkIso (EtArithA.specAut τA).hom Λ (geomPtAt t₂)).inv.app G).hom v)) h1).trans
    ((congrArg (fun v => (((geomPtAt t₂).stalkF Λ).map φG.hom).hom v) h2).trans h3)

end RamanujanPetersson.EtArithB1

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  (τk : k ≃+* k) (τA : A ≃+* A) (x₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
  (h₀ : PtSep x₀) (h₁ : PtSep (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))

/-- The identification `Spec Ω_t ≅ Spec k` over `Spec A` underlying `kPtIso`. -/
abbrev EK (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (hx : PtSep x) :
    CategoryTheory.Over.mk (EtArithA.kPt x).pt ≅ CategoryTheory.Over.mk (geomPtAt (ptCtr x)).pt :=
  EtCompact.GPtIso.overIsoGeomPtAt (ptCtr x) (EtArithA.kPt x) (ptRes x) (ptRes_spec x) hx

/-- `Spec Ω_{t₁} → Spec k → Spec k → Spec Ω_{t₀}` (`E₁⁻¹`, `Spec τk`, `E₀`). -/
def fK : Spec (CommRingCat.of (Om (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)))) ⟶
    Spec (CommRingCat.of (Om (ptCtr x₀))) :=
  (EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.left ≫
    Spec.map (CommRingCat.ofHom (τk : k →+* k)) ≫ (EK k A x₀ h₀).hom.left

theorem fK_w : fK k A τk τA x₀ h₀ h₁ ≫ (geomPtAt (ptCtr x₀)).pt =
    (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).pt ≫ (EtArithA.specAut τA).hom := by
  have e0 : (EK k A x₀ h₀).hom.left ≫ (geomPtAt (ptCtr x₀)).pt = x₀ := Over.w (EK k A x₀ h₀).hom
  have e1 : (EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.left ≫
      movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀ =
      (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).pt :=
    Over.w (EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv
  have e2 : Spec.map (CommRingCat.ofHom (τk : k →+* k)) ≫ x₀ =
      movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀ ≫ (EtArithA.specAut τA).hom :=
    (movePt_sq (EtArithA.sigK τk) (EtArithA.specAut τA) x₀).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e0).trans e2))).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e1)))

/-- The ring map `Ω_{t₀} → Ω_{t₁}` with `Spec thK = fK`. -/
def thK : Om (ptCtr x₀) →+* Om (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) :=
  (Spec.preimage (fK k A τk τA x₀ h₀ h₁)).hom

theorem specMap_thK : Spec.map (CommRingCat.ofHom (thK k A τk τA x₀ h₀ h₁)) = fK k A τk τA x₀ h₀ h₁ :=
  Spec.map_preimage _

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

-- ===== S4.Def_RP_EtArith_B1_FrobW =====
section

/-!
# S4-EtArith-B1 (8) FrobW: `Frob_w ∈ Γ_geo · Φ_η^(deg w)`

For a Weil sheaf `(G, φ)` on `Spec A` (`σ = Spec τA`, Frobenius lift `s̃`) and a `k`-point `x` whose orbit points are
separable with closed centres, `spK x : G_{kPt x} → G_η̄` (`kPtStalkIso⁻¹` then the specialization map):
* `spK_stkT`: `spK (movePt x) ∘ stkT x = Φ_η ∘ g ∘ spK x` for some `g ∈ Gal(η)`;
* `spK_orbT`: `spK (x_i) ∘ orbT i x = h · Φ_η^i ∘ spK x` with `h ∈ Γ_geo`;
* **`spK_arithPt`**: at a point over `F_(q^r)` (`IsPtOver r x`), EtArith-P's arithmetic Frobenius `arithPt r x`
  is carried by `spK x` to `h · Φ_η^r`, `h ∈ Γ_geo`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

/-- **`sp_x : G_{kPt x} → G_η̄`**: `kPtStalkIso⁻¹`, then the specialization map at `ptCtr x`. -/
def spK (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (hx : PtSep x)
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) :
    ((EtArithA.kPt x).stalkF Λ).obj G ⟶ stalk Λ G (genPt A) :=
  (kPtStalkIso Λ x hx).inv.app G ≫ spMap k A (ptCtr x) hc G

/-- `spK` is insensitive to rewriting the point (`stkEq`). -/
theorem spK_stkEq {x x' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)} (h : x' = x) (hx : PtSep x)
    (hc : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A)))) (hx' : PtSep x')
    (hc' : IsClosed ({ptCtr x'} : Set (Spec (CommRingCat.of A))))
    (v : ((EtArithA.kPt x').stalkF Λ).obj G) :
    (spK k A Λ G x hx hc).hom ((stkEq (EtArithA.specAut τA) ⟨G, φG⟩ h).hom v) = (spK k A Λ G x' hx' hc').hom v := by
  subst h
  rfl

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

open RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtArithP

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

theorem pre_spec [IsSepClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) :
    Spec.preimage x = rho (ptCtr x) ≫ ptRes x := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, rho, Spec.map_preimage]
  exact ptRes_spec x

theorem ker_pre [IsSepClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) :
    RingHom.ker (pre k A x) = RingHom.ker (chi (ptCtr x)).hom := by
  ext a
  have h1 : (chi (ptCtr x)).hom a = algebraMap _ (Om (ptCtr x)) ((rho (ptCtr x)).hom a) :=
    congrArg (fun f => CommRingCat.Hom.hom f a) (chi_eq (ptCtr x))
  have h2 : pre k A x a = (ptRes x).hom ((rho (ptCtr x)).hom a) :=
    congrArg (fun f => CommRingCat.Hom.hom f a) (pre_spec k A x)
  rw [RingHom.mem_ker, RingHom.mem_ker, h1, h2, map_eq_zero_iff _ (ptRes x).hom.injective]
  exact ⟨fun h => by rw [h, map_zero],
    fun h => (injective_iff_map_eq_zero _).mp (algebraMap _ (Om (ptCtr x))).injective _ h⟩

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

theorem pre_orbitPt (τk : k ≃+* k) (τA : A ≃+* A) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (n : ℕ) (a : A) :
    pre k A (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x (n + 1)) (τA a) =
      τk (pre k A (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x n) a) := by
  rw [← movePt_orbitPt]
  exact pre_movePt k A τk τA _ a

end Pt

section Red

end Red

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtPi1Punct_Mob =====
section

/-!
# S4-EtPi1Punct (a'): substitutions and Möbius changes of coordinate on `k(T)`

* `subst φ h : k(T) →ₐ[k] L`, `T ↦ φ`, for a transcendental `φ`; `algHom_ext_X`.
* `mu c : T ↦ c + 1/T` and its inverse `mu' c : T ↦ 1/(T - c)`; `muS s`, `muS' s` for `s : Option k`
  (`none` is the identity); `nuS s := ν∞ ∘ muS s` is the valuation of `k(T)` at `s` (`∞` for `none`).
* **(H)** `val_le_one_of_nuS`, `val_lt_one_of_nuS`: a valuation `ν` with `ν(muS' s (1/T)) < 1` dominates `nuS s`
  (`O_s ⊆ O_ν` and `m_s ⊆ m_ν`); `exists_nuS_sub_lt_one`: residues at `s`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial WithZero

namespace RamanujanPetersson.EtPi1Punct

open RamanujanPetersson.EtPi1Geo Places

section Subst

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

/-- The `k`-algebra map `k(T) → L`, `T ↦ φ`, for a transcendental `φ`. -/
def subst (φ : L) (h : Transcendental k φ) : RatFunc k →ₐ[k] L :=
  (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental φ h).toAlgHom

theorem subst_X (φ : L) (h : Transcendental k φ) : subst φ h RatFunc.X = φ := by
  simp [subst]

end Subst

section NotC

variable {k : Type} [Field k]

theorem not_C_of_one_lt [DecidableEq (RatFunc k)] {f : RatFunc k} (hf : 1 < RatFunc.inftyValuation k f) :
    ¬∃ c, f = RatFunc.C c := by
  rintro ⟨c, rfl⟩
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero] at hf
    exact absurd hf (not_lt.2 zero_le)
  · rw [RatFunc.inftyValuation.C k hc] at hf
    exact lt_irrefl _ hf

theorem algebraMap_k_eq_C (a : k) : algebraMap k (RatFunc k) a = RatFunc.C a := by
  rw [RatFunc.algebraMap_eq_C]

end NotC

section Mob

end Mob

end RamanujanPetersson.EtPi1Punct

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

variable {k : Type} [Field k]

/-- The coordinate `x0 = T + 1/g`. -/
def x0 (g : k[X]) : RatFunc k := RatFunc.X + (algebraMap k[X] (RatFunc k) g)⁻¹

theorem inftyValuation_x0 [DecidableEq (RatFunc k)] (g : k[X]) :
    RatFunc.inftyValuation k (x0 g) = exp 1 := by
  rw [x0, Valuation.map_add_eq_of_lt_left, RatFunc.inftyValuation.X]
  rw [RatFunc.inftyValuation.X, map_inv₀]
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, inv_zero]
    exact lt_of_le_of_lt (zero_le : (0 : ℤᵐ⁰) ≤ 1) (by rw [← exp_zero, exp_lt_exp]; omega)
  · rw [RatFunc.inftyValuation_apply (F := k), RatFunc.inftyValuation.polynomial (F := k) hg, ← exp_neg,
      exp_lt_exp]
    omega

theorem not_C_x0 (g : k[X]) : ¬∃ c, x0 g = RatFunc.C c := by
  classical
  exact not_C_of_one_lt (by rw [inftyValuation_x0, ← exp_zero, exp_lt_exp]; omega)

theorem transcendental_x0 (g : k[X]) : Transcendental k (x0 g) :=
  RatFunc.transcendental_of_ne_C _ (not_C_x0 g)

theorem x0_sub_X (g : k[X]) : x0 g - RatFunc.X = (algebraMap k[X] (RatFunc k) g)⁻¹ := by
  rw [x0]; ring

end X0

/-- `k(T)` as a field extension of `k(x)` through `x ↦ T + 1/g` (a type synonym of `RatFunc k`). -/
def Fg (k : Type) [Field k] (_g : k[X]) : Type := RatFunc k

namespace Fg

variable (k : Type) [Field k] (g : k[X])

instance : Field (Fg k g) := inferInstanceAs (Field (RatFunc k))

instance : Algebra k (Fg k g) := inferInstanceAs (Algebra k (RatFunc k))

/-- The identity `Fg k g ≃ k(T)`. -/
def toF0 : Fg k g ≃ₐ[k] RatFunc k := AlgEquiv.refl

/-- The structure map `k(x) → Fg k g`, `x ↦ T + 1/g`. -/
def phi : RatFunc k →ₐ[k] Fg k g := (toF0 k g).symm.toAlgHom.comp (subst (x0 g) (transcendental_x0 g))

instance : Algebra (RatFunc k) (Fg k g) := (phi k g).toRingHom.toAlgebra

instance : Algebra k[X] (Fg k g) :=
  ((algebraMap (RatFunc k) (Fg k g)).comp (algebraMap k[X] (RatFunc k))).toAlgebra

instance : IsScalarTower k[X] (RatFunc k) (Fg k g) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem algebraMap_apply (f : RatFunc k) :
    algebraMap (RatFunc k) (Fg k g) f = (toF0 k g).symm (subst (x0 g) (transcendental_x0 g) f) := rfl

theorem toF0_algebraMap (f : RatFunc k) :
    toF0 k g (algebraMap (RatFunc k) (Fg k g) f) = subst (x0 g) (transcendental_x0 g) f := rfl

instance : IsScalarTower k k[X] (Fg k g) := IsScalarTower.of_algebraMap_eq (fun a => by
  show _ = phi k g (algebraMap k[X] (RatFunc k) (algebraMap k k[X] a))
  rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes])

theorem he : (algebraMap (RatFunc k) (Fg k g)).comp
      ((RatFunc.algEquivOfTranscendental (x0 g) (transcendental_x0 g)).symm.toRingEquiv :
        IntermediateField.adjoin k {x0 g} →+* RatFunc k) =
    ((toF0 k g).symm.toRingEquiv : RatFunc k →+* Fg k g).comp
      (algebraMap (IntermediateField.adjoin k {x0 g}) (RatFunc k)) := by
  ext a
  simp [algebraMap_apply, subst]

theorem finiteDimensional_adjoin_x0 :
    FiniteDimensional (IntermediateField.adjoin k {x0 g}) (RatFunc k) := by
  have h := RatFunc.isAlgebraic_adjoin_simple_X (x0 g) (not_C_x0 g)
  have := IntermediateField.adjoin.finiteDimensional h.isIntegral
  exact LinearEquiv.finiteDimensional (RatFunc.IntermediateField.adjoinXEquiv _).toLinearEquiv

instance : FunctionField k (Fg k g) := by
  have := finiteDimensional_adjoin_x0 k g
  exact Module.Finite.of_equiv_equiv _ _ (he k g)

end Fg

section Sep

variable {k : Type} [Field k]

theorem derivative_ne_sq {g : k[X]} (hg : g ≠ 0) : derivative g ≠ g ^ 2 := by
  intro h
  have h1 := natDegree_derivative_le g
  rw [h, natDegree_pow] at h1
  have hd : g.natDegree = 0 := by omega
  rw [natDegree_eq_zero] at hd
  obtain ⟨a, rfl⟩ := hd
  rw [derivative_C] at h
  exact hg ((pow_eq_zero_iff two_ne_zero).1 h.symm)

/-- `g(Y) (x0 - Y) - 1` over `k(x0)`: `T` is a simple root. -/
def polyX0 (g : k[X]) : (IntermediateField.adjoin k {x0 g})[X] :=
  g.map (algebraMap k _) * (C (IntermediateField.AdjoinSimple.gen k (x0 g)) - X) - 1

theorem aeval_polyX0 {g : k[X]} (hg : g ≠ 0) : aeval (RatFunc.X : RatFunc k) (polyX0 g) = 0 := by
  have hG : algebraMap k[X] (RatFunc k) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
  simp only [polyX0, aeval_sub, aeval_mul, aeval_map_algebraMap, aeval_C, aeval_X, aeval_one,
    IntermediateField.AdjoinSimple.algebraMap_gen, RatFunc.aeval_X_left_eq_algebraMap, x0_sub_X]
  rw [mul_inv_cancel₀ hG, sub_self]

theorem aeval_derivative_polyX0 {g : k[X]} (hg : g ≠ 0) :
    aeval (RatFunc.X : RatFunc k) (derivative (polyX0 g)) ≠ 0 := by
  have hG : algebraMap k[X] (RatFunc k) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
  simp only [polyX0, derivative_sub, derivative_mul, derivative_map, derivative_C, derivative_X,
    derivative_one, aeval_sub, aeval_add, aeval_mul, aeval_map_algebraMap, aeval_C, aeval_X, map_neg,
    IntermediateField.AdjoinSimple.algebraMap_gen, RatFunc.aeval_X_left_eq_algebraMap, x0_sub_X,
    zero_sub, sub_zero, mul_neg, mul_one]
  intro h
  apply derivative_ne_sq hg
  apply RatFunc.algebraMap_injective k
  have h' : algebraMap k[X] (RatFunc k) (derivative g) * (algebraMap k[X] (RatFunc k) g)⁻¹ =
      algebraMap k[X] (RatFunc k) g := by
    linear_combination h
  rw [map_pow, pow_two]
  calc algebraMap k[X] (RatFunc k) (derivative g) = algebraMap k[X] (RatFunc k) (derivative g) *
        (algebraMap k[X] (RatFunc k) g)⁻¹ * algebraMap k[X] (RatFunc k) g := by
        rw [mul_assoc, inv_mul_cancel₀ hG, mul_one]
    _ = _ := by rw [h']

end Sep

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtPi1Punct_RfL =====
section

/-!
# S4-EtPi1Punct (a): `A' = k[T]_g` maps into `R_fin` of `Fg k g`, and `K_U(A') = K_U(R_fin)`

`Fg k g` is `k(T)` over `k(x)`, `x = T + 1/g`. With the `T`-structure **`tMap : k[T] → Fg k g`** (not an instance):
* `tF = T` is integral over `k[x]` (**`isIntegral_tF`**: `g(T)(x - T) = 1`, leading coefficient `-lc(g)` a unit),
  so is `1/g = x - T`; hence **`rhoR : k[T]_g →+* R_fin`** (`IsLocalization.Away.lift`), `rhoR_algebraMap`;
* the local algebras **`algAR`** (`k[T]_g → R_fin`) and **`algAF`** (`k[T]_g → Fg k g` through `R_fin`),
  `tower_AR`, **`isFractionRing_AF`**, **`isIntegral_AR`** (`R_fin` is integral over `k[T]_g`: `x = T + 1/g`);
* **`hUg : maxUnram k[T]_g (Fg k g) = maxUnram R_fin (Fg k g)`** (`maxUnram_eq_tower`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace RamanujanPetersson.EtPi1Punct

open Places Lefschetz

variable {k : Type} [Field k] (g : k[X])

/-- `T` in `Fg k g`. -/
def tF : Fg k g := (Fg.toF0 k g).symm RatFunc.X

/-- The `T`-structure `k[T] → Fg k g` (local use: the instance `Algebra k[X] (Fg k g)` is the `x`-structure). -/
def tMap : k[X] →+* Fg k g := (Fg.toF0 k g).symm.toRingEquiv.toRingHom.comp (algebraMap k[X] (RatFunc k))

theorem tMap_apply (P : k[X]) : tMap g P = (Fg.toF0 k g).symm (algebraMap k[X] (RatFunc k) P) := rfl

theorem tMap_C (a : k) : tMap g (C a) = algebraMap k (Fg k g) a := by
  rw [tMap_apply, RatFunc.algebraMap_C, ← algebraMap_k_eq_C]
  exact (Fg.toF0 k g).symm.commutes a

theorem tMap_X : tMap g X = tF g := by
  rw [tMap_apply, RatFunc.algebraMap_X]
  rfl

theorem aeval_tF (P : k[X]) : aeval (tF g) P = tMap g P := by
  rw [tF, aeval_algEquiv, AlgHom.comp_apply, RatFunc.aeval_X_left_eq_algebraMap]
  rfl

theorem tMap_ne_zero {g : k[X]} (hg : g ≠ 0) : tMap g g ≠ 0 := by
  intro h
  apply hg
  apply RatFunc.algebraMap_injective k
  rw [map_zero]
  apply (Fg.toF0 k g).symm.injective
  rw [map_zero]
  exact h

/-- The `x`-coordinate: `x = T + 1/g` in `Fg k g`. -/
theorem algebraMap_X_Fg : algebraMap k[X] (Fg k g) X = tF g + (tMap g g)⁻¹ := by
  rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) (Fg k g), RatFunc.algebraMap_X, Fg.algebraMap_apply,
    subst_X]
  rfl

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtPi1Punct_InstG =====
section

/-!
# S4-EtPi1Punct (a): the hypotheses of `cmp` for `A' = k[T]_g`, `AK = K[T]_g`, `F = Fg k g`

`K` algebraic over the finite field `k`, **`AK K g = K[T]_g`** (`g` mapped to `K[X]`), `FK` any fraction field of
`AK`. Local algebras (never instances): **`algLA`** (`k[T]_g → K[T]_g`, `IsLocalization.Away.map`), `algKF`
(`K → FK`), `algLF` (`k[T]_g → FK`), **`algFF`** (`Fg k g → FK`, `IsFractionRing.lift` for `RfL.algAF`).
Facts: `algLA_algebraMap`, `injective_LA`, `tower_LFF`, `tower_LAF`, **`algFF_tMap`** (`P(T) ↦ P(T)`),
**`mem_adjoin_G`** (`FK = Fg(K)`), `hgen_G`, `isAlgebraic_G`, `hcl_G`, **`isIntegral_LA`**, `charP_Fg`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IntermediateField

namespace RamanujanPetersson.EtPi1Punct

open Places Lefschetz CurveCoh EtPi1Geo

/-- `K[T]_g`. -/
abbrev AK {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (g : k[X]) : Type :=
  Localization.Away (g.map (algebraMap k K))

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (g : k[X])

theorem isLoc_AK : IsLocalization.Away ((mapRingHom (algebraMap k K)) g) (AK K g) := by
  show IsLocalization (Submonoid.powers (g.map (algebraMap k K))) _
  infer_instance

/-- `k[T]_g → K[T]_g` (local use only). -/
abbrev algLA : Algebra (Localization.Away g) (AK K g) :=
  haveI := isLoc_AK K g
  (IsLocalization.Away.map (Localization.Away g) (AK K g) (mapRingHom (algebraMap k K)) g).toAlgebra

theorem algLA_algebraMap (P : k[X]) : letI := algLA K g
    algebraMap (Localization.Away g) (AK K g) (algebraMap k[X] (Localization.Away g) P) =
      algebraMap K[X] (AK K g) (P.map (algebraMap k K)) := by
  letI := algLA K g
  haveI := isLoc_AK K g
  show IsLocalization.Away.map (Localization.Away g) (AK K g) (mapRingHom (algebraMap k K)) g
    (algebraMap k[X] (Localization.Away g) P) = _
  simp only [IsLocalization.Away.map, IsLocalization.map_eq, coe_mapRingHom]

theorem injective_LA : letI := algLA K g; Function.Injective (algebraMap (Localization.Away g) (AK K g)) := by
  letI := algLA K g
  haveI := isLoc_AK K g
  refine (IsLocalization.Away.map_injective_iff (AK K g) (mapRingHom (algebraMap k K)) g).2 fun a ha => ⟨0, ?_⟩
  rw [pow_zero, one_mul]
  exact Polynomial.map_injective _ (algebraMap k K).injective (ha.trans (Polynomial.map_zero _).symm)

variable (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]

/-- `K → FK` (local use only). -/
abbrev algKF : Algebra K FK := ((algebraMap (AK K g) FK).comp ((algebraMap K[X] (AK K g)).comp C)).toAlgebra

/-- `k[T]_g → FK` through `K[T]_g` (local use only). -/
abbrev algLF : Algebra (Localization.Away g) FK :=
  letI := algLA K g
  ((algebraMap (AK K g) FK).comp (algebraMap (Localization.Away g) (AK K g))).toAlgebra

theorem injective_LF : letI := algLA K g
    Function.Injective ((algebraMap (AK K g) FK).comp (algebraMap (Localization.Away g) (AK K g))) :=
  (IsFractionRing.injective (AK K g) FK).comp (injective_LA K g)

variable [Fintype k] [DecidableEq (RatFunc k)] {g}

theorem tower_LAF : letI := algLA K g; letI := algLF K g FK
    IsScalarTower (Localization.Away g) (AK K g) FK := by
  letI := algLA K g; letI := algLF K g FK
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra.IsAlgebraic k K]

include g in
theorem hcl_G [IsAlgClosed K] : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x :=
  letI := algKF K g FK
  hcl_of_isAlgClosed p FK K

theorem charP_Fg : CharP (Fg k g) p := charP_of_injective_algebraMap (algebraMap k (Fg k g)).injective p

/-- A polynomial integral over `R` through `φ`, pushed along `ψ`, is integral through `ψ ∘ φ`. -/
theorem isIntegralElem_comp {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {φ : R →+* A} (ψ : A →+* B)
    {x : A} (hx : φ.IsIntegralElem x) : (ψ.comp φ).IsIntegralElem (ψ x) := by
  obtain ⟨P, hP, h⟩ := hx
  exact ⟨P, hP, by rw [← Polynomial.hom_eval₂, h, map_zero]⟩

include p in
/-- **`K[T]_g` is integral over `k[T]_g`.** -/
theorem isIntegral_LA : letI := algLA K g; Algebra.IsIntegral (Localization.Away g) (AK K g) := by
  letI := algLA K g
  haveI := isLoc_AK K g
  have hcomp : (algebraMap K[X] (AK K g)).comp (mapRingHom (algebraMap k K)) =
      (algebraMap (Localization.Away g) (AK K g)).comp (algebraMap k[X] (Localization.Away g)) :=
    RingHom.ext fun P => (algLA_algebraMap K g P).symm
  have hpol : ∀ Q : K[X], IsIntegral (Localization.Away g) (algebraMap K[X] (AK K g) Q) := by
    intro Q
    letI := (mapRingHom (algebraMap k K)).toAlgebra
    have hQ : (mapRingHom (algebraMap k K)).IsIntegralElem Q :=
      (isIntegral_polyMap p (R := k) (S := K) (isConst_A1 k K p)).isIntegral Q
    have h2 := isIntegralElem_comp (algebraMap K[X] (AK K g)) hQ
    rw [hcomp] at h2
    obtain ⟨P, hP, h⟩ := h2
    exact ⟨P.map (algebraMap k[X] (Localization.Away g)), hP.map _, by rw [eval₂_map]; exact h⟩
  refine ⟨fun a => ?_⟩
  obtain ⟨⟨Q, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (g.map (algebraMap k K))) a
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  have hv : IsLocalization.mk' (Localization.Away g) (1 : k[X]) (⟨g ^ n, pow_mem (Submonoid.mem_powers g) n⟩ :
      Submonoid.powers g) * algebraMap k[X] (Localization.Away g) (g ^ n) = 1 :=
    (IsLocalization.mk'_spec (Localization.Away g) (1 : k[X]) ⟨g ^ n, pow_mem (Submonoid.mem_powers g) n⟩).trans
      (map_one _)
  have hinv : IsLocalization.mk' (AK K g) (1 : K[X]) s = algebraMap (Localization.Away g) (AK K g)
      (IsLocalization.mk' (Localization.Away g) (1 : k[X]) (⟨g ^ n, pow_mem (Submonoid.mem_powers g) n⟩ :
        Submonoid.powers g)) := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, ← hn, ← Polynomial.map_pow, ← algLA_algebraMap, ← map_mul, hv]
    simp only [map_one]
  show IsIntegral (Localization.Away g) (IsLocalization.mk' (AK K g) Q s)
  rw [IsLocalization.mk'_eq_mul_mk'_one, hinv]
  exact (hpol Q).mul isIntegral_algebraMap

end RamanujanPetersson.EtPi1Punct

end


end

-- ===== S4.Def_RP_EtArith_C2_SpI =====
section

/-!
# S4-EtArith-C2 I2a: specialization into the inertia invariants

For `A` a finite type domain over `k = k̄`, a closed point `t` of `Spec A` and any sheaf `F` on `Spec A`:
* **`spMap_mem_invH`**: the specialization map `sp : F_t̄ ⟶ F_η̄` lands in `(F_η̄)^{II(t)}`, the invariants of the
  inertia group `II A t ≤ Gal(η̄/η)` at `t` (`EtCompact.SpInv.galRep_spEta`);
* **`spInv`**: `sp` as a `Λ`-linear map `F_t̄ →ₗ (F_η̄)^{II(t)}`, natural in `F` (`spInv_natural`);
* **`spInv_injective_A1`** (I2, `A¹` form): for `H` on `A¹` with `H^0_c(A¹, H) = 0` (`HcZero`), `spInv` is
  injective at every closed point (`EtFinite.spEta_injective_A1`, row SP-INJ).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtSpecial

section Gen

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

/-- **`sp` lands in the inertia invariants**: `sp(y) ∈ (F_η̄)^{II(t)}`. -/
theorem spMap_mem_invH (F : EtSh Λ (Spec (CommRingCat.of A))) (y : stalk Λ F t) :
    (spMap k A t ht F).hom y ∈ invH (galRep Λ F (GenBr.genPt A)) (II A t) :=
  (mem_invH _ _ _).2 fun σ hσ => galRep_spEta k A t ht Λ F σ hσ y

end Gen

section A1

end A1

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_FrPull =====
section

/-!
# S4-EtArith-C2 I1a: Frobenius at a puncture, seen on the generic stalk of the open part

For an étale equivariant `g : Spec B ⟶ Spec A` with `g η_B = η_A` (e.g. `U = Spec k[T]_g ⊆ A¹`), a Weil sheaf
`(G, φ_G)` on `Spec A` (not necessarily lisse, e.g. `j_* (G|U)` or any `H` on `A¹`) and its pullback
`(g^*G, phiB)` (EtArith-B1 PullB0), with `P = pullGenIso : (g^*G)_η̄_B ≅ G_η̄_A`:
* `wordL_conj`: words of intertwined endomorphisms are intertwined;
* **`pull_phiG`**: `P ∘ (Φ_B ∘ ρ_B(σ)) = (Φ_A ∘ ρ_A(h · galTrX σ)) ∘ P` (B1 `phi_pull_g`, `pullGenIso_galRep`);
* **`spPull_arithPt`**: at a `k`-point `x` of `Spec A` over `F_(q^r)` (`x` need not lie in the image of `g`: a
  puncture), `P⁻¹ ∘ sp_x ∘ Frob_x = w_B ∘ P⁻¹ ∘ sp_x` with `w_B = wordL (Φ_B ∘ ρ_B(σ_j)) r` a word in the Weil
  action of `g^*G` on its own generic stalk, and EtArith-B1's prime conditions `StepCond` for `h · galTrX σ_j`
  (`galTrX` onto, e.g. open immersions: B1 `galTrX_surjective`); **`spPull_eigen`**: eigenvectors go to
  eigenvectors;
* **`spPull_fixed`**: `P⁻¹ ∘ sp_t` lands in the vectors fixed by every `σ` with `galTrX σ ∈ II A t` (inertia).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1
  RamanujanPetersson.EtCompact.GalTrE RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GenTr

theorem iso_inv_hom_apply {Λ : Type} [CommRing Λ] {M N : ModuleCat.{0} Λ} (e : M ≅ N) (v : M) :
    e.inv.hom (e.hom.hom v) = v :=
  congrArg (fun f => ModuleCat.Hom.hom f v) e.hom_inv_id

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_FrobU =====
section

/-!
# S4-EtArith-C2 T4c: Frobenius elements at the points of `U = A¹ ∖ Z(g)`

For a lisse Weil sheaf `(G, φ_G)` on `U = Spec K[T]_G` with C1's arithmetic representation `rhoArU` and a `K`-point
`x` of `U` over `F_(q^r)` (orbit points separable with closed centres), with `placeU x : k[T]_g → K` its place:
* **`exists_frobWordU`**: the explicit Frobenius word (B1's chain, through the generic `jBG`) is a Frobenius
  element at `placeU x` in `π₁(k[T]_g)` and `rhoArU` of it is `spKL x ∘ arithPt x ∘ spKL x⁻¹`;
* **`isConj_rhoArU_of_isFrobPt`**: for EVERY Frobenius element `F ∈ π₁(R_fin, Fg k g)` at a point `u` of `R_fin`
  restricting to `placeU x`, `rhoArU F` is conjugate to the transported stalk Frobenius.
This is B1's `CurvE` (`exists_frobWord`, `isConj_rhoArA1_of_isFrobPt`) for `U`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct

/-- The place `k[T]_g → K` of a `K`-point `x` of `U = Spec K[T]_g`. -/
def placeU {k : Type} [Field k] {g : k[X]} (K : Type) [Field K] [Algebra k K]
    (x : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AK K g))) : Localization.Away g →+* K :=
  letI := algLA K g
  (pre K (AK K g) x).comp (algebraMap (Localization.Away g) (AK K g))

end RamanujanPetersson.EtArithC2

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

theorem isUnit_evalU {a : K} (ha : (g.map (algebraMap k K)).eval a ≠ 0) :
    IsUnit (evalRingHom a (g.map (algebraMap k K))) := by
  rw [coe_evalRingHom]
  exact ha.isUnit

/-- Evaluation at `a` on `K[T]_g` (`g(a) ≠ 0`). -/
def evU (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) : AK K g →+* K :=
  IsLocalization.Away.lift (g.map (algebraMap k K)) (isUnit_evalU g ha)

theorem evU_alg (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) (P : K[X]) :
    evU g a ha (algebraMap K[X] (AK K g) P) = P.eval a :=
  IsLocalization.Away.lift_eq _ _ P

theorem evU_algK (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) (c : K) :
    evU g a ha (algebraMap K (AK K g) c) = c := by
  rw [IsScalarTower.algebraMap_apply K K[X] (AK K g), evU_alg, Polynomial.algebraMap_apply, eval_C]
  rfl

/-- **The `K`-point `a` of `U`** (`g(a) ≠ 0`). -/
def ptU (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AK K g)) :=
  Spec.map (CommRingCat.ofHom (evU g a ha))

theorem ptU_injective {a b : K} (ha : (g.map (algebraMap k K)).eval a ≠ 0)
    (hb : (g.map (algebraMap k K)).eval b ≠ 0) (h : ptU g a ha = ptU g b hb) : a = b := by
  have h1 := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have h2 := RingHom.congr_fun h1 (algebraMap K[X] (AK K g) X)
  simp only [CommRingCat.hom_ofHom] at h2
  rwa [evU_alg, evU_alg, eval_X, eval_X] at h2

variable (τ : K ≃+* K) (τA : AK K g ≃+* AK K g)
  (hτA : ∀ P : K[X], τA (algebraMap K[X] (AK K g) P) = algebraMap K[X] (AK K g) (P.map (τ : K →+* K)))
  (hτg : (g.map (algebraMap k K)).map (τ : K →+* K) = g.map (algebraMap k K))

theorem tau_eval_map (P : K[X]) (a : K) : (P.map (τ : K →+* K)).eval (τ a) = τ (P.eval a) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (τ : K →+* K) a

theorem tau_eval_map_symm (P : K[X]) (a : K) : τ ((P.map (τ.symm : K →+* K)).eval a) = P.eval (τ a) := by
  have h1 : (τ : K →+* K).comp (τ.symm : K →+* K) = RingHom.id K := by
    ext c
    simp
  have h := tau_eval_map τ (P.map (τ.symm : K →+* K)) a
  rw [Polynomial.map_map, h1, Polynomial.map_id] at h
  exact h.symm

include hτg in
theorem evalG_tau {a : K} (ha : (g.map (algebraMap k K)).eval a ≠ 0) : (g.map (algebraMap k K)).eval (τ a) ≠ 0 := by
  rw [← hτg, tau_eval_map]
  exact (map_ne_zero τ).2 ha

include hτA in
theorem tauA_symm_alg (P : K[X]) :
    τA.symm (algebraMap K[X] (AK K g) P) = algebraMap K[X] (AK K g) (P.map (τ.symm : K →+* K)) := by
  have h1 : (τ : K →+* K).comp (τ.symm : K →+* K) = RingHom.id K := by
    ext c
    simp
  rw [RingEquiv.symm_apply_eq, hτA, Polynomial.map_map, h1, Polynomial.map_id]

include hτA hτg in
/-- **The `σ`-move of `ptU a` is `ptU (τ a)`.** -/
theorem movePt_ptU (a : K) (ha : (g.map (algebraMap k K)).eval a ≠ 0) :
    movePt (sigK τ) (specAut τA) (ptU g a ha) = ptU g (τ a) (evalG_tau g τ hτg ha) := by
  rw [movePt, specAut_hom, specAut_inv, ptU, ptU, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine IsLocalization.ringHom_ext (Submonoid.powers (g.map (algebraMap k K))) (RingHom.ext fun P => ?_)
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [tauA_symm_alg g τ τA hτA, evU_alg, evU_alg]
  exact tau_eval_map_symm τ P a

include hτg in
theorem evalG_iter {a : K} (ha : (g.map (algebraMap k K)).eval a ≠ 0) (n : ℕ) :
    (g.map (algebraMap k K)).eval ((τ : K → K)^[n] a) ≠ 0 := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact evalG_tau g τ hτg ih

theorem ptU_congr {a b : K} (h : a = b) (ha : (g.map (algebraMap k K)).eval a ≠ 0)
    (hb : (g.map (algebraMap k K)).eval b ≠ 0) : ptU g a ha = ptU g b hb := by
  subst h
  rfl

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C2_PushFr =====
section

/-!
# S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly

Setting of C2 SpIP: `j : U = Spec A ⟶ P¹` open, `s` closed with chart `A¹ = Spec k[X]` and `p1Pt k s`, `H` on the
chart, `G` lisse on `U`, `e : G|_V ≅ H|_V`; now `H` carries a Weil structure `φH` for `σ = specAut τA` on `A¹`, and
`x : Spec k ⟶ A¹` is a `k`-point over `F_(q^r)` centred at `p1Pt k s`.
* `kSt : H_{kPt x} ≅ H_{p1Pt k s}` (`kPtStalkIso`), `spP1_kSt`: `spP1 ∘ kSt = genP1 ∘ sp_x` (B1 `spK`);
* `frobGen = genP1 ∘ Φ_H ∘ genP1⁻¹` on `G_η̄` and `genP1_phiG`: `genP1 ∘ (Φ_H ρ_H(g)) = frobGen ρ_G(θ g) ∘ genP1`
  (`θ = thetaP1 j s`, so the geometric part acts through `Gal(η_U)` and `π₁(U)`);
* **`spP1_arithPt`**: `spP1 (Frob_x y) = w (spP1 y)`, `w = ∏_{i<r} frobGen ∘ ρ_G(θ g_i)`, with EtArith-B1's
  Frobenius conditions `StepCond` for the `g_i` at `x` (any `H`, I2 + Frobenius);
* **I1 for `j_* G`** (`H = pushC j s G`, `e = eC`, any Weil structure `φ` on it): `pushKEquiv :
  (j_* G)_{kPt x} ≃ₗ (G_η̄)^{I_s}` (bijective: C2 PushSt) and **`pushSt_arithPt`**: it carries `Frob_x` to `w`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtArithP

/-- `sp` is insensitive to rewriting the closed point. -/
theorem spMap_eqToHom (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {Λ : Type} [CommRing Λ] (F : EtSh Λ (Spec (CommRingCat.of A)))
    {t t' : Spec (CommRingCat.of A)} (h : t = t') (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    (ht' : IsClosed ({t'} : Set (Spec (CommRingCat.of A)))) :
    eqToHom (congrArg (stalk Λ F) h) ≫ spMap k A t' ht' F = spMap k A t ht F := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

/-- **`H_{kPt x} ≅ H_{p1Pt k s}`** for a `k`-point `x` centred at `p1Pt k s`. -/
def kSt (x : Spec (CommRingCat.of k) ⟶ A1 k) (hx : PtSep x) (hxs : ptCtr x = p1Pt k s) :
    ((EtArithA.kPt x).stalkF Λ).obj H ≅ stalk Λ H (p1Pt k s) :=
  (kPtStalkIso Λ x hx).symm.app H ≪≫ eqToIso (congrArg (stalk Λ H) hxs)

/-! ### I1 for `j_* G` -/

end RamanujanPetersson.EtArithC2

end


end


