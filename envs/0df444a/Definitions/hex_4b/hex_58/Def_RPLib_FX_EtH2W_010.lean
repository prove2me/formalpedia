-- Prove2me | Definitions.hex_4b.hex_58.Def_RPLib_FX_EtH2W_010
-- name    : RPLib_FX_EtH2W_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:20:49.788421+00:00
-- url     : https://prove2.me/theorems/4b587b87-8d81-5b85-8337-c3449b36e7dd
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 010
-- statement:
--   File 010 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
--   * `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
--   * `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
--   * `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
--   * `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
--   * `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
--   * `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_3b.hex_43.Def_RPLib_FX_EtH2W_009

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 010

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
* `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
* `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
* `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_AbsWild_Loc`: S4-AbsWild, part 3 (Loc): local data at `Q_L` and the finite-level wild inertia `W L Q`
* `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
* `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
* `S4.Def_RP_EtCompact_BdP1`: S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1Pts =====
section

/-!
# S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)

* `P1.genPt K`: the generic point `(0)`; `closure {genPt} = univ`, so `P^1_K` is irreducible (hence connected).
* `P1.infPt K`: the point `∞ = (X₀)`; every point whose ideal contains `X₀` is `∞` (`P1.eq_infPt_of_X0_mem`).
* The image of the chart `chartA1 : A^1_K ⟶ P^1_K` is `D₊(X₀)`, its complement is `{∞}`, so `{∞}` is closed and
  `Spec κ(∞) ⟶ P^1_K` is a closed immersion; for algebraically closed `K`, `κ(∞) ≅ K` is algebraically closed.
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

universe u

variable (K : Type u) [Field K]

/-! ### The generic point -/

/-! ### The point at infinity -/

/-! ### The chart `A^1_K ⊆ P^1_K` and its complement `{∞}` -/

theorem P1.infPt_not_mem_range : P1.infPt K ∉ (chartA1 K).opensRange := by
  rw [P1.mem_range_chartA1_iff]
  exact fun h => h rfl

theorem P1.genPt_mem_range : P1.genPt K ∈ (chartA1 K).opensRange := by
  rw [P1.opensRange_chartA1, Proj.mem_basicOpen, P1.genPt_ideal, ← HomogeneousIdeal.mem_iff,
    HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]
  exact P1.X_ne_zero K 0

theorem P1.compl_range_chartA1 : ((chartA1 K).opensRange : Set (P1 K))ᶜ = {P1.infPt K} := by
  ext x
  rw [Set.mem_compl_iff, SetLike.mem_coe, P1.mem_range_chartA1_iff, Set.mem_singleton_iff, not_not]

theorem P1.isClosed_infPt : IsClosed ({P1.infPt K} : Set (P1 K)) := by
  rw [← P1.compl_range_chartA1]
  exact (chartA1 K).opensRange.isOpen.isClosed_compl

instance P1.isClosedImmersion_infPt :
    IsClosedImmersion ((P1 K).fromSpecResidueField (P1.infPt K)) :=
  isClosed_singleton_iff_isClosedImmersion.mp (P1.isClosed_infPt K)

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Cover =====
section

/-!
# S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)

* `dehom' = dehom ∘ swap` (`X₁ ↦ 1`, `X₀ ↦ t`), `awayDehom' : K[X₀, X₁]_(X₁) ≃ K[t]`, the chart
  `chartA1' : A^1_K ⟶ P^1_K` (`t ↦ [t : 1]`) with range `D₊(X₁)`.
* `P1.cover`: the two charts cover `P^1`; their overlap is nonempty and connected (`P^1` irreducible).
* **`P1.subsingleton_h1`**: `H^1(A^1, Λ) = 0 ⇒ H^1(P^1, Λ) = 0` (`subsingleton_h1_of_cover`).
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Chart1

end Chart1

section Cover

variable (K : Type u) [Field K]

theorem P1.mem_range_chartA1'_iff (x : P1 K) :
    x ∈ (chartA1' K).opensRange ↔ (X 1 : MvPolynomial (Fin 2) K) ∉ x.asHomogeneousIdeal := by
  rw [P1.opensRange_chartA1', Proj.mem_basicOpen]

/-- **The two charts cover `P^1`.** -/
theorem P1.cover (x : P1 K) : x ∈ (chartA1 K).opensRange ∨ x ∈ (chartA1' K).opensRange := by
  by_cases h : x = P1.infPt K
  · right
    rw [P1.mem_range_chartA1'_iff, h]
    exact P1.X1_not_mem K _ (P1.X0_mem_infPt K)
  · left
    exact (P1.mem_range_chartA1_iff K x).2 h

end Cover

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

instance LX.isDomain : IsDomain (LX k) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)

instance LX.isPrincipalIdealRing : IsPrincipalIdealRing (LX k) where
  principal J := by
    have h := IsLocalization.map_under (Submonoid.powers (X : k[X])) (LX k) J
    rw [← Ideal.span_singleton_generator (J.under k[X]), Ideal.map_span, Set.image_singleton] at h
    exact ⟨⟨_, h.symm⟩⟩

end LX

section Chart

variable (k : Type u) [Field k]

/-- `G_m = Spec k[X]_X`. -/
abbrev Gm : Scheme.{u} := Spec (CommRingCat.of (LX k))

theorem chartA1_preimage_range' :
    (chartA1 k) ⁻¹ᵁ (chartA1' k).opensRange = PrimeSpectrum.basicOpen (X : k[X]) := by
  rw [P1.opensRange_chartA1', chartA1, Scheme.Hom.comp_preimage, P1.chart0,
    Proj.awayι_preimage_basicOpen _ (P1.X_mem k 0) one_pos (P1.X_mem k 1) one_pos, SpecMap_preimage_basicOpen]
  congr 1
  show awayDehom _ = _
  rw [awayDehom_mk, map_pow, dehom_X1, pow_one]

end Chart

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_CurveHn =====
section

/-!
# S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)

* `gal_closed`: closed points of a finite type `k`-algebra (`k` algebraically closed) have trivial Galois groups
  (Mathlib `residueFieldIsoBase`);
* **`H_add_three_eq_zero`**: `H^(n+3)(Spec A, Λ) = 0` for a noetherian integrally closed domain of dimension `≤ 1`
  with `H²(η, -) = 0`, `R²g_* = 0` and Galois-trivial closed points (`R1Gen.H_push_gen_eq_zero` +
  `SgUnit.unitIsoPush`);
* **`A1.H_add_three_eq_zero`**, **`Gm.H_add_three_eq_zero`**: the hypotheses hold for `k[X]`, `k[X]_X` (Tsen +
  `R2Gen.isZero_R1_qt_of_C1`);
* **`P1.H_add_three_eq_zero`**: `H^(n+3)(P¹, Λ) = 0` (`P1.subsingleton_h_add_three`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen
  RamanujanPetersson.EtCompact.GenFrac

section Closed

end Closed

section Curves

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
  (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

omit [IsAlgClosed k] hl hΛ in
instance LX.finiteType : Algebra.FiniteType k (LX k) :=
  Algebra.FiniteType.trans (S := k[X]) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (X : k[X])) (LX k))

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

variable {x0 G}

variable (x0 G)

variable {x0 G} {b : (geomPtAt x0).point.fiber.obj V} {m : stalk Λ G x0}

theorem orbFun_equi (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) :
    Equi x0 G (orbFun x0 G b m) := by
  intro σ a
  by_cases ha : ∃ τ : Gal x0, (galAct x0 τ).app V b = a
  · obtain ⟨τ, rfl⟩ := ha
    rw [← galAct_mul, orbFun_val hst (σ * τ), orbFun_val hst τ, galRep_mul_apply]
  · have ha' : ¬ ∃ τ : Gal x0, (galAct x0 τ).app V b = (galAct x0 σ).app V a := by
      rintro ⟨τ, hτ⟩
      refine ha ⟨σ⁻¹ * τ, ?_⟩
      rw [galAct_mul, hτ, ← galAct_mul, inv_mul_cancel, galAct_one]
    unfold orbFun
    rw [dif_neg ha, dif_neg ha', map_zero]

theorem orbFun_self (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) :
    orbFun x0 G b m b = m := by
  have h := orbFun_val hst 1
  rw [galAct_one, map_one] at h
  exact h

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

theorem galTrEquiv_apply (σ : Gal (g y)) : galTrEquiv g y σ = galTr g y σ := rfl

end Equiv

section Chain

variable {X Y U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y) [IsOpenImmersion i]
  (Λ : Type u) [CommRing Λ] (G : EtSh Λ Y) (η : U')

/-- The Galois isomorphism `Gal (j' η) ≃* Gal (i η)` through `Gal η`. -/
def chainGal : Gal (j' η) ≃* Gal (i η) := (galTrEquiv j' η).trans (galTrEquiv i η).symm

theorem galTr_chainGal (σ : Gal (j' η)) : galTr i η (chainGal j' i η σ) = galTr j' η σ :=
  (galTrEquiv i η).apply_symm_apply (galTrEquiv j' η σ)

end Chain

section Gen

variable (B : Type) [CommRing B] [IsDomain B]

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

variable (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

/-- `chainGal` moved to arbitrary points. -/
def trGal (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0) (h1 : i η = x1) :
    Gal x0 ≃* Gal x1 := by
  subst h0 h1
  exact chainGal j' i η

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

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

end GenLoc

section Spec

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω)

/-- **`W L Q` is an `l'`-group**: `l ∤ |W L Q|` for every prime `l ≠ p = char K`. -/
theorem not_dvd_card_W {p : ℕ} [Fact p.Prime] [CharP K p] {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) :
    ¬ l ∣ Nat.card (W k h0 hk L) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [card_W]
  exact GOS.not_dvd_card_lower (locData k h0 hk L) le_rfl hl hlp

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Def =====
section

/-!
# S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`

`Pw0 K k h0 hk := ⨅ L, (W L Q).comap (rst L)` over all finite Galois `L ⊆ Ω` (`Ω / K` Galois). Then

* `exists_iota_eq`: every `y ∈ integralClosure A Ω` lies in some `S_L`;
* `pw0_stab`: elements of `Pw0` stabilise `Q` (they are in every finite-level inertia group);
* `pw0_normal`: `Pw0` is normalised by the stabiliser of `Q` (restrictions lie in the inertia groups of the
  `Q_L`, which normalise the `W L Q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Def

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

variable (K) in
/-- **The absolute wild inertia** `Pw0 = ⨅ L, (W L Q).comap (rst L) ⊆ Gal(Ω/K)`. -/
def Pw0 : Subgroup (Ω ≃ₐ[K] Ω) :=
  ⨅ L : FiniteGaloisIntermediateField K Ω, (W k h0 hk L).comap (rst L)

theorem mem_Pw0 {π : Ω ≃ₐ[K] Ω} : π ∈ Pw0 K k h0 hk ↔ ∀ L, rst L π ∈ W k h0 hk L :=
  Subgroup.mem_iInf

/-- **`Pw0` stabilises `Q`.** -/
theorem pw0_stab {π : Ω ≃ₐ[K] Ω} (hπ : π ∈ Pw0 K k h0 hk) (y : integralClosure A Ω) :
    π • y ∈ Q ↔ y ∈ Q := by
  obtain ⟨L, s, rfl⟩ := exists_iota_eq (K := K) y
  have hI := W_le_inertia k h0 hk L ((mem_Pw0 (K := K) k h0 hk).1 hπ L)
  rw [← iota_rst_smul]
  exact smul_mem_iff_of_mem_inertia (QL Q L) hI s

include h0 hk in
/-- An element of `Gal(Ω/K)` stabilising `Q` restricts into every finite-level inertia group. -/
theorem rst_mem_inertia_of_stab {σ : Ω ≃ₐ[K] Ω} (hσ : ∀ y : integralClosure A Ω, σ • y ∈ Q ↔ y ∈ Q)
    (L : FiniteGaloisIntermediateField K Ω) : rst L σ ∈ (QL Q L).inertia (L ≃ₐ[K] L) :=
  mem_inertia_of_forall k h0 hk L _ fun x => by
    show iota L (rst L σ • x) ∈ Q ↔ iota L x ∈ Q
    rw [iota_rst_smul]
    exact hσ _

end Def

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_Chart =====
section

/-!
# S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains

`B` etale over `k[X]` (`k` a field):
* `algebraMap_mem_nonZeroDivisors`, `algebraMap_injective`: `B` is flat, so nonzero polynomials stay regular;
* `comap_eq_bot_of_minimal`: minimal primes of `B` lie over `0`;
* **`isDomain_of_uniq`**: if only one prime of `B` lies over `0` (`GenPt.exists_chart_lift`), `B` is a domain
  (`B` is reduced, `EtKum.isReduced_of_loc`);
* **`isDedekindDomain_of_uniq`**: then `B` is a Dedekind domain (`EtDed.isDedekindDomain_of_unramified`).
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

variable (k : Type) [Field k] (B : Type) [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B]

/-- **A chart with one generic point is a domain.** -/
theorem isDomain_of_uniq [Nontrivial B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap k[X] B) = ⊥ →
      P₂.asIdeal.comap (algebraMap k[X] B) = ⊥ → P₁ = P₂) : IsDomain B := by
  have hred : IsReduced B := EtPBC.EtKum.isReduced_of_loc fun m hm =>
    EtPBC.EtKum.isDomain_loc_of_etale k[X] (Polynomial.not_isField k) B m hm
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  have := hM.isPrime
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal B) ≤ M)
  have hall : ∀ q ∈ minimalPrimes B, q = p := fun q hq =>
    congrArg PrimeSpectrum.asIdeal (huniq ⟨q, hq.1.1⟩ ⟨p, hp.1.1⟩ (comap_eq_bot_of_minimal k B hq)
      (comap_eq_bot_of_minimal k B hp))
  have hp0 : p = ⊥ := by
    have h1 : sInf (minimalPrimes B) = p :=
      le_antisymm (sInf_le hp) (le_sInf fun q hq => (hall q hq).ge)
    rw [← h1]
    exact (Ideal.sInf_minimalPrimes (I := (⊥ : Ideal B))).trans (nilradical_eq_zero B)
  have hbot : (⊥ : Ideal B).IsPrime := hp0 ▸ hp.1.1
  have : NoZeroDivisors B := ⟨fun {a b} hab => by
    have := hbot.mem_or_mem (Ideal.mem_bot.2 hab)
    simpa only [Ideal.mem_bot] using this⟩
  exact NoZeroDivisors.to_isDomain B

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtCompact_BdP1 =====
section

/-!
# S4-EtCompact, E6c (O9c-1): the boundary sheaf on `P¹` and the compactification `P1.cptOf j`

For a nonempty open `j : U ⟶ P¹` (`k = k̄`): `P1.genPt_mem_range`, `P1.isZero_bdQ` (the boundary sheaf
`Q = coker (j_! G → j_* G)` has zero generic stalk), **`P1.bdQ_acyclic`** (`H^(m+1)(P¹, Q) = 0`), the
compactification **`P1.cptOf j`** (`Z = P = P¹`) and **`P1.hcLshEquiv`**: `H^n_c(U, G) ≃ H^n(P¹, j_! G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- The generic point of `P¹` lies in every nonempty open. -/
theorem P1.genPt_mem_range {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j] [Nonempty U] :
    P1.genPt k ∈ Set.range j := by
  by_contra h
  have hc : closure ({P1.genPt k} : Set (P1 k)) ⊆ (Set.range j)ᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 h) j.isOpenEmbedding.isOpen_range.isClosed_compl
  rw [P1.closure_genPt] at hc
  obtain ⟨t⟩ := (inferInstance : Nonempty U)
  exact hc (Set.mem_univ (j t)) ⟨t, rfl⟩

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtH2W_Loc =====
section

/-!
# S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts

`k` algebraically closed, `t` a closed point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `FixAt k t jI G'`: on every etale chart `Spec B ⟶ A¹` (`B` a domain) and every point `v` over `t`, every lisse
  extension of `Λ` by `G'` (pulled back to `Spec B ×_{A¹} U`) has an `II B v`-fixed generic lift of `1`;
* `exists_pre_of_natIso`: preimages transported along a natural isomorphism;
* `exists_gg_lift`: on one chart, global germs of `j_* Q` lift through `j_* I` (`exists_lift_of_fix'`, `pushResBC`);
* **`epi_stalk_of_fixAt`**: for `0 → G' → I → Q → 0` on `U` with `G'` lisse, `FixAt` makes `(jI_* I)_t̄ → (jI_* Q)_t̄`
  onto (germs, `GenPt.exists_chart_lift`, `germ_mem_range`);
* **`locInf_of_fixAt`**: hence `LocInf k G` for `G` lisse on `A¹`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- Fixed generic lifts of `1` for every lisse extension of `Λ` by `G'`, on every etale chart over `t`. -/
def FixAt (t : A1 k) {U : Scheme.{0}} (jI : U ⟶ A1 k) [IsOpenImmersion jI] (G' : EtSh Λ U) : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k[X] B] [Algebra.Etale k[X] B] (v : Spec (CommRingCat.of B)),
    chMap k B v = t →
    ∀ (P : EtSh Λ (pullback (chMap k B) jI))
      (f : (res (pullback.snd (chMap k B) jI) Λ).obj G' ⟶ P)
      (g : P ⟶ unitSh Λ (pullback (chMap k B) jI)) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact → IsLisse Λ P →
        FixLift B v (pullback.fst (chMap k B) jI) g

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AbsWild_Cnj =====
section

/-!
# S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`

`Ω_A = (genS A).Ω = SeparableClosure κ0` with `κ0 = Frac A`.

* `conjK : Gal(genPt A) ≃* Gal(Ω_A/κ0)` (conjugation by `sepE`), with `conjK_open` (the `IPro.phi_open` pattern);
* `Pw A k h0 hk := (Pw0 κ0 k h0 hk).comap conjK`, with **`pw_stab`**, **`pw_normal`**, **`proUnit_pw`** and
  **`exists_pw_restr`** (`Pw` maps onto every finite-level `W L`);
* `A = k[X]`, `t` closed: `PwT k t ht Q hQ hQt` and **`wildBase_of_pw`**: `WildBase t jI G'` as soon as every
  `Pw`-invariant stalk element vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.AbsWild

section Cnj

variable (A : Type) [CommRing A] [IsDomain A]

theorem conjK_apply (σ : Gal (GenBr.genPt A)) (x : (EtCompact.GenPt.genS A).Ω) :
    conjK A σ x = EtCompact.GenPt.sepE A (σ ((EtCompact.GenPt.sepE A).symm x)) := rfl

/-- `galB (conj π)` is the action of `conjK π`. -/
theorem galB_conj_eq_smul (π : Gal (GenBr.genPt A))
    (y : integralClosure A (EtCompact.GenPt.genS A).Ω) :
    EtCompact.SpecLift.galB (EtCompact.GenPt.conj A π) y = conjK A π • y :=
  Subtype.ext rfl

/-- **Open subgroups of `Gal(genPt A)` contain `conjK`-preimages of open normal subgroups.** -/
theorem conjK_open (N : Subgroup (Gal (GenBr.genPt A))) (hN : IsOpen (N : Set (Gal (GenBr.genPt A)))) :
    ∃ N' : Subgroup ((EtCompact.GenPt.genS A).Ω ≃ₐ[EtCompact.GenFrac.κ0 A] (EtCompact.GenPt.genS A).Ω),
      IsOpen (N' : Set ((EtCompact.GenPt.genS A).Ω ≃ₐ[EtCompact.GenFrac.κ0 A] (EtCompact.GenPt.genS A).Ω)) ∧
      N'.Normal ∧ ∀ x, (conjK A).toMonoidHom x ∈ N' → x ∈ N := by
  obtain ⟨E, hE, hEN⟩ := (krullTopology_mem_nhds_one_iff _ _ (N : Set (Gal (GenBr.genPt A)))).mp
    (hN.mem_nhds N.one_mem)
  let b := Module.finBasis ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) E
  let S : Set (EtCompact.GenPt.genS A).Ω :=
    Set.range (fun i => EtCompact.GenPt.sepE A (b i : SeparableClosure ((Spec (CommRingCat.of A)).residueField
      (GenBr.genPt A))))
  have : Finite S := Set.finite_range _
  let E' := IntermediateField.adjoin (EtCompact.GenFrac.κ0 A) S
  have : FiniteDimensional (EtCompact.GenFrac.κ0 A) E' :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let E'' := IntermediateField.normalClosure (EtCompact.GenFrac.κ0 A) E' (EtCompact.GenPt.genS A).Ω
  refine ⟨E''.fixingSubgroup, E''.fixingSubgroup_isOpen, ?_, ?_⟩
  · rw [← IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  · intro x hx
    apply hEN
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    have hb : ∀ i, x (b i : SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))) =
        b i := by
      intro i
      have hS : EtCompact.GenPt.sepE A (b i : SeparableClosure ((Spec (CommRingCat.of A)).residueField
          (GenBr.genPt A))) ∈ E'' :=
        IntermediateField.le_normalClosure E' (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hx _ hS
      have h2 : EtCompact.GenPt.sepE A (x ((EtCompact.GenPt.sepE A).symm (EtCompact.GenPt.sepE A
          (b i : SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))))) =
          EtCompact.GenPt.sepE A (b i : SeparableClosure ((Spec (CommRingCat.of A)).residueField
            (GenBr.genPt A))) := h1
      rw [RingEquiv.symm_apply_apply] at h2
      exact (EtCompact.GenPt.sepE A).injective h2
    intro y hy
    have hy' : y = ((⟨y, hy⟩ : E) : SeparableClosure ((Spec (CommRingCat.of A)).residueField
        (GenBr.genPt A))) := rfl
    rw [hy', ← b.sum_repr ⟨y, hy⟩]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, map_sum, map_smul, hb]

end Cnj

section Pw

variable (A : Type) [CommRing A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈
    Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))

/-- **The absolute wild inertia** `Pw ⊆ Gal(genPt A)`: the `conjK`-pullback of `Pw0 = ⨅ L, rst⁻¹ (W L)`. -/
def Pw : Subgroup (Gal (GenBr.genPt A)) :=
  (Pw0 (EtCompact.GenFrac.κ0 A) k h0 hk).comap (conjK A).toMonoidHom

theorem mem_Pw {π : Gal (GenBr.genPt A)} :
    π ∈ Pw A k h0 hk ↔ conjK A π ∈ Pw0 (EtCompact.GenFrac.κ0 A) k h0 hk :=
  Iff.rfl

end Pw

section Base

open Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **`Pw` at a prime `Q` over a closed point `t` of `A¹_k`.** -/
def PwT (t : Spec (CommRingCat.of k[X])) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X]))))
    (Q : Ideal (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) (hQ : Q.IsPrime)
    (hQt : Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) = t.asIdeal) :
    Subgroup (Gal (GenBr.genPt k[X])) :=
  haveI := hQ
  Pw k[X] k (h0_of_over ht hQt) (hk_of_over k ht hQt)

end Base

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_WInf =====
section

/-!
# S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`

* `tInf k`, `jInf k`, `sInf k`: the point `∞` on the `∞`-chart `k[X]` (`X = 1/T`) and the overlap
  `U∞ = Spec k[X] ×_{P¹} A¹` with its two open immersions;
* **`WInf k G`** `:= WildBase (tInf k) (jInf k) ((res (sInf k) Λ).obj G)` (absolute wild inertia at `∞`);
* `WGen k G` (generic-stalk form, along `θ∞ = thetaP1 (chartA1 k) ∞`) and **`wInf_of_wGen`**;
* `WTame k F`: `Pw` acts trivially on the generic stalk of `F`;
* **`hc2_eq_zero_of_wInf`**: `H²_c(A¹, G) = 0` for `G` lisse with `WInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k]

/-- `sI : U∞ ⟶ A¹` (the `A¹` side of the overlap). -/
abbrev sInf : pullback (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) ⟶ A1 k :=
  pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)

end RamanujanPetersson.EtH2W

end

end


