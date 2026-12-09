-- Prove2me | Definitions.hex_b5.hex_af.Def_RPLib_FX_EtH2W_013
-- name    : RPLib_FX_EtH2W_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:26:50.666773+00:00
-- url     : https://prove2.me/theorems/b5af53cd-b501-5980-9a9c-bbca6de0be9f
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 013
-- statement:
--   File 013 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
--   * `S4.Def_RP_EtCompact_P1Cl`: S4-EtCompact, E0 (O7b): closed points of `P¹`
--   * `S4.Def_RP_EtCompact_P1Sky`: S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
--   * `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
--   * `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
--   * `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
--   * `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
--   * `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
--   * `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
--   * `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
--   * `S4.Def_RP_EtH2W_IStk`: S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly
--   * `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_4b.hex_58.Def_RPLib_FX_EtH2W_010
import Definitions.hex_1e.hex_10.Def_RPLib_FX_EtH2W_011

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 013

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
* `S4.Def_RP_EtCompact_P1Cl`: S4-EtCompact, E0 (O7b): closed points of `P¹`
* `S4.Def_RP_EtCompact_P1Sky`: S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
* `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
* `S4.Def_RP_EtH2W_Gen`: S4-EtH2-W (c): stalks of `j_*` at points of the open
* `S4.Def_RP_EtH2W_Leray`: S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`
* `S4.Def_RP_EtPBC_A_O2N1a`: S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`
* `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
* `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
* `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
* `S4.Def_RP_EtH2W_IStk`: S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly
* `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
-/

set_option autoImplicit false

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

end LX

section Chart

variable (k : Type u) [Field k]

/-- `G_m ⟶ A^1 ⟶ P^1` (`t ↦ [1 : t]`). -/
def chartGm : Gm k ⟶ P1 k :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (LX k))) ≫ chartA1 k

end Chart

end RamanujanPetersson.EtCompact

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

variable (k : Type) [Field k]

/-- **Every point of `P¹` other than the generic point is closed.** -/
theorem P1.isClosed_of_ne_genPt (y : P1 k) (hy : y ≠ P1.genPt k) : IsClosed ({y} : Set (P1 k)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  have hzy : z ≠ y := hz
  have key : ∃ O : Set (P1 k), IsOpen O ∧ z ∈ O ∧ y ∉ O := by
    rcases P1.cover k z with h | h
    · exact exists_open_of_chart k k[X] (chartA1 k) y hy z h hzy
    · exact exists_open_of_chart k k[X] (chartA1' k) y hy z h hzy
  obtain ⟨O, hO, hzO, hyO⟩ := key
  exact ⟨O, fun w hw (hw' : w = y) => hyO (hw' ▸ hw), hO, hzO⟩

/-- **Closed points of `P¹` have trivial Galois groups.** -/
theorem P1.gal_closed [IsAlgClosed k] (y : P1 k) (hy : IsClosed ({y} : Set (P1 k))) : Subsingleton (Gal y) := by
  have hy' : y ≠ P1.genPt k := by
    rintro rfl
    have h := (P1.isGenericPoint_genPt k).def
    rw [hy.closure_eq] at h
    have h2 : P1.infPt k ∈ ({P1.genPt k} : Set (P1 k)) := h ▸ Set.mem_univ _
    rw [Set.mem_singleton_iff] at h2
    exact P1.infPt_not_mem_range k (by rw [h2]; exact RamanujanPetersson.EtCompact.P1.genPt_mem_range k)
  rcases P1.cover k y with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have := isAlgClosed_of_chart k (chartA1 k) t hy'
    exact gal_subsingleton _
  · have := isAlgClosed_of_chart k (chartA1' k) t hy'
    exact gal_subsingleton _

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_P1Sky =====
section

/-!
# S4-EtCompact, E1b (O7b): `H¹` of point-supported sheaves on a union of two affines; `P¹`

* **`sections_surj_cover`**: for a short exact `0 → X₁ → X₂ → X₃ → 0` with `X₁` supported on closed points (Galois-trivial
  there), global sections of `X₂ → X₃` are surjective on `Y = U ∪ V` with `U`, `V`, `U ∩ V` affine;
* **`H1_eq_zero_of_cover`**: then `H¹(Y, X₁) = 0` (Cartan's argument with `0 → F → god F → Q → 0`);
* `P1.isLocallyNoetherian`; **`P1.H1_closed`**: `H¹(P¹, Z) = 0` when `Z` has zero stalk at the generic point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

end RamanujanPetersson.EtCompact.Cech

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtCompact Polynomial

variable (k : Type) [Field k]

instance P1.isLocallyNoetherian : IsLocallyNoetherian (P1 k) := by
  have hA : IsNoetherianRing Γ(A1 k, ⊤) :=
    isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso (CommRingCat.of k[X])).symm.commRingCatIsoToRingEquiv
  let S : Bool → (P1 k).affineOpens := fun b =>
    cond b ⟨(chartA1 k).opensRange, isAffineOpen_opensRange _⟩ ⟨(chartA1' k).opensRange, isAffineOpen_opensRange _⟩
  refine isLocallyNoetherian_of_affine_cover (S := S) ?_ fun b => ?_
  · refine top_unique fun x _ => ?_
    rw [Opens.mem_iSup]
    rcases P1.cover k x with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · cases b
    · exact isNoetherianRing_of_ringEquiv _ (IsOpenImmersion.ΓIsoTop (chartA1' k)).commRingCatIsoToRingEquiv
    · exact isNoetherianRing_of_ringEquiv _ (IsOpenImmersion.ΓIsoTop (chartA1 k)).commRingCatIsoToRingEquiv

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_GenSp =====
section

/-!
# (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points

`R` a ring, `t` a point of `Spec R` with `Om t` algebraically closed and `chi t : R → Om t` surjective (a closed
point over `k = k̄`), `Ω` a separably closed `R`-field, `𝔓` a prime of the integral closure of `R` in `Ω` over
`ker (chi t)`.

* `ResPt.psi_map`: `psi` is natural in the etale neighbourhood;
* `chartHom k`: the `R`-algebra map of a morphism `k : specE P₄ ⟶ specE P` of standard charts (`map_chartHom`);
* `gl t 𝔓 hκ hker P a'`: the generic lift `P.Ring →ₐ[R] Ω` of a fibre point `a'` of `specE R P.Ring`;
* `gl_map`: `gl` is natural along maps of standard charts; `gl_indep`: the induced `Spec Ω ⟶ W` does not depend
  on the standard chart;
* `genL W a : Spec Ω ⟶ W.left` (any chart computes it: `genL_eq`), natural in `W` (`genL_map`);
* for a geometric point `s` with `s.pt = Spec (algebraMap R s.Ω)` (`genL_w`): `spNat` the natural transformation
  `(geomPtAt t).point.fiber ⟶ s.point.fiber` and `spHom : s.point ⟶ (geomPtAt t).point`, the morphism of points
  whose `sheafFiber` is the specialization map `F_t̄ → F_s` (`spNat_left`: the lift of `a` is `genL W a`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

end Chart

section Lift

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- The generic lift `P.Ring →ₐ[R] Ω` of a fibre point of a standard chart. -/
def gl (P : StandardEtalePair R) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) : P.Ring →ₐ[R] Ω :=
  letI := (chi t).hom.toAlgebra
  genLift 𝔓 P hκ hker (psiS t P a')

/-- (C2d-iv) The generic lift `Spec Ω ⟶ W` of a fibre point `a` of `geomPtAt t` over `W`. -/
def genL (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    Spec (CommRingCat.of Ω) ⟶ W.left :=
  Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker (exists_std t W a).choose
    (exists_std t W a).choose_spec.choose_spec.choose).toRingHom) ≫ (exists_std t W a).choose_spec.choose.left

end Lift

section Sp

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

end

-- ===== S4.Def_RP_EtCompact_PushBC =====
section

/-!
# S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart

For an etale `c : V ⟶ X` and any `j : U ⟶ X`, put `U' = V ×_X U` with `j' = fst : U' ⟶ V`, `i = snd : U' ⟶ U`.
* `etBC`: `etComp c ⋙ etPull j ≅ etPull j' ⋙ etComp i` (`(W → V → X) ×_X U ≅ W ×_V U'` over `U`);
* **`pushResBC`**: `j_* ⋙ c^* ≅ i^* ⋙ j'_*` on etale sheaves (base change for an etale map);
* `stkBC` (`c` an open immersion): `(j_* G)_(c t) ≅ (j'_* (i^* G))_t`;
* **`stalkEquivBC`** (b2 on a chart): for `c : Spec A ⟶ X`, `j` open, `G` lisse, `t` closed,
  `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}`;
* on `P¹`: `p1Chart k s` (`chartA1` or `chartA1'`) and `p1Pt k s` with `p1Chart k s (p1Pt k s) = s` (closed if `s` is),
  `nonempty_pb` (`U ×_{P¹} A¹ ≠ ∅` for `U` nonempty), **`stalkEquivP1`**: `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PushBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Gen

end Gen

section Chart

open RamanujanPetersson.EtCompact.RelFull

end Chart

section P1

open RamanujanPetersson.EtCompact.RelFull

variable (k : Type) [Field k]

theorem exists_p1Pt (s : P1 k) : ∃ t : A1 k, p1Chart k s t = s := by
  have h : s ∈ (p1Chart k s).opensRange := by
    unfold p1Chart
    split_ifs with h
    · exact h
    · exact (P1.cover k s).resolve_left h
  rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange] at h
  exact h

/-- The point of the chart `p1Chart k s` over `s`. -/
def p1Pt (s : P1 k) : A1 k := (exists_p1Pt k s).choose

theorem p1Chart_p1Pt (s : P1 k) : p1Chart k s (p1Pt k s) = s := (exists_p1Pt k s).choose_spec

theorem isClosed_p1Pt (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) : IsClosed ({p1Pt k s} : Set (A1 k)) := by
  have e : (p1Chart k s) ⁻¹' {s} = {p1Pt k s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact (p1Chart k s).isOpenEmbedding.injective (h.trans (p1Chart_p1Pt k s).symm)
    · rintro rfl
      exact p1Chart_p1Pt k s
  rw [← e]
  exact hs.preimage (p1Chart k s).continuous

instance nonempty_pb {U : Scheme.{0}} (j : U ⟶ P1 k) [IsOpenImmersion j] [Nonempty U] (s : P1 k) :
    Nonempty (pullback (p1Chart k s) j : Scheme.{0}) := by
  obtain ⟨p, ⟨x, hx⟩, ⟨y, hy⟩⟩ := nonempty_preirreducible_inter (p1Chart k s).isOpenEmbedding.isOpen_range
    j.isOpenEmbedding.isOpen_range ⟨_, p1Pt k s, rfl⟩ (Set.range_nonempty _)
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y (hx.trans hy.symm)
  exact ⟨z⟩

end P1

end RamanujanPetersson.EtCompact.PushBC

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

end Equiv

section Chain

end Chain

section Gen

variable (B : Type) [CommRing B] [IsDomain B]

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

variable (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

omit [IsDomain A0] [IsDomain A] in
theorem trIso_galRep (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (σ : Gal x0) (m : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) x0) :
    (trIso A0 A j' i Λ G η h0 h1).hom.hom (galRep Λ ((push j' Λ).obj ((res i Λ).obj G)) x0 σ m) =
      galRep Λ G x1 (trGal A0 A j' i η h0 h1 σ) ((trIso A0 A j' i Λ G η h0 h1).hom.hom m) := by
  subst h0 h1
  exact chainIso_galRep j' i Λ G η σ _ (galTr_chainGal j' i η σ).symm m

/-- The matching isomorphism of generic Galois groups. -/
def genGal [Nonempty U'] : Gal (GenBr.genPt A0) ≃* Gal (GenBr.genPt A) :=
  trGal A0 A j' i (genEta A0 A j' i) (genEta_fst A0 A j' i) (genEta_snd A0 A j' i)

/-- **Galois equivariance of `genIso`.** -/
theorem genIso_galRep [Nonempty U'] (σ : Gal (GenBr.genPt A0))
    (m : stalk Λ ((push j' Λ).obj ((res i Λ).obj G)) (GenBr.genPt A0)) :
    (genIso A0 A j' i Λ G).hom.hom (galRep Λ ((push j' Λ).obj ((res i Λ).obj G)) (GenBr.genPt A0) σ m) =
      galRep Λ G (GenBr.genPt A) (genGal A0 A j' i σ) ((genIso A0 A j' i Λ G).hom.hom m) :=
  trIso_galRep A0 A j' i Λ G _ _ _ σ m

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- The generic Galois isomorphism `θ_s : Gal(η̄_{A¹}) ≃* Gal(η̄_A)` on the chart at `s`. -/
def thetaP1 (s : P1 k) : Gal (GenBr.genPt (Polynomial k)) ≃* Gal (GenBr.genPt A) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  genGal (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- `resTrIso⁻¹` is natural in the sheaf. -/
theorem resTrIso_inv_natural {U : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U) {F F' : EtSh Λ X}
    (φ : F ⟶ F') :
    ((geomPtAt (g y)).stalkF Λ).map φ ≫ (resTrIso g y Λ F').inv =
      (resTrIso g y Λ F).inv ≫ ((geomPtAt y).stalkF Λ).map ((res g Λ).map φ) := by
  rw [Iso.comp_inv_eq, Category.assoc, resTrIso_natural Λ g y φ, Iso.inv_hom_id_assoc]

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtCompact_BdSeq =====
section

/-!
# S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`

For an open immersion `j : U ⟶ X` and `G` on `U`:
* `cnt j G : j_! j^* j_* G ⟶ j_* G` (the counit; mono), `bdQ j G` its cokernel, **`bd_shortExact`**;
* `lshIso j G : j_! G ≅ j_! j^* j_* G`; the long exact sequence maps `cmp` (`H^n(j_! G) → H^n(j_* G)`) and
  `toQ`; elementwise exactness **`bd_exact₂`**, `toQ_cmp`, **`cmp_exact`**.

The boundary map `bdδ` and the other exactness statements are in `Def_RP_EtCompact_BdLes`, the injectivity and
surjectivity of `cmp` and `H^0(X, j_* G) ≃ H^0(U, G)` in `Def_RP_EtCompact_BdCmp`, the `P¹` part in
`Def_RP_EtCompact_BdP1`. (Split for compile time: every declaration mentioning `H` costs the kernel ≥ 2 s.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- The boundary sheaf `Q = coker (j_! G ⟶ j_* G)`. -/
abbrev bdQ (G : EtSh Λ U) : EtSh Λ X := cokernel (cnt j G)

/-- The boundary short complex `j_! j^* j_* G ⟶ j_* G ⟶ Q`. -/
abbrev bdSC (G : EtSh Λ U) : ShortComplex (EtSh Λ X) := Cech.cokSC (cnt j G)

end RamanujanPetersson.EtCompact.BdSeq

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

/-- **`Pw0` is normalised by the stabiliser of `Q`.** -/
theorem pw0_normal {σ : Ω ≃ₐ[K] Ω} (hσ : ∀ y : integralClosure A Ω, σ • y ∈ Q ↔ y ∈ Q)
    {π : Ω ≃ₐ[K] Ω} (hπ : π ∈ Pw0 K k h0 hk) : σ⁻¹ * π * σ ∈ Pw0 K k h0 hk := by
  rw [mem_Pw0 (K := K) k h0 hk] at hπ ⊢
  intro L
  rw [map_mul, map_mul, map_inv]
  exact conj_mem_W k h0 hk L (rst_mem_inertia_of_stab k h0 hk hσ L) (hπ L)

end Def

end RamanujanPetersson.AbsWild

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

section Onto

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **`Pw0` is pro-(prime to `l`)**: `ProUnit Λ Pw0` when `l ≠ p` and `l ^ m = 0` in `Λ`. -/
theorem proUnit_pw0 (Λ : Type*) [CommRing Λ] {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) : EtH2W.ProUnit Λ (Pw0 K k h0 hk) := by
  intro N hN hNn
  have hcl : IsClosed (N : Set (Ω ≃ₐ[K] Ω)) := Subgroup.isClosed_of_isOpen N hN
  let F : IntermediateField K Ω := IntermediateField.fixedField N
  have hFN : F.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hcl⟩
  have hfg : FiniteDimensional K F ∧ IsGalois K F :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois F).1
      ⟨by rw [hFN]; exact hN, by rw [hFN]; exact hNn⟩
  have := hfg.1
  have := hfg.2
  let L : FiniteGaloisIntermediateField K Ω := ⟨F⟩
  have hker : (rst L).ker = N := by
    rw [← hFN]
    exact IntermediateField.restrictNormalHom_ker F
  let f : Pw0 K k h0 hk →* (L ≃ₐ[K] L) := (rst L).comp (Pw0 K k h0 hk).subtype
  have hsub : N.subgroupOf (Pw0 K k h0 hk) = f.ker := by
    rw [← hker]
    exact MonoidHom.comap_ker _ _
  have hle : f.range ≤ W k h0 hk L := by
    rintro _ ⟨x, rfl⟩
    exact (mem_Pw0 (K := K) k h0 hk).1 x.2 L
  rw [hsub, Subgroup.index_ker]
  refine isUnit_natCast_of_not_dvd hl hΛ fun hd => not_dvd_card_W k h0 hk L (p := p) hl hlp ?_
  exact hd.trans (Subgroup.card_dvd_of_le hle)

end Onto

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_Gen =====
section

/-!
# S4-EtH2-W (c): stalks of `j_*` at points of the open

`j : Y ⟶ X` an open immersion, `u0 : Y`.
* **`pushGenIso j u0 F : (j_* F)_{j u0} ≅ F_{u0}`** (`resTrIso`, counit of `res j ⊣ j_*`), natural in `F`
  (`pushGenIso_natural`) and Galois equivariant along `galTr` (`pushGenIso_galRep`);
* `isIso_stalk_unitPush`: `Λ_X → j_* Λ_Y` is an isomorphism on the stalk at `j u0`;
* `isOpen_ker_galRep_of_finite`: a finite stalk has an open Galois kernel.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ] {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y)

/-- `pushGenIso` is natural. -/
theorem pushGenIso_natural {F F' : EtSh Λ Y} (φ : F ⟶ F') :
    ((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map φ) ≫ (pushGenIso j u0 F').hom =
      (pushGenIso j u0 F).hom ≫ ((geomPtAt u0).stalkF Λ).map φ := by
  have h1 := SpNat.resTrIso_natural Λ j u0 ((push j Λ).map φ)
  have h2 : ((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map φ) ≫ (resTrIso j u0 Λ ((push j Λ).obj F')).inv =
      (resTrIso j u0 Λ ((push j Λ).obj F)).inv ≫
        ((geomPtAt u0).stalkF Λ).map ((res j Λ).map ((push j Λ).map φ)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  rw [pushGenIso_hom, pushGenIso_hom, reassoc_of% h2, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact (resAdj j Λ).counit_naturality φ

theorem pushGenIso_natural_apply {F F' : EtSh Λ Y} (φ : F ⟶ F') (m : stalk Λ ((push j Λ).obj F) (j u0)) :
    (pushGenIso j u0 F').hom.hom ((((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map φ)).hom m) =
      (((geomPtAt u0).stalkF Λ).map φ).hom ((pushGenIso j u0 F).hom.hom m) :=
  congrArg (fun ψ => ModuleCat.Hom.hom ψ m) (pushGenIso_natural j u0 φ)

/-- On the stalk at `j u0`, `unitPush` is `resTrIso⁻¹` followed by `j^* Λ_X ≅ Λ_Y`. -/
theorem stalk_unitPush_comp :
    ((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush j) ≫ (pushGenIso j u0 (unitSh Λ Y)).hom =
      (resTrIso j u0 Λ (unitSh Λ X)).inv ≫ ((geomPtAt u0).stalkF Λ).map (resUnitIsoOf (Λ := Λ) j).hom := by
  have h1 := SpNat.resTrIso_natural Λ j u0 (ParExt.unitPush (Λ := Λ) j)
  have h2 : ((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush j) ≫
      (resTrIso j u0 Λ ((push j Λ).obj (unitSh Λ Y))).inv =
      (resTrIso j u0 Λ (unitSh Λ X)).inv ≫ ((geomPtAt u0).stalkF Λ).map ((res j Λ).map (ParExt.unitPush j)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have h3 : (res j Λ).map (ParExt.unitPush (Λ := Λ) j) ≫ (resAdj j Λ).counit.app (unitSh Λ Y) =
      (resUnitIsoOf (Λ := Λ) j).hom := by
    have := ParExt.adj_tri (resAdj j Λ) (resUnitIsoOf (Λ := Λ) j)
    rw [Iso.inv_comp_eq, Category.comp_id] at this
    exact this
  rw [pushGenIso_hom, reassoc_of% h2, ← Functor.map_comp, h3]

instance isIso_stalk_unitPush : IsIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j)) := by
  have h := stalk_unitPush_comp j u0 (Λ := Λ)
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Leray =====
section

/-!
# S4-EtH2-W (e): the Leray step `H²(X, g_* N) = 0` from `H²(Y, N) = 0` and `R¹g_* N = 0`

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`), a variant of `LerayG.H_push_two_eq_zero'` that needs
`Ext²(B, N) = 0` for the one object `N` only (not for all objects):
* **`LerayG.H_push_two_eq_zero_of`**: `Ext²(A, R N) = 0` when `Ext²(B, N) = 0` and every `A`-section of `R¹R N`
  lifts to `R (I/N)`;
* `LerayG.H_push_two_eq_zero_of_epi`: the same when `R I ⟶ R (I/N)` is an epimorphism (`R¹R N = 0`).
Specialised to `pull g ⊣ push g` (étale cohomology `H Λ`):
* **`H_push_two_eq_zero_of_epi`**: `H²(X, g_* N) = 0` when `H²(Y, N) = 0` and `g_* I ⟶ g_* (I/N)` is epi.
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

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {X Y : Scheme.{u}} {g : Y ⟶ X} {Λ : Type u} [CommRing Λ]

/-- **`H²(X, g_* N) = 0`** when `H²(Y, N) = 0` and `g_* I ⟶ g_* (I/N)` is an epimorphism (`R¹g_* N = 0`). -/
theorem H_push_two_eq_zero_of_epi (N : EtSh Λ Y) (h2 : ∀ e : H Λ N 2, e = 0)
    (hepi : Epi (LerayG.pushπ (push g Λ) N)) (e : H Λ ((push g Λ).obj N) 2) : e = 0 := by
  have := LerayG.pzm (pullAdj g Λ)
  exact LerayG.H_push_two_eq_zero_of_epi (pullAdj g Λ) (pullConst Λ g (ModuleCat.of Λ Λ)) N h2 hepi e

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtPBC_A_O2N1a =====
section

/-!
# S4-EtPBC-A, O2 M5 N1a: Galois transport along an etale map, and `Λ_U ≅ g^* Λ_X` with `1 ↦ 1`

For an etale `g : U ⟶ X` and `y : U` (generalizing `GalTr`, which treats open immersions):
* `eE g y`: the geometric points `ȳ ≫ g` and `(g y)‾` are isomorphic (`κ(y)/κ(g y)` is finite separable, so
  `κ(y)^sep` is a separable closure of `κ(g y)`); `sepE g y : κ(g y)^sep ≃ κ(y)^sep`;
* `galTrE g y : Gal y →* Gal (g y)` (conjugation by `sepE`, `galTrE_left`);
* `resTrIsoE g y Λ F : (g^* F)_ȳ ≅ F_(g y)‾`, natural (`resTrIsoE_natural`) and **Galois equivariant**
  (`galRep_resTrE`: `galRep (g^* F) y σ` corresponds to `galRep F (g y) (galTrE σ)`);
* `unitRes g Λ : Λ_U ⟶ g^* Λ_X` (the section `1` goes to the restriction of `1`), `resTrIsoE_unitRes`
  (`1 ↦ 1` on stalks), **`isIso_unitRes`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTrE

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtPBC.GenAlg

universe u

variable {U X : Scheme.{u}} (g : U ⟶ X) (y : U)

variable [Etale g]

/-- `galTrE` is a group homomorphism. -/
def galTrEHom : Gal y →* Gal (g y) where
  toFun := galTrE g y
  map_one' := AlgEquiv.ext fun x => (sepE g y).symm_apply_apply x
  map_mul' σ ρ := AlgEquiv.ext fun x =>
    congrArg (fun z => (sepE g y).symm (σ z)) ((sepE g y).apply_symm_apply (ρ (sepE g y x))).symm

theorem galTrE_left (σ : Gal y) :
    (eE g y).hom.left ≫ galSpec (g y) (galTrE g y σ) ≫ (eE g y).inv.left = galSpec y σ := by
  change Spec.map (CommRingCat.ofHom (sepE g y : SeparableClosure (X.residueField (g y)) →+*
      SeparableClosure (U.residueField y))) ≫ galSpec (g y) (galTrE g y σ) ≫ Spec.map (CommRingCat.ofHom
      ((sepE g y).symm : SeparableClosure (U.residueField y) →+* SeparableClosure (X.residueField (g y)))) =
    galSpec y σ
  rw [galSpec, galSpec, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  change sepE g y ((sepE g y).symm (σ (sepE g y ((sepE g y).symm x)))) = σ x
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

variable (Λ : Type u) [CommRing Λ]

/-- **Galois equivariance of `resTrIsoE`**. -/
theorem stalkAut_resTrE (F : EtSh Λ X) (σ : Gal y) :
    ((geomPtAt y).stalkAut Λ (galSpec y σ) (galSpec_comp y σ)).app ((res g Λ).obj F) ≫
        (resTrIsoE g y Λ F).hom =
      (resTrIsoE g y Λ F).hom ≫
        ((geomPtAt (g y)).stalkAut Λ (galSpec (g y) (galTrE g y σ)) (galSpec_comp (g y) _)).app F := by
  have hτs : ((eE g y).hom.left ≫ galSpec (g y) (galTrE g y σ) ≫ (eE g y).inv.left) ≫ ((geomPtAt y).map g).pt =
      ((geomPtAt y).map g).pt := by
    rw [galTrE_left]
    exact map_aut g (geomPtAt y) (galSpec_comp y _)
  have hP := stalkAut_ptIso Λ (eE g y) (galSpec (g y) (galTrE g y σ)) (galSpec_comp (g y) _) hτs
  have hP' : (ptIsoSheafFiber Λ (GPtIso.ptIso (eE g y))).inv ≫
      (geomPtAt (g y)).stalkAut Λ (galSpec (g y) (galTrE g y σ)) (galSpec_comp (g y) _) =
      ((geomPtAt y).map g).stalkAut Λ _ hτs ≫ (ptIsoSheafFiber Λ (GPtIso.ptIso (eE g y))).inv := by
    erw [Iso.inv_comp_eq, ← Category.assoc, ← hP, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hA := resFib_stalkAut g (geomPtAt y) Λ (galSpec_comp y σ) F
  have hC := stalkAut_congr Λ ((geomPtAt y).map g) (map_aut g (geomPtAt y) (galSpec_comp y σ)) hτs
    (galTrE_left g y σ).symm
  rw [resTrIsoE_hom]
  erw [← Category.assoc, hA, hC, Category.assoc, ← NatTrans.comp_app, ← hP', NatTrans.comp_app, Category.assoc]
  rfl

theorem galRep_resTrE (F : EtSh Λ X) (σ : Gal y) (v : stalk Λ ((res g Λ).obj F) y) :
    (resTrIsoE g y Λ F).hom.hom (galRep Λ ((res g Λ).obj F) y σ v) =
      galRep Λ F (g y) (galTrE g y σ) ((resTrIsoE g y Λ F).hom.hom v) :=
  congrArg (fun φ => ModuleCat.Hom.hom φ v) (stalkAut_resTrE g y Λ F σ)

/-! ### `Λ_U ⟶ g^* Λ_X` -/

end RamanujanPetersson.EtCompact.GalTrE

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

/-- **A chart with one generic point is a Dedekind domain.** -/
theorem isDedekindDomain_of_uniq [Nontrivial B]
    (huniq : ∀ P₁ P₂ : PrimeSpectrum B, P₁.asIdeal.comap (algebraMap k[X] B) = ⊥ →
      P₂.asIdeal.comap (algebraMap k[X] B) = ⊥ → P₁ = P₂) : IsDedekindDomain B :=
  haveI := isDomain_of_uniq k B huniq
  EtPBC.EtDed.isDedekindDomain_of_unramified k[X] B (algebraMap_injective k B)

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Bdry =====
section

/-!
# S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart

`k` an algebraic closure of a finite field, `l^m Λ = 0` with `l` invertible in `k`, `j = chartA1 k`, `G` lisse on
`A¹`. Write `c∞ = p1Chart k ∞ : A¹ ⟶ P¹` (the chart at infinity), `t∞ = p1Pt k ∞` (its origin),
`j' = fst : A¹ ×_{P¹} A¹ ⟶ A¹` and `i = snd` (the punctured chart).
* **`hc2_eq_zero_of_chart`**: if the stalk map at `t∞` of `j'_* i^*(I ⟶ I/G)` is epi then `H²_c(A¹, G) = 0`
  (`epi_pushπ_of_bdry`: the boundary of `j` is `{∞}` (`P1.mem_range_chartA1_iff`); `epi_stalk_push_of_chart`;
  `hc2_eq_zero_of_epi`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
  (hΛ : ((l ^ m : ℕ) : Λ) = 0)

/-- The local condition at `∞` (`R¹j_* G = 0` at `∞`), on the chart at infinity. -/
def LocInf (G : EtSh Λ (A1 k)) : Prop :=
  Epi (((geomPtAt (PushBC.p1Pt k (P1.infPt k))).stalkF Λ).map
    ((push (pullback.fst (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ).map
      ((res (pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ).map (cokernel.π (Injective.ι G)))))

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IPl =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form

For `A → B` injective with `g := Spec.map (A → B)` étale, `g (genPt B) = genPt A` (`gM_genPt`). The composite
`EE : Ω_A ≃+* Ω_B` of the identifications behind `conj` (`GenPt.sepE`), `GalTrE.sepE` and the point transport
`sepCongr` is `A`-linear (`EE_algebraMap`, from the `Over`-isomorphisms of geometric points and faithfulness of
`Spec`). `phi := galCongr ∘ galTrE g (genPt B) : Gal(genPt B) →* Gal(genPt A)` satisfies
`conj A (phi σ) = EE⁻¹ ∘ conj B σ ∘ EE` (`conj_phi`); it is injective (`phi_injective`), and every `ρ` whose
`EE`-conjugate fixes `B` is in its range (`exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPl

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac

section Congr

universe u

end Congr

section Gen

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- The Galois map of the chart, `Gal(genPt B) →* Gal(genPt A)`. -/
def phi : Gal (GenBr.genPt B) →* Gal (GenBr.genPt A) :=
  (galCongr (gM_genPt hAB)).toMonoidHom.comp (GalTrE.galTrEHom (gM A B) (GenBr.genPt B))

/-- HEADLINE: `conj A (phi σ) = EE⁻¹ ∘ conj B σ ∘ EE`. -/
theorem conj_phi (σ : Gal (GenBr.genPt B)) (x : (GenPt.genS A).Ω) :
    GenPt.conj A (phi A B hAB σ) x = (EE A B hAB).symm (GenPt.conj B σ (EE A B hAB x)) := by
  have h1 : ∀ z, phi A B hAB σ z = sepCongr (gM_genPt hAB) ((GalTrE.sepE (gM A B) (GenBr.genPt B)).symm
      (σ (GalTrE.sepE (gM A B) (GenBr.genPt B) ((sepCongr (gM_genPt hAB)).symm z)))) := by
    intro z
    rw [phi, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, galCongr_apply]
    rfl
  have e1 : ∀ z, (GenPt.sepE B).symm (GenPt.sepE B z) = z := fun z => (GenPt.sepE B).symm_apply_apply z
  rw [GenPt.conj_apply, GenPt.conj_apply]
  change GenPt.sepE A (phi A B hAB σ ((GenPt.sepE A).symm x)) = GenPt.sepE A (sepCongr (gM_genPt hAB)
    ((GalTrE.sepE (gM A B) (GenBr.genPt B)).symm ((GenPt.sepE B).symm (GenPt.sepE B (σ ((GenPt.sepE B).symm
      (GenPt.sepE B (GalTrE.sepE (gM A B) (GenBr.genPt B) ((sepCongr (gM_genPt hAB)).symm
        ((GenPt.sepE A).symm x))))))))))
  rw [e1, e1, h1]

/-- HEADLINE: `EE` is `A`-linear. -/
theorem EE_algebraMap (a : A) :
    EE A B hAB (algebraMap A (GenPt.genS A).Ω a) = algebraMap B (GenPt.genS B).Ω (algebraMap A B a) := by
  have h2 : Spec.map (CommRingCat.ofHom (EE A B hAB : (GenPt.genS A).Ω →+* (GenPt.genS B).Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (GenPt.genS A).Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap B (GenPt.genS B).Ω)) ≫ gM A B :=
    (congrArg (fun p => Spec.map (CommRingCat.ofHom (EE A B hAB : (GenPt.genS A).Ω →+* (GenPt.genS B).Ω)) ≫ p)
      (GenPt.genS_pt A).symm).trans ((specMap_EE A B hAB).trans (congrArg (· ≫ gM A B) (GenPt.genS_pt B)))
  have h3 : CommRingCat.ofHom (algebraMap A (GenPt.genS A).Ω) ≫
      CommRingCat.ofHom (EE A B hAB : (GenPt.genS A).Ω →+* (GenPt.genS B).Ω) =
      CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (algebraMap B (GenPt.genS B).Ω) :=
    Spec.map_injective ((Spec.map_comp _ _).trans (h2.trans (Spec.map_comp _ _).symm))
  exact congrArg (fun f => f.hom a) h3

/-- HEADLINE: every `ρ` whose `EE`-conjugate fixes `B` is in the range of `phi`. -/
theorem exists_phi_eq (ρ : Gal (GenBr.genPt A))
    (hρ : ∀ b : B, EE A B hAB (GenPt.conj A ρ ((EE A B hAB).symm (algebraMap B (GenPt.genS B).Ω b))) =
      algebraMap B (GenPt.genS B).Ω b) :
    ∃ σ : Gal (GenBr.genPt B), phi A B hAB σ = ρ := by
  let ρ' : (GenPt.genS B).Ω ≃+* (GenPt.genS B).Ω :=
    (EE A B hAB).symm.trans ((GenPt.conj A ρ).toRingEquiv.trans (EE A B hAB))
  let R := (GenPt.sepE B).trans (ρ'.trans (GenPt.sepE B).symm)
  have hR : ∀ r : (Spec (CommRingCat.of B)).residueField (GenBr.genPt B),
      R (algebraMap _ (SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) r) =
        algebraMap _ _ r := by
    intro r
    show (GenPt.sepE B).symm (ρ' (GenPt.sepE B (algebraMap _ _ r))) = _
    have hfx := fix_κ0 B ρ'.toRingHom hρ ((ptResidueIso (GenBr.genPt B)).hom.hom r)
    have e3 : ρ' (algebraMap (κ0 B) (SeparableClosure (κ0 B)) ((ptResidueIso (GenBr.genPt B)).hom.hom r)) =
        algebraMap (κ0 B) (SeparableClosure (κ0 B)) ((ptResidueIso (GenBr.genPt B)).hom.hom r) := hfx
    rw [GenPt.sepE_algebraMap, e3, ← GenPt.sepE_algebraMap, RingEquiv.symm_apply_apply]
  let σ : Gal (GenBr.genPt B) := AlgEquiv.ofRingEquiv (f := R) hR
  refine ⟨σ, conj_injective A fun x => ?_⟩
  rw [conj_phi]
  have e1 : ∀ z, GenPt.sepE B ((GenPt.sepE B).symm z) = z := fun z => (GenPt.sepE B).apply_symm_apply z
  have e2 : ∀ z, (EE A B hAB).symm (EE A B hAB z) = z := fun z => (EE A B hAB).symm_apply_apply z
  change (EE A B hAB).symm (GenPt.sepE B ((GenPt.sepE B).symm (EE A B hAB (GenPt.conj A ρ ((EE A B hAB).symm
    (GenPt.sepE B ((GenPt.sepE B).symm (EE A B hAB x)))))))) = GenPt.conj A ρ x
  exact (congrArg (EE A B hAB).symm (e1 _)).trans ((e2 _).trans
    ((congrArg (fun z => GenPt.conj A ρ ((EE A B hAB).symm z)) (e1 _)).trans
      (congrArg (GenPt.conj A ρ) (e2 x))))

end Gen

end RamanujanPetersson.EtH2W.IPl

end

end

-- ===== S4.Def_RP_EtH2W_Wild =====
section

/-!
# S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open

`j : Y ⟶ X` an open immersion, `u0 : Y`, `x = j u0`, `0 → G → P → Λ_Y → 0` short exact on `Y` with `P` lisse.
* **`exists_fixed_push`**: if `Pw ≤ Gal x` is pro-(unit in `Λ`), normalised by `I ≤ Gal x`, and `(j_* G)_x̄^{Pw} = 0`,
  then `(j_* g)_x̄` hits `(unitPush)_x̄ 1` at an `I`-fixed vector (`exists_fixed_lift_of_wild` on the extension
  `(j_* G)_x̄ → (j_* P)_x̄ → Λ`, built through `pushGenIso` from `isRepExt_stalk` at `u0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ] {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y)

/-- The coordinate `(j_* Λ_Y)_{j u0} ≅ Λ` sending `(unitPush)_x̄ 1` to `1`. -/
def pushCoord : stalk Λ ((push j Λ).obj (unitSh Λ Y)) (j u0) →ₗ[Λ] Λ :=
  unitCoord Λ (j u0) ∘ₗ
    (asIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j))).toLinearEquiv.symm.toLinearMap

theorem pushCoord_injective : Function.Injective (pushCoord (Λ := Λ) j u0) :=
  (constStalkIso Λ (geomPtAt (j u0)) (ModuleCat.of Λ Λ)).toLinearEquiv.injective.comp
    (asIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j))).toLinearEquiv.symm.injective

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IPro =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map

* `proUnit_comap`: for `φ : G₁ →* G₂` such that every open `N ≤ G₁` contains `φ⁻¹ N'` for an open normal
  `N' ≤ G₂`, `ProUnit Λ P → P ≤ range φ → ProUnit Λ (P.comap φ)`.
* `phi_apply`: `phi σ = T⁻¹ ∘ σ ∘ T` for `T := GalTrE.sepE ∘ sepCongr⁻¹`.
* `phi_open`: `phi` has the property above (Krull topology: a finite subextension `E` upstairs, a basis of `E`
  pulled back by `T`, the normal closure of what it generates downstairs).
* **`proUnit_comap_phi`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IPro

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

theorem phi_apply (σ : Gal (GenBr.genPt B)) (z : SeparableClosure ((Spec (CommRingCat.of A)).residueField
    (GenBr.genPt A))) : phi A B hAB σ z = (TT A B hAB).symm (σ (TT A B hAB z)) := by
  rw [phi, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, galCongr_apply]
  rfl

/-- HEADLINE: open subgroups upstairs contain preimages of open normal subgroups downstairs. -/
theorem phi_open (N : Subgroup (Gal (GenBr.genPt B))) (hN : IsOpen (N : Set (Gal (GenBr.genPt B)))) :
    ∃ N' : Subgroup (Gal (GenBr.genPt A)), IsOpen (N' : Set (Gal (GenBr.genPt A))) ∧ N'.Normal ∧
      ∀ x, phi A B hAB x ∈ N' → x ∈ N := by
  obtain ⟨E, hE, hEN⟩ := (krullTopology_mem_nhds_one_iff _ _ (N : Set (Gal (GenBr.genPt B)))).mp
    (hN.mem_nhds N.one_mem)
  let b := Module.finBasis ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)) E
  let S : Set (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))) :=
    Set.range (fun i => (TT A B hAB).symm (b i : SeparableClosure ((Spec (CommRingCat.of B)).residueField
      (GenBr.genPt B))))
  have : Finite S := Set.finite_range _
  let E' := IntermediateField.adjoin ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) S
  have : FiniteDimensional ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) E' :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let E'' := IntermediateField.normalClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) E'
    (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))
  refine ⟨E''.fixingSubgroup, E''.fixingSubgroup_isOpen, ?_, ?_⟩
  · rw [← IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  · intro x hx
    apply hEN
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    have hb : ∀ i, x (b i : SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) = b i := by
      intro i
      have hS : (TT A B hAB).symm (b i : SeparableClosure ((Spec (CommRingCat.of B)).residueField
          (GenBr.genPt B))) ∈ E'' :=
        IntermediateField.le_normalClosure E' (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hx _ hS
      rw [phi_apply, RingEquiv.apply_symm_apply] at h1
      exact (TT A B hAB).symm.injective h1
    intro y hy
    have hy' : y = ((⟨y, hy⟩ : E) : SeparableClosure ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B))) := rfl
    rw [hy', ← b.sum_repr ⟨y, hy⟩]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, map_sum, map_smul, hb]

end RamanujanPetersson.EtH2W.IPro

end

end

-- ===== S4.Def_RP_EtH2W_IStk =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 5: the generic stalk of an étale chart, Galois-equivariantly

For `A → B` injective with `gM A B` étale and an open immersion `jI : U ⟶ Spec A`, the generic stalk of
`(push fst)(res snd G')` on `Spec B` is linearly isomorphic to the generic stalk of `(push jI) G'` on `Spec A`,
equivariantly along `phi : Gal(genPt B) →* Gal(genPt A)` (`exists_stalkTr`): base change `pushResBC`, the stalk
of a restriction `GalTrE.resTrIsoE`, and the point transport `gM (genPt B) = genPt A`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2W.IStk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- HEADLINE: the generic stalk of the chart restriction of `(push jI) G'`, equivariantly along `phi`. -/
theorem exists_stalkTr {Λ : Type} [CommRing Λ] {U : Scheme.{0}} (jI : U ⟶ Spec (CommRingCat.of A))
    (G' : EtSh Λ U) :
    ∃ T : stalk Λ ((push (pullback.fst (gM A B) jI) Λ).obj ((res (pullback.snd (gM A B) jI) Λ).obj G'))
        (GenBr.genPt B) ≃ₗ[Λ] stalk Λ ((push jI Λ).obj G') (GenBr.genPt A),
      ∀ σ m, T (galRep Λ _ (GenBr.genPt B) σ m) = galRep Λ _ (GenBr.genPt A) (phi A B hAB σ) (T m) := by
  obtain ⟨e3, he3⟩ := exists_congr ((push jI Λ).obj G') (gM_genPt hAB)
  let φ := ((PushBC.pushResBC (gM A B) jI Λ).app G').inv
  let e1 : stalk Λ ((push (pullback.fst (gM A B) jI) Λ).obj ((res (pullback.snd (gM A B) jI) Λ).obj G'))
      (GenBr.genPt B) ≃ₗ[Λ] stalk Λ ((res (gM A B) Λ).obj ((push jI Λ).obj G')) (GenBr.genPt B) :=
    (((geomPtAt (GenBr.genPt B)).stalkF Λ).mapIso ((PushBC.pushResBC (gM A B) jI Λ).app G').symm).toLinearEquiv
  let e2 := (GalTrE.resTrIsoE (gM A B) (GenBr.genPt B) Λ ((push jI Λ).obj G')).toLinearEquiv
  refine ⟨e1.trans (e2.trans e3), fun σ m => ?_⟩
  have h1 : e1 (galRep Λ _ (GenBr.genPt B) σ m) = galRep Λ _ (GenBr.genPt B) σ (e1 m) :=
    LinearMap.congr_fun (galRep_natural Λ φ (GenBr.genPt B) σ) m
  have h2 : ∀ w, e2 (galRep Λ _ (GenBr.genPt B) σ w) =
      galRep Λ _ (gM A B (GenBr.genPt B)) (GalTrE.galTrE (gM A B) (GenBr.genPt B) σ) (e2 w) :=
    fun w => GalTrE.galRep_resTrE (gM A B) (GenBr.genPt B) Λ ((push jI Λ).obj G') σ w
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1, h2, he3]
  rfl

end RamanujanPetersson.EtH2W.IStk

end

end

-- ===== S4.Def_RP_EtH2W_IStab =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs

For `A → B` injective and étale, `v ∈ Spec B`, put `QA := fA⁻¹ (PP B v)`, a prime of `integralClosure A Ω_A`
over `gM v` (`QA_comap`), where `fA x = EE x`. Then `phi` maps `II B v` into the stabilizer of `QA`
(`phi_mem_stab`), and, when every element of `integralClosure B Ω_B` is congruent mod `PP B v` to an element
of `A` (trivial residue extension), every element of that stabilizer is in the range of `phi`
(`exists_phi_of_stab`, through `IFld.fix_of_stab` and `IPl.exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IStab

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/- Low priority, so that `GenPt.algS` stays the instance on `Ω_A` (else `algAB A A` competes). -/
attribute [local instance 10] algAB

attribute [local instance] towerAB

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- `EE` as an `A`-algebra isomorphism. -/
def Ealg : (GenPt.genS A).Ω ≃ₐ[A] (GenPt.genS B).Ω :=
  AlgEquiv.ofRingEquiv (f := EE A B hAB) fun a => EE_algebraMap A B hAB a

include hAB in
theorem isAlg_B : Algebra.IsAlgebraic A (GenPt.genS B).Ω := by
  have := isAlg_A A
  exact Algebra.IsAlgebraic.of_injective (Ealg A B hAB).symm.toAlgHom (Ealg A B hAB).symm.injective

/-- `integralClosure A Ω_A → integralClosure B Ω_B`, `x ↦ EE x`. -/
def fA : integralClosure A (GenPt.genS A).Ω →+* integralClosure B (GenPt.genS B).Ω :=
  (IFld.eT (A := A) (B := B) (Ω := (GenPt.genS B).Ω)).toRingHom.comp
    (Ealg A B hAB).mapIntegralClosure.toRingEquiv.toRingHom

theorem fA_coe (x : integralClosure A (GenPt.genS A).Ω) :
    ((fA A B hAB x : integralClosure B (GenPt.genS B).Ω) : (GenPt.genS B).Ω) = EE A B hAB x := rfl

/-- The prime of `integralClosure A Ω_A` below `PP B v`. -/
def QA (v : Spec (CommRingCat.of B)) : Ideal (integralClosure A (GenPt.genS A).Ω) := (GenPt.PP B v).comap (fA A B hAB)

instance QA_isPrime (v : Spec (CommRingCat.of B)) : (QA A B hAB v).IsPrime := Ideal.comap_isPrime _ _

theorem QA_comap (v : Spec (CommRingCat.of B)) :
    (QA A B hAB v).comap (algebraMap A (integralClosure A (GenPt.genS A).Ω)) = (gM A B v).asIdeal := by
  ext a
  rw [Ideal.mem_comap, QA, Ideal.mem_comap]
  have e : fA A B hAB (algebraMap A (integralClosure A (GenPt.genS A).Ω) a) =
      algebraMap B (integralClosure B (GenPt.genS B).Ω) (algebraMap A B a) :=
    Subtype.ext (EE_algebraMap A B hAB a)
  rw [e, ← Ideal.mem_comap, ← GenPt.PP_ker, RingHom.mem_ker, EtPi1Geo.chi_eq_zero_iff]
  rfl

/-- HEADLINE: `phi` maps the inertia `II B v` into the stabilizer of `QA`. -/
theorem phi_mem_stab (v : Spec (CommRingCat.of B)) (σ : Gal (GenBr.genPt B)) (hσ : σ ∈ GenPt.II B v)
    (y : integralClosure A (GenPt.genS A).Ω) :
    galB (GenPt.conj A (phi A B hAB σ)) y ∈ QA A B hAB v ↔ y ∈ QA A B hAB v := by
  have e : fA A B hAB (galB (GenPt.conj A (phi A B hAB σ)) y) = galB (GenPt.conj B σ) (fA A B hAB y) := by
    apply Subtype.ext
    rw [fA_coe, galB_coe, galB_coe, fA_coe, conj_phi, RingEquiv.apply_symm_apply]
  rw [QA, Ideal.mem_comap, Ideal.mem_comap, e]
  exact (GenPt.mem_II B v σ).mp hσ _

end RamanujanPetersson.EtH2W.IStab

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

end Cnj

section Pw

variable (A : Type) [CommRing A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈
    Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))

/-- **`Pw` stabilises `Q`.** -/
theorem pw_stab {π : Gal (GenBr.genPt A)} (hπ : π ∈ Pw A k h0 hk)
    (y : integralClosure A (EtCompact.GenPt.genS A).Ω) :
    EtCompact.SpecLift.galB (EtCompact.GenPt.conj A π) y ∈ Q ↔ y ∈ Q := by
  rw [galB_conj_eq_smul]
  exact pw0_stab k h0 hk hπ y

/-- **`Pw` is normalised by the stabiliser of `Q`.** -/
theorem pw_normal (σ : Gal (GenBr.genPt A))
    (hσ : ∀ y, EtCompact.SpecLift.galB (EtCompact.GenPt.conj A σ) y ∈ Q ↔ y ∈ Q)
    {π : Gal (GenBr.genPt A)} (hπ : π ∈ Pw A k h0 hk) : σ⁻¹ * π * σ ∈ Pw A k h0 hk := by
  rw [mem_Pw, map_mul, map_mul, map_inv]
  exact pw0_normal k h0 hk (fun y => by rw [← galB_conj_eq_smul]; exact hσ y) hπ

/-- **`Pw` is pro-(prime to `l`).** -/
theorem proUnit_pw {p : ℕ} [Fact p.Prime] [CharP (EtCompact.GenFrac.κ0 A) p] (Λ : Type*) [CommRing Λ]
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    EtH2W.ProUnit Λ (Pw A k h0 hk) :=
  EtH2W.IPro.proUnit_comap (conjK A).toMonoidHom _
    (fun x _ => MonoidHom.mem_range.2 ⟨(conjK A).symm x, (conjK A).apply_symm_apply x⟩)
    (conjK_open A) (proUnit_pw0 (K := EtCompact.GenFrac.κ0 A) k h0 hk (p := p) Λ hl hlp hΛ)

end Pw

section Base

open Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

variable {Λ : Type} [CommRing Λ]

/-- **HEADLINE: `WildBase` from the absolute wild inertia** at a closed point `t` of `A¹_k`. -/
theorem wildBase_of_pw {p : ℕ} [Fact p.Prime] [CharP k p] {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0)
    {m : ℕ} (hΛ : ((l ^ m : ℕ) : Λ) = 0) (t : Spec (CommRingCat.of k[X]))
    (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X])))) {U : Scheme.{0}}
    (jI : U ⟶ Spec (CommRingCat.of k[X])) [IsOpenImmersion jI] (G' : EtSh Λ U)
    (hM : ∀ (Q : Ideal (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) (hQ : Q.IsPrime)
      (hQt : Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) = t.asIdeal),
      ∀ m : stalk Λ ((push jI Λ).obj G') (GenBr.genPt k[X]),
        (∀ π ∈ PwT k t ht Q hQ hQt, galRep Λ _ (GenBr.genPt k[X]) π m = m) → m = 0) :
    EtH2W.WildBase t jI G' := by
  intro Q hQ hQt
  have := hQ
  have := charP_κ0 k[X] k p
  have hlp : l ≠ p := fun h => hl (by rw [h]; exact CharP.cast_eq_zero k p)
  refine ⟨PwT k t ht Q hQ hQt, fun π hπ y => pw_stab k[X] k _ _ hπ y,
    fun σ hσ π hπ => pw_normal k[X] k _ _ σ hσ hπ,
    proUnit_pw k[X] k _ _ (p := p) Λ Fact.out hlp hΛ, hM Q hQ hQt⟩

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

/-- `t∞`: the point `∞` on the `∞`-chart `Spec k[X]` (`X = 1/T`). -/
abbrev tInf : A1 k := PushBC.p1Pt k (P1.infPt k)

omit [IsAlgClosed k] in
theorem isClosed_tInf : IsClosed ({tInf k} : Set (A1 k)) :=
  PushBC.isClosed_p1Pt k _ (P1.isClosed_infPt k)

/-- `θ∞ : Gal(η̄, ∞-chart) ≃* Gal(η̄, A¹)`. -/
abbrev thInf : Gal (GenBr.genPt k[X]) ≃* Gal (GenBr.genPt k[X]) :=
  GenTr.thetaP1 (chartA1 k) (P1.infPt k)

/-- Primes of `integralClosure k[X] Ω` (`∞`-chart) over `t∞`. -/
abbrev OverInf (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) : Prop :=
  Q.comap (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) = (tInf k).asIdeal

variable {Λ : Type} [CommRing Λ]

/-- **W∞** (absolute wild inertia at `∞`): `WildBase` on the `∞`-chart for `G|U∞`. -/
abbrev WInf (G : EtSh Λ (A1 k)) : Prop :=
  WildBase (tInf k) (jInf k) ((res (sInf k) Λ).obj G)

/-- **W∞, generic-stalk form**: no nonzero `θ∞(Pw)`-fixed vector in `G_η̄`, for every `Q` over `t∞`. -/
def WGen (G : EtSh Λ (A1 k)) : Prop :=
  ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) (hQ : Q.IsPrime) (hQt : OverInf k Q),
    ∀ v : stalk Λ G (GenBr.genPt k[X]),
      (∀ π ∈ AbsWild.PwT k (tInf k) (isClosed_tInf k) Q hQ hQt,
        galRep Λ G (GenBr.genPt k[X]) (thInf k π) v = v) → v = 0

end RamanujanPetersson.EtH2W

end

end


