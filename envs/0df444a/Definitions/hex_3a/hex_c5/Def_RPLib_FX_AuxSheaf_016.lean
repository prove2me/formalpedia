-- Prove2me | Definitions.hex_3a.hex_c5.Def_RPLib_FX_AuxSheaf_016
-- name    : RPLib_FX_AuxSheaf_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:02:43.051553+00:00
-- url     : https://prove2.me/theorems/3ac5c990-81c1-5861-a62e-b7fa9c3dfe31
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 016
-- statement:
--   File 016 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArtinVan_CovH2`: S4-EtArtinVan, (a) on the cover: `H²(Spec B, Λ) = 0` for `B = integralClosure k[X] L`
--   * `S4.Def_RP_EtArtinVan_Lisse2`: S4-EtArtinVan, **O3-LISSE**: `H^n(A¹_k, G) = 0` for `n ≥ 2`, `G` lisse
--   * `S4.Def_RP_EtH2W_Hc2`: S4-EtH2-W (e): `H²_c(A¹, G) = 0` from `R¹j_* G = 0`
--   * `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
--   * `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
--   * `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--   * `S4.Def_RP_EtH2W_Brk1`: S4-EtH2-W (f3), `Brk1`: `F ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `F` are `< deg f`
--   * `S4.Def_RP_AuxSheaf_K6c`: S4-AuxSheaf, part 2: K6 for general `F`, from the fibrewise count (K4C)
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_72.hex_68.Def_RPLib_FX_AuxSheaf_015

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 016

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArtinVan_CovH2`: S4-EtArtinVan, (a) on the cover: `H²(Spec B, Λ) = 0` for `B = integralClosure k[X] L`
* `S4.Def_RP_EtArtinVan_Lisse2`: S4-EtArtinVan, **O3-LISSE**: `H^n(A¹_k, G) = 0` for `n ≥ 2`, `G` lisse
* `S4.Def_RP_EtH2W_Hc2`: S4-EtH2-W (e): `H²_c(A¹, G) = 0` from `R¹j_* G = 0`
* `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
* `S4.Def_RP_EtH2W_Thm`: S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts
* `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
* `S4.Def_RP_EtH2W_Brk1`: S4-EtH2-W (f3), `Brk1`: `F ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `F` are `< deg f`
* `S4.Def_RP_AuxSheaf_K6c`: S4-AuxSheaf, part 2: K6 for general `F`, from the fibrewise count (K4C)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArtinVan_CovH2 =====
section

/-!
# S4-EtArtinVan, (a) on the cover: `H²(Spec B, Λ) = 0` for `B = integralClosure k[X] L`

`k` algebraically closed and algebraic over a finite field `Fp`, `L/k(X)` finite Galois and unramified over `k[X]`,
`l` a prime with `l ≠ 0` in `k`, `l^m Λ = 0`.

**`H_two_eq_zero_cover`**: DED-GLS `Ded.H_two_eq_zero_of_alg` with the class-group divisibility
`Desc.classGroup_div`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
  (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ

/-- **DED-GLS on the cover**: `H²(Y, Λ) = 0` for `Y = Spec (integralClosure k[X] L)`. -/
theorem H_two_eq_zero_cover (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)))
    (hL : L ∈ unramSet k[X] (RatFunc k)) (e : H Λ (unitSh Λ (SY (coverOf k[X] (RatFunc k) L hL))) 2) :
    e = 0 := by
  haveI : FiniteDimensional (RatFunc k) L := hL.1
  haveI : IsGalois (RatFunc k) L := hL.2.1
  haveI : IsFractionRing (integralClosure k[X] L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := k[X]) (RatFunc k) L
  haveI : IsDedekindDomain (integralClosure k[X] L) := integralClosure.isDedekindDomain k[X] (RatFunc k) L
  letI : Algebra k (integralClosure k[X] L) :=
    ((algebraMap k[X] (integralClosure k[X] L)).comp (algebraMap k k[X])).toAlgebra
  exact Ded.H_two_eq_zero_of_alg k (integralClosure k[X] L) L l hl m hΛ
    (fun c => Desc.classGroup_div Fp L l hl c) e

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_Lisse2 =====
section

/-!
# S4-EtArtinVan, **O3-LISSE**: `H^n(A¹_k, G) = 0` for `n ≥ 2`, `G` lisse

`k` algebraically closed and algebraic over a finite field `Fp`, `l` a prime with `l ≠ 0` in `k`, `l^m Λ = 0`.

* `H_two_eq_zero_cover` (file `CovH2`): `H²(Spec B, Λ) = 0` for `B = integralClosure k[X] L`, `L/k(X)` finite
  Galois (DED-GLS `Ded.H_two_eq_zero_of_alg` with the class-group divisibility `Desc.classGroup_div`);
* **`H_two_eq_zero_of_lisse`**: `H²(A¹_k, G) = 0` (`G ≅ F_V` for a cover trivialising `G`, the trace epimorphism
  `F_{Ind Λ^r} ↠ F_{Ind V} ↠ F_V` and right exactness of `H²` on `A¹_k`);
* **`H_eq_zero_of_lisse`** (O3-LISSE): `H^n(A¹_k, G) = 0` for all `n ≥ 2`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
  (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ

/-- **`H²(A¹_k, G) = 0`** for `G` lisse. -/
theorem H_two_eq_zero_of_lisse (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (hG : IsLisse Λ G)
    (e : H Λ G 2) : e = 0 := by
  classical
  obtain ⟨L, hL, ρ, -, ⟨iso⟩⟩ := EssSurj.essSurj k[X] (RatFunc k) G hG
  haveI : Module.Finite Λ (stalk Λ G (GenBr.genPt k[X])) := hG.finite_stalkF (geomPtAt (GenBr.genPt k[X]))
  obtain ⟨r, q, hq⟩ := Module.Finite.exists_fin' Λ (stalk Λ G (GenBr.genPt k[X]))
  letI : Fintype (coverOf k[X] (RatFunc k) L hL).G := Fintype.ofFinite _
  let Q : ((coverOf k[X] (RatFunc k) L hL).G → (Fin r → Λ)) →ₗ[Λ]
      ((coverOf k[X] (RatFunc k) L hL).G → stalk Λ G (GenBr.genPt k[X])) :=
    LinearMap.compLeft q (coverOf k[X] (RatFunc k) L hL).G
  have hQ : ∀ g, Q ∘ₗ indRep (C := coverOf k[X] (RatFunc k) L hL) (V := Fin r → Λ) Λ g =
      indRep (C := coverOf k[X] (RatFunc k) L hL) (V := stalk Λ G (GenBr.genPt k[X])) Λ g ∘ₗ Q :=
    fun g => LinearMap.ext fun f => rfl
  have hQs : Function.Surjective Q := fun g =>
    ⟨fun τ => (hq (g τ)).choose, funext fun τ => (hq (g τ)).choose_spec⟩
  haveI := epi_FVMap_of_surjective Λ _ _ Q hQ hQs
  haveI := epi_FVMap_norm (C := coverOf k[X] (RatFunc k) L hL) Λ ρ
  have hP := H_FV_ind_eq_zero (C := coverOf k[X] (RatFunc k) L hL) Λ (Fin r) 2
    (H_two_eq_zero_cover Fp k l hl m hΛ L hL)
  have hFV := A1.H_two_eq_zero_of_epi k l hl m hΛ (FVMap Λ _ _ Q hQ ≫ FVMap Λ _ ρ (normMap Λ ρ)
    (normMap_comm Λ ρ)) hP
  exact (Hiso Λ iso 2).map_eq_zero_iff.1 (hFV _)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtH2W_Hc2 =====
section

/-!
# S4-EtH2-W (e): `H²_c(A¹, G) = 0` from `R¹j_* G = 0`

`k` an algebraic closure of a finite field, `l^m Λ = 0` with `l` invertible in `k`, `j = chartA1 k : A¹ ⟶ P¹`,
`G` lisse on `A¹`.
* **`hc2_eq_zero_of_epi`**: if `j_* I ⟶ j_* (I/G)` is an epimorphism (`I = Injective.under G`, i.e. `R¹j_* G = 0`)
  then `H²_c(A¹, G) = 0`: `H²_c(A¹, G) ≃ H²(P¹, j_* G)` (`P1.hcPushEquiv`), and `H²(P¹, j_* G) = 0` by the Leray step
  `H_push_two_eq_zero_of_epi` with `H²(A¹, G) = 0` (S4-EtArtinVan O3-LISSE).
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

include Fp hl hΛ in
/-- **`H²_c(A¹, G) = 0`** for `G` lisse when `R¹j_* G = 0` (`j_* I ⟶ j_* (I/G)` epi). -/
theorem hc2_eq_zero_of_epi (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hepi : Epi (LerayG.pushπ (push (chartA1 k) Λ) G)) (e : (A1.cpt k).Hc Λ Set.univ G 2) : e = 0 := by
  let h := CurveHn.P1.hcPushEquiv (chartA1 k) (CurveHn.P1.genPt_mem_range (j := chartA1 k)) G 0
  let e' : (CurveHn.P1.cptOf (chartA1 k)).Hc Λ Set.univ G (0 + 2) := e
  have : e' = 0 := by
    apply h.injective
    rw [map_zero]
    exact H_push_two_eq_zero_of_epi G (EtArtinVan.Lisse.H_two_eq_zero_of_lisse Fp k l hl m hΛ G hG) hepi _
  exact this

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

include Fp hl hΛ in
/-- **`H²_c(A¹, G) = 0`** for `G` lisse under the local condition at `∞`. -/
theorem hc2_eq_zero_of_locInf (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) (hloc : LocInf k G)
    (e : (A1.cpt k).Hc Λ Set.univ G 2) : e = 0 :=
  hc2_eq_zero_of_epi Fp k l hl m hΛ G hG (epi_pushπ_of_locInf k G hloc) e

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Thm =====
section

/-!
# S4-EtH2-W: `H²_c(A¹, G) = 0` under wild inertia at `∞` on the etale charts

`k` algebraically closed, `t` a point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `WildAt k t jI G'`: on every etale chart `(Spec B, v)` over `t` (`B` a domain) there is a pro-(unit in `Λ`) subgroup
  `Pw ≤ Gal(η̄_B)`, normalised by the inertia `II B v`, with no nonzero `Pw`-fixed vector in the generic stalk of
  `G'` pulled back to `Spec B ×_{A¹} U` and pushed to `Spec B` (absolute wild inertia, chart form);
* `fixAt_of_wildAt`: `WildAt → FixAt` (`exists_fixed_push` at the generic point of the chart);
* **`hc2_eq_zero_of_wildAt`** (H2W, chart form): `H²_c(A¹, G) = 0` for `G` lisse on `A¹` with `WildAt` at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable (Fp : Type) [Field Fp] [Fintype Fp] [Algebra Fp k] [Algebra.IsAlgebraic Fp k] (l : ℕ) [Fact l.Prime]
  (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ in
/-- **H2W** (chart form): `H²_c(A¹, G) = 0` for `G` lisse on `A¹` with absolute wild inertia at `∞` on every etale
chart (`WildAt`). -/
theorem hc2_eq_zero_of_wildAt (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hW : WildAt k (PushBC.p1Pt k (P1.infPt k)) (pullback.fst (PushBC.p1Chart k (P1.infPt k)) (chartA1 k))
      ((res (pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ).obj G))
    (e : (A1.cpt k).Hc Λ Set.univ G 2) : e = 0 :=
  hc2_eq_zero_of_locInf Fp k l hl m hΛ G hG (locInf_of_fixAt k G hG (fixAt_of_wildAt k _ _ _ hW)) e

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_IThm =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart

`WildBase t jI G'`: for every prime `Q` of `integralClosure A Ω_A` over `t` there is a subgroup `Pw` of
`Gal(genPt A)` inside the stabilizer of `Q`, normalised by that stabilizer, with `ProUnit Λ Pw`, and with no
nonzero `Pw`-fixed vector in the generic stalk of `(push jI) G'`. This is the absolute wild inertia at `t`
(the stabilizer of `Q` is the inertia group at `t`, the residue field being algebraically closed).

* `chart_wild`: on an étale chart `(B, v)` over `t` with trivial residue extension, `Pw.comap phi` works:
  normalised by `II B v` (`IStab.phi_mem_stab`), pro-unit (`IPro.proUnit_comap_phi`, as `Pw ⊆ range phi` by
  `IStab.exists_phi_of_stab`), no fixed vectors (`IStk.exists_stalkTr`).
* **`wildAt_of_wildBase`** (`A = k[X]`, `t` closed), and **`hc2_eq_zero_of_wildBase`**: H2W under `WildBase`
  at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift
  RamanujanPetersson.EtH2W.IPl

section Base

end Base

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable (Fp : Type) [Field Fp] [Fintype Fp] [Algebra Fp k] [Algebra.IsAlgebraic Fp k] (l : ℕ) [Fact l.Prime]
  (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ in
/-- **H2W**: `H²_c(A¹, G) = 0` for `G` lisse on `A¹` with absolute wild inertia at `∞` (`WildBase`). -/
theorem hc2_eq_zero_of_wildBase (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hW : WildBase (PushBC.p1Pt k (P1.infPt k)) (pullback.fst (PushBC.p1Chart k (P1.infPt k)) (chartA1 k))
      ((res (pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ).obj G))
    (e : (A1.cpt k).Hc Λ Set.univ G 2) : e = 0 :=
  hc2_eq_zero_of_wildAt (Fp := Fp) (k := k) (l := l) (hl := hl) (m := m) (hΛ := hΛ) G hG
    (wildAt_of_wildBase k _ (PushBC.isClosed_p1Pt k _ (P1.isClosed_infPt k)) _ _ hW) e

end RamanujanPetersson.EtH2W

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

variable {Λ : Type} [CommRing Λ]

variable (Fp : Type) [Field Fp] [Fintype Fp] [Algebra Fp k] [Algebra.IsAlgebraic Fp k] (l : ℕ) [Fact l.Prime]
  (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ in
/-- **H2W under `WInf`**: `H²_c(A¹, G) = 0` for `G` lisse on `A¹` with absolute wild inertia at `∞`. -/
theorem hc2_eq_zero_of_wInf (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) (hW : WInf k G)
    (e : (A1.cpt k).Hc Λ Set.univ G 2) : e = 0 :=
  hc2_eq_zero_of_wildBase k Fp l hl m hΛ G hG hW e

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Brk1 =====
section

/-!
# S4-EtH2-W (f3), `Brk1`: `F ⊗ L_ψ(f)` is totally wild at `∞` when all `∞`-breaks of `F` are `< deg f`

* `UpperTriv k F v` (the `hbrk` form, K-model): for every prime `Q` over `t∞` there is a finite level `L0` such that
  every `x` with `rst L0 (conjK x) ∈ I(Q_L0)^v` acts trivially on `F_η̄` ("`G^v` acts trivially on `F`", i.e. all
  breaks `< v`);
* `exists_pw_shift_upper` (generic `A`): an Artin-Schreier shift realised in `Pw` by some `σ` with
  `rst L0 (conjK σ) ∈ I(Q_L0)^N` (`Tw.exists_pw0_shift_upper`, Herbrand at `L0 ⊔ L_f`);
* `exists_pwT_asVal_upper`: the same on `k[X]` with `asVal f`;
* **`wInf_tens_Lpsi_brk`** (f3): `WInf k (F ⊗ L_ψ(f))` for `UpperTriv k F (deg f)`, `1 ≤ deg f`, `p ∤ deg f`;
* **`hc2_eq_zero_tens_Lpsi_brk`**: `H²_c(A¹_k, F ⊗ L_ψ(f)) = 0` for such `F` lisse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial IsDedekindDomain MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtLpsi

section Defs

end Defs

section Cnj

end Cnj

section AS

end AS

section F3

variable (Fq : Type) [Field Fq] [Fintype Fq] {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
  (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]
  (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
/-- **`H²_c(A¹_k, F ⊗ L_ψ(f)) = 0`** for `F` lisse with all `∞`-breaks `< deg f` (`UpperTriv`), `p ∤ deg f`. -/
theorem hc2_eq_zero_tens_Lpsi_brk [Algebra.IsAlgebraic Fq k] (F : EtSh Λ (A1 k)) (hF : IsLisse Λ F)
    (f : k[X]) (hN : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree) (hψ : ∃ a, IsUnit (ψ a - 1))
    (hFb : UpperTriv k F f.natDegree)
    (e : (A1.cpt k).Hc Λ Set.univ (F ⊗ Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] f)) 2) : e = 0 :=
  hc2_eq_zero_of_wInf k Fq l hl m hΛ _ (hF.tens (isLisse_Lpsi Fq Λ ψ _ _ _))
    (wInf_tens_Lpsi_brk Fq ψ k l hl m hΛ F f hN hpN hψ hFb) e

end F3

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AuxSheaf_K6c =====
section

/-!
# S4-AuxSheaf, part 2: K6 for general `F`, from the fibrewise count (K4C)

On `A^2_K = Spec K[z₀, z₁]` (`K` algebraically closed, algebraic over `F_q`), with `pr : A^1_T × A^2 ⟶ A^2` and
`G_q := R^q pr_! (pr_T^* F ⊗ L_ψ(T^N + z₀·T + z₁·T^e))` (`e < N`, `p ∤ N`; Katz's `G` is `e = 2`, or `e = 3` in
characteristic 2) for a lisse `F` on `A^1_K` with free closed stalks and all `∞`-breaks `< N` (`UpperTriv K F N`):
* **`auxR_zero`**, **`auxR_two`**, **`auxR_add_three`**: `G_0 = 0`, `G_2 = 0` (S4-EtH2-W f3 on every fibre
  `F ⊗ L_ψ(f_ab)`), `G_q = 0` for `q ≥ 3`;
* **`auxR_stalk_basis`**: given the fibrewise count `K4C` (`H^1_c(A^1_K, F ⊗ L_ψ(f_ab))` free of rank `r` at every
  `(a, b) ∈ K^2`), the stalk of `G_1` at every `K`-rational point is free of rank `r`;
* **`auxR_isLisse`**: `G_1` is lisse (S4-EtFinite LISSE-SURF, line hypothesis S4-EtOrth FOV-LINE (b) `fovLine_K6`);
* **`k6_of_count`**: the K6 bundle.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.AuxSheaf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D
  RamanujanPetersson.EtH2W

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)

variable (hΛ' : ((l ^ m : ℕ) : Λ) = 0)

include p hl hΛ' in
/-- **`G_2 = 0`** for lisse `F` with all `∞`-breaks `< N` (S4-EtH2-W f3 on every fibre `F ⊗ L_ψ(f_ab)`). -/
theorem auxR_two (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F) (N e : ℕ) (hN : 1 < N) (he : e < N)
    (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : UpperTriv K F (N : ℚ)) :
    IsZero (auxR Fq K Λ ψ F N e 2) := by
  have key : IsZero (((A1.cptOver K (AnP.toSpecK K 2)).Rshriek Λ 2).obj
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (g2Fn K N e) F)) := by
    refine isZero_rshriek_A1_of_fib K Λ p l hl m (smul_eq_zero_of_cast hΛ') (AnP.toSpecK K 2) _ 2
      fun s _ => ⟨fun x y => ?_⟩
    obtain ⟨a, ha⟩ := exists_fibSec_liftP K (AnP.toSpecK K 2) s (zc K 0)
    obtain ⟨b, hb⟩ := exists_fibSec_liftP K (AnP.toSpecK K 2) s (zc K 1)
    have hf := fibSec_famFn K (AnP.toSpecK K 2) s (X ^ N) X (X ^ e) (zc K 0) (zc K 1) a b ha hb
    have hdeg := natDegree_g2 K N e a b hN he
    have hFb' : UpperTriv K F ((X ^ N + C a * X + C b * X ^ e : K[X]).natDegree : ℚ) := by
      rw [hdeg]
      exact hFb
    let E := hcIsoL Λ (A1.cpt K) (fibFamIsoF Fq K Λ ψ (AnP.toSpecK K 2) s _ _ hf F) 2
    apply E.injective
    rw [hc2_eq_zero_tens_Lpsi_brk Fq ψ K l hl m hΛ' F hFl (X ^ N + C a * X + C b * X ^ e)
        (by rw [hdeg]; omega) (by rw [hdeg]; exact hpN) hψ hFb' (E x),
      hc2_eq_zero_tens_Lpsi_brk Fq ψ K l hl m hΛ' F hFl (X ^ N + C a * X + C b * X ^ e)
        (by rw [hdeg]; omega) (by rw [hdeg]; exact hpN) hψ hFb' (E y)]
  exact key

include p hl hΛ' in
/-- **`G_1` is lisse** (LISSE-SURF with FOV-LINE (b) and the fibrewise count). -/
theorem auxR_isLisse (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N e r : ℕ) (hK : K4C Fq K Λ ψ F N e r) :
    IsLisse Λ (auxR Fq K Λ ψ F N e 1) := by
  have hΛ := smul_eq_zero_of_cast hΛ'
  refine isLisse_of_lines (n := 2) (by norm_num) _ (fun z d _ => ?_) (Nat.card Λ ^ r)
    (fun y hy => ?_) (fun y hy => ?_)
  · have : LocallyOfFiniteType (line K 2 z d ≫ AnP.toSpecK K 2) := by
      rw [line_toSpecK]
      infer_instance
    exact fovLine_K6 Fq K Λ ψ p l hl m hΛ (AnP.toSpecK K 2) (line K 2 z d) (line_toSpecK z d) F hFl hF N e
      (zc K 0) (zc K 1) (z 0) (d 0) (z 1) (d 1) (line_zc K z d 0) (line_zc K z d 1)
  · have := isIso_geomPtAt (AnP.toSpecK K 2) y hy
    obtain ⟨B⟩ := auxR_stalk_basis Fq K Λ ψ p l hl m hΛ' F N e r hK (geomPtAt y)
    exact ⟨Module.Free.of_basis B, Module.Finite.of_basis B⟩
  · have := isIso_geomPtAt (AnP.toSpecK K 2) y hy
    obtain ⟨B⟩ := auxR_stalk_basis Fq K Λ ψ p l hl m hΛ' F N e r hK (geomPtAt y)
    rw [Nat.card_congr B.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r),
      Fintype.card_fin]

include p hl hΛ' in
/-- **K6 from the fibrewise count**: for lisse `F` with free closed stalks of positive rank and all `∞`-breaks `< N`,
`G_1` is lisse with free closed stalks of rank `r` (given `K4C`), and `G_0 = G_2 = 0`, `G_q = 0` for `q ≥ 3`. -/
theorem k6_of_count (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N e r : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1))
    (hFb : UpperTriv K F (N : ℚ)) (hK : K4C Fq K Λ ψ F N e r) :
    IsLisse Λ (auxR Fq K Λ ψ F N e 1) ∧
      (∀ y : AnP K 2, IsClosed ({y} : Set (AnP K 2)) →
        Nonempty (Module.Basis (Fin r) Λ (((geomPtAt y).stalkF Λ).obj (auxR Fq K Λ ψ F N e 1)))) ∧
      IsZero (auxR Fq K Λ ψ F N e 0) ∧ IsZero (auxR Fq K Λ ψ F N e 2) ∧
      ∀ q : ℕ, 3 ≤ q → IsZero (auxR Fq K Λ ψ F N e q) :=
  ⟨auxR_isLisse Fq K Λ ψ p l hl m hΛ' F hFl hF N e r hK, fun y hy => by
      have := isIso_geomPtAt (AnP.toSpecK K 2) y hy
      exact auxR_stalk_basis Fq K Λ ψ p l hl m hΛ' F N e r hK (geomPtAt y),
    auxR_zero Fq K Λ ψ p l hl m hΛ' F hFl N e, auxR_two Fq K Λ ψ p l hl m hΛ' F hFl N e hN he hpN hψ hFb,
    fun q hq => auxR_add_three Fq K Λ ψ p l hl m hΛ' F N e q hq⟩

end RamanujanPetersson.AuxSheaf

end

end


