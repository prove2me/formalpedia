-- Prove2me | Definitions.hex_1b.hex_50.Def_RPLib_FX_AuxSheaf_011
-- name    : RPLib_FX_AuxSheaf_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:50:08.52853+00:00
-- url     : https://prove2.me/theorems/1b50dd7a-d220-5b3c-bad8-f8bea8d67210
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 011
-- statement:
--   File 011 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_Swan_GlobK4`: S4-Swan (K2), part 24: Katz's K4 at `∞` for an Artin-Schreier cover (cover level)
--   * `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
--   * `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
--   * `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--   * `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
--   * `S4.Def_RP_EtArtinVan_FinH2`: S4-EtArtinVan, O3-LISSE (b3'): cohomology along a finite etale Galois cover
--   * `S4.Def_RP_EtArtinVan_FinH3`: S4-EtArtinVan, O3-LISSE (b3''): `H^n(X, SV) ≃ H^n(Y, V_Y)`
--   * `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
--   * `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
--   * `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
--   * `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
--   * `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
--   * `S4.Def_RP_EtH2W_Tr`: S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs
--   * `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
--   * `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
--   * `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
--   * `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
--   * `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
--   * `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
--   * `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
--   * `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
--   * `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_82.hex_06.Def_RPLib_FX_AuxSheaf_009

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 011

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_Swan_GlobK4`: S4-Swan (K2), part 24: Katz's K4 at `∞` for an Artin-Schreier cover (cover level)
* `S4.Def_RP_AbsWild_Fin`: S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure
* `S4.Def_RP_AbsWild_Res`: S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_EtH2W_LocVan`: S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants
* `S4.Def_RP_AbsWild_Def`: S4-AbsWild, part 7 (Def): the pro-`p` wild inertia `Pw0 ⊆ Gal(Ω/K)`
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
* `S4.Def_RP_EtArtinVan_FinH`: S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover
* `S4.Def_RP_EtArtinVan_FinH2`: S4-EtArtinVan, O3-LISSE (b3'): cohomology along a finite etale Galois cover
* `S4.Def_RP_EtArtinVan_FinH3`: S4-EtArtinVan, O3-LISSE (b3''): `H^n(X, SV) ≃ H^n(Y, V_Y)`
* `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
* `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
* `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
* `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
* `S4.Def_RP_EtH2W_ChLift`: S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`
* `S4.Def_RP_EtH2W_Tr`: S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs
* `S4.Def_RP_EtH2W_Chart`: S4-EtH2-W (a): etale charts of `A¹` with one generic point are Dedekind domains
* `S4.Def_RP_EtH2W_IPl`: S4-EtH2-W (b) INERT-ET, part 3: the Galois map of an étale chart in `conj` form
* `S4.Def_RP_EtH2W_IFix`: S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood
* `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
* `S4.Def_RP_EtH2W_IPro`: S4-EtH2-W (b) INERT-ET, part 4: `ProUnit` pulls back along the chart Galois map
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
* `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
* `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
* `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
* `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
-/

set_option autoImplicit false

-- ===== S4.Def_RP_PicDescent_E4 =====
section

/-!
# S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`

For a function field `F / Fq` with full constant field `K = constField Fq F` (`#K = q ^ d`, `d = [K : Fq]`,
`card_constField`), `F` is rebased as a function field over `K` with the same separating element `x`:
* instances `Algebra K[X] F` (`x ↦ xF Fq F`), `Algebra (RatFunc K) F`, the towers, `FunctionField K F`,
  `Algebra.IsSeparable (RatFunc K) F`; `xF_constField : xF K F = xF Fq F`;
* `constField_K : constField K F = ⊥` (`F / K` is geometrically connected),
  `exists_deg_one_K` (F. K. Schmidt over `K`), `finite_Pic0_K`;
so parts A–E apply over `K` with `q ^ d` in place of `q`; the `K`-Frobenius is `π ^ d` (`mem_Lc_K`).
Restated over `K`: `picBarEquivK`, `pic0BarEquivK`, `picBaseEquivK`, `pic0BaseEquivK`, `classNumber_barK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Rebase

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

instance functionField_K : FunctionField (constField Fq F) F := by
  let _ : Algebra (RatFunc Fq) (RatFunc (constField Fq F)) := (ratMap Fq (constField Fq F)).toAlgebra
  have : IsScalarTower (RatFunc Fq) (RatFunc (constField Fq F)) F :=
    IsScalarTower.of_algebraMap_eq fun g =>
      (RingHom.congr_fun (compat_rat_hom (F := F) (F' := F) (hx_K Fq F)) g).symm
  exact Module.Finite.of_restrictScalars_finite (RatFunc Fq) (RatFunc (constField Fq F)) F

instance isSeparable_ratK : Algebra.IsSeparable (RatFunc (constField Fq F)) F := by
  let _ : Algebra (RatFunc Fq) (RatFunc (constField Fq F)) := (ratMap Fq (constField Fq F)).toAlgebra
  have : IsScalarTower (RatFunc Fq) (RatFunc (constField Fq F)) F :=
    IsScalarTower.of_algebraMap_eq fun g =>
      (RingHom.congr_fun (compat_rat_hom (F := F) (F' := F) (hx_K Fq F)) g).symm
  exact Algebra.isSeparable_tower_top_of_isSeparable (RatFunc Fq) (RatFunc (constField Fq F)) F

/-- **`F / K` is geometrically connected**: the full constant field of `F` over `K` is `K`. -/
theorem constField_K : constField (constField Fq F) F = ⊥ :=
  algebraicClosure.algebraicClosure_eq_bot Fq F

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Swan_GlobK4 =====
section

/-!
# S4-Swan (K2), part 24: Katz's K4 at `∞` for an Artin-Schreier cover (cover level)

`IsASGen C Fq L y f N` bundles the Artin-Schreier hypotheses (`y^q = y - f`, `deg f = N ≥ 1`, `p ∤ N`, `y`
generates). For a representation `ρ` of the cover group with `Sw_∞(ρ) < N` and a nontrivial character `χ`
(e.g. `L_ψ(f)`): `ρ ⊗ χ` has all breaks `N` (`allBrkInf_twist_as`), `Sw_∞(ρ ⊗ χ) = N · dim V`
(`swanInf_twist_as`), and no invariants under the (wild) inertia (`fixd_twist_as`); a nontrivial character has
`Sw_∞ = N` (`swanInf_char_as`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson

namespace Swan

end Swan

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section K4

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable (L : Type) [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]
variable {C Fq L} {y : L} {f : RatFunc Fq} {N : ℕ}

attribute [local instance] infChartAction infChart_isGaloisGroup

theorem IsASGen.chiAllBrk (h : C.IsASGen Fq L y f N) {k : Type} [Field k] (χ : C.G →* kˣ)
    (hχ : ∃ σ, χ σ ≠ 1) (P : HeightOneSpectrum (infChart Fq L)) :
    (C.infRamFn Fq L P).ChiAllBrk (χ.comp (C.infInertia Fq L P.asIdeal).subtype) N :=
  chiAllBrk_as C Fq L χ hχ P h.eq h.ne_zero h.deg h.one_le h.coprime h.gen

end K4

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_AbsWild_Fin =====
section

/-!
# S4-AbsWild, part 1 (Fin): finite Galois levels of the integral closure

Generic setting: `A` a Dedekind domain with fraction field `K`, `Ω ⊇ K` a field with `A → K → Ω`
(later `K = κ0 A`, `Ω = SeparableClosure K = (GenPt.genS A).Ω`). For a finite Galois intermediate field
`L : FiniteGaloisIntermediateField K Ω`:

* `S_L := integralClosure A L` is a Dedekind domain, finite over `A`, with fraction field `L`, and
  `Gal(L/K)` is a Galois group of `S_L / A` (`IsGaloisGroup`);
* `iota L : S_L →ₐ[A] integralClosure A Ω` is the inclusion, `QL Q L := Q.comap (iota L)` for a prime `Q` of
  `integralClosure A Ω`: prime, over the same prime of `A`, maximal when `Q ∩ A ≠ ⊥` (`QLh`: as a
  `HeightOneSpectrum`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Fin

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

variable (Q : Ideal (integralClosure A Ω))

instance QL_isPrime [Q.IsPrime] (L : FiniteGaloisIntermediateField K Ω) : (QL Q L).IsPrime :=
  Ideal.comap_isPrime _ _

theorem QL_under (L : FiniteGaloisIntermediateField K Ω) :
    (QL Q L).comap (algebraMap A (integralClosure A L)) = Q.comap (algebraMap A (integralClosure A Ω)) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_QL, AlgHom.commutes]

variable {Q}

theorem under_isMaximal [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥) :
    (Q.comap (algebraMap A (integralClosure A Ω))).IsMaximal :=
  Ideal.IsPrime.isMaximal inferInstance h0

theorem QL_ne_bot (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (L : FiniteGaloisIntermediateField K Ω) : QL Q L ≠ ⊥ := by
  intro h
  apply h0
  rw [← QL_under Q L, h, ← RingHom.ker_eq_comap_bot,
    (RingHom.injective_iff_ker_eq_bot _).1 (algebraMap_SL_injective L)]

/-- `Q_L` as a height-one prime of `S_L`. -/
def QLh [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (L : FiniteGaloisIntermediateField K Ω) : HeightOneSpectrum (integralClosure A L) :=
  ⟨QL Q L, inferInstance, QL_ne_bot h0 L⟩

theorem QLh_asIdeal [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
    (L : FiniteGaloisIntermediateField K Ω) : (QLh h0 L).asIdeal = QL Q L := rfl

end Fin

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Res =====
section

/-!
# S4-AbsWild, part 2 (Res): trivial residue extension at a point with residue field `k = k̄`

Setting of `Fin`, plus `k` algebraically closed with `k → A`, a prime `Q` of `integralClosure A Ω` with
`p = Q ∩ A ≠ ⊥` and residue field `k` (`hk : ∀ a, ∃ c : k, a - c ∈ p`).

* `res_Q`, `res_QL`: every element of `integralClosure A Ω` (of `S_L`) is congruent mod `Q` (mod `Q_L`) to an
  element of `A` (the residue ring is integral over `A/p ≅ k`, which is algebraically closed);
* `mem_inertia_of_smul_eq`: the decomposition group of `Q_L` in `Gal(L/K)` is its inertia group
  (`smul_mem_iff_of_mem_inertia`: inertia elements preserve the ideal);
* `perfectField_of_res`: residue fields that are images of `k` are perfect (`perfectField_under`, `_QL`);
* K-model copies of `Swan.GlobE` with `[PerfectField]` in place of a finite residue field:
  `ramificationIdx'_under_eq_card'`, `intValuation_algebraMap_eq_pow'`, `adicAdd_algebraMap_eq'`
  (`|inertia Q| = e(Q | Q ∩ A)`, via Mathlib's `card_inertia_eq_ramificationIdxIn`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain WithZero
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Perfect

end Perfect

section Fix

end Fix

section ResQ

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h0 hk

/-- **Trivial residue extension**: every `y` is congruent mod `Q` to an element of `A`. -/
theorem res_Q (y : integralClosure A Ω) : ∃ a : A, y - algebraMap A (integralClosure A Ω) a ∈ Q := by
  have := under_isMaximal h0
  let _ : Field (A ⧸ Q.comap (algebraMap A (integralClosure A Ω))) := Ideal.Quotient.field _
  have hbij : Function.Bijective (algebraMap k (A ⧸ Q.comap (algebraMap A (integralClosure A Ω)))) := by
    refine ⟨RingHom.injective _, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc⟩ := hk a
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    exact sub_mem_comm_iff.1 hc
  have : IsAlgClosed (A ⧸ Q.comap (algebraMap A (integralClosure A Ω))) :=
    IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ hbij)
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := A ⧸ Q.comap (algebraMap A (integralClosure A Ω)))
    (K := integralClosure A Ω ⧸ Q)).2 (Ideal.Quotient.mk Q y)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq]
  have hm : algebraMap (A ⧸ Q.comap (algebraMap A (integralClosure A Ω))) (integralClosure A Ω ⧸ Q)
      (Ideal.Quotient.mk (Q.comap (algebraMap A (integralClosure A Ω))) a) =
      Ideal.Quotient.mk Q (algebraMap A (integralClosure A Ω) a) := rfl
  exact ha.symm.trans hm

/-- **Trivial residue extension at level `L`**: every `s ∈ S_L` is congruent mod `Q_L` to an element of `A`. -/
theorem res_QL (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L) :
    ∃ a : A, s - algebraMap A (integralClosure A L) a ∈ QL Q L := by
  obtain ⟨a, ha⟩ := res_Q k h0 hk (iota L s)
  refine ⟨a, ?_⟩
  rw [mem_QL, map_sub, AlgHom.commutes]
  exact ha

/-- The residue field of `Q_L ∩ A` (as `HeightOneSpectrum.under`) is perfect. -/
theorem perfectField_QLh_under (L : FiniteGaloisIntermediateField K Ω) :
    PerfectField ((QLh h0 L).under A).asIdeal.ResidueField := by
  have e : ((QLh h0 L).under A).asIdeal = Q.comap (algebraMap A (integralClosure A Ω)) := QL_under Q L
  exact perfectField_of_res k _ (algebraMap k A) (fun a => by rw [e]; exact hk a)

end ResQ

section GlobE'

end GlobE'

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Rst =====
section

/-!
# S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels

* `rst L : Gal(Ω/K) →* Gal(L/K)` (`restrictNormalHom`), `iota_rst_smul`: `iota (rst σ • s) = σ • iota s`;
* `inclS h : S_L1 → S_L2` for `L1 ≤ L2`, `rst_eq_of_le`: `rst L1 σ` only depends on `rst L2 σ`;
* `rst_mem_inertia_iff`: `rst L σ` is in the inertia group of `Q_L` iff `σ • y - y ∈ Q` for `y ∈ S_L`;
  `rst_mem_inertia_of_le`, and (`W` = `p`-elements of inertia, `PEl`) `rst_mem_W_of_le`: if `rst L2 σ ∈ W L2`
  then `rst L1 σ ∈ W L1`;
* `mem_inertia_of_forall`: the elementwise form of `mem_inertia_of_smul_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Rst

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

variable (Q : Ideal (integralClosure A Ω))

/-- **Inertia at level `L`, read in `Ω`.** -/
theorem rst_mem_inertia_iff (L : FiniteGaloisIntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) :
    rst L σ ∈ (QL Q L).inertia (L ≃ₐ[K] L) ↔ ∀ s : integralClosure A L, σ • iota L s - iota L s ∈ Q := by
  have e : ∀ s : integralClosure A L, (rst L σ • s - s ∈ QL Q L) ↔ σ • iota L s - iota L s ∈ Q :=
    fun s => by rw [mem_QL, map_sub, iota_rst_smul]
  exact ⟨fun hσ s => (e s).1 (hσ s), fun hσ s => (e s).2 (hσ s)⟩

theorem rst_mem_inertia_of_le {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) {σ : Ω ≃ₐ[K] Ω}
    (hσ : rst L2 σ ∈ (QL Q L2).inertia (L2 ≃ₐ[K] L2)) : rst L1 σ ∈ (QL Q L1).inertia (L1 ≃ₐ[K] L1) := by
  rw [rst_mem_inertia_iff] at hσ ⊢
  intro s
  have := hσ (inclS h s)
  rwa [iota_inclS] at this

end Rst

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Tow =====
section

/-!
# S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)

Here `Ω / K` is Galois (later `Ω = SeparableClosure K`).

* `fixH h12 ⊆ Gal(L2/K)`: the elements fixing `L1`; `mem_L1_of_fixH`: its fixed points in `L2` lie in `L1`
  (infinite Galois theory of `Ω / K`, `InfiniteGalois.fixedField_fixingSubgroup`);
* `exists_fixH_stab`: `fixH` acts transitively on the primes of `S_L2` over `Q_L1`
  (`Algebra.IsInvariant.exists_smul_of_under_eq` over the fixed subalgebra), in elementwise form;
* `exists_rst_inertia`: every `τ` in the inertia group of `Q_L1` is `rst L1 σ` with `rst L2 σ` in the inertia
  group of `Q_L2` (decomposition group = inertia group, `mem_inertia_of_forall`);
* **`exists_rst_W`**: every `τ ∈ W L1` is `rst L1 σ` with `rst L2 σ ∈ W L2` (the `p`-part of a lift, `PEl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Tow

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

variable {Q : Ideal (integralClosure A Ω)} [Q.IsPrime]

include h12 in
/-- **Transitivity of `Gal(L2/L1)` on the primes of `S_L2` over `Q_L1`** (elementwise form): if `g1⁻¹`
preserves `Q_L2` on `fixH`-fixed elements, some `h ∈ fixH` makes `h * g1` stabilise `Q_L2`. -/
theorem exists_fixH_stab {g1 : L2 ≃ₐ[K] L2}
    (hg1 : ∀ x : integralClosure A L2, (∀ g ∈ fixH (L1 := L1) (L2 := L2), g • x = x) →
      (g1⁻¹ • x ∈ QL Q L2 ↔ x ∈ QL Q L2)) :
    ∃ h ∈ fixH (L1 := L1) (L2 := L2), ∀ x : integralClosure A L2, (h * g1) • x ∈ QL Q L2 ↔ x ∈ QL Q L2 := by
  obtain ⟨g, hg⟩ := exists_smul_of_fixed (G := fixH (L1 := L1) (L2 := L2)) (QL Q L2) (g1 • QL Q L2)
    fun b hb => by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      exact (hg1 b fun g hg => hb ⟨g, hg⟩).symm
  refine ⟨(g : L2 ≃ₐ[K] L2)⁻¹, (fixH (L1 := L1) (L2 := L2)).inv_mem g.2, fun x => ?_⟩
  have hy : g1 • x ∈ g1 • QL Q L2 ↔ g1 • x ∈ g • QL Q L2 := Iff.of_eq (congrArg (fun I => g1 • x ∈ I) hg)
  have h1 : g1 • x ∈ g1 • QL Q L2 ↔ x ∈ QL Q L2 := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  have h2 : g1 • x ∈ g • QL Q L2 ↔ g⁻¹ • (g1 • x) ∈ QL Q L2 := Ideal.mem_pointwise_smul_iff_inv_smul_mem
  rw [mul_smul]
  exact (h1.symm.trans (hy.trans h2)).symm

end Tow

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtH2W_LocVan =====
section

/-!
# S4-EtH2-W (c) LOC-VAN: `H¹(I, M) = 0` when the wild part of `I` has no invariants

`G` a profinite group, `ρ : G → End_Λ(M)`, `I ≤ G` a subgroup and `P ≤ I` a subgroup normalised by `I` which is
*pro-(unit in `Λ`)*: every open normal subgroup of `G` meets `P` in a subgroup whose index is a unit of `Λ`
(`ProUnit`; a pro-`p` group with `p` invertible in `Λ` is an example). Hypothesis W: `M^P = 0`.

* `exists_cobdry_on`: a cocycle vanishing on an open normal subgroup is a coboundary on `P` (averaging over the
  finite quotient `P/(P ∩ N)`, whose order is a unit of `Λ`);
* **`cobdry_of_wild`**: under W every locally constant cocycle is a coboundary on `I`
  (`c(πg) = c(g(g⁻¹πg))` puts `c(g) - (gm - m)` into `M^P = 0`);
* **`exists_fixed_lift_of_wild`**: an extension `0 → M → E → Λ → 0` of representations with open kernel on `E`
  has an `I`-fixed lift of `1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtCompact

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable {ρ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **LOC-VAN.** Every locally constant cocycle is a coboundary on `I` when `P ⊴ I` is pro-(unit in `Λ`) and
`M^P = 0`. -/
theorem cobdry_of_wild {c : G → M} (hc : IsCocycle ρ c) (hcl : IsLocallyConstant c) (I P : Subgroup G)
    (hPn : ∀ g ∈ I, ∀ π ∈ P, g⁻¹ * π * g ∈ P) (hP : ProUnit Λ P)
    (hM : ∀ m : M, (∀ π ∈ P, ρ π m = m) → m = 0) : ∃ m : M, ∀ g ∈ I, c g = ρ g m - m := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G)
    (hcl.isOpen_fiber 0) (show c 1 = 0 from hc.map_one)
  have hNn : N.toSubgroup.Normal := N.isNormal'
  obtain ⟨m, hm⟩ := exists_cobdry_on P N.toSubgroup (hP N.toSubgroup N.isOpen' hNn) hc
    (fun n hn => hN hn)
  refine ⟨m, fun g hg => ?_⟩
  have key : ∀ π ∈ P, ρ π (c g - (ρ g m - m)) = c g - (ρ g m - m) := by
    intro π hπ
    have h1 := hc π g
    have h2 := hc g (g⁻¹ * π * g)
    have he : g * (g⁻¹ * π * g) = π * g := by group
    rw [he, hm _ (hPn g hg π hπ)] at h2
    rw [hm π hπ] at h1
    have h5 : ρ g (ρ (g⁻¹ * π * g) m) = ρ π (ρ g m) := by
      rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply]
    rw [map_sub, h5] at h2
    have E : ρ π m - m + ρ π (c g) = c g + (ρ π (ρ g m) - ρ g m) := h1.symm.trans h2
    rw [map_sub, map_sub, ← sub_eq_zero]
    have : ρ π (c g) - (ρ π (ρ g m) - ρ π m) - (c g - (ρ g m - m)) =
        (ρ π m - m + ρ π (c g)) - (c g + (ρ π (ρ g m) - ρ g m)) := by abel
    rw [this, E, sub_self]
  exact sub_eq_zero.1 (hM _ key)

end RamanujanPetersson.EtH2W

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

/-- Every element of `integralClosure A Ω` comes from some finite Galois level. -/
theorem exists_iota_eq (y : integralClosure A Ω) :
    ∃ (L : FiniteGaloisIntermediateField K Ω) (s : integralClosure A L), iota L s = y := by
  let L := FiniteGaloisIntermediateField.adjoin K ({(y : Ω)} : Set Ω)
  have hyL : (y : Ω) ∈ L.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K ({(y : Ω)} : Set Ω) rfl
  have hint : IsIntegral A (⟨(y : Ω), hyL⟩ : L) :=
    (isIntegral_algHom_iff (L.val.restrictScalars A) L.val.toRingHom.injective).1 y.2
  exact ⟨L, ⟨_, hint⟩, rfl⟩

end Def

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtArtinVan_IndIso =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`

`C` a Galois cover with group `G`, `V` a `Λ`-module, `indRep` the action of `G` on `G → V`.

* `bijective_proj`: an additive functor `E` of `Λ`-modules splits `E(ι → V)` as `ι → E V`;
* `cpt T τ`: the `τ`-component on sections of `(G → V)_X` over `T`; `cpt_bijective`, `cpt_map`, `cpt_th`;
* `tL_mul`, `tL_one`, `tE_mul`, `tE_one`: `1 × σ_Y` is an action;
* **`indIso : F_{Ind V} ≅ SV`** (the component at `1`), so `F_{Ind V} ≅ π_* π^* V_X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Split

end Split

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]

theorem mem_FV_ind (U : (SX A).Etale) (s : (SV C Λ (C.G → V)).obj.obj (op U)) :
    s ∈ eqSecSub (SV C Λ (C.G → V)) (aS C Λ (C.G → V)) (bS C Λ (indRep (C := C) (V := V) Λ)) U ↔
      ∀ σ τ : C.G, ((VX A Λ V).obj.map (tE C σ U).op).hom (cpt Λ (pU U) τ s) = cpt Λ (pU U) (σ * τ) s := by
  constructor
  · intro h σ τ
    exact (cpt_map Λ (tE C σ U) τ s).symm.trans ((congrArg (cpt Λ (pU U) τ)
      ((mem_eqSecSub _ _ _ s).1 h σ)).trans (cpt_th Λ (pU U) σ τ s))
  · intro h
    refine (mem_eqSecSub _ _ _ s).2 fun σ => cpt_ext Λ (pU (C := C) U) fun τ => ?_
    exact (cpt_map Λ (tE C σ U) τ s).trans ((h σ τ).trans (cpt_th Λ (pU U) σ τ s).symm)

theorem indMap_bijective (U : (SX A).Etale) :
    Function.Bijective ((indMap (C := C) (V := V) Λ).hom.app (op U)).hom := by
  constructor
  · intro s s' h
    rw [indMap_app, indMap_app] at h
    have hs := (mem_FV_ind Λ U s.1).1 s.2
    have hs' := (mem_FV_ind Λ U s'.1).1 s'.2
    refine Subtype.ext (cpt_ext Λ (pU (C := C) U) fun τ => ?_)
    have e1 : cpt Λ (pU (C := C) U) τ s.1 =
        ((VX A Λ V).obj.map (tE C τ U).op).hom (cpt Λ (pU (C := C) U) 1 s.1) := by
      rw [hs τ 1, mul_one]
    have e2 : cpt Λ (pU (C := C) U) τ s'.1 =
        ((VX A Λ V).obj.map (tE C τ U).op).hom (cpt Λ (pU (C := C) U) 1 s'.1) := by
      rw [hs' τ 1, mul_one]
    rw [e1, e2, h]
  · intro t
    change (VX A Λ V).obj.obj (op (pU (C := C) U)) at t
    obtain ⟨s, hs⟩ := (cpt_bijective (C := C) (V := V) Λ (pU (C := C) U)).2
      (fun τ => ((VX A Λ V).obj.map (tE C τ U).op).hom t)
    have hc : ∀ τ, cpt Λ (pU (C := C) U) τ s = ((VX A Λ V).obj.map (tE C τ U).op).hom t :=
      fun τ => congrFun hs τ
    have hmem : s ∈ eqSecSub (SV C Λ (C.G → V)) (aS C Λ (C.G → V))
        (bS C Λ (indRep (C := C) (V := V) Λ)) U := by
      refine (mem_FV_ind Λ U s).2 fun σ τ => ?_
      rw [hc, hc]
      exact (map_map_apply (VX A Λ V) (tE C τ U) (tE C σ U) t).trans
        (congrArg (fun f => ((VX A Λ V).obj.map f.op).hom t) (tE_mul σ τ U))
    refine ⟨⟨s, hmem⟩, ?_⟩
    show cpt Λ (pU (C := C) U) 1 s = t
    rw [hc, tE_one, op_id, CategoryTheory.Functor.map_id]
    rfl

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_FinH =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b3): cohomology along a finite etale Galois cover

`C` a Galois cover `π : Y = Spec B → X = Spec A` with group `G`.

* `prEt C`: `π` as an etale `X`-scheme; **`card_fiber`**: every geometric fibre of `π` has `|G|` points;
* `push_pr_preservesFiniteColimits`: `π_*` is exact;
* `svIso : SV ≅ π_* π^* V_X` (definitional), `resVX : π^* V_X ≅ V_Y`.
`finH` (`H^n(X, π_* G) ≃ H^n(Y, G)`) is in `FinH2`, `svH` (`H^n(X, SV) ≃ H^n(Y, V_Y)`) in `FinH3`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtShap

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

/-- **Geometric fibres of `π` have `|G|` points.** -/
theorem card_fiber (y : SX A) : Nat.card ((geomPtAt y).point.fiber.obj (prEt C)) = Nat.card C.G := by
  obtain ⟨l, hl⟩ := exists_lift (C := C) (geomPtAt y)
  exact (Nat.card_congr (Equiv.ofBijective _ (fibAct_bijective C y l hl))).symm

variable (Λ : Type) [CommRing Λ]

/-- **`π_*` is exact.** -/
theorem push_pr_preservesFiniteColimits : PreservesFiniteColimits (push (pr C) Λ) := by
  have : QuasiCompact (prEt C).hom := (inferInstance : QuasiCompact (pr C))
  have : IsSeparated (prEt C).hom := (inferInstance : IsSeparated (pr C))
  exact push_preservesFiniteColimits_of_deg Λ (prEt C) (Nat.card C.G) (card_fiber C)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_FinH2 =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b3'): cohomology along a finite etale Galois cover

**`finH`**: `H^n(X, π_* G) ≃ H^n(Y, G)` for a Galois cover `π : Y → X` (`π_*` exact, `π^* ⊣ π_*`, `π^* Λ_X = Λ_Y`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtShap

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

variable (Λ : Type) [CommRing Λ]

/-- **Finite etale pushforward**: `H^n(X, π_* G) ≃ H^n(Y, G)`. -/
def finH (G : EtSh Λ (SY C)) (n : ℕ) : H Λ ((push (pr C) Λ).obj G) n ≃+ H Λ G n :=
  haveI := push_pr_preservesFiniteColimits C Λ
  (extAdjEquiv (pullAdj (pr C) Λ) (unitSh Λ (SX A)) G n).symm.trans
    (extIsoLeft (pullConst Λ (pr C) (ModuleCat.of Λ Λ)).symm G n)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_FinH3 =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b3''): `H^n(X, SV) ≃ H^n(Y, V_Y)`

**`svH`**: `SV = π_* π^* V_X`, `π^* V_X ≅ V_Y` and `finH`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtShap

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)

variable (Λ : Type) [CommRing Λ] (V : Type) [AddCommGroup V] [Module Λ V]

/-- **`H^n(X, SV) ≃ H^n(Y, V_Y)`.** -/
def svH (n : ℕ) : H Λ (SV C Λ V) n ≃+ H Λ (constSh Λ (SY C) (ModuleCat.of Λ V)) n :=
  (Hiso Λ (svIso C Λ V ≪≫ (push (pr C) Λ).mapIso (resVX C Λ V)) n).trans (finH C Λ _ n)

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc1 =====
section

/-!
# S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants

`k` is algebraic over a field `Fp`; `Ω = (k(X))^alg`, `x = X ∈ Ω`. For an intermediate field `E ⊆ k`:
* `transcendental_xO`: `x` is transcendental over `E`; `ratE E : E(X) →ₐ[E] Ω`, `X ↦ x`;
* `ratE_poly`: `ratE` agrees with `k(X) → Ω` on polynomials with coefficients in `E`;
* `exists_level`: every polynomial over `k(X)` has its image in `Ω[X]` lifted to `E(X)` for a finite `E / Fp`;
* `exists_desc`: a finite separable `L / k(X)` inside `Ω` is `k(X)⟮α⟯` with `α` a root of a monic separable
  polynomial over `E(X)`, `E / Fp` finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

/-- **Descent of a finite separable extension of `k(X)`** to a finite field of constants. -/
theorem exists_desc [Algebra.IsAlgebraic Fp k]
    (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) [FiniteDimensional (RatFunc k) L]
    [Algebra.IsSeparable (RatFunc k) L] :
    ∃ (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)), FiniteDimensional Fp E ∧
      (∃ f0 : (RatFunc E)[X], f0.Monic ∧ f0.Separable ∧ eval₂ (ratE E).toRingHom α f0 = 0) ∧
      L = (RatFunc k)⟮α⟯ := by
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element (RatFunc k) L
  set α : AlgebraicClosure (RatFunc k) := (β : AlgebraicClosure (RatFunc k)) with hαdef
  have hβint : IsIntegral (RatFunc k) β := IsIntegral.of_finite (RatFunc k) β
  have hαint : IsIntegral (RatFunc k) α := hβint.map (IsScalarTower.toAlgHom (RatFunc k) L _)
  have hmin : minpoly (RatFunc k) α = minpoly (RatFunc k) β :=
    minpoly.algebraMap_eq (algebraMap L (AlgebraicClosure (RatFunc k))).injective β
  have hsep : (minpoly (RatFunc k) α).Separable := by
    rw [hmin]; exact Algebra.IsSeparable.isSeparable (RatFunc k) β
  obtain ⟨E, hE, hlift⟩ := exists_level (Fp := Fp) (minpoly (RatFunc k) α)
  obtain ⟨f0, hf0map, -, hf0monic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlift ((minpoly.monic hαint).map _)
  refine ⟨E, α, hE, ⟨f0, hf0monic, ?_, ?_⟩, ?_⟩
  · rw [← Polynomial.separable_map (ratE E).toRingHom, hf0map]
    exact hsep.map
  · rw [← Polynomial.eval_map, hf0map, Polynomial.eval_map_algebraMap, minpoly.aeval]
  · apply le_antisymm
    · intro y hy
      have h1 : (⟨y, hy⟩ : L) ∈ (RatFunc k)⟮β⟯ := by rw [hβ]; trivial
      have h2 : y ∈ ((RatFunc k)⟮β⟯).map (IsScalarTower.toAlgHom (RatFunc k) L
          (AlgebraicClosure (RatFunc k))) := (IntermediateField.mem_map _).2 ⟨_, h1, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
      exact h2
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact β.2

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc2 =====
section

/-!
# S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group

For `E ⊆ k` and `α ∈ Ω = (k(X))^alg` (scoped instances `E(X) → Ω` by `ratE`, `E[X] → Ω`):
* `Fun E α := E(X)⟮α⟯ ⊆ Ω`, with the function-field package over `E` (towers `towerFunPR`, `towerFunEP`);
* `classGroup_fbar`: for `KF` the constant field of `Fun E α` and `l ≠ char`, every class of
  `ClassGroup (Rfin k̄ (Fun · k̄))` (inside `Ω`) is an `l`-th power (`pic0K_divisible` + `ClDiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

scoped instance towerFunPR (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) :
    IsScalarTower E[X] (RatFunc E) (Fun E α) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance towerFunEP (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) :
    IsScalarTower E E[X] (Fun E α) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    change algebraMap E (AlgebraicClosure (RatFunc k)) c =
      ratE E (algebraMap E[X] (RatFunc E) (algebraMap E E[X] c))
    rw [← IsScalarTower.algebraMap_apply E E[X] (RatFunc E), (ratE E).commutes]

theorem functionField_Fun (E : IntermediateField Fp k) {α : AlgebraicClosure (RatFunc k)}
    (hα : IsIntegral (RatFunc E) α) : FunctionField E (Fun E α) :=
  IntermediateField.adjoin.finiteDimensional hα

theorem isSeparable_Fun (E : IntermediateField Fp k) {α : AlgebraicClosure (RatFunc k)}
    (hα : IsSeparable (RatFunc E) α) : Algebra.IsSeparable (RatFunc E) (Fun E α) :=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc E) _).2 hα

/-- `l ∤ #KF` when `l ≠ char k`. -/
theorem not_dvd_card (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
    [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]
    (l : ℕ) [hlp : Fact l.Prime] (hl : (l : k) ≠ 0) :
    ¬ l ∣ Fintype.card (constField E (Fun E α)) := by
  intro hdvd
  obtain ⟨p, -, n, hp, hcard⟩ := FiniteField.card' (constField E (Fun E α))
  have hp0 : ((p : ℕ) : constField E (Fun E α)) = 0 := by
    have h := FiniteField.cast_card_eq_zero (constField E (Fun E α))
    rw [hcard, Nat.cast_pow] at h
    exact pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 n.pos) |>.1 h
  rw [hcard] at hdvd
  have hlp' : l = p := (Nat.prime_dvd_prime_iff_eq hlp.out hp).1 (hlp.out.dvd_of_dvd_pow hdvd)
  apply hl
  have h1 := congrArg (algebraMap (constField E (Fun E α)) (AlgebraicClosure (RatFunc k))) hp0
  rw [map_natCast, map_zero, ← hlp'] at h1
  apply (algebraMap k (AlgebraicClosure (RatFunc k))).injective
  rw [map_natCast, map_zero]
  exact h1

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc3 =====
section

/-!
# S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`

* generic: `isIntegral_of_pow_eq_self`, `exists_pow_eq_self`, `exists_algebraMap_eq_of_isIntegral`,
  `integralClosureEquiv` (integral closures along compatible ring isomorphisms);
* `kbar_eq_range`: `k̄ = alg. closure of KF in Ω` is the image of `k`; `sigmaK : k ≃+* k̄`;
* `mem_Fbar_iff`: `F̄ = Fun · k̄` and `L` have the same elements of `Ω`;
* the final `classGroup_div` is in `Desc4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Fixed

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

theorem algebraMap_mem_kbar (c : k) :
    algebraMap k (AlgebraicClosure (RatFunc k)) c ∈
      JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)) := by
  obtain ⟨N, hN, h⟩ := exists_pow_eq_self_k Fp c
  exact isIntegral_of_pow_eq_self hN (by rw [← map_pow, h])

theorem kbar_eq_range {z : AlgebraicClosure (RatFunc k)}
    (hz : z ∈ JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k))) :
    ∃ c, algebraMap k (AlgebraicClosure (RatFunc k)) c = z := by
  obtain ⟨N, hN, h⟩ := exists_pow_eq_self (K := constField E (Fun E α)) hz
  exact exists_algebraMap_eq_of_isIntegral (isIntegral_of_pow_eq_self hN h)

/-- `k ≃ k̄` (the algebraic closure of the constant field `KF` inside `Ω`). -/
noncomputable def sigmaK : k ≃+* JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)) :=
  RingEquiv.ofBijective ((algebraMap k (AlgebraicClosure (RatFunc k))).codRestrict _
    (algebraMap_mem_kbar (Fp := Fp) E α))
    ⟨RingHom.injective _, fun z => by
      obtain ⟨c, hc⟩ := kbar_eq_range (Fp := Fp) E α z.2
      exact ⟨c, Subtype.ext hc⟩⟩

theorem coe_sigmaK (c : k) : (sigmaK (Fp := Fp) E α c : AlgebraicClosure (RatFunc k)) =
    algebraMap k (AlgebraicClosure (RatFunc k)) c := rfl

theorem aeval_mem_Fbar (p : k[X]) :
    aeval (xO k) p ∈ JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) := by
  have hx : xO k ∈ JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) := by
    have h1 : xO k = algebraMap (Fun E α) (AlgebraicClosure (RatFunc k))
        (algebraMap (RatFunc E) (Fun E α) RatFunc.X) := by
      change _ = ratE E RatFunc.X
      rw [← RatFunc.algebraMap_X, ratE, JacComplete.ratHom_algebraMap, aeval_X]
    rw [h1]; exact IntermediateField.algebraMap_mem _ _
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact IntermediateField.subset_adjoin _ _ (algebraMap_mem_kbar (Fp := Fp) E α a)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact mul_mem (IntermediateField.subset_adjoin _ _ (algebraMap_mem_kbar (Fp := Fp) E α a))
      (pow_mem hx _)

/-- `F̄ = Fun · k̄` and `L = k(X)⟮α⟯` have the same elements. -/
theorem mem_Fbar_iff (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)))
    (hL : L = (RatFunc k)⟮α⟯) (z : AlgebraicClosure (RatFunc k)) :
    z ∈ JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)) ↔ z ∈ L := by
  have hαL : α ∈ L := by rw [hL]; exact mem_adjoin_simple_self _ _
  constructor
  · intro hz
    have hle : (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))).toSubfield
        ≤ L.toSubfield := by
      rw [JacFrob.Fbar, adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨⟨w, hw⟩, rfl⟩ | hw)
      · have hle2 : (Fun E α).toSubfield ≤ L.toSubfield := by
          rw [Fun, adjoin_toSubfield, Subfield.closure_le]
          rintro y (⟨r, rfl⟩ | hy)
          · exact ratE_mem E L r
          · rw [Set.mem_singleton_iff.1 hy]; exact hαL
        exact hle2 hw
      · obtain ⟨c, rfl⟩ := kbar_eq_range (Fp := Fp) E α hw
        rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))]
        exact IntermediateField.algebraMap_mem L _
    exact hle hz
  · intro hz
    have hle : L.toSubfield ≤
        (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))).toSubfield := by
      rw [hL, adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨r, rfl⟩ | hw)
      · rw [← RatFunc.num_div_denom r, map_div₀, algebraMap_poly_eq_aeval, algebraMap_poly_eq_aeval]
        exact div_mem (aeval_mem_Fbar (Fp := Fp) E α _) (aeval_mem_Fbar (Fp := Fp) E α _)
      · rw [Set.mem_singleton_iff.1 hw]
        exact IntermediateField.algebraMap_mem _ (⟨α, mem_adjoin_simple_self _ _⟩ : Fun E α)
    exact hle hz

end Fixed

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc4 =====
section

/-!
# S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`

* `eLF : L ≃+* F̄` and the coercion lemmas `coe_algebraMap_L`, `coe_eLF`, `coe_X`;
  `comp_eq` and `classGroup_div` (the `l`-divisibility of `ClassGroup (integralClosure k[X] L)`) are in `Desc5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Final

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

-- (AuxSheaf G0 011) pack env also has Lefschetz.algPolyKc (Algebra (Kc ..)[X] _), which instance search
-- picks first; isScalarTower_ratK is stated over algebra_polyK, as in the lib env
attribute [local instance 2000] PicDescent.algebra_polyK in
theorem coe_X : ((algebraMap (JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)))[X]
    (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))) X :
      JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k))) :
      AlgebraicClosure (RatFunc k)) = xO k := by
  rw [JacFrob.algebraMap_polyK, aeval_X]
  change ((RR.xF (constField E (Fun E α)) (Fun E α) : Fun E α) : AlgebraicClosure (RatFunc k)) = xO k
  rw [RR.xF, PicDescent.algebraMap_polyK, aeval_X, RR.xF]
  change ratE E (algebraMap E[X] (RatFunc E) X) = xO k
  rw [ratE, JacComplete.ratHom_algebraMap, aeval_X]

end Final

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtH2W_ChLift =====
section

/-!
# S4-EtH2-W (a) LOC-CRIT on a chart: lifting a section through `j_*` from a fixed lift of `1`

`A` a normal noetherian finite type `k`-domain, `t` a closed point, `j : U ⟶ Spec A` an open immersion, `U ≠ ∅`.
* `pb_shortExact`: pulling a short exact sequence back along `s : Y ⟶ X₃` keeps it short exact;
* `spInv_natural`, `spInv_oneStalk`: the specialisation `F_t̄ → F_η̄` is natural and keeps `1`;
* `FixLift`: `g : P ⟶ Λ_U` has an `II A t`-fixed generic lift of `1`;
* `exists_lift_of_inv`: `(j_* g)_t̄` hits `x` once an `II`-fixed generic vector maps to `sp x` (`RelFull.stalkEquiv`);
* **`exists_lift_of_fix`** (LOC-CRIT): for `0 → G → I → Q → 0` on `U` with `G` lisse and `s : Λ_U ⟶ Q`, if every
  lisse extension of `Λ_U` by `G` has a fixed lift of `1`, the germ of `s` at `t̄` lifts through `(j_* I)_t̄`;
  `exists_lift_of_fix'`: the same for any `c : Λ_{Spec A} ⟶ j_* Q`; `gg_eq_ofSec`: global germs are images of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull

section PB

end PB

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

variable {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

variable [IsIntegrallyClosed A] [IsNoetherianRing A] [Nonempty U]

include k ht in
/-- **LOC-CRIT on a chart**, for any `c : Λ_{Spec A} ⟶ j_* Q` (adjunction `res j ⊣ push j`). -/
theorem exists_lift_of_fix' (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (c : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push j Λ).obj S.X₃)
    (hfix : ∀ (P : EtSh Λ U) (f : S.X₁ ⟶ P) (g : P ⟶ unitSh Λ U) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact → IsLisse Λ P → FixLift A t j g) :
    ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map S.g)).hom y =
      (((geomPtAt t).stalkF Λ).map c).hom (oneStalk Λ t) := by
  have hc : ParExt.unitPush j ≫ (push j Λ).map ((resUnitIsoOf (Λ := Λ) j).inv ≫
      ((resAdj j Λ).homEquiv _ _).symm c) = c := by
    rw [ParExt.unitPush, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc,
      ← (resAdj j Λ).homEquiv_unit, Equiv.apply_symm_apply]
  rw [← hc]
  exact exists_lift_of_fix k A t ht j S hS hG _ hfix

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Tr =====
section

/-!
# S4-EtH2-W (a): germs over an etale neighbourhood are transported global germs

For an etale `V ⟶ X`, a point `v` of `V` with `Gal (V.hom v)` trivial and a lift `b` of the geometric point at
`V.hom v` sitting over `v`:
* **`germ_eq_resTrIsoE`**: the germ at `b` of `z ∈ F(V)` is `resTrIsoE` of the global germ of `resSec F V z` at `v`;
* **`germ_mem_range`**: hence the germ lies in the image of `φ_{V.hom v}` once the global germ lies in the image of
  `(V.hom^* φ)_v` (`resTrIsoE_natural_apply`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **Germs over an etale chart**: the germ of `z ∈ F'(V)` at `b` lies in the image of `φ` once the global germ of
`resSec F' V z` at `v` lies in the image of `V.hom^* φ`. -/
theorem germ_mem_range {F F' : EtSh Λ X} (φ : F ⟶ F') (V : X.Etale) [Etale V.hom] (v : V.left)
    [Subsingleton (Gal (V.hom v))] (b : (geomPtAt (V.hom v)).point.fiber.obj V)
    (hb : Cech.fpt (V.hom v) b = v) (z : F'.obj.obj (op V))
    (h : ∃ y, (((geomPtAt v).stalkF Λ).map ((res V.hom Λ).map φ)).hom y =
      GGerm.gg (geomPtAt v) ((res V.hom Λ).obj F') (EtFinite.resSec F' V z)) :
    ∃ y, (((geomPtAt (V.hom v)).stalkF Λ).map φ).hom y =
      ((geomPtAt (V.hom v)).point.toPresheafFiber V b F'.obj).hom z := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(GalTrE.resTrIsoE V.hom v Λ F).hom.hom y, ?_⟩
  rw [germ_eq_resTrIsoE F' V v b hb z, ← hy, GalTrE.resTrIsoE_natural_apply]

end RamanujanPetersson.EtH2W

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

end Gen

end RamanujanPetersson.EtH2W.IPl

end

end

-- ===== S4.Def_RP_EtH2W_IFix =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 1: an inertia automorphism fixes an étale neighbourhood

`T` an integrally closed domain over `A`, `R'` standard étale over `A`, `O` a local domain with `A`-algebra maps
`α : T → O` (injective) and `β : R' → O`. If `τ : T ≃ₐ[A] T` moves every element into `α⁻¹(𝔪_O)` (an inertia
element at that prime), then `τ ⊗ 1` preserves the kernel of `α ⊗ β : T ⊗[A] R' → O` (unibranch property:
both kernels are primes over `(0)` below `α⁻¹ ⊗ β⁻¹ (𝔪_O)`). Consequence `fix_of_eq`: if `α x = β r` then
`τ x = x`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtH2W.IFix

open RamanujanPetersson.EtSheaves

variable {A T R' O : Type*} [CommRing A] [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra A T]
  [CommRing R'] [Algebra A R'] [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra A O]

/-- If `α x = β r` for an inertia automorphism `τ`, then `τ x = x`. -/
theorem fix_of_eq (P0 : StandardEtalePresentation A R') (α : T →ₐ[A] O) (hα : Function.Injective α)
    (β : R' →ₐ[A] O) (τ : T ≃ₐ[A] T) (hτ : ∀ x, α (τ x - x) ∈ IsLocalRing.maximalIdeal O)
    (x : T) (r : R') (hxr : α x = β r) : τ x = x := by
  have hs : mu α β (x ⊗ₜ[A] (1 : R') - (1 : T) ⊗ₜ[A] r) = 0 := by
    simp [mu, hxr]
  have h := mu_tauT_eq_zero P0 α hα β τ hτ _ hs
  rw [map_sub, InertiaFix.tauT_tmul, InertiaFix.tauT_tmul, map_one] at h
  apply hα
  have h' : α (τ x) - β r = 0 := by simpa [mu] using h
  rw [sub_eq_zero] at h'
  rw [h', hxr]

end RamanujanPetersson.EtH2W.IFix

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

theorem pushCoord_one : pushCoord j u0
    ((((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j)).hom (oneStalk Λ (j u0))) = 1 := by
  show unitCoord Λ (j u0) ((asIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j))).toLinearEquiv.symm
    ((asIso (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j))).toLinearEquiv (oneStalk Λ (j u0)))) = 1
  rw [LinearEquiv.symm_apply_apply, unitCoord_oneStalk]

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

/-- HEADLINE: `ProUnit` pulls back along `phi`. -/
theorem proUnit_comap_phi {Λ : Type*} [CommRing Λ] (P : Subgroup (Gal (GenBr.genPt A)))
    (hP : P ≤ (phi A B hAB).range) (h : ProUnit Λ P) : ProUnit Λ (P.comap (phi A B hAB)) :=
  proUnit_comap (phi A B hAB) P hP (phi_open A B hAB) h

end RamanujanPetersson.EtH2W.IPro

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

end Pw

section Base

open Polynomial

end Base

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AuxSheaf_Cmp =====
section

/-!
# S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`

For `M₁, M₂ ≤ maxUnram` (finite Galois over `K = F_q(T)`), the joint restriction
`cmpPi : π₁ → range (res₁ × res₂)` has kernel the fixing subgroup of `M₁ ⊔ M₂`
(`cmpPi_eq_one_iff`, the `hπM` input of GOS-C's `k4_h1c` for `Mf := M₁ ⊔ M₂`), is onto and has
open kernel. `restrict_sup` is the field-theory step `restrict (M₁ ⊔ M₂) = restrict M₁ ⊔ restrict M₂`.
-/

set_option autoImplicit false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS

section Cmp

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]
  (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

omit [Fintype Fq] [DecidableEq (RatFunc Fq)] [FiniteDimensional (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] in
theorem cmpPi_surjective : Function.Surjective (cmpPi Fq h1 h2) :=
  prodR_surjective _ _

end Cmp

end RamanujanPetersson.AuxSheaf


end

-- ===== S4.Def_RP_AuxSheaf_CntX =====
section

/-!
# S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`

`twR ρ χ`: `twistP ρ χ` pulled back to `π₁` along `cmpPi`, with `isOpen_ker_twR` and `isEquivariant_twR` (a
`ρ`-equivariant `Λ`-linear map is `twR`-equivariant); `subrep_eq_one` / `quotient_eq_one` (trivial actions pass to
subrepresentations and quotients). **`cx1_surjective_twist`**: the cone differential `d¹` of `twR ρ χ` is onto
(`H2K ≅ H²_c = 0`, `subsingleton_h2c_of_twist`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine CurveCoh CP4a PerfectCx Representation EtOrth

section Rep

end Rep

section CntX

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1] [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

/-- `twistP ρ χ` pulled back to `π₁` along the joint restriction `cmpPi`. -/
abbrev twR (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) {Λ V : Type} [CommRing Λ] [AddCommGroup V]
    [Module Λ V] (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) V) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) :
    Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) V :=
  (twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1) (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2) ρ χ).comp
    (cmpPi Fq h1 h2)

end CntX

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_EtH2W_TwL =====
section

/-!
# S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`

For `L1 ≤ L2` finite Galois levels of `Ω / K` and a prime `Q` of `integralClosure A Ω` over a point with residue
field `k = k̄`:

* `res12 h12 : Gal(L2/K) →* Gal(L1/K)` (restriction), `res12_coe`, `res12_rst` (`res12 (rst L2 σ) = rst L1 σ`);
* `resI h12 Q : I(Q_L2) →* I(Q_L1)` on inertia groups;
* `tower12`: `AbsWild.locData L1`, `AbsWild.locData L2` form a `Swan.LocData.Tower` along `L1 ⊆ L2` and `resI`
  (`Tw.resTower`; onto by `AbsWild.exists_rst_inertia`);
* **`map_upper12`** (Herbrand): `resI (I(Q_L2)^v) = I(Q_L1)^v` for every `v : ℚ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W.Tw

open AbsWild

section Lev

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

variable (Q : Ideal (integralClosure A Ω))

theorem iota_res12_smul (g : L2 ≃ₐ[K] L2) (s : integralClosure A L1) :
    iota L1 (res12 h12 g • s) = iota L2 (g • inclS h12 s) :=
  Subtype.ext (res12_coe h12 g (s : L1))

theorem res12_mem_inertia {g : L2 ≃ₐ[K] L2} (hg : g ∈ (QL Q L2).inertia (L2 ≃ₐ[K] L2)) :
    res12 h12 g ∈ (QL Q L1).inertia (L1 ≃ₐ[K] L1) := by
  intro s
  have h := (mem_QL Q L2 _).1 (hg (inclS h12 s))
  rw [map_sub, ← iota_res12_smul h12 g s, iota_inclS] at h
  show _ ∈ QL Q L1
  rw [mem_QL, map_sub]
  exact h

/-- Restriction of inertia groups `I(Q_L2) → I(Q_L1)`. -/
def resI : (QL Q L2).inertia (L2 ≃ₐ[K] L2) →* (QL Q L1).inertia (L1 ≃ₐ[K] L1) :=
  ((res12 h12).comp ((QL Q L2).inertia (L2 ≃ₐ[K] L2)).subtype).codRestrict _
    fun σ => res12_mem_inertia h12 Q σ.2

theorem resI_coe (σ : (QL Q L2).inertia (L2 ≃ₐ[K] L2)) :
    (resI h12 Q σ : L1 ≃ₐ[K] L1) = res12 h12 (σ : L2 ≃ₐ[K] L2) := rfl

end Lev

end RamanujanPetersson.EtH2W.Tw

end

end

-- ===== S4.Def_RP_EtH2W_ASU =====
section

/-!
# S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)

For `L ⊆ Ω` generated over `K` by a root `y` of `y^q - y = g` with `v_P(g) = -N`, `1 ≤ N`, `(N, q) = 1`
(K-model copy of `Swan.infRamFn_constI_as`):

* `as_card_inertia_val`: `|I(Q_L)| = |Gal(L/K)| = q` and `v_{Q_L}(y) = -N`;
* `adicAdd_const`: nonzero constants `ιq c` have valuation `0`;
* **`as_constI`**: every `σ ≠ 1` in `I(Q_L)` has `i(σ) = N + 1` (`Swan.ramFn_i_of_as` with the uniformizer
  `t^m y^b`, `q m = 1 + N b`);
* `as_upper_top`, `as_upper_bot`: `I(Q_L)^v = ⊤` for `v ≤ N` and `= ⊥` for `v > N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W

section ASU

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥) (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

/-- Nonzero constants `ιq c` have valuation `0` at `Q_L`. -/
theorem adicAdd_const (L : FiniteGaloisIntermediateField K Ω) {c : Fq} (hc : c ≠ 0) :
    Swan.adicAdd (AbsWild.QLh h0 L) (algebraMap K L (ιq c)) = 0 := by
  have hu0 : algebraMap K L (ιq c) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero ιq).2 hc)
  have hpow : algebraMap K L (ιq c) ^ (Fintype.card Fq - 1) = 1 := by
    rw [← map_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one, map_one]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1
    ((AddValuation.ne_top_iff (Swan.adicAdd (AbsWild.QLh h0 L))).2 hu0)
  have h := congrArg (Swan.adicAdd (AbsWild.QLh h0 L)) hpow
  rw [AddValuation.map_pow, AddValuation.map_one, ← ht, ← WithTop.coe_nsmul, ← WithTop.coe_zero,
    WithTop.coe_inj, nsmul_eq_mul] at h
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hne : ((Fintype.card Fq - 1 : ℕ) : ℤ) ≠ 0 := by
    have : 0 < Fintype.card Fq - 1 := by omega
    exact_mod_cast this.ne'
  rw [← ht, (mul_eq_zero.1 h).resolve_left hne]
  rfl

end ASU

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_ASV =====
section

/-!
# S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart

`A = k[X]` is both the `A¹` ring (`T`) and the `∞`-chart ring (`X = 1/T`); `Φ∞ = phiP1 (chartA1 k) ∞`.

* `yInf f := Φ∞⁻¹ (yGen f)`; **`conj_yInf`**: `conj π` moves it by `-asVal (θ∞ π) f ∈ F_q`;
* `gInf f := rev f / X^N` and **`yInf_root`**: `y^q - y = g∞` (`g∞` is `f(1/X)`);
* `PInf k` (`t∞` as a height-one prime, `= (X)`) and **`adicAdd_gInf`**: `v_∞(g∞) = -deg f`;
* **`exists_pwT_asVal`**: for every `c ∈ F_q` some `π` in the absolute wild inertia `PwT Q` has
  `asVal (θ∞ π) f = c` (`p ∤ deg f`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtLpsi

section Chart

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **`v_∞(g∞) = -deg f`**. -/
theorem adicAdd_gInf (f : k[X]) (hf : f ≠ 0) :
    Swan.adicAdd (PInf k) (gInf k f) = ((-(f.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hX0 : algebraMap k[X] (κ0 k[X]) X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (κ0 k[X]))).2 Polynomial.X_ne_zero
  have h := congrArg (Swan.adicAdd (PInf k))
    (div_mul_cancel₀ (algebraMap k[X] (κ0 k[X]) f.reverse) (pow_ne_zero f.natDegree hX0))
  change Swan.adicAdd (PInf k) (gInf k f * _) = _ at h
  rw [AddValuation.map_mul, AddValuation.map_pow, adicAdd_X, adicAdd_reverse k f hf] at h
  have hne : Swan.adicAdd (PInf k) (gInf k f) ≠ ⊤ := by
    intro h'
    rw [h', top_add] at h
    exact WithTop.top_ne_zero h
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hn, ← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe,
    nsmul_eq_mul, mul_one] at h
  rw [← hn, WithTop.coe_eq_coe]
  omega

end Chart

section AS

end AS

end RamanujanPetersson.EtH2W

end

end


