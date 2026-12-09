-- Prove2me | Definitions.hex_a7.hex_a5.Def_RPLib_FX_Lisse2D_063
-- name    : RPLib_FX_Lisse2D_063
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:23:25.419661+00:00
-- url     : https://prove2.me/theorems/a7a57354-7f36-5f64-80b4-4105eda8b7dd
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 063
-- statement:
--   File 063 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
--   * `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--   * `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
--   * `S4.Def_RP_Swan_GlobASF1`: S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtOrth_AsGeoT`: S4-EtOrth, part 14 (COUNT, C5): `π₁^geo` surjects onto `Gal(M_f/K)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_3b.hex_1e.Def_RPLib_FX_Lisse2D_046
import Definitions.hex_8d.hex_c4.Def_RPLib_FX_Lisse2D_048
import Definitions.hex_6f.hex_4f.Def_RPLib_FX_Lisse2D_049
import Definitions.hex_a1.hex_72.Def_RPLib_FX_Lisse2D_050
import Definitions.hex_6a.hex_6a.Def_RPLib_FX_Lisse2D_051
import Definitions.hex_98.hex_5c.Def_RPLib_FX_Lisse2D_052
import Definitions.hex_95.hex_39.Def_RPLib_FX_Lisse2D_055
import Definitions.hex_a2.hex_42.Def_RPLib_FX_Lisse2D_056

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 063

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_Swan_GlobC`: S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`
* `S4.Def_RP_Swan_GlobAS2`: S4-Swan (K2), part 23: Artin-Schreier covers at `∞`
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
* `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
* `S4.Def_RP_Swan_GlobASF1`: S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
* `S4.Def_RP_EtOrth_AsGeoT`: S4-EtOrth, part 14 (COUNT, C5): `π₁^geo` surjects onto `Gal(M_f/K)`
-/

set_option autoImplicit false

-- ===== S3.Places_A =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs -/

section CardQuot

end CardQuot

section NormCard

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

variable (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]

variable [Fintype Fq]

/-- `#(Oinf ⧸ y) = q ^ (-intDegree y)`. -/
theorem card_quot_Oinf {y : Oinf Fq} (hy : y ≠ 0) :
    Nat.card (Oinf Fq ⧸ Ideal.span {y}) = Fintype.card Fq ^ (-(y : RatFunc Fq).intDegree).toNat := by
  have : (Ideal.span {piInf Fq}).IsPrime := (span_piInf_isMaximal Fq).isPrime
  rw [span_eq_pow Fq hy, ← Submodule.cardQuot_apply, cardQuot_pow_of_prime (span_piInf_ne_bot Fq),
    Submodule.cardQuot_apply, card_residue]

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S4.Def_RP_Lefschetz_UnrIn =====
section

/-!
# S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field

`UnrIn A K Ω L`: `L` is a finite Galois subextension of `Ω/K` whose inertia groups on the integral closure of `A`
vanish. For `Ω = K̄` (`AlgebraicClosure K`) this is `unramSet A K` (`unramSet_eq_unrIn`, by `rfl`). The predicate is
transported along any `K`-isomorphism `ι : Ω₁ ≃ₐ[K] Ω₂` (`unrIn_map_iff`), and membership in `K_U` is membership
in one unramified `L` (`mem_maxUnram_iff`), so `y ∈ K_U ↔ ∃ L, UnrIn A K Ω₂ L ∧ ι y ∈ L` (`mem_maxUnram_iff_of_equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism and a group isomorphism -/

section InertiaTransport2

end InertiaTransport2

/-! ### `UnrIn` and its transport -/

section UnrIn

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- `y ∈ K_U` iff `ι y` lies in some `A`-unramified finite Galois subextension of `Ω/K`. -/
theorem mem_maxUnram_iff_of_equiv {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
    (ι : AlgebraicClosure K ≃ₐ[K] Ω) (y : AlgebraicClosure K) :
    y ∈ maxUnram A K ↔ ∃ L : IntermediateField K Ω, UnrIn A K Ω L ∧ ι y ∈ L := by
  rw [mem_maxUnram_iff, ← exists_unrIn_iff ι y]
  rfl

end MemMax

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobC =====
section

/-!
# S4-Swan (K2), part 17: local data of a Galois cover at a place over `∞`

For a finite separable `L / Fq(X)` the chart at infinity `infChart Fq L = integralClosure O_∞ L` is a Dedekind
domain, finite and free over `O_∞`, with finite residue rings (instances below, as in `S3-Places_B` for `Rinf`).
For a Galois cover `C : GalCover A` with function field `L`, a nonzero prime `P` of the chart gives local data
`C.infLocData Fq L P : LocData (infInertia P) L` (the `P`-adic valuation on `L` with the inertia group at `P`),
hence a ramification function `C.infRamFn` on the inertia group and the Swan conductor `C.swanInf ρ P` of a
representation `ρ` of the cover group at `P`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain Polynomial

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section InfChart

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] (L : Type) [Field L] [Algebra (RatFunc Fq) L]
  [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L]

theorem finite_quot_span [Fintype Fq] (a : infChart Fq L) (ha : a ≠ 0) :
    Finite (infChart Fq L ⧸ Ideal.span {a}) := by
  have hN : Algebra.norm (Places.Oinf Fq) a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  apply Nat.finite_of_card_ne_zero
  rw [Places.card_quot_eq_card_quot_norm (A := Places.Oinf Fq) a ha, Places.card_quot_Oinf Fq hN]
  exact pow_ne_zero _ Fintype.card_ne_zero

instance infChart_finite_residue [Fintype Fq] (P : HeightOneSpectrum (infChart Fq L)) :
    Finite (infChart Fq L ⧸ P.asIdeal) := by
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  have := finite_quot_span Fq L a ha0
  exact Finite.of_surjective _
    (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).mpr haP))

/-- A boundary place at infinity as a height-one prime of the chart. -/
def IsInfBoundary.toHOS {P : Ideal (infChart Fq L)} (hP : IsInfBoundary Fq L P) :
    HeightOneSpectrum (infChart Fq L) :=
  ⟨P, hP.1, hP.2⟩

end InfChart

section SwanInf

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable (L : Type) [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]

variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]

/-- The local data of the cover at a place `P` over `∞`: the `P`-adic valuation with the inertia group. -/
def infLocData (P : HeightOneSpectrum (infChart Fq L)) :
    Swan.LocData (C.infInertia Fq L P.asIdeal) L :=
  letI := C.chartAction (RatFunc Fq) L (Places.Oinf Fq)
  haveI := C.isGaloisGroup_chart (RatFunc Fq) L (Places.Oinf Fq)
  Swan.inertiaLocData (R := Places.Oinf Fq) (fun _ _ => rfl) P

theorem infLocData_v (P : HeightOneSpectrum (infChart Fq L)) :
    (C.infLocData Fq L P).v = Swan.adicAdd P := rfl

/-- The ramification function of the inertia group at a place over `∞`. -/
def infRamFn (P : HeightOneSpectrum (infChart Fq L)) : Swan.RamFn (C.infInertia Fq L P.asIdeal) :=
  (C.infLocData Fq L P).ramFn

instance infInertia_fintype (P : HeightOneSpectrum (infChart Fq L)) :
    Fintype (C.infInertia Fq L P.asIdeal) :=
  Fintype.ofFinite _

/-- The Swan conductor at a place `P` over `∞` of a representation of the cover group. -/
def swanInf {k V : Type} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k C.G V)
    (P : HeightOneSpectrum (infChart Fq L)) : ℚ :=
  (C.infRamFn Fq L P).swan (ρ.comp (C.infInertia Fq L P.asIdeal).subtype)

end SwanInf

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Swan_GlobAS2 =====
section

/-!
# S4-Swan (K2), part 23: Artin-Schreier covers at `∞`

For a Galois cover `C` whose function field `L` is generated over `Fq(X)` by `y` with `y^q = y - f`,
`deg f = N ≥ 1`, `p ∤ N`, and a place `P` of `L` over `∞`: every `σ` moves `y` by a constant of `Fq`, so
`|G| ≤ q`; the valuation `v_P(y^q) = v_P(f) = -e N` forces `q ∣ e`, hence the inertia group at `P` is all of
`G` (`e = |G| = q`) and `v_P(y) = -N`; with `q m = 1 + N b` the element `π^m y^b` is a uniformizer and
`LocData.ramFn_i_of_as` gives one ramification jump at `N` (`infRamFn_constI_as`). Headlines:
`swanInf_as` (`Sw_∞(ρ) = N · codim V^G`) and `chiAllBrk_as` (a nontrivial character has all breaks `N`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ASVal

variable {A : Type} [CommRing A] [IsDomain A] (C : GalCover A)
variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable (L : Type) [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]

attribute [local instance] infChartAction infChart_isGaloisGroup

/-- `v_P(x) = e_P · v_∞(x) = -e_P deg x` for `x ∈ Fq(X)` and a place `P` over `∞`. -/
theorem infVal_eq (P : HeightOneSpectrum (infChart Fq L)) {x : RatFunc Fq} (hx : x ≠ 0) :
    Swan.adicAdd P (algebraMap (RatFunc Fq) L x) =
      (((Nat.card (P.asIdeal.inertia C.G) : ℤ) * -x.intDegree : ℤ) : WithTop ℤ) :=
  Swan.adicAdd_algebraMap_eq (A := Places.Oinf Fq) C.G P x (-x.intDegree)
    (Swan.adicAdd_inf_eq (P.under (Places.Oinf Fq)) hx)

variable {C Fq L}

variable (C Fq L)

/-- **Total ramification at `∞`**: `e_P = |G| = q` and `v_P(y) = -N`. -/
theorem as_inertia_val (P : HeightOneSpectrum (infChart Fq L)) {y : L} {f : RatFunc Fq} {N : ℕ}
    (hy : y ^ Fintype.card Fq = y - algebraMap (RatFunc Fq) L f) (hf0 : f ≠ 0)
    (hfN : f.intDegree = N) (hN : 1 ≤ N) (hcop : Nat.Coprime N (Fintype.card Fq))
    (hgen : ∀ σ : C.G, σ • y = y → σ = 1) :
    Nat.card (P.asIdeal.inertia C.G) = Fintype.card Fq ∧ Nat.card C.G = Fintype.card Fq ∧
      Swan.adicAdd P y = ((-(N : ℤ) : ℤ) : WithTop ℤ) := by
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have he1 : 1 ≤ Nat.card (P.asIdeal.inertia C.G) := Nat.card_pos
  have heG : Nat.card (P.asIdeal.inertia C.G) ≤ Nat.card C.G := Subgroup.card_le_card_group _
  have hGq := card_le_of_as (C := C) hy hgen
  have hF := infVal_eq C Fq L P hf0
  rw [hfN] at hF
  have hyF : algebraMap (RatFunc Fq) L f = y - y ^ Fintype.card Fq := by rw [hy]; ring
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), sub_zero, map_eq_zero_iff _ (algebraMap (RatFunc Fq) L).injective] at hyF
    exact hf0 hyF
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff (Swan.adicAdd P)).2 hy0)
  have hpow : Swan.adicAdd P (y ^ Fintype.card Fq) = ((Fintype.card Fq * m : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ← hm, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have heN : (1 : ℤ) ≤ (Nat.card (P.asIdeal.inertia C.G) : ℤ) * N := by
    have h1 : (1 : ℤ) ≤ Nat.card (P.asIdeal.inertia C.G) := by exact_mod_cast he1
    have h2 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hq' : (2 : ℤ) ≤ Fintype.card Fq := by exact_mod_cast hq
  have hm0 : m < 0 := by
    have hmin := AddValuation.map_sub (Swan.adicAdd P) y (y ^ Fintype.card Fq)
    rw [← hyF, hF, ← hm, hpow, ← WithTop.coe_min, WithTop.coe_le_coe] at hmin
    by_contra h
    have h := not_lt.1 h
    rcases min_le_iff.1 hmin with h' | h' <;> nlinarith
  have hlt : Swan.adicAdd P (-(y ^ Fintype.card Fq)) < Swan.adicAdd P y := by
    rw [AddValuation.map_neg, hpow, ← hm, WithTop.coe_lt_coe]; nlinarith
  have heq := hF
  rw [hyF, sub_eq_neg_add, AddValuation.map_add_eq_of_lt_left _ hlt, AddValuation.map_neg, hpow,
    WithTop.coe_eq_coe] at heq
  have hdvd : Fintype.card Fq ∣ Nat.card (P.asIdeal.inertia C.G) * N := by
    have : ((Fintype.card Fq : ℕ) : ℤ) ∣ ((Nat.card (P.asIdeal.inertia C.G) * N : ℕ) : ℤ) :=
      ⟨-m, by push_cast; linear_combination heq⟩
    exact Int.natCast_dvd_natCast.1 this
  have hqe : Fintype.card Fq ∣ Nat.card (P.asIdeal.inertia C.G) :=
    (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hdvd
  have he : Nat.card (P.asIdeal.inertia C.G) = Fintype.card Fq :=
    le_antisymm (heG.trans hGq) (Nat.le_of_dvd (by omega) hqe)
  refine ⟨he, le_antisymm hGq (he ▸ heG), ?_⟩
  rw [he] at heq
  have hq0 : ((Fintype.card Fq : ℕ) : ℤ) ≠ 0 := by omega
  rw [← hm, mul_left_cancel₀ hq0 heq]

include C in
/-- Nonzero constants have valuation `0` at `P`. -/
theorem infVal_const (P : HeightOneSpectrum (infChart Fq L)) {c : Fq} (hc : c ≠ 0) :
    Swan.adicAdd P (algebraMap (RatFunc Fq) L (algebraMap Fq (RatFunc Fq) c)) = 0 := by
  have h0 : algebraMap Fq (RatFunc Fq) c ≠ 0 := (map_ne_zero _).2 hc
  rw [infVal_eq C Fq L P h0,
    show (algebraMap Fq (RatFunc Fq) c).intDegree = 0 from RatFunc.intDegree_C c]
  simp

/-- **One ramification jump at `N`** for an Artin-Schreier cover at `∞`. -/
theorem infRamFn_constI_as (P : HeightOneSpectrum (infChart Fq L)) {y : L} {f : RatFunc Fq} {N : ℕ}
    (hy : y ^ Fintype.card Fq = y - algebraMap (RatFunc Fq) L f) (hf0 : f ≠ 0)
    (hfN : f.intDegree = N) (hN : 1 ≤ N) (hcop : Nat.Coprime N (Fintype.card Fq))
    (hgen : ∀ σ : C.G, σ • y = y → σ = 1) : (C.infRamFn Fq L P).ConstI N := by
  obtain ⟨he, -, hyv⟩ := as_inertia_val C Fq L P hy hf0 hfN hN hcop hgen
  obtain ⟨b, m, hbm⟩ := exists_bezout hcop Fintype.one_lt_card
  have hbF : (b : Fq) ≠ 0 := by
    intro h0
    have h1 := congrArg (Nat.cast : ℕ → Fq) hbm
    push_cast at h1
    rw [FiniteField.cast_card_eq_zero, h0] at h1
    simp at h1
  have hb : Swan.adicAdd P (b : L) = 0 := by
    have : (b : L) = algebraMap (RatFunc Fq) L (algebraMap Fq (RatFunc Fq) (b : Fq)) := by simp
    rw [this]; exact infVal_const C Fq L P hbF
  have hxv : Swan.adicAdd P (algebraMap (RatFunc Fq) L
      (algebraMap (Places.Oinf Fq) (RatFunc Fq) (Places.piInf Fq) ^ m)) =
      ((Nat.card (P.asIdeal.inertia C.G) * m : ℤ) : WithTop ℤ) :=
    Swan.adicAdd_algebraMap_eq (A := Places.Oinf Fq) C.G P _ (m : ℤ)
      (by rw [AddValuation.map_pow, Swan.adicAdd_piInf]; simp)
  have hϖ : Swan.adicAdd P (algebraMap (RatFunc Fq) L
      (algebraMap (Places.Oinf Fq) (RatFunc Fq) (Places.piInf Fq) ^ m) * y ^ b) = 1 := by
    rw [AddValuation.map_mul, hxv, AddValuation.map_pow, hyv, he, ← WithTop.coe_nsmul,
      ← WithTop.coe_add, ← WithTop.coe_one, WithTop.coe_eq_coe, nsmul_eq_mul]
    have h1 : ((Fintype.card Fq * m : ℕ) : ℤ) = ((1 + N * b : ℕ) : ℤ) := by rw [hbm]
    push_cast at h1
    linear_combination h1
  have hD : (C.infLocData Fq L P).v = Swan.adicAdd P := rfl
  intro σ hσ
  obtain ⟨c, hc⟩ := exists_smul_sub (C := C) hy (σ : C.G)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, add_zero] at hc
    exact hσ (Subtype.ext (hgen _ hc))
  exact (C.infLocData Fq L P).ramFn_i_of_as hN (smul_algebraMap_K C Fq L (σ : C.G) _) hc
    (by rw [hD]; exact infVal_const C Fq L P hc0) (by rw [hD]; exact hyv) (by rw [hD]; exact hb)
    (by rw [hD]; exact hϖ)

/-- The inertia group at `∞` of an Artin-Schreier cover is the whole cover group. -/
theorem infInertia_eq_top_as (P : HeightOneSpectrum (infChart Fq L)) {y : L} {f : RatFunc Fq} {N : ℕ}
    (hy : y ^ Fintype.card Fq = y - algebraMap (RatFunc Fq) L f) (hf0 : f ≠ 0)
    (hfN : f.intDegree = N) (hN : 1 ≤ N) (hcop : Nat.Coprime N (Fintype.card Fq))
    (hgen : ∀ σ : C.G, σ • y = y → σ = 1) : C.infInertia Fq L P.asIdeal = ⊤ := by
  obtain ⟨he, hG, -⟩ := as_inertia_val C Fq L P hy hf0 hfN hN hcop hgen
  exact Subgroup.eq_top_of_card_eq _ (he.trans hG.symm)

/-- **Swan conductor of an Artin-Schreier cover at `∞`**: `Sw_P(ρ) = N · codim V^G`
(`= N` for a nontrivial character, e.g. `L_ψ(f)`). -/
theorem swanInf_as {k V : Type} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k C.G V)
    (P : HeightOneSpectrum (infChart Fq L)) {y : L} {f : RatFunc Fq} {N : ℕ}
    (hy : y ^ Fintype.card Fq = y - algebraMap (RatFunc Fq) L f) (hf0 : f ≠ 0)
    (hfN : f.intDegree = N) (hN : 1 ≤ N) (hcop : Nat.Coprime N (Fintype.card Fq))
    (hgen : ∀ σ : C.G, σ • y = y → σ = 1) : C.swanInf Fq L ρ P = N * Swan.cod ρ ⊤ := by
  rw [swanInf, (infRamFn_constI_as C Fq L P hy hf0 hfN hN hcop hgen).swan, Swan.cod_comp,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype, infInertia_eq_top_as C Fq L P hy hf0 hfN hN hcop hgen]

end ASVal

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Lefschetz_ShapData =====
section

/-!
# S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover

Generic part (`ShapGen`): two pro-charts with boundary data `D` (of `V`) and `D'` (of `U`), an isomorphism
`f : proChart(V) ≃+* proChart(U)` equivariant along an injective `r : π₁(U) →* π₁(V)` with `r⁻¹(Γ) = Γ_U`, and
"stabiliser in `Γ` ⇒ inertia" on `V`. Then `gπ`, `gxT` (from `D.cover`), `gJ` satisfy the three Shapiro
hypotheses `InertiaLift`, `DCover`, `DDisj` of `CurveCoh_ShapiroCone` for `H = range r`.

Concrete part (`ShapE`): `V = K`, `U = E ⊆ K_U` over `k' = Kc 𝔽_q E`, `f = chartE.symm`, `r = thetaE`:
`thetaE_mem_pi1geo_iff`, `thetaE_injective`, `stab_mem_inertia_K`, the objects `bdPiE`, `bdxE`, `bdJE` and
`shap_inertiaLift`, `shap_dCover`, `shap_dDisj`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section ShapGen

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
variable {A' K' R0' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [CommRing R0'] [Algebra R0' K']
  [Algebra R0' (maxUnram A' K')] [IsScalarTower R0' K' (maxUnram A' K')]

variable {q q' : ℕ} {S T : Type} (D : BdryData A K q R0 S) (D' : BdryData A' K' q' R0' T)
  (f : proChart A K R0 ≃+* proChart A' K' R0')
  (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q) (hD'B : ∀ Q, D'.B Q ↔ IsBdryPrime A' K' R0' Q)

variable (r : Pi1 A' K' →* Pi1 A K) (hf : ∀ σ x, f (r σ • x) = σ • f x) (hgeo : ∀ σ, r σ ∈ pi1geo A K q ↔ σ ∈ pi1geo A' K' q') (hstab : ∀ Q, IsBdryPrime A K R0 Q → ∀ σ ∈ pi1geo A K q, σ • Q = Q → σ ∈ Q.inertia (Pi1 A K))

include hf hgeo hstab in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem gen_dCover :
    DCover (pi1geo A K q) r.range D.inertia (gπ D D' f hDB hD'B) (gxT D D' f hDB hD'B) := by
  intro s y
  have hQ : IsBdryPrime A K R0 ((y : Pi1 A K) • D.P s) :=
    isBdryPrime_smul A K R0 (y : Pi1 A K) ((hDB _).1 (D.mem s))
  obtain ⟨t, g', hg', hQ'⟩ := D'.cover _ ((hD'B _).2 (isBdryPrime_comap f.symm hQ))
  have hg'K : r g' ∈ pi1geo A K q := (hgeo g').2 hg'
  have h1 : (y : Pi1 A K) • D.P s =
      (r g' * (gxT D D' f hDB hD'B t : Pi1 A K)) • D.P (gπ D D' f hDB hD'B t) := by
    have h2 := congrArg (Ideal.comap f) hQ'
    rw [comap_comap_symm, comap_smul_equiv f r hf, gxT_spec D D' f hDB hD'B t,
      ← mul_smul (r g') (gxT D D' f hDB hD'B t : Pi1 A K) (D.P (gπ D D' f hDB hD'B t))] at h2
    exact h2
  have hπ : gπ D D' f hDB hD'B t = s := by
    refine D.disj _ _ ((y : Pi1 A K)⁻¹ * (r g' * (gxT D D' f hDB hD'B t : Pi1 A K))) ?_ ?_
    · exact (pi1geo A K q).mul_mem ((pi1geo A K q).inv_mem y.2)
        ((pi1geo A K q).mul_mem hg'K (gxT D D' f hDB hD'B t).2)
    · rw [mul_smul ((y : Pi1 A K)⁻¹) (r g' * (gxT D D' f hDB hD'B t : Pi1 A K)) (D.P (gπ D D' f hDB hD'B t)), ← h1, inv_smul_smul]
  have hg0 : (r g' * (gxT D D' f hDB hD'B t : Pi1 A K))⁻¹ * (y : Pi1 A K) ∈ pi1geo A K q :=
    (pi1geo A K q).mul_mem ((pi1geo A K q).inv_mem
      ((pi1geo A K q).mul_mem hg'K (gxT D D' f hDB hD'B t).2)) y.2
  have hfix : ((r g' * (gxT D D' f hDB hD'B t : Pi1 A K))⁻¹ * (y : Pi1 A K)) • D.P s = D.P s :=
    calc ((r g' * (gxT D D' f hDB hD'B t : Pi1 A K))⁻¹ * (y : Pi1 A K)) • D.P s = (r g' * (gxT D D' f hDB hD'B t : Pi1 A K))⁻¹ • ((y : Pi1 A K) • D.P s) :=
          mul_smul _ _ _
      _ = (r g' * (gxT D D' f hDB hD'B t : Pi1 A K))⁻¹ • ((r g' * (gxT D D' f hDB hD'B t : Pi1 A K)) • D.P (gπ D D' f hDB hD'B t)) :=
          congrArg (fun Q : Ideal (proChart A K R0) => (r g' * (gxT D D' f hDB hD'B t : Pi1 A K))⁻¹ • Q) h1
      _ = D.P (gπ D D' f hDB hD'B t) := inv_smul_smul _ _
      _ = D.P s := congrArg D.P hπ
  have hI : (r g' * (gxT D D' f hDB hD'B t : Pi1 A K))⁻¹ * (y : Pi1 A K) ∈ D.inertia s :=
    hstab (D.P s) ((hDB _).1 (D.mem s)) ((r g' * (gxT D D' f hDB hD'B t : Pi1 A K))⁻¹ * (y : Pi1 A K)) hg0 hfix
  refine ⟨t, hπ, ⟨⟨r g', MonoidHom.mem_range.2 ⟨g', rfl⟩⟩, Subgroup.mem_subgroupOf.2 hg'K⟩,
    ⟨_, hg0⟩, hI, ?_⟩
  exact (mul_inv_cancel_left (r g' * (gxT D D' f hDB hD'B t : Pi1 A K)) (y : Pi1 A K)).symm

end ShapGen

section ShapE

end ShapE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_FrobSpec =====
section

/-!
# S4-Lefschetz, L4h part 3: Frobenius data at the boundary

For boundary data `D` (points `P s` of the pro-chart, inertia `D.inertia s`):
* `FrobSpec D ψ τ h`: `ψ⁻¹ • P s = h_s • P (τ s)` (the defining property of `trueTau`/`trueH`);
  `frobSpec_true`, `frobSpec_compat` (gives `BdryCompat`), `frobSpec_mul_geo`, `frobSpec_pow` (with `hpow`);
* `frobSpec_disj`, `frobSpec_unique` (geometric stabilisers of boundary points lie in inertia);
  `frobH1c_eq_true`: the Frobenius on `H¹_c` of any `FrobSpec` datum is the one of `trueTau`/`trueH`;
* `geoLift`, `gen_frobMatch`, `gen_bdryCompat`: for a cover (ShapGen setting of `Def_RP_Lefschetz_ShapData`), Frobenius
  data on the cover and on the base satisfy `FrobMatch` (the hypothesis of `shapiroH1c_frob`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section Spec

end Spec

section Match

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
variable {A' K' R0' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [CommRing R0'] [Algebra R0' K']
  [Algebra R0' (maxUnram A' K')] [IsScalarTower R0' K' (maxUnram A' K')]
variable {q q' : ℕ} {S T : Type} (D : BdryData A K q R0 S) (D' : BdryData A' K' q' R0' T)
  (f : proChart A K R0 ≃+* proChart A' K' R0')
  (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q) (hD'B : ∀ Q, D'.B Q ↔ IsBdryPrime A' K' R0' Q)
  (r : Pi1 A' K' →* Pi1 A K) (hf : ∀ σ x, f (r σ • x) = σ • f x)
  (hgeo : ∀ σ, r σ ∈ pi1geo A K q ↔ σ ∈ pi1geo A' K' q')

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
include hf in
/-- Frobenius data on the base (`r ψ'`) and on the cover (`ψ'`) match. -/
theorem gen_frobMatch (hstabD : ∀ s, ∀ σ ∈ pi1geo A K q, σ • D.P s = D.P s → σ ∈ D.inertia s)
    (ψ' : Pi1 A' K') {τ : S → S} {h : S → pi1geo A K q} {τ' : T → T} {h'' : T → pi1geo A' K' q'}
    (hS : FrobSpec D (r ψ') τ h) (hS' : FrobSpec D' ψ' τ' h'') :
    FrobMatch (pi1geo A K q) r.range D.inertia (gπ D D' f hDB hD'B) (gxT D D' f hDB hD'B)
      (rangeElt r ψ') τ h τ' (geoLift r hgeo h'') := by
  intro t
  have e3 : (ψ'⁻¹ • D'.P t).comap f =
      (r ψ')⁻¹ • ((gxT D D' f hDB hD'B t : Pi1 A K) • D.P (gπ D D' f hDB hD'B t)) := by
    rw [comap_smul_equiv f r hf, gxT_spec D D' f hDB hD'B t, map_inv]
  have e4 : (ψ'⁻¹ • D'.P t).comap f =
      r (h'' t) • ((gxT D D' f hDB hD'B (τ' t) : Pi1 A K) • D.P (gπ D D' f hDB hD'B (τ' t))) := by
    rw [hS' t, comap_smul_equiv f r hf, gxT_spec D D' f hDB hD'B (τ' t)]
  have e5 : ((r ψ')⁻¹ * (gxT D D' f hDB hD'B t : Pi1 A K) * r ψ' *
      (h (gπ D D' f hDB hD'B t) : Pi1 A K)) • D.P (τ (gπ D D' f hDB hD'B t)) =
      (r (h'' t) * (gxT D D' f hDB hD'B (τ' t) : Pi1 A K)) • D.P (gπ D D' f hDB hD'B (τ' t)) := by
    calc _ = ((r ψ')⁻¹ * (gxT D D' f hDB hD'B t : Pi1 A K) * r ψ') •
          ((h (gπ D D' f hDB hD'B t) : Pi1 A K) • D.P (τ (gπ D D' f hDB hD'B t))) :=
          mul_smul ((r ψ')⁻¹ * (gxT D D' f hDB hD'B t : Pi1 A K) * r ψ')
            (h (gπ D D' f hDB hD'B t) : Pi1 A K) (D.P (τ (gπ D D' f hDB hD'B t)))
      _ = ((r ψ')⁻¹ * (gxT D D' f hDB hD'B t : Pi1 A K) * r ψ') •
          ((r ψ')⁻¹ • D.P (gπ D D' f hDB hD'B t)) := by rw [← hS (gπ D D' f hDB hD'B t)]
      _ = (r ψ')⁻¹ • ((gxT D D' f hDB hD'B t : Pi1 A K) • D.P (gπ D D' f hDB hD'B t)) := by
          rw [smul_smul ((r ψ')⁻¹ * (gxT D D' f hDB hD'B t : Pi1 A K) * r ψ') (r ψ')⁻¹, mul_inv_cancel_right]
          exact mul_smul (r ψ')⁻¹ (gxT D D' f hDB hD'B t : Pi1 A K) (D.P (gπ D D' f hDB hD'B t))
      _ = r (h'' t) • ((gxT D D' f hDB hD'B (τ' t) : Pi1 A K) • D.P (gπ D D' f hDB hD'B (τ' t))) :=
          e3.symm.trans e4
      _ = _ := (mul_smul (r (h'' t)) (gxT D D' f hDB hD'B (τ' t) : Pi1 A K)
          (D.P (gπ D D' f hDB hD'B (τ' t)))).symm
  have ha : (r ψ')⁻¹ * (gxT D D' f hDB hD'B t : Pi1 A K) * r ψ' * (h (gπ D D' f hDB hD'B t) : Pi1 A K) ∈
      pi1geo A K q :=
    (pi1geo A K q).mul_mem (conjΓ (pi1geo A K q) (r ψ') (gxT D D' f hDB hD'B t)).2 (h _).2
  have hb : r (h'' t) * (gxT D D' f hDB hD'B (τ' t) : Pi1 A K) ∈ pi1geo A K q :=
    (pi1geo A K q).mul_mem ((hgeo _).2 (h'' t).2) (gxT D D' f hDB hD'B (τ' t)).2
  exact frobSpec_disj D hstabD ha hb e5

end Match

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Swan_GlobASF1 =====
section

/-!
# S4-Swan (K2), part 25: the Artin-Schreier character of a cover and `Sw_∞(L_ψ(f)) = N` (cover level)

For Artin-Schreier generator data `h : C.IsASGen Fq L y f N` every `σ` of the cover group moves `y` by a
constant: `σ y = y + h.val σ` with `h.val σ ∈ Fq`. The map `h.val` is an injective additive character
(`h.char : C.G →* Multiplicative Fq`), bijective because `|G| = q`. For an additive character `ψ : Fq → k`
the rank-one character `h.lpsi ψ : σ ↦ ψ(σ y - y)` is the cover-level `L_ψ(f)`; for `ψ` nontrivial it has
`Sw_∞ = N` (`swanInf_lpsi`), and Katz's K4 holds for `ρ ⊗ L_ψ(f)` when `Sw_∞(ρ) < N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section ASChar

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}
variable {Fq : Type} [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra A (RatFunc Fq)]
  [IsFractionRing A (RatFunc Fq)]
variable {L : Type} [Field L] [Algebra C.B L] [IsFractionRing C.B L] [Algebra (RatFunc Fq) L]
  [Algebra A L] [IsScalarTower A (RatFunc Fq) L] [IsScalarTower A C.B L] [MulSemiringAction C.G L]
  [SMulDistribClass C.G C.B L]
variable [FiniteDimensional (RatFunc Fq) L] [Algebra.IsSeparable (RatFunc Fq) L] [Fintype Fq]
variable {y : L} {f : RatFunc Fq} {N : ℕ}

attribute [local instance] infChartAction infChart_isGaloisGroup

/-- `σ ↦ σ y - y` is a bijection `G ≃ Fq` (the cover has degree `q`). -/
theorem IsASGen.val_bijective (h : C.IsASGen Fq L y f N) (P : HeightOneSpectrum (infChart Fq L)) :
    Function.Bijective h.val := by
  have hc := (as_inertia_val C Fq L P h.eq h.ne_zero h.deg h.one_le h.coprime h.gen).2.1
  have := Fintype.ofFinite C.G
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨h.val_injective, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact hc

end ASChar

end GalCover

end RamanujanPetersson

end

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

/-- **Descent**: `ι⁻¹` maps `maxUnram AK FK` into `maxUnram A' F`. -/
theorem iotaK_symm_mem (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) {y : AlgebraicClosure FK}
    (hy : y ∈ maxUnram AK FK) : (iotaK F FK).symm y ∈ maxUnram A' F := by
  letI := algFK F FK
  haveI := towerFK F FK
  haveI : IsAlgClosure FK (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) FK⟩
  rw [maxUnram_eq_tower A' AK FK] at hy
  obtain ⟨L, hL, hyL⟩ := (mem_maxUnram_iff_of_equiv A' FK
    (IsAlgClosure.equiv FK (AlgebraicClosure F) (AlgebraicClosure FK)).symm y).1 hy
  exact mem_maxUnram_of_unrIn_const p A' F FK hgen L hL hyL

/-- `ι = iotaK` restricted: `maxUnram A' F → maxUnram AK FK` is bijective. -/
theorem jK_surjective (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) :
    Function.Surjective (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom) := fun y =>
  ⟨⟨(iotaK F FK).symm y, iotaK_symm_mem p A' F FK AK hgen y.2⟩, Subtype.ext ((iotaK F FK).apply_symm_apply _)⟩

/-- `jι` as an isomorphism `maxUnram A' F ≃ₐ[F] maxUnram AK FK`. -/
def jEquiv (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) : maxUnram A' F ≃ₐ[F] maxUnram AK FK :=
  AlgEquiv.ofBijective (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom)
    ⟨EtPi1.jι_injective _, jK_surjective p A' F FK AK hgen⟩

/-- **The field identification** `ι : maxUnram AK FK ≃ₐ[F] maxUnram A' F`. -/
def iota (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) : maxUnram AK FK ≃ₐ[F] maxUnram A' F :=
  (jEquiv p A' F FK AK hgen).symm

theorem jEquiv_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (x : maxUnram A' F) :
    jEquiv p A' F FK AK hgen x = EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom x := rfl

theorem coe_iota_symm (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (x : maxUnram A' F) :
    (((iota p A' F FK AK hgen).symm x : maxUnram AK FK) : AlgebraicClosure FK) = iotaK F FK x := rfl

theorem coe_iota (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (y : maxUnram AK FK) :
    ((iota p A' F FK AK hgen y : maxUnram A' F) : AlgebraicClosure F) = (iotaK F FK).symm y := by
  rw [AlgEquiv.eq_symm_apply, ← coe_iota_symm p A' F FK AK hgen, AlgEquiv.symm_apply_apply]

/-- `ι` is `phiFK` on `FK` (it fixes `F`, sends the constants of `FK` to constants of `F̄`). -/
theorem iota_algebraMap (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (c : FK) :
    ((iota p A' F FK AK hgen (algebraMap FK (maxUnram AK FK) c) : maxUnram A' F) : AlgebraicClosure F) =
      phiFK F FK c := by
  rw [coe_iota p A' F FK AK hgen, AlgEquiv.symm_apply_eq]
  exact (iotaK_phiFK F FK c).symm

variable (q : ℕ)

theorem cmpHom_injective (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Function.Injective (cmpHom p A' F FK AK q hq hcl) := fun σ τ h => by
  have h' := congrArg Subtype.val h
  refine AlgEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := jK_surjective p A' F FK AK hgen y
  rw [← EtPi1.pi1Fun_apply, ← EtPi1.pi1Fun_apply]
  exact congrArg _ (DFunLike.congr_fun h' x)

/-- Conjugation `jι ∘ τ ∘ jι⁻¹` of `τ ∈ π₁(A')`. -/
def conjAlg (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (τ : Pi1 A' F) :
    maxUnram AK FK ≃ₐ[F] maxUnram AK FK :=
  ((jEquiv p A' F FK AK hgen).symm.trans τ).trans (jEquiv p A' F FK AK hgen)

theorem conjAlg_fix (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (τ : pi1geo A' F q)
    (hq : ∃ e, 0 < e ∧ q = p ^ e) (c : FK) :
    conjAlg p A' F FK AK hgen τ (algebraMap FK (maxUnram AK FK) c) = algebraMap FK (maxUnram AK FK) c := by
  obtain ⟨e, he, hqe⟩ := hq
  have key : (conjAlg p A' F FK AK hgen τ).toAlgHom.comp (IsScalarTower.toAlgHom F FK (maxUnram AK FK)) =
      IsScalarTower.toAlgHom F FK (maxUnram AK FK) := by
    refine algHom_ext_const p F FK hgen fun x hx => ?_
    have hc : IsConst p ((jEquiv p A' F FK AK hgen).symm (algebraMap FK (maxUnram AK FK) x)) :=
      ((show IsConst p x from hx).map (algebraMap FK (maxUnram AK FK))).map (jEquiv p A' F FK AK hgen).symm
    have hc' : IsConst q ((jEquiv p A' F FK AK hgen).symm (algebraMap FK (maxUnram AK FK) x)) := by
      rw [hqe]; exact isConst_pow_of e hc
    have hτ := (mem_pi1geo A' F q τ).1 τ.2 _ hc'
    show (jEquiv p A' F FK AK hgen) ((τ : Pi1 A' F) ((jEquiv p A' F FK AK hgen).symm
      (algebraMap FK (maxUnram AK FK) x))) = algebraMap FK (maxUnram AK FK) x
    rw [hτ, AlgEquiv.apply_symm_apply]
  exact DFunLike.congr_fun key c

/-- The preimage of `τ ∈ π₁^geo(A')`: `jι τ jι⁻¹`, `FK`-linear. -/
def conjPi1 (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (τ : pi1geo A' F q) : Pi1 AK FK :=
  AlgEquiv.ofRingEquiv (f := (conjAlg p A' F FK AK hgen τ).toRingEquiv) (conjAlg_fix p A' F FK AK q hgen τ hq)

theorem cmpHom_surjective (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Function.Surjective (cmpHom p A' F FK AK q hq hcl) := fun τ => by
  refine ⟨conjPi1 p A' F FK AK q hgen hq τ, Subtype.ext ?_⟩
  rw [cmpHom_coe]
  refine (EtPi1.pi1Fun_eq_iff (A := A') (A' := AK) (iotaK F FK).toAlgHom _ _).2 fun y => ?_
  show _ = jEquiv p A' F FK AK hgen ((τ : Pi1 A' F) ((jEquiv p A' F FK AK hgen).symm
    (jEquiv p A' F FK AK hgen y)))
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- `cmp` as a group isomorphism. -/
def cmpEquiv (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Pi1 AK FK ≃* pi1geo A' F q :=
  MulEquiv.ofBijective (cmpHom p A' F FK AK q hq hcl)
    ⟨cmpHom_injective p A' F FK AK q hgen hq hcl, cmpHom_surjective p A' F FK AK q hgen hq hcl⟩

/-- **PI1-CMP**: `π₁(AK) ≃ₜ* π₁^geo(A')`, conjugation by `iota`. -/
def cmp (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Pi1 AK FK ≃ₜ* pi1geo A' F q :=
  have hc : Continuous (cmpEquiv p A' F FK AK q hgen hq hcl) :=
    (EtPi1.pi1Fun_continuous (A := A') (A' := AK) (iotaK F FK).toAlgHom).subtype_mk _
  have : T2Space (Pi1 A' F) := krullTopology_t2
  { cmpEquiv p A' F FK AK q hgen hq hcl with
    continuous_toFun := hc
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := (cmpEquiv p A' F FK AK q hgen hq hcl).toEquiv) hc).symm.continuous }

theorem cmp_coe (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK) :
    (cmp p A' F FK AK q hgen hq hcl σ : Pi1 A' F) =
      EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom σ := rfl

/-- **`cmp_apply`**: `cmp g = ι ∘ g ∘ ι⁻¹`. -/
theorem cmp_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK)
    (x : maxUnram A' F) :
    (cmp p A' F FK AK q hgen hq hcl σ : Pi1 A' F) x =
      iota p A' F FK AK hgen (σ ((iota p A' F FK AK hgen).symm x)) := by
  rw [cmp_coe p A' F FK AK q hgen hq hcl]
  show _ = (jEquiv p A' F FK AK hgen).symm (σ (jEquiv p A' F FK AK hgen x))
  rw [AlgEquiv.eq_symm_apply]
  exact EtPi1.pi1Fun_apply _ σ x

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

section A1

end A1

section CmpA1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- **PI1-CMP for `A¹`**: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`, conjugation by `iotaA1`. -/
def cmpA1 : Pi1 k[X] FK ≃ₜ* pi1geo Fq[X] (RatFunc Fq) (Fintype.card Fq) :=
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  cmp p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p) (hcl_A1 k FK p)

/-- **The field identification for `A¹`**: `maxUnram k[X] FK ≃+* maxUnram 𝔽_q[X] 𝔽_q(X)`. -/
def iotaA1 : maxUnram k[X] FK ≃+* maxUnram Fq[X] (RatFunc Fq) :=
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  (iota p Fq[X] (RatFunc Fq) FK k[X] (hgen_A1 Fq k FK p)).toRingEquiv

/-- **`cmpA1_apply`**: `cmpA1 g = ι ∘ g ∘ ι⁻¹`. -/
theorem cmpA1_apply (σ : Pi1 k[X] FK) (x : maxUnram Fq[X] (RatFunc Fq)) :
    (cmpA1 p Fq k FK σ : Pi1 Fq[X] (RatFunc Fq)) x = iotaA1 p Fq k FK (σ ((iotaA1 p Fq k FK).symm x)) := by
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact cmp_apply p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p)
    (hcl_A1 k FK p) σ x

/-- The `𝔽_q(X)`-embedding `FK → 𝔽_q(X)‾` (`phiFK`). -/
def phiA1 : FK →+* AlgebraicClosure (RatFunc Fq) :=
  letI := algRF Fq k FK
  haveI := isAlgebraic_A1 Fq k FK p
  (phiFK (RatFunc Fq) FK).toRingHom

/-- `k → 𝔽_q(X)‾`: the constants of `FK`, embedded by `phiA1`. -/
def kA1 : k →+* AlgebraicClosure (RatFunc Fq) := (phiA1 p Fq k FK).comp ((algebraMap k[X] FK).comp C)

omit [IsAlgClosed k] in
/-- **Restriction lemma**: `ι` is `phiA1` on `FK`. -/
theorem iotaA1_algebraMap (c : FK) :
    (iotaA1 p Fq k FK (algebraMap FK (maxUnram k[X] FK) c) : AlgebraicClosure (RatFunc Fq)) = phiA1 p Fq k FK c := by
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact iota_algebraMap p Fq[X] (RatFunc Fq) FK k[X] (hgen_A1 Fq k FK p) c

omit [IsAlgClosed k] in
/-- `ι` sends the constant `c : k` to `kA1 c`. -/
theorem iotaA1_C (c : k) :
    (iotaA1 p Fq k FK (algebraMap FK (maxUnram k[X] FK) (algebraMap k[X] FK (C c))) :
      AlgebraicClosure (RatFunc Fq)) = kA1 p Fq k FK c :=
  iotaA1_algebraMap p Fq k FK _

omit [IsAlgClosed k] in
/-- `kA1` lands in the constants. -/
theorem kA1_isConst (c : k) : IsConst p (kA1 p Fq k FK c) :=
  (isConst_A1 Fq k p c).map (kA1 p Fq k FK)

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Asm1 =====
section

/-!
# S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`

The concrete field identification **`iotaR : maxUnram k[X] FK ≃+* maxUnram R_fin 𝔽_q(T)`** (`iotaA1`
followed by `maxUnram 𝔽_q[X] = maxUnram R_fin`), the matching **`rA1 σ = pi1Congr (cmpA1 σ)`** with
`hrA1 : iotaR (σ y) = rA1 σ (iotaR y)`, the chart hypotheses `hevA` (`s ↦ s(1/T)`) and `hgenA`, and the
resulting boundary prime **`primeA1`** of `𝔽_q(T)` with **`mem_inertP1_A1_iff`**:
`σ ∈ inertP1 FK (chartA1 k) ∞ ↔ rA1 σ ∈ I(primeA1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.Lefschetz Polynomial CurveCoh Places

section Asm1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- `iotaA1` into the algebraic closure (local use). -/
def iota0 : maxUnram k[X] FK →+* AlgebraicClosure (RatFunc Fq) :=
  (algebraMap (maxUnram Fq[X] (RatFunc Fq)) (AlgebraicClosure (RatFunc Fq))).comp (iotaA1 p Fq k FK).toRingHom

theorem iota0_apply (y : maxUnram k[X] FK) : iota0 p Fq k FK y = (iotaA1 p Fq k FK y : _) := by
  rw [iota0, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    IntermediateField.algebraMap_apply]

theorem mem_iotaR (y : maxUnram k[X] FK) :
    iota0 p Fq k FK y ∈ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq) := by
  rw [iota0_apply, ← hU Fq]; exact (iotaA1 p Fq k FK y).2

/-- **The field identification at the `R_fin` level**: `y ↦ iotaA1 y` into `K_U(R_fin) = K_U(𝔽_q[X])` (built
from values: `equivOfEq` composites hit kernel deterministic timeouts). -/
def iotaR : maxUnram k[X] FK ≃+* MF Fq where
  toFun y := ⟨iota0 p Fq k FK y, mem_iotaR p Fq k FK y⟩
  invFun x := (iotaA1 p Fq k FK).symm ⟨x, mem_iotaR_symm Fq x⟩
  left_inv y := by
    simp only [iota0_apply, Subtype.coe_eta, RingEquiv.symm_apply_apply]
  right_inv x := Subtype.ext (by rw [Subtype.coe_mk, iota0_apply, RingEquiv.apply_symm_apply, Subtype.coe_mk])
  map_mul' a b := Subtype.ext (map_mul (iota0 p Fq k FK) a b)
  map_add' a b := Subtype.ext (map_add (iota0 p Fq k FK) a b)

theorem iotaR_apply (x : maxUnram k[X] FK) :
    iotaR p Fq k FK x = ⟨iota0 p Fq k FK x, mem_iotaR p Fq k FK x⟩ := rfl

theorem coe_iotaR (x : maxUnram k[X] FK) :
    ((iotaR p Fq k FK x : MF Fq) : AlgebraicClosure (RatFunc Fq)) = (iotaA1 p Fq k FK x : _) := by
  rw [iotaR_apply, Subtype.coe_mk, iota0_apply]

theorem iotaR_eq (x : maxUnram k[X] FK) :
    iotaR p Fq k FK x = IntermediateField.equivOfEq (hU Fq) (iotaA1 p Fq k FK x) := by
  apply Subtype.ext
  rw [coe_iotaR, IntermediateField.equivOfEq_apply, Subtype.coe_mk]

omit [IsAlgClosed k] [DecidableEq (RatFunc Fq)] in
theorem phiA1_map (P : Fq[X]) : phiA1 p Fq k FK (algebraMap k[X] FK (P.map (algebraMap Fq k))) =
    algebraMap (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) (algebraMap Fq[X] (RatFunc Fq) P) := by
  letI := algRF Fq k FK
  haveI := isAlgebraic_A1 Fq k FK p
  have h : algebraMap k[X] FK (P.map (algebraMap Fq k)) = algebraMap (RatFunc Fq) FK (algebraMap Fq[X] _ P) :=
    (IsFractionRing.lift_algebraMap (injective_PF Fq k FK) P).symm
  rw [h]
  exact (phiFK (RatFunc Fq) FK).commutes _

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtOrth_AsGeoT =====
section

/-!
# S4-EtOrth, part 14 (COUNT, C5): `π₁^geo` surjects onto `Gal(M_f/K)`

Along `rA1 = phiG : π₁(k[X]) → π₁^geo(R_fin)` (`k` algebraically closed, algebraic over `𝔽_q`) the Artin-Schreier
value is preserved: **`asVal_rA1`** `asVal_R(f)(rA1 σ) = asVal_{k[X]}(f)(σ)`. With part 12 (`asVal_surjective`) this
gives **`geo_top`**: `π₁^geo(R_fin).map (asPi f) = ⊤` for `deg f = N ≥ 1`, `(N, q) = 1`, and **`geo_top'`** (with
`k = 𝔽̄_q`, no `k` in the statement), the hypothesis `hgeo` of `finrank_h1c_as`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section T

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

theorem iotaR_cU (c : Fq) : ((iotaR p Fq k FK (cU Fq k[X] FK c) : MF Fq) : AlgebraicClosure (RatFunc Fq)) =
    algebraMap Fq (AlgebraicClosure (RatFunc Fq)) c := by
  rw [coe_iotaR, cU, iotaA1_algebraMap, IsScalarTower.algebraMap_apply Fq k[X] FK, Polynomial.algebraMap_apply]
  have h := phiA1_map p Fq k FK (C c)
  rw [Polynomial.map_C] at h
  rw [h, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

theorem iotaR_f (f0 : Fq[X]) :
    ((iotaR p Fq k FK (algebraMap k[X] (maxUnram k[X] FK) (f0.map (algebraMap Fq k))) : MF Fq) :
      AlgebraicClosure (RatFunc Fq)) =
      algebraMap (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) (algebraMap Fq[X] (RatFunc Fq) f0) := by
  rw [coe_iotaR, IsScalarTower.algebraMap_apply k[X] FK (maxUnram k[X] FK), iotaA1_algebraMap, phiA1_map]

end T

end RamanujanPetersson.EtOrth

end

end


