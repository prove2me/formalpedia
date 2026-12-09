-- Prove2me | Definitions.hex_95.hex_39.Def_RPLib_FX_Lisse2D_055
-- name    : RPLib_FX_Lisse2D_055
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:18:20.191426+00:00
-- url     : https://prove2.me/theorems/95392e52-ce44-52d0-a44d-9cec4fbb82d1
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 055
-- statement:
--   File 055 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
--   * `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
--   * `S4.Def_RP_CupDuality_Cover`: Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places
--   * `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
--   * `S4.Def_RP_Swan_GlobAS1`: S4-Swan (K2), part 21: the valuation at `∞` of `Fq(X)` is minus the degree
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--   * `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
--   * `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
--   * `S4.Def_RP_GOS_C_SWS`: S4-GOS-C, part SWS: the Swan conductors at conjugate places agree
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_17.hex_73.Def_RPLib_FX_Lisse2D_041
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042
import Definitions.hex_1c.hex_89.Def_RPLib_FX_Lisse2D_043

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 055

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
* `S4.Def_RP_EtCompact_ParInj`: S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`
* `S4.Def_RP_CupDuality_Cover`: Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places
* `S4.Def_RP_GOS_B_Gal`: S4-GOS-B, part Gal: the charts of a Galois extension of function fields
* `S4.Def_RP_Swan_GlobAS1`: S4-Swan (K2), part 21: the valuation at `∞` of `Fq(X)` is minus the degree
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
* `S4.Def_RP_Lefschetz_FrobSpec`: S4-Lefschetz, L4h part 3: Frobenius data at the boundary
* `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
* `S4.Def_RP_GOS_C_SWS`: S4-GOS-C, part SWS: the Swan conductors at conjugate places agree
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

theorem span_piInf_isMaximal : (Ideal.span {piInf Fq}).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (RingEquiv.ofBijective _ (residue_bijective Fq)).symm.toMulEquiv.isField (Field.toIsField Fq)

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S4.Def_RP_CP4a_BdS =====
section

/-!
# S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty

* `bdrySetoid`, `BdryS`, `bdryData`: for any chart `R0`, the `π₁^geo`-orbits of nonzero primes of the pro-chart
  with chosen representatives form a `BdryData` whose `B` is exactly `IsBdryPrime` (`bdryData_B`).
* For `R0 = Rinf` of a function field `F/𝔽_q`: `piInf_mem` (`π_∞` lies under every boundary prime),
  `bres_pow_card` (all residues lie in `𝔽_{q^M}`, `M = (#Rinf/(π_∞))!`), `finite_bdry` (any boundary data over `∞`
  has finitely many points: `s ↦ sres s` factors through the finite ring `Rinf/(π_∞)` into `𝔽_{q^M}`) and
  `nonempty_bdry` (lying over a place at `∞`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section Orb

end Orb

section Setoid

end Setoid

section Fin

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

set_option synthInstance.maxHeartbeats 200000 in
/-- `π_∞` lies under every boundary prime over `∞`. -/
theorem piInf_mem (Q : Ideal (proChart (Rfin Fq F) F (Rinf Fq F)))
    (hQ : IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q) :
    algebraMap (Oinf Fq) (Rinf Fq F) (piInf Fq) ∈ Q.under (Rinf Fq F) := by
  have := hQ.1
  have hne' : (Q.under (Rinf Fq F)).under (Oinf Fq) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (under_ne_bot Q hQ)
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  have hmax : ((Q.under (Rinf Fq F)).under (Oinf Fq)).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hne'
  have hpi : piInf Fq ∈ IsLocalRing.maximalIdeal (Oinf Fq) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (span_piInf_isMaximal Fq).ne_top (Ideal.span_singleton_eq_top.2 hu)
  rw [← IsLocalRing.eq_maximalIdeal hmax] at hpi
  exact hpi

end Fin

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_EtCompact_ParInj =====
section

/-!
# S4-EtCompact, (c) T6: restriction on cohomology and `H¹(X, j_* G) ↪ H¹(U, G)`

For an open immersion `j : U ⟶ X`:
* `resH j F n : H^n(X, F) → H^n(U, F|_U)` (`e ↦ mk₀ (Λ_U ≅ j^* Λ_X) ∘ j^*(e)`), `resH_extClass`;
* **`resH_push_injective`**: for `F = j_* G` the map `H¹(X, j_* G) → H¹(U, j^* j_* G)` is injective
  (an extension of `Λ_X` by `j_* G` that splits on `U` splits: retraction `η ≫ j_* r ≫ j_* ε`);
* `resPush j G : H¹(X, j_* G) →+ H¹(U, G)` (composed with the counit iso) and `resPush_injective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParInj

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- **`H¹(X, j_* G) ↪ H¹(U, G)`.** -/
theorem resPush_injective (G : EtSh Λ U) : Function.Injective (resPush j (Λ := Λ) G) :=
  (Hiso Λ ((asIso (resAdj j Λ).counit).app G) 1).injective.comp (resH_push_injective j G)

end RamanujanPetersson.EtCompact.ParInj

end

end

-- ===== S4.Def_RP_CupDuality_Cover =====
section

/-!
# Curve duality (unit S4-CurveDuality), finite covers of function fields: contraction of places

For a finite extension `Y / F` of function fields over `K` (both carrying the `K[X] ⊆ RatFunc K` package, with
`F → Y` compatible):
* generic Dedekind pairs: `eUnder A w` (ramification index of `w` over `w.under A`), `valuation_under`, `ord_under`;
* the ring maps `Rfin K F → Rfin K Y`, `Rinf K F → Rinf K Y` (integral, torsion free);
* `contr : Place K Y → Place K F`, `eQ F Q`, **`placeVal_contr`** (`v_Q` on `F` is `v_(contr Q) ^ eQ`), `ord_contr`,
  `evU_contr`;
* `placeVal_eq_of_ord`, `eq_of_ord_mul` (two places with `e' ord' = e ord` coincide) and **`contr_placeEquiv`**
  (contraction is invariant under `F`-automorphisms of `Y`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped WithZero

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin Rinf Oinf)

section Generic

end Generic

section Package

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]
variable {Y : Type*} [Field Y] [Algebra K Y] [Algebra K[X] Y] [Algebra (RatFunc K) Y]
  [IsScalarTower K[X] (RatFunc K) Y] [IsScalarTower K K[X] Y] [FunctionField K Y]
  [Algebra.IsSeparable (RatFunc K) Y]
variable [Algebra F Y] [IsScalarTower K F Y] [IsScalarTower K[X] F Y] [IsScalarTower (RatFunc K) F Y]

instance isScalarTower_rinf_top : IsScalarTower (Rinf K F) (Rinf K Y) Y :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance isScalarTower_rfin_bot : IsScalarTower K[X] (Rfin K F) (Rfin K Y) :=
  IsScalarTower.of_algebraMap_eq fun p => Subtype.ext (IsScalarTower.algebraMap_apply K[X] F Y p)

instance isScalarTower_rinf_bot : IsScalarTower (Oinf K) (Rinf K F) (Rinf K Y) :=
  IsScalarTower.of_algebraMap_eq fun p => Subtype.ext (IsScalarTower.algebraMap_apply (Oinf K) F Y p)

instance isIntegral_rfin : Algebra.IsIntegral (Rfin K F) (Rfin K Y) :=
  ⟨fun b => by
    have hb : IsIntegral K[X] b := integralClosure.isIntegral (R := K[X]) (A := Y) b
    exact hb.tower_top⟩

instance isIntegral_rinf : Algebra.IsIntegral (Rinf K F) (Rinf K Y) :=
  ⟨fun b => by
    have hb : IsIntegral (Oinf K) b := integralClosure.isIntegral (R := Oinf K) (A := Y) b
    exact hb.tower_top⟩

instance isTorsionFree_rfin : Module.IsTorsionFree (Rfin K F) (Rfin K Y) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap F Y).injective (congrArg Subtype.val h))

instance isTorsionFree_rinf : Module.IsTorsionFree (Rinf K F) (Rinf K Y) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap F Y).injective (congrArg Subtype.val h))

end Package

end RamanujanPetersson.CupDuality


end

-- ===== S4.Def_RP_GOS_B_Gal =====
section

/-!
# S4-GOS-B, part Gal: the charts of a Galois extension of function fields

For function fields `K → L` over `Fq` and a finite group `G` with `IsGaloisGroup G K L`: the action of `G` on
the charts `Rfin Fq L`, `Rinf Fq L`, and `IsGaloisGroup G (Rfin Fq K) (Rfin Fq L)`, `IsGaloisGroup G (Rinf Fq K) (Rinf Fq L)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Rfin Rinf Oinf)
open RamanujanPetersson.CupDuality

section Gal

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]

theorem isGaloisGroup_rfin :
    letI := actRfin Fq K L G
    IsGaloisGroup G (Rfin Fq K) (Rfin Fq L) :=
  letI := actRfin Fq K L G
  haveI := smulDistribClass_rfin Fq K L G
  IsGaloisGroup.of_isFractionRing G (Rfin Fq K) (Rfin Fq L) K L

theorem isGaloisGroup_rinf :
    letI := actRinf Fq K L G
    IsGaloisGroup G (Rinf Fq K) (Rinf Fq L) :=
  letI := actRinf Fq K L G
  haveI := smulDistribClass_rinf Fq K L G
  IsGaloisGroup.of_isFractionRing G (Rinf Fq K) (Rinf Fq L) K L

end Gal

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Swan_GlobAS1 =====
section

/-!
# S4-Swan (K2), part 21: the valuation at `∞` of `Fq(X)` is minus the degree

For the (unique) height-one prime `p` of `O_∞ ⊆ Fq(X)`, `adicAdd p x = -deg x` (`adicAdd_inf_eq`): `p = (1/X)`,
`v_p(1/X) = 1`, and `x / X^{deg x}` is a unit of `O_∞`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain Polynomial

namespace RamanujanPetersson

namespace Swan

section InfVal

variable {Fq : Type} [Field Fq] [DecidableEq (RatFunc Fq)] (p : HeightOneSpectrum (Places.Oinf Fq))

theorem asIdeal_eq_span_piInf : p.asIdeal = Ideal.span {Places.piInf Fq} := by
  rw [IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal p.ne_bot),
    IsLocalRing.eq_maximalIdeal (Places.span_piInf_isMaximal Fq)]

theorem adicAdd_piInf :
    adicAdd p (algebraMap (Places.Oinf Fq) (RatFunc Fq) (Places.piInf Fq)) = 1 := by
  have h0 : algebraMap (Places.Oinf Fq) (RatFunc Fq) (Places.piInf Fq) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (Places.piInf_ne_zero Fq)
  rw [adicAdd_apply, negLogV_of_ne p h0, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton p (Places.piInf_ne_zero Fq) (asIdeal_eq_span_piInf p)]
  simp

theorem adicAdd_polynomial {P : Fq[X]} (hP : P ≠ 0) :
    adicAdd p (algebraMap Fq[X] (RatFunc Fq) P) = ((-(P.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  set n := P.natDegree
  have hXn : (X ^ n : Fq[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hX : algebraMap Fq[X] (RatFunc Fq) (X ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hXn
  have hP' : algebraMap Fq[X] (RatFunc Fq) P ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hP
  set w := algebraMap Fq[X] (RatFunc Fq) P / algebraMap Fq[X] (RatFunc Fq) (X ^ n) with hw_def
  have hw0 : w ≠ 0 := div_ne_zero hP' hX
  have hw : w ∈ Places.Oinf Fq := by
    rw [Places.mem_Oinf_iff' Fq hw0, hw_def, Places.intDegree_div_polys Fq hP hXn, natDegree_X_pow, sub_self]
  have hw' : w⁻¹ ∈ Places.Oinf Fq := by
    rw [Places.mem_Oinf_iff' Fq (inv_ne_zero hw0), hw_def, inv_div,
      Places.intDegree_div_polys Fq hXn hP, natDegree_X_pow, sub_self]
  have hv := adicAdd_eq_zero_of_mem p hw hw' hw0
  have hpi : algebraMap Fq[X] (RatFunc Fq) (X ^ n) =
      (algebraMap (Places.Oinf Fq) (RatFunc Fq) (Places.piInf Fq))⁻¹ ^ n := by
    rw [map_pow, inv_pow]
    show _ = ((1 / RatFunc.X : RatFunc Fq) ^ n)⁻¹
    rw [one_div, inv_pow, inv_inv, RatFunc.algebraMap_X]
  have he : algebraMap Fq[X] (RatFunc Fq) P = w * algebraMap Fq[X] (RatFunc Fq) (X ^ n) :=
    (div_mul_cancel₀ _ hX).symm
  rw [he, AddValuation.map_mul, hv, zero_add, hpi, AddValuation.map_pow, AddValuation.map_inv, adicAdd_piInf,
    show (-(1 : WithTop ℤ)) = ((-1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_nsmul]
  congr 1
  simp

/-- **The valuation at `∞`:** `v_∞(x) = -deg x`. -/
theorem adicAdd_inf_eq {x : RatFunc Fq} (hx : x ≠ 0) :
    adicAdd p x = ((-x.intDegree : ℤ) : WithTop ℤ) := by
  have hn : x.num ≠ 0 := RatFunc.num_ne_zero hx
  have hd : x.denom ≠ 0 := x.denom_ne_zero
  have hdeg := Places.intDegree_div_polys Fq hn hd
  rw [RatFunc.num_div_denom x] at hdeg
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [AddValuation.map_div, adicAdd_polynomial p hn, adicAdd_polynomial p hd, hdeg,
    ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  congr 1
  ring

end InfVal

end Swan

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ValGen

end ValGen

section EqVal

end EqVal

section CongrVal

end CongrVal

section ChartGen

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
variable {A' K' R0' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [CommRing R0'] [Algebra R0' K']
  [Algebra R0' (maxUnram A' K')] [IsScalarTower R0' K' (maxUnram A' K')]

/-- Boundary primes pull back along an isomorphism of pro-charts. -/
theorem isBdryPrime_comap (e : proChart A K R0 ≃+* proChart A' K' R0') {Q : Ideal (proChart A' K' R0')}
    (hQ : IsBdryPrime A' K' R0' Q) : IsBdryPrime A K R0 (Q.comap e) := by
  have := hQ.1
  refine ⟨Ideal.IsPrime.comap e, fun h => hQ.2 ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have h1 : e.symm x ∈ Q.comap e := by
    rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
    exact hx
  rw [h, Ideal.mem_bot] at h1
  rw [Ideal.mem_bot, ← e.apply_symm_apply x, h1, map_zero]

end ChartGen

section ChartE2

/-! ### The chart of `E` over `∞` -/

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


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

include hDB hD'B in
theorem exists_cover_comap (t : T) : ∃ s, ∃ g ∈ pi1geo A K q, (D'.P t).comap f = g • D.P s :=
  D.cover _ ((hDB _).2 (isBdryPrime_comap f ((hD'B _).1 (D'.mem t))))

/-- The boundary point of `V` under the boundary point `t` of `U`. -/
def gπ (t : T) : S := (exists_cover_comap D D' f hDB hD'B t).choose

/-- A representative `x_t ∈ Γ` with `f^*(P'_t) = x_t • P_{π t}`. -/
def gxT (t : T) : pi1geo A K q :=
  ⟨(exists_cover_comap D D' f hDB hD'B t).choose_spec.choose,
    (exists_cover_comap D D' f hDB hD'B t).choose_spec.choose_spec.1⟩

theorem gxT_spec (t : T) :
    (D'.P t).comap f = (gxT D D' f hDB hD'B t : Pi1 A K) • D.P (gπ D D' f hDB hD'B t) :=
  (exists_cover_comap D D' f hDB hD'B t).choose_spec.choose_spec.2

/-- The inertia at `t`, as a subgroup of `H = range r`. -/
def gJ (r : Pi1 A' K' →* Pi1 A K) (t : T) : Subgroup r.range := ((D'.inertia t).map r).subgroupOf r.range

variable (r : Pi1 A' K' →* Pi1 A K) (hf : ∀ σ x, f (r σ • x) = σ • f x) (hr : Function.Injective r)

include hf hr in
theorem gen_inertiaLift :
    InertiaLift (pi1geo A K q) r.range D.inertia (gJ D' r) (gπ D D' f hDB hD'B) (gxT D D' f hDB hD'B) := by
  intro t h
  obtain ⟨σ0, hσ0⟩ := MonoidHom.mem_range.1 (h : r.range).2
  have e1 : (h : r.range) ∈ gJ D' r t ↔ σ0 ∈ D'.inertia t := by
    rw [gJ, Subgroup.mem_subgroupOf, ← hσ0, Subgroup.mem_map_iff_mem hr]
  rw [e1, ← hσ0]
  have e2 := mem_inertia_comap_iff f r hf (D'.P t) σ0
  rw [gxT_spec D D' f hDB hD'B t, mem_inertia_smul_iff] at e2
  exact e2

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

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  {q : ℕ} {S : Type} (D : BdryData A K q R0 S)

/-- `(ψ, τ, h)` is a Frobenius datum at the boundary: `ψ⁻¹ • P s = h_s • P (τ s)`. -/
def FrobSpec (ψ : Pi1 A K) (τ : S → S) (h : S → pi1geo A K q) : Prop :=
  ∀ s, ψ⁻¹ • D.P s = ((h s : pi1geo A K q) : Pi1 A K) • D.P (τ s)

theorem frobSpec_compat {ψ : Pi1 A K} {τ : S → S} {h : S → pi1geo A K q} (hS : FrobSpec D ψ τ h) :
    BdryCompat (pi1geo A K q) D.inertia ψ τ h := by
  intro s x hx
  have hx' : (x : Pi1 A K) ∈ (D.P s).inertia (Pi1 A K) := hx
  have h1 := conj_mem_inertia_smul A K R0 ψ⁻¹ hx'
  rw [inv_inv] at h1
  exact inv_conj_mem_inertia A K R0 (hS s) h1

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem frobSpec_mul_geo {ψ : Pi1 A K} {τ : S → S} {h : S → pi1geo A K q} (hS : FrobSpec D ψ τ h)
    (γ0 : pi1geo A K q) : FrobSpec D (ψ * γ0) τ (fun s => γ0⁻¹ * h s) := by
  intro s
  calc (ψ * (γ0 : Pi1 A K))⁻¹ • D.P s = ((γ0 : Pi1 A K))⁻¹ • (ψ⁻¹ • D.P s) := by
        rw [mul_inv_rev]; exact mul_smul ((γ0 : Pi1 A K))⁻¹ ψ⁻¹ (D.P s)
    _ = ((γ0 : Pi1 A K))⁻¹ • ((h s : Pi1 A K) • D.P (τ s)) := by rw [hS s]
    _ = _ := (mul_smul ((γ0 : Pi1 A K))⁻¹ (h s : Pi1 A K) (D.P (τ s))).symm

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem frobSpec_pow {ψ : Pi1 A K} {τ : S → S} {h : S → pi1geo A K q} (hS : FrobSpec D ψ τ h) (m : ℕ) :
    FrobSpec D (ψ ^ m) τ^[m] (hpow (pi1geo A K q) ψ τ h m) := by
  induction m with
  | zero =>
    intro s
    show (ψ ^ 0)⁻¹ • D.P s = ((1 : pi1geo A K q) : Pi1 A K) • D.P s
    rw [pow_zero, inv_one, Subgroup.coe_one]
  | succ m ih =>
    intro s
    show (ψ ^ (m + 1))⁻¹ • D.P s = ((ψ ^ m)⁻¹ * (h s : Pi1 A K) * ψ ^ m *
      (hpow (pi1geo A K q) ψ τ h m (τ s) : Pi1 A K)) • D.P (τ^[m] (τ s))
    calc (ψ ^ (m + 1))⁻¹ • D.P s = (ψ ^ m)⁻¹ • (ψ⁻¹ • D.P s) := by
          rw [pow_succ', mul_inv_rev]; exact mul_smul (ψ ^ m)⁻¹ ψ⁻¹ (D.P s)
      _ = (ψ ^ m)⁻¹ • ((h s : Pi1 A K) • D.P (τ s)) := by rw [hS s]
      _ = ((ψ ^ m)⁻¹ * (h s : Pi1 A K) * ψ ^ m) • ((ψ ^ m)⁻¹ • D.P (τ s)) := by
          rw [smul_smul ((ψ ^ m)⁻¹ * (h s : Pi1 A K) * ψ ^ m) (ψ ^ m)⁻¹, mul_inv_cancel_right]
          exact (mul_smul (ψ ^ m)⁻¹ (h s : Pi1 A K) (D.P (τ s))).symm
      _ = _ := by
          rw [ih (τ s)]
          exact (mul_smul ((ψ ^ m)⁻¹ * (h s : Pi1 A K) * ψ ^ m)
            (hpow (pi1geo A K q) ψ τ h m (τ s) : Pi1 A K) (D.P (τ^[m] (τ s)))).symm

end Spec

section Match

end Match

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_BS =====
section

/-!
# S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`

For `F = 𝔽_q(T)` the residue field of `R_∞` at `∞` is `𝔽_q` (`exists_sub_mem_span_piInf`), so every `r ∈ R_∞` has
the constant residue `a ∈ 𝔽_q` at every boundary prime (`hres_inf`); `exists_pi1geo_smul` (S4-CP4a) then makes any
two boundary primes `π₁^geo`-conjugate: **`bdryS_subsingleton`**, and with `nonempty_bdryS` the boundary type
`BdryS` of `bdryInf` is a singleton.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial Places CurveCoh CP4a
open scoped Pointwise

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p]

set_option synthInstance.maxHeartbeats 200000 in
/-- At every boundary prime, `r - a ∈ Q` for the residue `a ∈ 𝔽_q` of `r` at `∞`. -/
theorem sub_const_mem (r : Oinf Fq) (a : Fq) (ha : r - algebraMap Fq (Oinf Fq) a ∈ Ideal.span {piInf Fq})
    (Q0 : Ideal (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))))
    (hQ0 : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)) Q0) :
    algebraMap (Rinf Fq (RatFunc Fq)) _ (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) r) -
      algebraMap (Rinf Fq (RatFunc Fq)) _ (algebraMap Fq (Rinf Fq (RatFunc Fq)) a) ∈ Q0 := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ha
  have hpi := Ideal.mem_comap.1 (piInf_mem Q0 hQ0)
  rw [IsScalarTower.algebraMap_apply Fq (Oinf Fq) (Rinf Fq (RatFunc Fq)) a]
  have e : algebraMap (Rinf Fq (RatFunc Fq)) (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))
        (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) r) -
      algebraMap (Rinf Fq (RatFunc Fq)) (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))
        (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) (algebraMap Fq (Oinf Fq) a)) =
      algebraMap (Rinf Fq (RatFunc Fq)) _ (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) w) *
        algebraMap (Rinf Fq (RatFunc Fq)) _ (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) (piInf Fq)) := by
    rw [← map_mul, ← map_mul, hw, map_sub, map_sub]
  rw [e]
  exact Q0.mul_mem_left _ hpi

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_GOS_C_SWS =====
section

/-!
# S4-GOS-C, part SWS: the Swan conductors at conjugate places agree

`swanQ_conj`: `Sw_{σ Q} = Sw_Q` (S4-Swan's `swan_inertia_conj`); `exists_smul_eq_rinf`: places of `L` over the same
place of `K` are conjugate; **`sum_swanQ_of_conj`**: if all places over `∞` are conjugate to `Q₀`, then
`Σ_Q deg Q |I_Q| Sw_Q = Sw_{Q₀} Σ_Q deg Q |I_Q|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical Module
open scoped Pointwise

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Rfin Rinf Oinf)

section SWS

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]
variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {Gf : Type*} [Group Gf] [Fintype Gf]

theorem exists_smul_eq_rinf (Q Q' : HeightOneSpectrum (Rinf Fq L))
    (h : Q.asIdeal.under (Rinf Fq K) = Q'.asIdeal.under (Rinf Fq K)) :
    letI := actRinf Fq K L G
    ∃ σ : G, σ • Q.asIdeal = Q'.asIdeal := by
  letI := actRinf Fq K L G
  haveI := isGaloisGroup_rinf Fq K L G
  have : Algebra.IsInvariant (Rinf Fq K) (Rinf Fq L) G := IsGaloisGroup.isInvariant
  have : SMulCommClass G (Rinf Fq K) (Rinf Fq L) := IsGaloisGroup.commutes
  have : Algebra.IsIntegral (Rinf Fq K) (Rinf Fq L) :=
    Algebra.IsInvariant.isIntegral (Rinf Fq K) (Rinf Fq L) G
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (A := Rinf Fq K) (B := Rinf Fq L) (G := G)
    Q.asIdeal Q'.asIdeal h
  exact ⟨σ, hσ.symm⟩

end SWS

end RamanujanPetersson.GOS

end

end


