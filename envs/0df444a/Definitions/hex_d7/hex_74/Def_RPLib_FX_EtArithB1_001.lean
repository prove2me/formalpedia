-- Prove2me | Definitions.hex_d7.hex_74.Def_RPLib_FX_EtArithB1_001
-- name    : RPLib_FX_EtArithB1_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:48:06.463438+00:00
-- url     : https://prove2.me/theorems/d77454e1-282c-5436-b494-75c5aa5e704e
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 001
-- statement:
--   File 001 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
--   * `S4.Def_RP_EtCompact_StdNbd`: S4-EtCompact, O9c (b2) step C2c: standard etale neighbourhoods of fibre points
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
--   * `S4.Def_RP_EtArith_P_StkIso`: S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares
--   * `S4.Def_RP_EtArith_B1_TwPair`: S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs
--   * `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
--   * `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
--   * `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_58.hex_29.Def_RPLib_FX_EtArithP_001

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 001

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
* `S4.Def_RP_EtCompact_StdNbd`: S4-EtCompact, O9c (b2) step C2c: standard etale neighbourhoods of fibre points
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
* `S4.Def_RP_EtArith_P_StkIso`: S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares
* `S4.Def_RP_EtArith_B1_TwPair`: S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs
* `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
* `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
* `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CurveCoh_Curve =====
section

/-!
# S4-CurveCoh, part 7: the curve instance

`U = Spec A` with function field `K` (for the project's curves `K = 𝔽_q(X)`), `π₁(U) = Gal(K_U/K)`
(`Pi1 A K`, S4-GalCover, Krull topology, compact).

* Constants: `IsConst q x` (`x ∈ 𝔽_{qⁿ}` for some `n ≥ 1`); the geometric fundamental group
  `pi1geo A K q = π₁(U ⊗ 𝔽̄_q)`, the automorphisms fixing every constant: closed (`pi1geo_isClosed`), normal,
  compact (`pi1geo_compactSpace`, used by the colimit description `curveH1_exists_finite_level`).
* Frobenius lifts `IsFrobLift A K q φ` (`φ x = x^q` on constants): two lifts differ by `π₁^geo`
  (`IsFrobLift.inv_mul_mem`). The EXISTENCE of a lift (the constant-field extensions are unramified, so lie in `K_U`)
  is not proved here: every statement takes the lift `φ` as an argument (supplied by S4-Kummer / CP4a).
* Boundary: for a chart ring `R0` with fraction field `K` (for `∞`: `R0 = O_∞`, S3-Places `Places.Oinf`), the
  pro-chart `proChart A K R0 = integralClosure R0 K_U` with its `π₁(U)`-action; `BdryData` chooses representatives
  `P s` of the `π₁^geo`-orbits of the boundary points (a `π₁(U)`-stable predicate `B`, for `∞` the nonzero primes);
  `I s = BdryData.inertia s` is the inertia group (review R5). `conj_mem_inertia_smul`: inertia is transported by
  conjugation, so every `ψ` permutes the boundary (`BdryData.exists_compat`, giving the data of `frobH1c`).
  Two boundary families (e.g. `∞` and finite removed points) combine with `bdryCompat_sum`.
* Curve cohomology (any commutative coefficient ring `Λ`, review R19): `curveH0/H1/H1c/H1par/H2c` and the
  GEOMETRIC Frobenius `geomFrobH0/H1/H1c/Bdry/H2c` (`F = T_{φ⁻¹}`, `q` on `H²_c`), the exact sequence `curve_les`,
  Frobenius compatibility `geomFrob_les`.
* Lisse coefficients `IsLisse ρ` (open kernel): they factor through a finite Galois etale cover
  (`IsLisse.exists_cover`, via S4-GalCover `exists_cover_of_isOpen`).
* Sanity: `curveH0_trivialEquiv` (`H⁰(Λ) = Λ`, e.g. `Λ = ℤ/lⁿ`), `curveH2c_trivialEquiv` with
  `geomFrobH2c_trivial` (`F = q` on `H²_c(Λ) = Λ(-1)`), `finrank_curveH1c_trivial` (rank of `H¹_c(Λ)` is
  `#boundary - 1` when `H¹_par = 0`, e.g. on `U_j` where S4-Kummer gives `Pic(Ū_j) = 0`).
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

/-! ## Constants and the geometric fundamental group -/

/-- `x` is a constant of level `q`: `x ∈ 𝔽_{qⁿ}` for some `n ≥ 1`. -/
def IsConst {L : Type} [Field L] (q : ℕ) (x : L) : Prop := ∃ n : ℕ, 0 < n ∧ x ^ q ^ n = x

theorem IsConst.map {L L' F : Type} [Field L] [Field L'] [FunLike F L L'] [RingHomClass F L L'] (f : F)
    {q : ℕ} {x : L} (hx : IsConst q x) : IsConst q (f x) := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

section Geo

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)

/-- The geometric fundamental group `π₁(U ⊗ 𝔽̄_q) = Gal(K_U / K_U ∩ K𝔽̄_q) ⊆ π₁(U)`: the automorphisms of `K_U`
fixing every constant. -/
def pi1geo : Subgroup (Pi1 A K) where
  carrier := {σ | ∀ x : maxUnram A K, IsConst q x → σ x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {σ τ} hσ hτ x hx => by
    show σ (τ x) = x
    rw [hτ x hx, hσ x hx]
  inv_mem' := fun {σ} hσ x hx => by
    show σ.symm x = x
    rw [AlgEquiv.symm_apply_eq]
    exact (hσ x hx).symm

theorem mem_pi1geo (σ : Pi1 A K) : σ ∈ pi1geo A K q ↔ ∀ x : maxUnram A K, IsConst q x → σ x = x := Iff.rfl

/-- The stabilizer of one element of `K_U`. -/
def fixElt (x : maxUnram A K) : Subgroup (Pi1 A K) where
  carrier := {σ | σ x = x}
  one_mem' := rfl
  mul_mem' := fun {σ τ} (hσ : σ x = x) (hτ : τ x = x) => show σ (τ x) = x by rw [hτ, hσ]
  inv_mem' := fun {σ} (hσ : σ x = x) => show σ.symm x = x by rw [AlgEquiv.symm_apply_eq, hσ]

/-- `φ ∈ π₁(U)` is an (arithmetic) Frobenius lift: `φ x = x^q` on constants. -/
def IsFrobLift (φ : Pi1 A K) : Prop := ∀ x : maxUnram A K, IsConst q x → φ x = x ^ q

/-! ## Boundary points and their inertia -/

section Boundary

variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)]
  [IsScalarTower R0 K (maxUnram A K)]

/-- The pro-chart over `Spec R0`: the integral closure of `R0` in `K_U`, acted on by `π₁(U)`. -/
abbrev proChart : Type := integralClosure R0 (maxUnram A K)

end Boundary

/-! ## Curve cohomology and the geometric Frobenius -/

section Cohomology

/-! ## Lisse coefficients -/

end Cohomology

/-! ## Sanity checks for the constant sheaf -/

section Sanity

end Sanity

end Geo

/-! ## The boundary at infinity (S3-Places) -/

section Infinity

end Infinity

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_Const =====
section

/-!
# S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory

`K` of characteristic `p`, `q = p ^ e` (`e > 0`), `A` any ring with `K = Frac`-like algebra `A → K` (no hypothesis on
`A` is needed: constant extensions are unramified over every `A`).

* `constLevel K p k = K(roots of X^(p^k) - X)` is a finite Galois subextension of `K̄/K` with trivial inertia at every
  prime of the integral closure of `A` (`constLevel_mem_unramSet`): an inertia element `σ` moves a root `s` to a root,
  `σ s - s` is again a root (Frobenius is additive), hence `0` or a unit, and it lies in the prime;
* `mem_maxUnram_of_isConst`: every constant of `K̄` lies in `K_U = maxUnram A K`;
* `exists_zeta`: for `N` prime to `p` there is a primitive `N`-th root of unity `ζ ∈ K_U` which is a constant;
  `zeta_fixed`: `π₁^geo` fixes it; `frobLift_zeta`: an arithmetic Frobenius lift sends `ζ ↦ ζ ^ q`;
* `curveKummerEquiv`: `H¹(U ⊗ 𝔽̄, ZMod N) ≃ rad / (π₁^geo-fixed units)`, and `geomFrobH1_kclass`:
  `F [kchar α] = q • [kchar (φ⁻¹ α)]` for the GEOMETRIC Frobenius of `Def_RP_CurveCoh_Curve` (review R4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh Polynomial

noncomputable section

/-- In a field, `y ^ n = y`, `y ≠ 0`, `1 ≤ n` give `y ^ (n - 1) = 1`. -/
theorem pow_pred_eq_one {F : Type} [Field F] {y : F} {n : ℕ} (hn : 1 ≤ n) (hy : y ^ n = y) (h0 : y ≠ 0) :
    y ^ (n - 1) = 1 := by
  have h : y ^ (n - 1) * y = 1 * y := by rw [← pow_succ, Nat.sub_add_cancel hn, hy, one_mul]
  exact mul_right_cancel₀ h0 h

section Level

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- The constant level `K(𝔽_{p^k}) = K(roots of X^(p^k) - X)` inside `K̄`. -/
def constLevel (k : ℕ) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (((X : K[X]) ^ (p ^ k) - X).rootSet (AlgebraicClosure K))

variable {K p}

theorem one_lt_pow_p {k : ℕ} (hk : 0 < k) : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.out.one_lt

theorem mem_constLevel {k : ℕ} (hk : 0 < k) {x : AlgebraicClosure K} (hx : x ^ (p ^ k) = x) :
    x ∈ constLevel K p k := by
  refine IntermediateField.subset_adjoin _ _ ((mem_rootSet).2 ⟨FiniteField.X_pow_card_sub_X_ne_zero K
    (one_lt_pow_p hk), ?_⟩)
  simp [hx]

/-- **Constant extensions are unramified**: `K(𝔽_{p^k}) ∈ unramSet A K`. -/
theorem constLevel_mem_unramSet {k : ℕ} (hk : 0 < k) : constLevel K p k ∈ unramSet A K := by
  have hn : 1 < p ^ k := one_lt_pow_p hk
  have hsplit : ((X : K[X]) ^ (p ^ k) - X).IsSplittingField K (constLevel K p k) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hsep : ((X : K[X]) ^ (p ^ k) - X).Separable := galois_poly_separable p (p ^ k) (dvd_pow_self p hk.ne')
  set L := constLevel K p k with hL
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  refine ⟨hsplit.finiteDimensional _ _, IsGalois.of_separable_splitting_field hsep, fun Q hQ => ?_⟩
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  -- `σ` fixes every generator
  have hgen : ∀ y : L, ((y : AlgebraicClosure K)) ^ (p ^ k) = y → σ y = y := by
    intro y hy0
    have hyp : y ^ (p ^ k) = y := Subtype.ext hy0
    have hint : IsIntegral A y := by
      by_cases h0 : y = 0
      · rw [h0]
        exact isIntegral_zero
      · refine IsIntegral.of_pow (by omega : 0 < p ^ k - 1) ?_
        rw [pow_pred_eq_one hn.le hyp h0]
        exact isIntegral_one
    let yA : integralClosure A L := ⟨y, hint⟩
    have hd : σ • yA - yA ∈ Q := hσ yA
    have hdval : ((σ • yA - yA : integralClosure A L) : L) = σ y - y := rfl
    by_contra hne
    have hd0 : σ y - y ≠ 0 := sub_ne_zero.2 hne
    have hdp : (σ y - y) ^ (p ^ k) = σ y - y := by
      rw [sub_pow_char_pow, ← map_pow, hyp]
    have h1 : (σ • yA - yA) ^ (p ^ k - 1) ∈ Q := Ideal.pow_mem_of_mem Q hd _ (by omega)
    have h1' : (σ • yA - yA) ^ (p ^ k - 1) = 1 := by
      apply Subtype.val_injective
      change ((σ • yA - yA : integralClosure A L) : L) ^ (p ^ k - 1) = 1
      rw [hdval, pow_pred_eq_one hn.le hdp hd0]
    rw [h1'] at h1
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1)
  have hext : (L.val.comp (σ : L →ₐ[K] L)) = L.val := by
    refine IntermediateField.algHom_ext_of_eq_adjoin K hL (fun x hx => ?_)
    have hx' : x ^ (p ^ k) = x := by
      have := ((mem_rootSet).1 hx).2
      simpa [sub_eq_zero] using this
    simp only [AlgHom.comp_apply, IntermediateField.coe_val]
    rw [AlgEquiv.coe_toAlgHom, hgen _ hx']
  ext y
  have := congrArg (fun f : L →ₐ[K] AlgebraicClosure K => f y) hext
  simp only [AlgHom.comp_apply, IntermediateField.coe_val, AlgEquiv.coe_toAlgHom] at this
  rw [AlgEquiv.one_apply]
  exact this

theorem mem_maxUnram_of_pow {k : ℕ} (hk : 0 < k) {x : AlgebraicClosure K} (hx : x ^ (p ^ k) = x) :
    x ∈ maxUnram A K :=
  le_iSup (fun L : unramSet A K => (L : IntermediateField K (AlgebraicClosure K)))
    ⟨_, constLevel_mem_unramSet A hk⟩ (mem_constLevel hk hx)

/-- Every constant (`x ^ (q ^ n) = x`, `q = p ^ e`, `e, n > 0`) of `K̄` lies in `K_U`. -/
theorem mem_maxUnram_of_isConst {e : ℕ} (he : 0 < e) {x : AlgebraicClosure K} (hx : IsConst (p ^ e) x) :
    x ∈ maxUnram A K := by
  obtain ⟨n, hn, h⟩ := hx
  rw [← pow_mul] at h
  exact mem_maxUnram_of_pow A (Nat.mul_pos he hn) h

end Level

section Zeta

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
  {e : ℕ} (he : 0 < e) (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)

include hN in
theorem coprime_q : Nat.Coprime (p ^ e) N := by
  have h : ¬ p ∣ N := fun h => hN ((CharP.cast_eq_zero_iff K p N).2 h)
  exact Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h)

end Zeta

section Curve

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S3.SB_GalA =====
section

/-!
# S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound

For a function field `E` over `Fq` that is Galois over `K = RatFunc Fq` with group `G`:
* `G` acts on `Rfin Fq E` (`galActRfin`), invariantly over `Fq[X]` (`isInvariant_poly`);
* an `L`-valued point `y` with `y ∘ g = Frob^m ∘ y` has a kernel `P` on which `g f ≡ f ^ (q ^ m)`
  (`valuation_twist_lt`), so twisted Stepanov bounds the number of such points
  (`card_twisted_le`): `N(g) ≤ ℓ0 (q ^ m + (2 g_E + 1) q ^ (m/2))`;
* if `ℓ0 ∣ m`, `N(g) = 0` unless `g` fixes the constant field (`fix_const_of_twist`).
-/

set_option autoImplicit false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

instance smulCommClass_gal_poly : SMulCommClass (E ≃ₐ[RatFunc Fq] E) Fq[X] E where
  smul_comm g a x := by
    change g (a • x) = a • g x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) E,
      AlgEquiv.commutes]

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_EtCompact_ResPt =====
section

/-!
# S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`

`X = Spec R`, `t : X`, `Ω_t = κ(t)^sep` (the field of `geomPtAt t`).
* `chi t : R ⟶ Ω_t`, the ring map of `geomPtAt t`; `chi_eq`: it is `R → κ(t) → Ω_t`.
* For `A` of finite type over `k = k̄` and `t` closed: `base_bijective` (`k → κ(t)` is bijective),
  `isAlgClosed_residue`, **`isAlgClosed_Om`** (`Ω_t` is algebraically closed) and **`chi_surjective`**.
* Fibre points of `geomPtAt t` over an etale `V` with `e : V ⟶ Spec B`: `psi t e a : B ⟶ Ω_t`,
  `psi_comp` (on the structure map it is `chi t`), `psiAlg` (an `R`-algebra map for the structure `chi t`),
  `fiber_ext_psi` (`e` mono: fibre points are determined by `psi`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

/-- `F → F^sep` is onto for an algebraically closed `F`. -/
theorem sepClosure_surjective (F : Type u) [Field F] [IsAlgClosed F] :
    Function.Surjective (algebraMap F (SeparableClosure F)) :=
  IsSepClosed.algebraMap_surjective (k := F) (K := SeparableClosure F)

section Gen

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

/-- The field `Ω_t = κ(t)^sep` of `geomPtAt t`. -/
abbrev Om : Type u := SeparableClosure ((Spec (CommRingCat.of R)).residueField t)

/-- The residue map `R → κ(t)`. -/
def rho : CommRingCat.of R ⟶ (Spec (CommRingCat.of R)).residueField t :=
  Spec.preimage ((Spec (CommRingCat.of R)).fromSpecResidueField t)

/-- The ring map `R → Ω_t` of the geometric point `geomPtAt t`. -/
def chi : CommRingCat.of R ⟶ CommRingCat.of (Om t) :=
  Spec.preimage (geomPtAt t).pt

theorem pt_eq : (geomPtAt t).pt = Spec.map (CommRingCat.ofHom (algebraMap
    ((Spec (CommRingCat.of R)).residueField t) (Om t))) ≫ (Spec (CommRingCat.of R)).fromSpecResidueField t :=
  rfl

variable {V : (Spec (CommRingCat.of R)).Etale} {B : CommRingCat.{u}} (e : V.left ⟶ Spec B)

/-- The ring map `B → Ω_t` of `Spec Ω_t → V → Spec B` at a fibre point `a`. -/
def psi (a : (geomPtAt t).point.fiber.obj V) : B ⟶ CommRingCat.of (Om t) :=
  Spec.preimage (((geomPtAt t).liftOf a).left ≫ e)

/-- On the structure map of `B`, `psi` is `chi t`. -/
theorem psi_comp (φB : CommRingCat.of R ⟶ B) (he : e ≫ Spec.map φB = V.hom)
    (a : (geomPtAt t).point.fiber.obj V) : φB ≫ psi t e a = chi t := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map φB) (Spec.map_preimage _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (((geomPtAt t).liftOf a).left ≫ ·) he).trans ?_
  exact (Over.w ((geomPtAt t).liftOf a)).trans (Spec.map_preimage _).symm

/-- `psi` as an `R`-algebra map, for the `R`-algebra structure `chi t` on `Ω_t`. -/
def psiAlg {B' : Type u} [CommRing B'] [Algebra R B'] {V : (Spec (CommRingCat.of R)).Etale}
    (e : V.left ⟶ Spec (CommRingCat.of B'))
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap R B')) = V.hom) (a : (geomPtAt t).point.fiber.obj V) :
    @AlgHom R B' (Om t) _ _ _ _ (chi t).hom.toAlgebra :=
  letI := (chi t).hom.toAlgebra
  { toRingHom := (psi t e a).hom
    commutes' := fun r => congrArg (fun f => f.hom r) (psi_comp t e _ he a) }

theorem psiAlg_apply {B' : Type u} [CommRing B'] [Algebra R B'] {V : (Spec (CommRingCat.of R)).Etale}
    (e : V.left ⟶ Spec (CommRingCat.of B'))
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap R B')) = V.hom) (a : (geomPtAt t).point.fiber.obj V)
    (c : B') : psiAlg t e he a c = (psi t e a).hom c :=
  rfl

end Gen

section Closed

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

omit [IsAlgClosed k] in
theorem lft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 inferInstance)

include k ht in
/-- `k → κ(t)` is bijective at a closed point. -/
theorem base_bijective : Function.Bijective (CommRingCat.ofHom (algebraMap k A) ≫ rho t).hom := by
  have := lft k A
  have h : CommRingCat.ofHom (algebraMap k A) ≫ rho t =
      (residueFieldIsoBase (Spec.map (CommRingCat.ofHom (algebraMap k A))) t ht).inv := by
    apply Spec.map_injective
    rw [SpecMap_residueFieldIsoBase_inv, Spec.map_comp]
    simp only [rho, Spec.map_preimage]
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

include k ht in
theorem isAlgClosed_residue : IsAlgClosed ((Spec (CommRingCat.of A)).residueField t) :=
  IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ (base_bijective k A t ht))

include k ht in
/-- **`Ω_t` is algebraically closed** at a closed point. -/
theorem isAlgClosed_Om : IsAlgClosed (Om t) := by
  have := isAlgClosed_residue k A t ht
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective
    (algebraMap ((Spec (CommRingCat.of A)).residueField t) (Om t))
    ⟨(algebraMap ((Spec (CommRingCat.of A)).residueField t) (Om t)).injective, sepClosure_surjective _⟩)

end Closed

end RamanujanPetersson.EtCompact.ResPt

end

end

-- ===== S4.Def_RP_EtCompact_StdNbd =====
section

/-!
# S4-EtCompact, O9c (b2) step C2c: standard etale neighbourhoods of fibre points

`X = Spec R`, `t : X`. Every point `a` of the fibre of `geomPtAt t` over an etale `W → X` comes from a standard etale
neighbourhood (`exists_std`): there are `P : StandardEtalePair R`, `g : Spec P.Ring ⟶ W` over `X` and a fibre point
`a'` over `Spec P.Ring` with `g a' = a`.

Proof (as in `EtSheaves.ChartSch.hChart`): an affine open `Spec S ⊆ W` around the image of `a` (`S` etale over `R`),
`Algebra.IsEtaleAt.exists_isStandardEtale` at that prime gives `f₀` with `S_{f₀}` standard etale, and `a` lifts
through the open immersions `Spec S_{f₀} ⊆ Spec S ⊆ W`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.StdNbd

open RamanujanPetersson.EtSheaves

variable (R : Type u) [CommRing R]

/-- `Spec B → Spec R` as an object of the small etale site of `Spec R`. -/
def specE (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] : (Spec (CommRingCat.of R)).Etale :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance))

variable {R}

/-- **Standard etale neighbourhoods**: every fibre point of `geomPtAt t` over an etale `W` comes from the spectrum
of a standard etale `R`-algebra mapping to `W`. -/
theorem exists_std (t : Spec (CommRingCat.of R)) (W : (Spec (CommRingCat.of R)).Etale)
    (a : (geomPtAt t).point.fiber.obj W) :
    ∃ (P : StandardEtalePair R) (g : specE R P.Ring ⟶ W) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)),
      (geomPtAt t).point.fiber.map g a' = a := by
  have : Etale W.hom := W.prop
  obtain ⟨p0⟩ : Nonempty (Spec (CommRingCat.of (geomPtAt t).Ω)) := ⟨default⟩
  have hsub : ∀ p : Spec (CommRingCat.of (geomPtAt t).Ω), p = p0 := fun p =>
    Subsingleton.elim (α := PrimeSpectrum (geomPtAt t).Ω) _ _
  obtain ⟨S, j, _, ⟨y, hy⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (X := W.left)
    (x := ((geomPtAt t).liftOf a).left p0) (U := ⊤) (by simp)
  have hR : Set.range ((geomPtAt t).liftOf a).left ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    exact ⟨y, by rw [hsub p]; exact hy⟩
  have hlf := IsOpenImmersion.lift_fac j ((geomPtAt t).liftOf a).left hR
  have hl : IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR p0 = y := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hlf]
    exact hy.symm
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (j ≫ W.hom)
  let _ : Algebra R S := ψ.hom.toAlgebra
  have hEt : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  have : Algebra.Etale R S :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt)
  have hyP : y.asIdeal.IsPrime := y.isPrime
  have : Algebra.IsEtaleAt R y.asIdeal := Algebra.FormallyEtale.comp R S (Localization.AtPrime y.asIdeal)
  obtain ⟨f₀, hf₀, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) y.asIdeal
  let Pr := hstd.nonempty_standardEtalePresentation.some
  let e : Localization.Away f₀ ≃ₐ[R] Pr.Ring := Pr.equivRing
  have hdisj : Disjoint (Submonoid.powers f₀ : Set S) y.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hf₀
  have hprime : (y.asIdeal.map (algebraMap S (Localization.Away f₀))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f₀) _ y.asIdeal hyP hdisj
  have h1 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f₀) (Localization.Away f₀) hyP hdisj
  rw [Ideal.under] at h1
  have hR2 : Set.range (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) ⊆
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀)))) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨y.asIdeal.map (algebraMap S (Localization.Away f₀)), hprime⟩, ?_⟩
    rw [hsub p, hl]
    exact PrimeSpectrum.ext h1
  have hlf2 := IsOpenImmersion.lift_fac (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))))
    (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) hR2
  have hring : CommRingCat.ofHom (algebraMap R Pr.Ring) = ψ ≫
      CommRingCat.ofHom (algebraMap S (Localization.Away f₀)) ≫ CommRingCat.ofHom e.toAlgHom.toRingHom := by
    ext r
    show algebraMap R Pr.Ring r = e (algebraMap S (Localization.Away f₀) (ψ r))
    rw [← e.commutes r, IsScalarTower.algebraMap_apply R S (Localization.Away f₀)]
    rfl
  have hcancel : Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp]
    have h2 : CommRingCat.ofHom e.toAlgHom.toRingHom ≫ CommRingCat.ofHom e.symm.toAlgHom.toRingHom = 𝟙 _ := by
      ext x
      exact e.symm_apply_apply x
    rw [h2, Spec.map_id]
  have hh : (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))) ≫ j) ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap R Pr.Ring)) := by
    rw [hring, Spec.map_comp, Spec.map_comp, hψ]
    simp only [Category.assoc]
  have hfin : (IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))))
      (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) hR2 ≫
        Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom)) ≫
      (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))) ≫ j) =
      ((geomPtAt t).liftOf a).left := by
    rw [Category.assoc, ← Category.assoc (Spec.map _) (Spec.map _), hcancel, Category.id_comp,
      ← Category.assoc, hlf2, hlf]
  have hw : (IsOpenImmersion.lift (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f₀))))
      (IsOpenImmersion.lift j ((geomPtAt t).liftOf a).left hR) hR2 ≫
        Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R Pr.Ring)) = (geomPtAt t).pt := by
    rw [← hh, ← Category.assoc, hfin]
    exact Over.w ((geomPtAt t).liftOf a)
  refine ⟨Pr.P, MorphismProperty.Over.homMk _ hh trivial,
    (Over.homMk _ hw : CategoryTheory.Over.mk (geomPtAt t).pt ⟶
      (Scheme.Etale.forget _).obj (specE R Pr.Ring)), ?_⟩
  exact fiber_ext _ hfin

end RamanujanPetersson.EtCompact.StdNbd

end

end

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

/-- Roots congruent modulo a prime, with derivative outside the prime, coincide. -/
theorem root_eq_of_sub_mem {R : Type*} [CommRing R] [IsDomain R] (𝔓 : Ideal R) [𝔓.IsPrime]
    (f : R[X]) {a b : R} (ha : f.eval a = 0) (hb : f.eval b = 0) (hab : b - a ∈ 𝔓)
    (hd : f.derivative.eval a ∉ 𝔓) : a = b := by
  obtain ⟨k, hk⟩ := binomExpansion f a (b - a)
  have e : a + (b - a) = b := by ring
  rw [e] at hk
  have h : (b - a) * (f.derivative.eval a + k * (b - a)) = 0 := by
    linear_combination -hk + hb - ha
  rcases mul_eq_zero.mp h with h | h
  · exact (sub_eq_zero.mp h).symm
  · exfalso
    apply hd
    have h2 : f.derivative.eval a = -(k * (b - a)) := eq_neg_of_add_eq_zero_left h
    rw [h2]
    exact 𝔓.neg_mem_iff.mpr (𝔓.mul_mem_left k hab)

/-- A simple root over a separably closed field lies in that field. -/
theorem mem_range_of_simple_root {F E : Type*} [Field F] [IsSepClosed F] [Field E] [Algebra F E]
    {g : F[X]} {r : E} (hr : aeval r g = 0) (hr' : aeval r (derivative g) ≠ 0) :
    r ∈ (algebraMap F E).range := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hr' (by simp)
  have hint : IsIntegral F r := (IsAlgebraic.isIntegral ⟨g, hg0, hr⟩)
  have hirr := minpoly.irreducible hint
  have hdvd : minpoly F r ∣ g := minpoly.dvd F r hr
  have hsep : (minpoly F r).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero hirr]
    intro h0
    obtain ⟨h, hh⟩ := hdvd
    apply hr'
    rw [hh, derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  exact minpoly.mem_range_of_degree_eq_one F r
    (IsSepClosed.degree_eq_one_of_irreducible F hirr hsep)

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

/-- A root of a monic polynomial is integral. -/
theorem isIntegral_of_root {S : Type*} [CommRing S] [Algebra A S] {f : A[X]} (hf : f.Monic) {x : S}
    (hx : aeval x f = 0) : IsIntegral A x :=
  ⟨f, hf, by rw [← aeval_def]; exact hx⟩

theorem mem_ic {S : Type*} [CommRing S] [Algebra A S] {x : S} (h : IsIntegral A x) :
    x ∈ integralClosure A S := h

theorem ic_isIntegral {S : Type*} [CommRing S] [Algebra A S] (b : integralClosure A S) :
    IsIntegral A (b : S) := b.2

theorem coe_aeval {S : Type*} [CommRing S] [Algebra A S] (B : Subalgebra A S) (y : B) (q : A[X]) :
    ((aeval y q : B) : S) = aeval (y : S) q :=
  (aeval_algHom_apply B.val y q).symm

theorem nontriv {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime] : Nontrivial (R ⧸ I) :=
  Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)

/-- The action of an `A`-automorphism of `Ω` on the integral closure. -/
def galB (σ : Ω ≃ₐ[A] Ω) : integralClosure A Ω →ₐ[A] integralClosure A Ω :=
  ((σ : Ω →ₐ[A] Ω).comp (integralClosure A Ω).val).codRestrict (integralClosure A Ω)
    (fun b => mem_ic ((ic_isIntegral b).map (σ : Ω →ₐ[A] Ω)))

theorem galB_coe (σ : Ω ≃ₐ[A] Ω) (b : integralClosure A Ω) : ((galB σ b : integralClosure A Ω) : Ω) = σ b :=
  rfl

variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime] (P : StandardEtalePair A)

/-- A unit modulo `𝔓` is nonzero in `Ω`. -/
theorem ne_zero_of_isUnit_mk {x : integralClosure A Ω} (hx : IsUnit (Ideal.Quotient.mk 𝔓 x)) :
    (x : Ω) ≠ 0 := by
  haveI := nontriv 𝔓
  intro h
  have hx0 : x = 0 := Subtype.ext h
  rw [hx0, map_zero] at hx
  exact not_isUnit_zero hx

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

omit [𝔓.IsPrime] in
/-- `B ⧸ 𝔓` is integral over `A`. -/
theorem quot_isIntegral (x : integralClosure A Ω ⧸ 𝔓) : IsIntegral A x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := (integralClosure.isIntegral b).map (Ideal.Quotient.mkₐ A 𝔓)
  rwa [Ideal.Quotient.mkₐ_eq_mk] at h

omit [𝔓.IsPrime] in
/-- The kernel of `A → B ⧸ 𝔓` is `𝔓 ∩ A`. -/
theorem ker_quot : RingHom.ker (algebraMap A (integralClosure A Ω ⧸ 𝔓)) =
    𝔓.comap (algebraMap A (integralClosure A Ω)) := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable {κ : Type u} [Field κ] [Algebra A κ]

variable (P : StandardEtalePair A)

/-- Lying over for `A ⊆ Ω`. -/
theorem exists_prime_over (hinj : Function.Injective (algebraMap A Ω)) (m : Ideal A) [m.IsPrime] :
    ∃ 𝔔 : Ideal (integralClosure A Ω), 𝔔.IsPrime ∧
      𝔔.comap (algebraMap A (integralClosure A Ω)) = m := by
  haveI : Algebra.IsIntegral A (integralClosure A Ω) := ⟨fun x => integralClosure.isIntegral x⟩
  refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain m ?_
  intro a ha
  have h0 : algebraMap A Ω a = 0 := congrArg Subtype.val (RingHom.mem_ker.mp ha)
  rw [hinj (h0.trans (map_zero _).symm)]
  exact m.zero_mem

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenAlg =====
section

/-!
# (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart

`genLift_reduce`: whenever the generic lift of `w` sends `z` into `B = integralClosure A Ω`, the
reduction mod `𝔓` is `w z` (transported by `quotEquiv`).
`genLift_comp`: for an `A`-algebra map `φ : P₁.Ring → P₃.Ring` of standard etale algebras,
`genLift (w₃ ∘ φ) = genLift w₃ ∘ φ`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

/-- A standard etale algebra is presented by its own pair. -/
def selfPres {A : Type u} [CommRing A] (P : StandardEtalePair A) :
    StandardEtalePresentation A P.Ring :=
  ⟨P, P.X, P.hasMap_X, by
    rw [StandardEtalePair.lift_X_left]
    exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩⟩

end RamanujanPetersson.EtCompact.SpecLift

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

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

/-- (C2d-iii-a) `psi` is natural in the etale neighbourhood. -/
theorem psi_map {V V' : (Spec (CommRingCat.of R)).Etale} {B B' : CommRingCat.{u}}
    (e : V.left ⟶ Spec B) (e' : V'.left ⟶ Spec B') (h : V ⟶ V') (φ : B' ⟶ B)
    (hc : e ≫ Spec.map φ = h.left ≫ e') (a : (geomPtAt t).point.fiber.obj V) :
    φ ≫ psi t e a = psi t e' ((geomPtAt t).point.fiber.map h a) := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map φ) (Spec.map_preimage _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hc).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (Spec.map_preimage
    (((geomPtAt t).liftOf ((geomPtAt t).point.fiber.map h a)).left ≫ e')).symm

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

/-- The ring map of a morphism of standard charts is an `R`-algebra map. -/
theorem chart_comm {P P₄ : StandardEtalePair R} (k : specE R P₄.Ring ⟶ specE R P.Ring) :
    CommRingCat.ofHom (algebraMap R P.Ring) ≫
      Spec.preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring)) =
      CommRingCat.ofHom (algebraMap R P₄.Ring) := by
  apply Spec.map_injective
  refine (Spec.map_comp _ _).trans ?_
  refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap R P.Ring))) (Spec.map_preimage _)).trans ?_
  exact MorphismProperty.Over.w k

end Chart

section Lift

end Lift

section Sp

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

end

-- ===== S4.Def_RP_EtCompact_SpGerm =====
section

/-!
# S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance

Generic part (any `R`, any point `t` with `Om t` algebraically closed, `s` a geometric point over `Spec R` with
`s.pt = Spec (algebraMap R s.Ω)`, `𝔓` a prime of `integralClosure R s.Ω` over `t`):

* `gl_fixed`, `genL_fixed`: an `R`-automorphism `σ` of `Ω` with `σ 𝔓 ⊆ 𝔓` fixes the generic lifts;
* `tau_w`: `Spec σ` is an automorphism of `s` over `Spec R`;
* `autHom_spHom`: `autHom (Spec σ) ≫ spHom = spHom` for such `σ`;
* `sheafFiber_spHom_fixed`: so the specialization map of stalks `F_t̄ → F_s` lands in the `σ`-invariants.

Instance (`A` a domain of finite type over `k = k̄`, `t` closed): `genS A = x̄0 ≫ gen A`, a prime `PP A t` over `t`,
`spT : genS ⟶ t̄` and `spEta : η̄ ⟶ t̄` (through `GPtIso.ptIso`), whose `sheafFiber` is `F_t̄ → F_η̄`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Fix

end Fix

section SpFix

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

/-- The generic geometric point `x̄0 ≫ gen A` of `Spec A`. -/
abbrev genS : GeomPt (Spec (CommRingCat.of A)) := (geomPtAt (x0 A)).map (gen A)

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_Kummer_Fix =====
section

/-!
# S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels

`pi1geo A K q` (automorphisms of `K_U` fixing every constant) has fixed field `⋃_k K(𝔽_{p^k}) ∩ K_U`
(infinite Galois correspondence on `K_U / K`):

* `fixed_iff_mem_constLevel`: `x ∈ K_U` is fixed by `π₁^geo` iff `x ∈ constLevel K p k` for some `k > 0`;
* `mem_rad_pi1geo_iff`: `α ∈ rad π₁^geo N` iff `α ^ N` lies in some constant level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh Polynomial

noncomputable section

/-- `y ^ b ^ n = y` implies `y ^ b ^ (n * j) = y`. -/
theorem pow_pow_mul_eq {L : Type*} [Monoid L] {y : L} {b n : ℕ} (h : y ^ b ^ n = y) (j : ℕ) :
    y ^ b ^ (n * j) = y := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

/-- Generic: an automorphism fixing a set fixes the field it generates. -/
theorem mem_fixingSubgroup_adjoin' {K E : Type*} [Field K] [Field E] [Algebra K E] {S : Set E}
    {σ : E ≃ₐ[K] E} (h : ∀ x ∈ S, σ x = x) : σ ∈ (IntermediateField.adjoin K S).fixingSubgroup := by
  have hle : IntermediateField.adjoin K S ≤
      IntermediateField.fixedField (_root_.fixingSubgroup (E ≃ₐ[K] E) S) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (_root_.mem_fixingSubgroup_iff _).1 hf x hx
  exact (IntermediateField.le_iff_le _ _).1 hle ((_root_.mem_fixingSubgroup_iff _).2 h)

section Fix

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The constants of `K_U` (of level `q`) generate an intermediate field of `K_U / K`. -/
def constFieldU (q : ℕ) : IntermediateField K (maxUnram A K) :=
  IntermediateField.adjoin K {x | IsConst q x}

theorem fixingSubgroup_constFieldU (q : ℕ) : (constFieldU A K q).fixingSubgroup = pi1geo A K q := by
  ext σ
  constructor
  · intro hσ
    rw [mem_pi1geo]
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff ..).1 hσ x (IntermediateField.subset_adjoin K _ hx)
  · intro hσ
    exact mem_fixingSubgroup_adjoin' fun x hx => (mem_pi1geo A K q σ).1 hσ x hx

end Fix

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrTower =====
section

/-!
# S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure

`IsUnramifiedSub A K L` asks that the inertia groups of `Gal(L/K)` on the integral closure of `A` in `L` vanish.
If `R → S → K` is a tower with `S` integral over `R`, the integral closures of `R` and `S` in `L` are the same
subring of `L` (as `Gal(L/K)`-rings), so `unramSet S K = unramSet R K` and `maxUnram S K = maxUnram R K`.
Applications: `maxUnram (Rfin 𝔽_q F) F = maxUnram 𝔽_q[X] F`, and for a covering function field `E` with full
constant field `k'` (L4a) `maxUnram (Rfin k' E) E = maxUnram 𝔽_q[X] E` (`k'[X]` is integral over `𝔽_q[X]`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism -/

section InertiaTransport

variable {G B B' : Type} [Group G] [CommRing B] [CommRing B'] [MulSemiringAction G B]
  [MulSemiringAction G B']

theorem inertia_eq_bot_of_equiv (f : B ≃+* B') (hf : ∀ (σ : G) (b : B), f (σ • b) = σ • f b)
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (Q' : Ideal B') (hQ' : Q'.IsPrime) :
    Q'.inertia G = ⊥ := by
  have hP : (Q'.comap f).IsPrime := Ideal.IsPrime.comap _
  rw [eq_bot_iff]
  intro σ hσ
  have hin : σ ∈ (Q'.comap f).inertia G := by
    intro y
    show f (σ • y - y) ∈ Q'
    rw [map_sub, hf]
    exact hσ (f y)
  rw [h _ hP] at hin
  exact hin

theorem inertia_eq_bot_iff_of_equiv (f : B ≃+* B') (hf : ∀ (σ : G) (b : B), f (σ • b) = σ • f b) :
    (∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) ↔
      (∀ Q' : Ideal B', Q'.IsPrime → Q'.inertia G = ⊥) := by
  refine ⟨inertia_eq_bot_of_equiv f hf, inertia_eq_bot_of_equiv f.symm ?_⟩
  intro σ b
  apply f.injective
  rw [hf, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end InertiaTransport

/-! ### Integral towers `R → S → K` give the same `K_U` -/

section Tower

variable (R S K : Type) [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra R K] [Algebra S K]
  [IsScalarTower R S K] [Algebra.IsIntegral R S]

theorem isScalarTower_sub (L : IntermediateField K (AlgebraicClosure K)) : IsScalarTower R S L :=
  IsScalarTower.of_algebraMap_eq fun r => by
    apply Subtype.ext
    show algebraMap R (AlgebraicClosure K) r = algebraMap S (AlgebraicClosure K) (algebraMap R S r)
    rw [IsScalarTower.algebraMap_apply R K (AlgebraicClosure K),
      IsScalarTower.algebraMap_apply S K (AlgebraicClosure K), ← IsScalarTower.algebraMap_apply R S K]

theorem isIntegral_iff_tower (L : IntermediateField K (AlgebraicClosure K)) (x : L) :
    IsIntegral S x ↔ IsIntegral R x := by
  have := isScalarTower_sub R S K L
  exact ⟨fun h => isIntegral_trans x h, fun h => h.tower_top⟩

end Tower

/-! ### Applications: `Rfin`, and `k'[X]` over `𝔽_q[X]` -/

section Apps

end Apps

end

end Lefschetz
end RamanujanPetersson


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

variable {G G' B B' : Type} [Group G] [Group G'] [CommRing B] [CommRing B'] [MulSemiringAction G B]
  [MulSemiringAction G' B']

theorem inertia_eq_bot_of_equiv₂ (f : B ≃+* B') (g : G ≃* G') (hf : ∀ (σ : G) (b : B), f (σ • b) = g σ • f b)
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (Q' : Ideal B') (hQ' : Q'.IsPrime) :
    Q'.inertia G' = ⊥ := by
  have hP : (Q'.comap f).IsPrime := Ideal.IsPrime.comap _
  rw [eq_bot_iff]
  intro σ' hσ'
  have hin : g.symm σ' ∈ (Q'.comap f).inertia G := by
    intro y
    show f (g.symm σ' • y - y) ∈ Q'
    rw [map_sub, hf, MulEquiv.apply_symm_apply]
    exact hσ' (f y)
  rw [h _ hP, Subgroup.mem_bot] at hin
  rw [Subgroup.mem_bot, ← g.apply_symm_apply σ', hin, map_one]

end InertiaTransport2

/-! ### `UnrIn` and its transport -/

section UnrIn

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- `L` is a finite Galois subextension of `Ω/K`, unramified over `A`. -/
def UnrIn (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
    (L : IntermediateField K Ω) : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧
    ∀ Q : Ideal (integralClosure A L), Q.IsPrime → Q.inertia (L ≃ₐ[K] L) = ⊥

theorem unramSet_eq_unrIn : unramSet A K = {L | UnrIn A K (AlgebraicClosure K) L} := rfl

variable {A K} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂] [Algebra A Ω₁]
  [Algebra A Ω₂] [IsScalarTower A K Ω₁] [IsScalarTower A K Ω₂]

theorem map_map_symm (ι : Ω₁ ≃ₐ[K] Ω₂) (L : IntermediateField K Ω₁) :
    (L.map (ι : Ω₁ →ₐ[K] Ω₂)).map (ι.symm : Ω₂ →ₐ[K] Ω₁) = L := by
  ext x
  simp only [IntermediateField.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨ι x, ⟨x, hx, rfl⟩, by simp⟩

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

end MemMax

end

end Lefschetz
end RamanujanPetersson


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

theorem ptMor_comp (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hσ : σ ≫ s.pt = t.pt)
    (σ' : Spec (CommRingCat.of w.Ω) ⟶ Spec (CommRingCat.of t.Ω)) (hσ' : σ' ≫ t.pt = w.pt) :
    ptMor t w σ' hσ' ≫ ptMor s t σ hσ =
      ptMor s w (σ' ≫ σ) (by rw [Category.assoc, hσ, hσ']) := by
  apply GrothendieckTopology.Point.hom_ext
  rw [GrothendieckTopology.Point.comp_hom]
  unfold ptMor
  dsimp only
  rw [← Functor.whiskerLeft_comp, ← Functor.map_comp, ← op_comp]
  have h : ((Over.homMk σ' hσ' : Over.mk w.pt ⟶ Over.mk t.pt) ≫
      (Over.homMk σ hσ : Over.mk t.pt ⟶ Over.mk s.pt)) =
      (Over.homMk (σ' ≫ σ) (by simp [hσ, hσ']) : Over.mk w.pt ⟶ Over.mk s.pt) :=
    Over.OverMorphism.ext rfl
  simp only [h]

variable (Λ : Type u) [CommRing Λ]

theorem stalkMor_congr {σ₁ σ₂ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)} (h : σ₁ = σ₂)
    (h₁ : σ₁ ≫ s.pt = t.pt) (h₂ : σ₂ ≫ s.pt = t.pt) : stalkMor s t σ₁ h₁ Λ = stalkMor s t σ₂ h₂ Λ := by
  subst h
  rfl

theorem stalkMor_comp (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hσ : σ ≫ s.pt = t.pt)
    (σ' : Spec (CommRingCat.of w.Ω) ⟶ Spec (CommRingCat.of t.Ω)) (hσ' : σ' ≫ t.pt = w.pt) :
    stalkMor s t σ hσ Λ ≫ stalkMor t w σ' hσ' Λ =
      stalkMor s w (σ' ≫ σ) (by rw [Category.assoc, hσ, hσ']) Λ := by
  unfold stalkMor
  rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptMor_comp]

end Pt

section Sq

end Sq

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B1_TwPair =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs

For a ring automorphism `τ` of `R` and a standard étale pair `P` over `R`:
* `twP τ P`: the pair with coefficients mapped by `τ`;
* `twE τ P : P.Ring ≃+* (twP τ P).Ring`, `τ`-semilinear (`twE_algebraMap`), `twE_X`;
* **`genLift_tw`**: the generic lift (EtCompact `genLift`) is transported by a `τ`-semilinear isomorphism of
  separably closed fields `τ̃ : Ω₂ ≃+* Ω₁`, a `τ`-semilinear map of residue fields `θ : κ₁ →+* κ₂` and primes
  `𝔓₂ = τ̃⁻¹ 𝔓₁`: `τ̃ (genLift 𝔓₂ (twP τ P) w₂ (twE c)) = genLift 𝔓₁ P w₁ c` when `w₂ ∘ twE = θ ∘ w₁`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtCompact.SpecLift

universe u

section Pair

variable {R : Type u} [CommRing R] (τ : R ≃+* R)

/-- The coefficient twist of a standard étale pair. -/
def twP (P : StandardEtalePair R) : StandardEtalePair R where
  f := P.f.map (τ : R →+* R)
  monic_f := P.monic_f.map _
  g := P.g.map (τ : R →+* R)
  cond := by
    obtain ⟨p₁, p₂, n, h⟩ := P.cond
    refine ⟨p₁.map (τ : R →+* R), p₂.map (τ : R →+* R), n, ?_⟩
    rw [Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, h,
      Polynomial.map_pow]

/-- The ring automorphism of `R[X][Y]` mapping all coefficients by `τ`. -/
def tw2 : Polynomial (Polynomial R) ≃+* Polynomial (Polynomial R) :=
  Polynomial.mapEquiv (Polynomial.mapEquiv τ)

theorem tw2_C (p : Polynomial R) : tw2 τ (C p) = C (p.map (τ : R →+* R)) := by
  simp [tw2]

theorem tw2_X : tw2 τ (X : Polynomial (Polynomial R)) = X := by
  simp [tw2]

theorem span_tw (P : StandardEtalePair R) :
    Ideal.span {C (twP τ P).f, X * C (twP τ P).g - 1} =
      (Ideal.span {C P.f, X * C P.g - 1}).map ((tw2 τ : Polynomial (Polynomial R) ≃+* _) :
        Polynomial (Polynomial R) →+* Polynomial (Polynomial R)) := by
  rw [Ideal.map_span, Set.image_pair]
  simp only [RingEquiv.coe_toRingHom, map_sub, map_mul, map_one, tw2_C, tw2_X]
  rfl

variable (P : StandardEtalePair R)

/-- **The `τ`-semilinear isomorphism** `P.Ring ≃+* (twP τ P).Ring`. -/
def twE : P.Ring ≃+* (twP τ P).Ring :=
  Ideal.quotientEquiv _ _ (tw2 τ) (span_tw τ P)

theorem twE_mk (p : Polynomial (Polynomial R)) :
    twE τ P (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (tw2 τ p) :=
  rfl

theorem twE_X : twE τ P P.X = (twP τ P).X := by
  change twE τ P (Ideal.Quotient.mk _ (C (X : Polynomial R))) = Ideal.Quotient.mk _ (C (X : Polynomial R))
  rw [twE_mk, tw2_C, Polynomial.map_X]

theorem twE_algebraMap (r : R) : twE τ P (algebraMap R P.Ring r) = algebraMap R (twP τ P).Ring (τ r) := by
  change twE τ P (Ideal.Quotient.mk _ (C (C r))) = Ideal.Quotient.mk _ (C (C (τ r)))
  rw [twE_mk, tw2_C, Polynomial.map_C]
  rfl

end Pair

section Lift

variable {R : Type u} [CommRing R] (τ : R ≃+* R) (P : StandardEtalePair R)
  {Ω₁ Ω₂ : Type*} [Field Ω₁] [Field Ω₂] [Algebra R Ω₁] [Algebra R Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (τt : Ω₂ ≃+* Ω₁) (hτt : ∀ r, τt (algebraMap R Ω₂ (τ r)) = algebraMap R Ω₁ r)

include hτt in
theorem isIntegral_tw {x : Ω₂} (hx : IsIntegral R x) : IsIntegral R (τt x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (τ.symm : R →+* R), hp.map _, ?_⟩
  have h1 : (algebraMap R Ω₁).comp (τ.symm : R →+* R) = (τt : Ω₂ →+* Ω₁).comp (algebraMap R Ω₂) := by
    ext r
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [← hτt (τ.symm r), RingEquiv.apply_symm_apply]
  have h2 := Polynomial.hom_eval₂ p (algebraMap R Ω₂) (τt : Ω₂ →+* Ω₁) x
  rw [hpx, map_zero] at h2
  rw [Polynomial.eval₂_map, h1]
  exact h2.symm

end Lift

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_B1_PrTw =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism

For `τ : R ≃+* R` and a `τ`-semilinear `τ̃ : Ω₂ ≃+* Ω₁` (`τ̃ (r • 1) = τ⁻¹ r • 1` in the form
`τ̃ (algebraMap (τ r)) = algebraMap r`):
* `twB : integralClosure R Ω₁ →+* integralClosure R Ω₂` (restriction of `τ̃⁻¹`), `twB_algebraMap`;
* `twIdeal 𝔓₂ := 𝔓₂.comap twB` (prime), with `mem_twIdeal_iff` (the hypothesis `h𝔓` of `genL_tw`);
* `ker_tw`: the residue-kernel condition `hker` transports along a `τ`-semilinear `θ : κ₁ →+* κ₂`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB1

universe u

variable {R : Type u} [CommRing R] (τ : R ≃+* R) {Ω₁ Ω₂ : Type*} [Field Ω₁] [Field Ω₂] [Algebra R Ω₁]
  [Algebra R Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (τt : Ω₂ ≃+* Ω₁) (hτt : ∀ r, τt (algebraMap R Ω₂ (τ r)) = algebraMap R Ω₁ r)

include hτt in
theorem symm_tw (r : R) : τt.symm (algebraMap R Ω₁ (τ.symm r)) = algebraMap R Ω₂ r := by
  rw [RingEquiv.symm_apply_eq, ← hτt (τ.symm r), RingEquiv.apply_symm_apply]

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_B1_GalTr =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime

`A` an integrally closed domain with fraction field `K`, `Ω/K` Galois (e.g. `Ω = K^sep`, infinite). With the Krull
topology on `Gal(Ω/K)` (profinite) and the restriction action on `B = integralClosure A Ω` (discrete), `A = B^G`, so
Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite` applies:
* **`exists_galB_conj`**: two primes `P`, `Q` of `B` over the same prime of `A` are conjugate by an
  `A`-automorphism `σ` of `Ω`: `b ∈ P ↔ galB σ b ∈ Q` (EtCompact SpecLift's `galB`).
Used to compare the specialization morphisms `spHom t s 𝔓` for different primes `𝔓` over a closed point `t`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open RamanujanPetersson.EtCompact.SpecLift IntermediateField

noncomputable section

section GalTr

variable (A K Ω : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

/-- The restriction action of `Gal(Ω/K)` on `B = integralClosure A Ω` (Mathlib's AKLB action). -/
abbrev galAct : MulSemiringAction Gal(Ω/K) (integralClosure A Ω) :=
  IsIntegralClosure.MulSemiringAction A K Ω (integralClosure A Ω)

omit [IsDomain A] [IsIntegrallyClosed A] in
theorem galAct_coe (g : Gal(Ω/K)) (b : integralClosure A Ω) :
    letI := galAct A K Ω
    ((g • b : integralClosure A Ω) : Ω) = g (b : Ω) :=
  algebraMap_galRestrict_apply (A := A) (K := K) (L := Ω) (B := integralClosure A Ω) g b

theorem galAct_invariant : letI := galAct A K Ω
    Algebra.IsInvariant A (integralClosure A Ω) Gal(Ω/K) := by
  letI := galAct A K Ω
  refine ⟨fun b hb => ?_⟩
  have hfix : ∀ g : Gal(Ω/K), g (b : Ω) = (b : Ω) := fun g => by
    rw [← galAct_coe, hb g]
  have hbot := (InfiniteGalois.mem_bot_iff_fixed (b : Ω)).2 hfix
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hbot
  have hint : IsIntegral A (algebraMap K Ω c) := hc ▸ b.2
  have hint' : IsIntegral A c :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K Ω) (algebraMap K Ω).injective).1 hint
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  refine ⟨a, Subtype.ext ?_⟩
  rw [← hc, ← IsScalarTower.algebraMap_apply]
  rfl

end GalTr

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_GalConj =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side

* `adAut t u ht : Aut_R(E) ≃* Aut_R(E)`, `g ↦ t g t⁻¹`, for a ring automorphism `t` of `E` that is semilinear over a
  ring automorphism `u` of `R` (`t ∘ algebraMap = algebraMap ∘ u`).
* For `s : K_U ≃+* K_U` semilinear over `τK : K ≃+* K` (e.g. `σ̃ = sigT φ`, which extends `Frob_K^m ⊗ id`):
  `adPi = adAut s τK` on `π₁(Spec A)`; **`sLift`**: an extension of `s` to `Ω = κ(η)^sep` along `genEmb`
  (`sLift_genEmb`), semilinear over `tauG = fracIso ∘ τK ∘ fracIso⁻¹` (`sLift_algebraMap`);
  `adGal = adAut sLift tauG` on `Gal(η)`, and **`genToPi1_adGal`**: `genToPi1 (adGal g) = adPi (genToPi1 g)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open EtSheaves EtSheaves.GenBr

noncomputable section

section AdAut

variable {R E : Type} [Field R] [Field E] [Algebra R E] (t : E ≃+* E) (u : R ≃+* R)
  (ht : ∀ c : R, t (algebraMap R E c) = algebraMap R E (u c))

include ht in
theorem symm_algebraMap_of_semilinear (c : R) : t.symm (algebraMap R E c) = algebraMap R E (u.symm c) := by
  rw [RingEquiv.symm_apply_eq, ht, RingEquiv.apply_symm_apply]

/-- `g ↦ t g t⁻¹` (underlying function). -/
def adAutFun (g : E ≃ₐ[R] E) : E ≃ₐ[R] E :=
  AlgEquiv.ofRingEquiv (f := t.symm.trans (g.toRingEquiv.trans t)) (fun c => by
    show t (g (t.symm (algebraMap R E c))) = algebraMap R E c
    rw [symm_algebraMap_of_semilinear t u ht, g.commutes, ht, RingEquiv.apply_symm_apply])

theorem adAutFun_apply (g : E ≃ₐ[R] E) (x : E) : adAutFun t u ht g x = t (g (t.symm x)) := rfl

/-- **Conjugation by a semilinear automorphism** `t`: `Aut_R(E) ≃* Aut_R(E)`, `g ↦ t g t⁻¹`. -/
def adAut : (E ≃ₐ[R] E) ≃* (E ≃ₐ[R] E) where
  toFun := adAutFun t u ht
  invFun := adAutFun t.symm u.symm (symm_algebraMap_of_semilinear t u ht)
  left_inv g := AlgEquiv.ext fun x => by
    rw [adAutFun_apply, adAutFun_apply, RingEquiv.symm_symm, RingEquiv.symm_apply_apply,
      RingEquiv.symm_apply_apply]
  right_inv g := AlgEquiv.ext fun x => by
    rw [adAutFun_apply, adAutFun_apply, RingEquiv.symm_symm, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
  map_mul' g h := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, adAutFun_apply, adAutFun_apply, adAutFun_apply, RingEquiv.symm_apply_apply]
    rfl

theorem adAut_apply (g : E ≃ₐ[R] E) (x : E) : adAut t u ht g x = t (g (t.symm x)) := rfl

theorem adAut_symm_apply (g : E ≃ₐ[R] E) (x : E) : (adAut t u ht).symm g x = t.symm (g (t x)) := rfl

end AdAut

section Gen

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))

/-- **`Ad(s)` on `π₁(Spec A)`**: `g ↦ s g s⁻¹` for `s` semilinear over `τK`. -/
abbrev adPi : Pi1 A K ≃* Pi1 A K := adAut s τK hs

omit [IsFractionRing A K] in
/-- `Ω = κ(η)^sep` is a separable closure of `K_U` for any embedding `j` that is `e`-semilinear on `K`. -/
theorem isSepClosure_of (j : maxUnram A K →+* SeparableClosure (genField A)) (e : K ≃+* genField A)
    (hj : ∀ c : K, j (algebraMap K (maxUnram A K) c) =
      algebraMap (genField A) (SeparableClosure (genField A)) (e c)) :
    @IsSepClosure (maxUnram A K) _ (SeparableClosure (genField A)) _ j.toAlgebra := by
  letI : Algebra (maxUnram A K) (SeparableClosure (genField A)) := j.toAlgebra
  letI : Algebra K (SeparableClosure (genField A)) := (j.comp (algebraMap K (maxUnram A K))).toAlgebra
  haveI : IsScalarTower K (maxUnram A K) (SeparableClosure (genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable K (SeparableClosure (genField A)) :=
    Algebra.IsSeparable.of_equiv_equiv (A₁ := genField A) (B₁ := SeparableClosure (genField A)) e.symm
      (RingEquiv.refl _) (RingHom.ext fun y => by
        show j (algebraMap K (maxUnram A K) (e.symm y)) = algebraMap (genField A) _ y
        rw [hj, RingEquiv.apply_symm_apply])
  exact ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K (maxUnram A K) _⟩

include hs in
theorem genEmb_s_algebraMap (c : K) :
    (genEmb A K).comp s.toRingHom (algebraMap K (maxUnram A K) c) =
      algebraMap (genField A) (SeparableClosure (genField A)) ((τK.trans (fracIso A K)) c) := by
  show genEmb A K (s (algebraMap K (maxUnram A K) c)) = _
  rw [hs, genEmb_algebraMap]
  rfl

/-- `Ω` over `K_U` through `genEmb` (local use only). -/
abbrev algE : Algebra (maxUnram A K) (SeparableClosure (genField A)) := (genEmb A K).toAlgebra

/-- `τK` transported to `κ(η)`. -/
def tauG : genField A ≃+* genField A := (fracIso A K).symm.trans (τK.trans (fracIso A K))

end Gen

end

end EtArithB1
end RamanujanPetersson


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

/-- The ring map `ι : A → Ω` of the geometric generic point `η̄`. -/
def iotaG : A →+* SeparableClosure (genField A) :=
  (algebraMap (genField A) (SeparableClosure (genField A))).comp (Plumb.toGen A)

omit [Field K] [Algebra A K] [IsFractionRing A K] in
theorem specMap_iotaG : Spec.map (CommRingCat.ofHom (iotaG A)) = (geomPtAt (genPt A)).pt := by
  letI := Plumb.genAlgA A
  have h : iotaG A = algebraMap A (SeparableClosure (genField A)) :=
    RingHom.ext fun a => (Plumb.genAlgA_apply A a).symm
  rw [h]
  exact Plumb.spec_algebraMap A

theorem iotaG_eq (a : A) : iotaG A a = genEmb A K (algebraMap K (maxUnram A K) (algebraMap A K a)) := by
  rw [genEmb_algebraMap, UnramMain.fracIso_algebraMap']
  rfl

omit [Field K] [Algebra A K] [IsFractionRing A K] in
theorem specMap_comp' {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : S →+* T) (g : R →+* S) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) = Spec.map (CommRingCat.ofHom (f.comp g)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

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


