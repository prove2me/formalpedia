-- Prove2me | Definitions.hex_16.hex_e6.Def_RPLib_FX_Lisse2D_087
-- name    : RPLib_FX_Lisse2D_087
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:02:24.453925+00:00
-- url     : https://prove2.me/theorems/16e66989-9426-53a5-ba3c-fa85fdd39f9c
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 087
-- statement:
--   File 087 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
--   * `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
--   * `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
--   * `S4.Def_RP_PicDescent_D4c`: S4-PicDescent, part D4c: conorm of divisors and the Galois action
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
--   * `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
--   * `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
--   * `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacLaw_GenDiv`: S4-JacLaw, file O9d (G3b GenDiv): divisors of sections with reduced zero sets, and the rank condition
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--   * `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
--   * `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
--   * `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
--   * `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
--   * `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
--   * `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
--   * `S4.Def_RP_ThetaCube_Reach`: S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`
--   * `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
--   * `S4.Def_RP_EtCompact_ParNec`: S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`
--   * `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_d5.hex_7b.Def_RPLib_FX_Lisse2D_082
import Definitions.hex_00.hex_d2.Def_RPLib_FX_Lisse2D_083
import Definitions.hex_19.hex_d7.Def_RPLib_FX_Lisse2D_084

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 087

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
* `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
* `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
* `S4.Def_RP_PicDescent_D4c`: S4-PicDescent, part D4c: conorm of divisors and the Galois action
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
* `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
* `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
* `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacLaw_GenDiv`: S4-JacLaw, file O9d (G3b GenDiv): divisors of sections with reduced zero sets, and the rank condition
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
* `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
* `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
* `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
* `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
* `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
* `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
* `S4.Def_RP_ThetaCube_Reach`: S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`
* `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
* `S4.Def_RP_EtCompact_ParNec`: S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`
* `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
-/

set_option autoImplicit false

-- ===== S3.RR_D =====
section

/-!
# Riemann-Roch, part D: the pole-divisor family and constant field extensions

For the separating element `x` with pole divisor `B`, `L(n B) = Rfin ∩ x ^ n Rinf`
(`mem_LF_poleB`). For a constant field extension `F' / L` of `F / Fq` (given in coordinates by an
`Fq`-basis `c` of `L`: the images of `c` form an `F`-basis of `F'`, both rings of integers are spanned
coordinatewise, and `x` is kept), `ℓ'(n B') = ℓ(n B)` for every `n`; hence `ℓ'(0) = ℓ(0)`,
`deg B' = deg B`, the genus is invariant (`IsConstExt.genusF_eq`) and a full constant field stays full.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

section PoleFamily

end PoleFamily

section ConstantFieldExtension

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (L : Type*) [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable (F' : Type*) [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

variable {Fq L}
variable {ι : Type*} [Fintype ι]

variable {F F'}
variable {c : Module.Basis ι Fq L}

/-- **Invariance of `ℓ` under constant field extension**: `ℓ'(D') = ℓ(D)` whenever `L'(D')` is
`L(D)` coordinatewise (`L'(D') = L ⊗ L(D)`). -/
theorem IsConstExt.ellF_eq (h : IsConstExt Fq F L F' c) {D : Places.Divisor Fq F}
    {D' : Places.Divisor L F'}
    (hD : ∀ f : ι → F, coordMap F F' c f ∈ LF L F' D' ↔ ∀ j, f j ∈ LF Fq F D) :
    ellF L F' D' = ellF Fq F D := by
  have := finiteDimensional_LF (Fq := Fq) (F := F) D
  have : Module.Finite Fq L := Module.Finite.of_finite
  have e1 := (LinearEquiv.ofBijective (h.psi hD) (h.psi_bijective hD)).finrank_eq
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Module.finrank_mul_finrank Fq L (LF L F' D'), ← Module.finrank_eq_card_basis c] at e1
  have hpos : 0 < Module.finrank Fq L := Module.finrank_pos
  exact (Nat.eq_of_mul_eq_mul_left hpos e1).symm

/-- `ℓ'(n B') = ℓ(n B)` for the pole divisors of `x` in the constant field extension. -/
theorem IsConstExt.ellF_poleB (h : IsConstExt Fq F L F' c) (n : ℕ) :
    ellF L F' (n • poleB L F') = ellF Fq F (n • poleB Fq F) :=
  h.ellF_eq (h.mem_LF_iff n)

end ConstantFieldExtension

end RamanujanPetersson.RR


end

-- ===== S3.SB_Upper =====
section

/-!
# S3-ZetaSB, D1: the Galois-twist upper bound

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`) and `F` with full constant field `Fq`:
* `exists_lift_tower` (U1): Frobenius-fixed points of `R` lift to `S` for a tower `R0 → R → S` with `S` free of
  finite rank over `R0`;
* `piInfR_mem`, `Cinf` (U2): every place over `x = ∞` contains `1/x`, so these places are finite in number;
  `Cinf` is the sum of their degrees;
* `numPoints_le_fixed_add` (U3): `N_m(F) ≤ #{w : Rfin F → L, Frob^m-fixed} + Cinf`;
* `card_Hs_eq` (U4): `|Gal(E/F)| = ℓ0 · |Gal(E/F) ⊓ ker constRes|`;
* `sum_twisted_H_eq` (U5): `Σ_{h ∈ Gal(E/F)} N(h) = |Gal(E/F)| · #{w fixed}`;
* `upper_bound_core` (U6): `N_m(F) ≤ q ^ m + (2 g_E + 1) q ^ (m/2) + Cinf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- (U3) `N_m(F) ≤ #{w : Rfin F → L, Frob^m-fixed} + C_∞` when `m ∣ [L : Fq]`. -/
theorem numPoints_le_fixed_add (p : ℕ) [Fact p.Prime] [CharP Fq p] (L : Type*) [Field L] [Algebra Fq L]
    [Finite L] [Fintype (Places.Rfin Fq F →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq F →ₐ[Fq] L)]
    {m : ℕ} (hm : m ≠ 0) (hL : m ∣ finrank Fq L) (φ : L →ₐ[Fq] L)
    (hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m)) :
    Places.numPoints Fq F m ≤
      (Finset.univ.filter fun w : Places.Rfin Fq F →ₐ[Fq] L => φ.comp w = w).card + Cinf Fq F := by
  classical
  haveI : NeZero m := ⟨hm⟩
  let Lm := FiniteField.Extension Fq p m
  letI : Fintype Lm := Fintype.ofFinite Lm
  obtain ⟨χ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := Fq) (K := Lm) (L := L)
    (by rw [FiniteField.finrank_extension]; exact hL)
  have hcard : Fintype.card Lm = Fintype.card Fq ^ m := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have h1 := Places.numPoints_eq_card_algHom Fq F Lm
  rw [FiniteField.finrank_extension] at h1
  rw [h1]
  refine Nat.add_le_add ?_ ?_
  · calc Nat.card (Places.Rfin Fq F →ₐ[Fq] Lm)
        ≤ Nat.card {w : Places.Rfin Fq F →ₐ[Fq] L // φ.comp w = w} := by
          refine Nat.card_le_card_of_injective (fun w => ⟨χ.comp w, AlgHom.ext fun a => ?_⟩) fun w w' h => ?_
          · rw [AlgHom.comp_apply, AlgHom.comp_apply, hφ, ← map_pow, ← hcard, FiniteField.pow_card]
          · exact AlgHom.ext fun a => (χ : Lm →+* L).injective
              (congrArg (fun u : {w : Places.Rfin Fq F →ₐ[Fq] L // φ.comp w = w} => u.1 a) h)
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [Places.card_algHom_eq_sum Fq Lm (T := (finite_infPlaces Fq F).toFinset) (fun P _ => mem_infPlaces P)]
    unfold Cinf
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Zeta_A =====
section

/-!
# S3-ZetaSB, O5 part A: effective divisors and the Newton identity

`A_n` = number of effective divisors of degree `n` (finite: they are supported on the places of degree `≤ n`).
Newton identity (the coefficientwise form of `t Z'(t) = Z(t) · Σ_m N_m t^m`):
`n A_n = Σ_{m=1}^n N_m A_{n-m}`, proved by the bijection `D ↦ D - k P` (no infinite products).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.ZetaSB

open Places

section Eff

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The effective divisors of degree `n`. -/
noncomputable def effDivs (n : ℕ) : Finset (Divisor Fq F) :=
  ((lowPlaces Fq F n).finsupp fun _ => Finset.Icc (0 : ℤ) n).filter fun D => Divisor.deg D = n

/-- `A_n`: the number of effective divisors of degree `n`. -/
noncomputable def numEff (n : ℕ) : ℕ := (effDivs Fq F n).card

variable {Fq F}

theorem mem_effDivs {n : ℕ} {D : Divisor Fq F} : D ∈ effDivs Fq F n ↔ 0 ≤ D ∧ Divisor.deg D = n := by
  classical
  rw [effDivs, Finset.mem_filter, Finset.mem_finsupp_iff]
  constructor
  · rintro ⟨⟨hsupp, hval⟩, hdeg⟩
    refine ⟨Finsupp.le_def.mpr fun P => ?_, hdeg⟩
    by_cases hP : P ∈ lowPlaces Fq F n
    · simpa using (Finset.mem_Icc.mp (hval P hP)).1
    · have : P ∉ D.support := fun h => hP (hsupp h)
      simp [Finsupp.notMem_support_iff.mp this]
  · rintro ⟨hD, hdeg⟩
    refine ⟨⟨fun P hP => ?_, fun P _ => ?_⟩, hdeg⟩
    · rw [mem_lowPlaces]
      have := deg_le_of_apply_ne hD (Finsupp.mem_support_iff.mp hP)
      rw [hdeg] at this
      exact_mod_cast this
    · rw [Finset.mem_Icc, ← hdeg]
      exact ⟨nonneg_apply hD P, apply_le_deg hD P⟩

theorem support_subset_lowPlaces {n : ℕ} {D : Divisor Fq F} (hD : D ∈ effDivs Fq F n) :
    D.support ⊆ lowPlaces Fq F n := by
  classical
  rw [effDivs, Finset.mem_filter, Finset.mem_finsupp_iff] at hD
  exact hD.1.1

/-- For `D ∈ Eff_n`: `n = Σ_{P, deg P ≤ n} Σ_{k=1}^n [k ≤ D(P)] deg P`. -/
theorem eq_sum_of_mem_effDivs {n : ℕ} {D : Divisor Fq F} (hD : D ∈ effDivs Fq F n) :
    n = ∑ P ∈ lowPlaces Fq F n, ∑ k ∈ Finset.Icc 1 n, if (k : ℤ) ≤ D P then P.deg else 0 := by
  classical
  have hsupp := support_subset_lowPlaces hD
  rw [mem_effDivs] at hD
  have hin : ∀ P, ∑ k ∈ Finset.Icc 1 n, (if (k : ℤ) ≤ D P then P.deg else 0) = (D P).toNat * P.deg := by
    intro P
    have h0 := nonneg_apply hD.1 P
    have hle : D P ≤ n := hD.2 ▸ apply_le_deg hD.1 P
    set a := (D P).toNat with ha
    have ha' : (a : ℤ) = D P := Int.toNat_of_nonneg h0
    have han : a ≤ n := by exact_mod_cast (ha' ▸ hle)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have : (Finset.Icc 1 n).filter (fun k : ℕ => (k : ℤ) ≤ D P) = Finset.Icc 1 a := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, ← ha']
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by exact_mod_cast h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans han⟩, by exact_mod_cast h2⟩
    rw [this, Nat.card_Icc]; omega
  rw [Finset.sum_congr rfl fun P _ => hin P]
  have key : ((∑ P ∈ lowPlaces Fq F n, (D P).toNat * P.deg : ℕ) : ℤ) = Divisor.deg D := by
    rw [deg_eq_sum_of_subset D hsupp]
    push_cast
    exact Finset.sum_congr rfl fun P _ => by rw [Int.toNat_of_nonneg (nonneg_apply hD.1 P)]
  have := hD.2
  rw [← key] at this
  exact_mod_cast this.symm

end Eff

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Zeta_B =====
section

/-!
# S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`

* `delta Fq F`: the least positive degree of a divisor; every divisor degree is a multiple of it, so
  `A_n = 0` unless `δ ∣ n` (`numEff_eq_zero_of_not_dvd`).
* `newton_delta`: the Newton identity compressed to multiples of `δ`.
* Divisor classes `Divisor ⧸ princ`. With full constant field (`constField Fq F = ⊥`), every class of degree
  `n ≥ 2g - 1` has `(q ^ (n + 1 - g) - 1) / (q - 1)` effective members and the number of such classes does not
  depend on `n ∈ δℕ`, whence `numEff_formula` : `(q - 1) A_n = h (q ^ (n + 1 - g) - 1)` and the linear recurrence
  `numEff_rec` : `A_{n+2δ} + q^δ A_n = (1 + q^δ) A_{n+δ}` for `δ ∣ n`, `n ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.ZetaSB

open Places RR

section Delta

end Delta

section Classes

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

variable [DecidableEq (Divisor Fq F ⧸ princ Fq F)]

variable (Fq F) in
/-- The number of divisor classes containing an effective divisor of degree `n`. -/
noncomputable def hcl (n : ℕ) : ℕ := ((effDivs Fq F n).image (cls Fq F)).card

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_PicDescent_C1 =====
section

/-!
# S4-PicDescent, part C1: the rings of a constant field extension are tensor products

For a constant field extension `F' / L` of `F / Fq` in the coordinates of `RR.IsConstExt`, the rings
of places are `Rfin L F' ≃ L ⊗[Fq] Rfin Fq F` and `Rinf L F' ≃ L ⊗[Fq] Rinf Fq F` (`tensorEquiv`, one
generic statement for both rings). Hence `B_1(F') = N_m(F)` with `m = [L : Fq]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial TensorProduct

namespace RamanujanPetersson.PicDescent

open Polynomial

section TensorIso

end TensorIso

section Instances

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (L : Type*) [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable (F' : Type*) [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}

variable {Fq F L F'}

variable (L' : Type*) [Field L'] [Algebra L L'] [Algebra Fq L'] [IsScalarTower Fq L L']

theorem numPoints_constExt_of [Finite L'] (h : RR.IsConstExt Fq F L F' c) :
    Places.numPoints L F' (Module.finrank L L') = Places.numPoints Fq F (Module.finrank Fq L') := by
  rw [Places.numPoints_eq_card_algHom L F' L', Places.numPoints_eq_card_algHom Fq F L',
    card_algHom_Rfin_constExt L' h, card_algHom_Rinf_constExt L' h]

/-- **`N_k(F') = N_{mk}(F)`** for a constant field extension `F' / L` of degree `m = [L : Fq]`. -/
theorem numPoints_constExt (h : RR.IsConstExt Fq F L F' c) {k : ℕ} (hk : k ≠ 0) :
    Places.numPoints L F' k = Places.numPoints Fq F (Module.finrank Fq L * k) := by
  have : Fact (ringChar L).Prime := ⟨CharP.char_is_prime L _⟩
  have : NeZero k := ⟨hk⟩
  let : Algebra Fq (FiniteField.Extension L (ringChar L) k) :=
    ((algebraMap L (FiniteField.Extension L (ringChar L) k)).comp (algebraMap Fq L)).toAlgebra
  have : IsScalarTower Fq L (FiniteField.Extension L (ringChar L) k) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 := numPoints_constExt_of (FiniteField.Extension L (ringChar L) k) h
  rwa [FiniteField.finrank_extension, ← Module.finrank_mul_finrank Fq L,
    FiniteField.finrank_extension] at h1

end Instances

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D4c =====
section

/-!
# S4-PicDescent, part D4c: conorm of divisors and the Galois action

For `h : RR.IsConstExt Fq F L F' c`:
* `conorm h : Divisor Fq F →+ Divisor L F'`, `conorm h D P' = D (P' ∩ F)`; `conorm_div` (`ι (div f) = div f'`),
  `deg_conorm` (`deg ι D = deg D`), `conorm_injective`.
* `actD h τ : Divisor L F' ≃+ Divisor L F'`, `(actD τ D) P' = D (τ⁻¹ P')`; `div_gal` (`div (gal τ f) = actD τ (div f)`),
  `actD_conorm` (conorms are invariant), `exists_conorm_eq` (invariant divisors are conorms).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Conorm

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
variable (h : RR.IsConstExt Fq F L F' c)

/-- **`ι (div f) = div f'`**. -/
theorem conorm_div (f : F) : conorm h (div f) = div (algebraMap F F' f) := by
  ext P'
  rw [conorm_apply, div_apply, div_apply, ord_contract]

/-- **`div (gal τ f) = actD τ (div f)`**. -/
theorem div_gal (τ : L ≃ₐ[Fq] L) (f : F') : div (gal h.linearIndependent h.span τ f) = actD h τ (div f) := by
  ext P'
  rw [actD_apply, div_apply, div_apply, ord_plE]

end Conorm

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D5 =====
section

/-!
# S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension

For `h : RR.IsConstExt Fq F L F' c` with `constField Fq F = ⊥`, `π = frobL Fq L` the ARITHMETIC Frobenius `x ↦ x ^ q`
of `L / Fq` (review R4), acting on `F' = L ⊗ F` by `frobF h = π ⊗ id`, on divisors by `actD h π` and on classes by
`actPic h π`:
* `conormPic h : Pic Fq F →+ Pic L F'`, `degPic_conormPic` (degree preserved), `actPic_conormPic` (image is fixed);
* `conormPic_injective` (Hilbert 90 for `L / Fq`, `hilbert90_cyclic`);
* `exists_conormPic_eq`: every `π`-fixed class comes from `F` (Hilbert 90 for `F' / F` plus surjectivity of the norm
  `L^× → Fq^×`, i.e. `Br(Fq) = 0`, `exists_pnorm_frob_eq`);
* **`picEquiv h hk : Pic Fq F ≃+ fixedPic h`** (`Pic(F) = Pic(F')^π`) and
  **`pic0Equiv h hk : Pic0 Fq F ≃+ (fixedPic h ⊓ Pic0 L F')`** (`Pic⁰(F) = Pic⁰(F')^π`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Toolkit

end Toolkit

section Frob

end Frob

section Descent

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
variable (h : RR.IsConstExt Fq F L F' c)

/-! ### Places and divisors -/

/-! ### The Frobenius on `F'` -/

theorem div_frobF (f : F') : (div (frobF h f) : Divisor L F') = actD h (frobL Fq L) (div f) :=
  div_gal h (frobL Fq L) f

/-! ### `Pic` -/

/-- **Conorm on classes** `Pic(F) → Pic(F')`. -/
noncomputable def conormPic : Pic Fq F →+ Pic L F' :=
  QuotientAddGroup.map (princ Fq F) (princ L F') (conorm h) (by
    rintro _ ⟨f, hf, rfl⟩
    rw [AddSubgroup.mem_comap]
    exact (mem_princ L F').2 ⟨algebraMap F F' f, (_root_.map_ne_zero _).2 hf, (conorm_div h f).symm⟩)

theorem conormPic_mk (D : Divisor Fq F) :
    conormPic h (QuotientAddGroup.mk D) = (QuotientAddGroup.mk (conorm h D) : Pic L F') := rfl

theorem degPic_conormPic (x : Pic Fq F) : degPic L F' (conormPic h x) = degPic Fq F x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [conormPic_mk, degPic_mk, degPic_mk, deg_conorm]

end Descent

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_C2 =====
section

/-!
# S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`

`F_n = Fc Fq F Ω n` over `L_n = Lc Fq Ω n` (`Ω` algebraically closed, `#L_n = q ^ n`).
* `numPoints_Fc`: `N_k(F_n) = N_{nk}(F)`.
* `classNumber_Fc`: for any multiset `c` with `N_m(F) = 1 + q^m - Σ c_i^m` (`m ≥ 1`),
  `#Pic⁰(F_n) = Π (1 - c_i ^ n)`.
* `Lpoly c n = Π (1 - c_i^n t)`, the `L`-polynomial of `F_n`; `classNumber_Fc_zeta`: with the zeta multiset of
  `F` (`|c_i| ≤ √q`, at most `2g` roots), `h_n = #Pic⁰(F_n) = L_n(1) = Π (1 - c_i ^ n)` for every `n ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Polynomial

section ClassNumber

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω] [IsAlgClosed Ω]

/-- `N_k(F_n) = N_{nk}(F)`. -/
theorem numPoints_Fc (hk : Places.constField Fq F = ⊥) (n : ℕ) [NeZero n] {k : ℕ} (hk0 : k ≠ 0) :
    Places.numPoints (Lc Fq Ω n) (Fc Fq F Ω n) k = Places.numPoints Fq F (n * k) := by
  rw [numPoints_constExt (isConstExt_Fc Fq F Ω hk n) hk0, finrank_Lc Fq Ω (NeZero.ne n)]

variable {Fq F}

/-- The point counts of `F_n` in terms of a multiset `c` describing those of `F`. -/
theorem numPoints_Fc_formula (hk : Places.constField Fq F = ⊥) (c : Multiset ℂ)
    (hc : ∀ m : ℕ, 1 ≤ m →
      (Places.numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum)
    (n : ℕ) [NeZero n] (m : ℕ) (hm : 1 ≤ m) :
    (Places.numPoints (Lc Fq Ω n) (Fc Fq F Ω n) m : ℂ) =
      1 + (Fintype.card (Lc Fq Ω n) : ℂ) ^ m - ((c.map (· ^ n)).map (· ^ m)).sum := by
  have e1 : c.map (· ^ (n * m)) = (c.map (· ^ n)).map (· ^ m) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => pow_mul z n m
  rw [numPoints_Fc Fq F Ω hk n (by omega),
    hc (n * m) (Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne n) (by omega))),
    card_Lc_fintype Fq Ω n, e1]
  push_cast
  ring

end ClassNumber

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_Frob =====
section

/-!
# S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`

* `geomFrobH1_mem_curveH1par`: the geometric Frobenius preserves `H¹_par`.
* `piBar_toBar`, `divN_frobF`, `psiAt_frobF`: the arithmetic Frobenius `π` on `Pic(X̄)` and `[div(a)/N]`.
* `frobLift_Fc`: an arithmetic Frobenius lift `φ ∈ π₁(U)` restricts to `frobF` on every constant level `F_m`.
* `Psi_frob`: `Ψ(φ α) = π Ψ(α)`.
* `exists_kummerPicEquiv_frob` (**K5e**): `Φ : H¹_par ≃+ Pic⁰(X̄)[N]` with `Φ[kchar α] = Ψ α` and
  `π (Φ (F x)) = q • Φ x` for the geometric Frobenius `F` (the `μ_N⁻¹` twist, review R4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial PicDescent Places

noncomputable section

section Generic

end Generic

section ParFrob

end ParFrob

section DivFrob

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
variable (h : RR.IsConstExt Fq F L F' c)

/-- `div(π f) / N = π (div(f) / N)`. -/
theorem divN_frobF (N : ℕ) (f : F') : divN L N (frobF h f) = actD h (frobL Fq L) (divN L N f) := by
  ext P
  have h1 : (Places.div (frobF h f) : Divisor L F') P = actD h (frobL Fq L) (Places.div f) P := by
    rw [div_frobF]
  rw [actD_apply] at h1
  rw [actD_apply, divN_apply, divN_apply, ← Places.div_apply, ← Places.div_apply, h1]

end DivFrob

section FrobPic

end FrobPic

section Curve

section PsiFrob

end PsiFrob

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_JacComplete_PlaceF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)

* `placeVal P : Valuation F ℤᵐ⁰` (the valuation of a place), `ord_eq_neg_log`;
* `placeVal_algebraMap` (trivial on `K^×`), `exists_placeVal_unif` (normalized);
* `placeVal_inl_x_le` / `one_lt_placeVal_inr_x`: finite places see `x` as integral, infinite ones as a pole;
* **`placeVal_injective`** and **`exists_placeVal_eq`**: the places of `F` are exactly the normalized discrete
  valuations of `F` trivial on `K^×` (independent of the coordinate `x`);
* **`placeEquiv σ`** for `σ : F ≃ₐ[K] F'` (two function-field structures): a bijection of places with
  `ord_placeEquiv : (placeEquiv σ P).ord (σ f) = P.ord f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Oinf piInf Rfin Rinf Place span_piInf_isMaximal mem_Oinf_iff')

section PlaceF

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

section Range

end Range

section Equiv

variable {F' : Type*} [Field F'] [Algebra K F'] [Algebra K[X] F'] [Algebra (RatFunc K) F']
  [IsScalarTower K[X] (RatFunc K) F'] [IsScalarTower K K[X] F'] [FunctionField K F']
  [Algebra.IsSeparable (RatFunc K) F']

/-- **Places do not depend on the function-field structure.** -/
noncomputable def placeEquiv (σ : F ≃ₐ[K] F') : Place K F ≃ Place K F' where
  toFun := placeMap σ
  invFun := placeMap σ.symm
  left_inv P := placeVal_injective <| by
    rw [placeVal_placeMap, placeVal_placeMap]
    ext f
    rw [Valuation.comap_apply, Valuation.comap_apply]
    have e : (σ.symm : F' →+* F) ((σ.symm.symm : F →+* F') f) = f := σ.symm_apply_apply f
    rw [e]
  right_inv P := placeVal_injective <| by
    rw [placeVal_placeMap, placeVal_placeMap]
    ext f
    rw [Valuation.comap_apply, Valuation.comap_apply]
    have e : (σ.symm.symm : F →+* F') ((σ.symm : F' →+* F) f) = f := σ.apply_symm_apply f
    rw [e]

@[simp] theorem placeEquiv_apply (σ : F ≃ₐ[K] F') (P : Place K F) : placeEquiv σ P = placeMap σ P := rfl

end Equiv

end PlaceF

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_GenF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)

* `ratHom K hh : K(X) →ₐ[K] F`, `X ↦ h` (`h` transcendental), `ratEquiv K hh : K(X) ≃+* K⟮h⟯`;
* bridge for the package coordinate `x`: `FiniteDimensional K⟮x⟯ F`, `Algebra.IsSeparable K⟮x⟯ F`;
* `GenF K F h`: a type synonym of `F` with the function-field package whose coordinate is `h`
  (`genAlg_apply`, `genAlg_X`, `FunctionField`, separability from `Algebra.IsSeparable K⟮h⟯ F`);
* `genEquiv`, `genPlace` (places of `F` and of `GenF K F h`, preserving `ord`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place)

section RatHom

end RatHom

section Bridge

end Bridge

section Gen

end Gen

section GenPlace

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]
variable (h : F) [Fact (Transcendental K h)] [FiniteDimensional K⟮h⟯ F] [Algebra.IsSeparable K⟮h⟯ F]

/-- The places of `F` and of the synonym `GenF K F h` agree. -/
noncomputable def genPlace : Place K F ≃ Place K (GenF K F h) := placeEquiv (genEquiv K F h)

end GenPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacRRFam_G =====
section

/-!
# Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`

`ballK K P n = {f | v_P f ≤ exp n}` as a `K`-subspace, with codimension
`cd (ballK P n) (ballK P (n+1)) = deg P = dim_K S/P` (`cd_ballK`, the dimension version of
S3's `relIndex_ballG`). The data `ffDataK K F` of a function field `F / K(x)` over an arbitrary
field `K` satisfies the local axioms `AxiomsK0` (`ffDataK_axioms0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section LocalIndexK

end LocalIndexK

/-! ### The data of a function field over an arbitrary field -/

section FunctionFieldK

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {K F}

variable (K F)

variable {K F}

/-- The local axioms hold for function fields over any field. -/
theorem ffDataK_axioms0 : (ffDataK K F).AxiomsK0 where
  nonempty := ⟨Sum.inr (PlacesK.nonempty_infPlace K F).some⟩
  deg_pos := PlacesK.Place.deg_pos
  localIndex := ffDataK_localIndex
  deg_div f hf := by rw [ffDataK_div, ffDataK_degD]; exact PlacesK.deg_div hf
  finite_L0 := ffDataK_finite_L0

end FunctionFieldK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_H =====
section

/-!
# Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (no finiteness, no perfectness),
`ffDataK K F` satisfies all axioms `AxiomsK` (`ffDataK_axioms`): the Riemann input uses the pole
divisor `B` of `x` and the pole divisor `C` of an integral basis (Fintype-free port of S3 `RR_C`).
Consequences: Riemann-Roch `riemannRochFK`, and for `constField K F = ⊥` (e.g. a geometrically
integral curve) `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1` (`ellFK_eq_of_deg`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section RiemannInputK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem poleBK_eq :
    poleBK K F = Finsupp.sumElim 0 (-(PlacesK.divS (Places.Rinf K F) (xF K F))) := by
  ext P
  have hv : ffv K F P (xF K F) ≠ 0 := (Valuation.ne_zero_iff _).2 xF_ne_zeroK
  rw [poleBK, Finsupp.sup_apply, Finsupp.neg_apply, Data.div_apply, ffDataK_v, neg_neg,
    Finsupp.coe_zero, Pi.zero_apply]
  rcases P with P | P
  · rw [Finsupp.sumElim_inl, Finsupp.coe_zero, Pi.zero_apply]
    exact sup_eq_right.2 ((log_nonpos_iff' hv).2 (ffv_xF_inlK P))
  · rw [Finsupp.sumElim_inr, Finsupp.neg_apply, PlacesK.divS_apply,
      sup_eq_left.2 ((log_nonneg_iff' hv).2 (one_le_ffv_xF_inrK P)), Places.ord, neg_neg]
    rfl

theorem degD_poleBK :
    (ffDataK K F).degD (poleBK K F) =
      Fintype.card (Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F)) := by
  rw [ffDataK_degD, poleBK_eq, PlacesK.Divisor.deg_sumElim, degS_zeroK, zero_add, ← zero_sub,
    PlacesK.degS_sub, degS_zeroK, zero_sub]
  have hsum := PlacesK.degS_fin_add_degS_inf (K := K) (xF_ne_zeroK (K := K) (F := F))
  have hxR : algebraMap K[X] (Places.Rfin K F) X ≠ 0 := fun h => xF_ne_zeroK (K := K) (F := F) (by
    rw [xF, IsScalarTower.algebraMap_apply K[X] (Places.Rfin K F) F, h, map_zero])
  have e : xF K F = algebraMap (Places.Rfin K F) F (algebraMap K[X] (Places.Rfin K F) X) :=
    IsScalarTower.algebraMap_apply _ _ _ _
  have hfin : Places.degS K (PlacesK.divS (Places.Rfin K F) (xF K F)) =
      Fintype.card (Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F)) := by
    rw [e, PlacesK.degS_fin hxR, ← PlacesK.norm_bridge_fin K F,
      Algebra.norm_algebraMap_of_basis (bas K F), RatFunc.intDegree_polynomial, natDegree_X_pow]
  omega

theorem ell_geK (m : ℕ) :
    Fintype.card (Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F)) * (m + 1) ≤
      (ffDataK K F).ell (m • poleBK K F + poleCK K F) := by
  have := Data.finite_LDK (ffDataK_axioms0 (K := K) (F := F)) (m • poleBK K F + poleCK K F)
  rw [← finrank_domK, Data.ell]
  exact LinearMap.finrank_le_finrank_of_injective (f := (Phi K F m).codRestrict _ (Phi_memK m))
    fun p q h => Phi_injectiveK m (congrArg Subtype.val h)

end RiemannInputK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_I =====
section

/-!
# Riemann-Roch over an arbitrary field, part I: the classical statements for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (e.g. `K = k(V)`, non-perfect and infinite):
`L(D)`, `ℓ(D) = dim_K L(D)`, the genus, canonical divisors; Riemann-Roch
`ℓ(D) - ℓ(W - D) = deg D + ℓ(0) - g`; and when the full constant field is `K` (`constField K F = ⊥`,
e.g. a geometrically integral curve over `K`): `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section ConcreteK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem finiteDimensional_LFK (D : Places.Divisor K F) : FiniteDimensional K (LFK K F D) :=
  Data.finite_LDK ffDataK_axioms0 D

/-! #### Full constant field `K` (`ℓ(0) = 1`), e.g. a geometrically integral curve over `K` -/

section FullConstantFieldK

end FullConstantFieldK

end ConcreteK

/-! ### The pole-divisor family and constant field extensions (port of S3 `RR_D` to any `K`) -/

section PoleFamilyK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem degD_poleBK_pos : 0 < (poleBK K F).deg := by
  have := (bas K F).index_nonempty
  have hpos : 0 < Fintype.card (Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F)) :=
    Fintype.card_pos
  rw [← ffDataK_degD, degD_poleBK]; exact_mod_cast hpos

end PoleFamilyK

section ConstantFieldExtensionK

end ConstantFieldExtensionK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacLaw_RRk =====
section

/-!
# S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`

* `IsInf H`: `H` vanishes at the finite places. `Linf H := L(H) ∩ B` as a `K`-subspace of `B`;
  `finrank_Linf` (`= ℓ(H)`, since `L(H) ⊆ B`), `finrank_Linf_eq` (`= deg H + 1 - g` for `deg H ≥ 2g - 1`).
* `mul_mem_Linf`, `poleDiv f = (-div f) ⊔ 0`, `mem_Linf_poleDiv`.
* `ExactPole s Pinf N`: `ord_P s = -N` at `Pinf` and `0` at the other infinite places. Then
  `s ∈ Linf (N • ptInf Pinf)`, `L(H) ∩ s B = s L(H - N Pinf)` (`mem_Linf_sub_of_mul`) and `dim_K B/(s) = N`
  (`finrank_quot_of_exactPole`, when `deg Pinf = 1`).
* `deg_eq_one`: over an algebraically closed `K` every place has degree one; `constField_eq_bot'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section RRk

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (K F) in
/-- `L(H) ∩ B` as a `K`-subspace of `B`. -/
noncomputable def Linf (H : Places.Divisor K F) : Submodule K (Places.Rfin K F) :=
  (LFK K F H).comap (incB K F).toLinearMap

theorem mem_Linf {H : Places.Divisor K F} {b : Places.Rfin K F} : b ∈ Linf K F H ↔ incB K F b ∈ LFK K F H :=
  Iff.rfl

theorem finrank_Linf {H : Places.Divisor K F} (hH : IsInf H) : finrank K (Linf K F H) = ellFK K F H := by
  let φ : Linf K F H →ₗ[K] LFK K F H :=
    ((incB K F).toLinearMap.domRestrict (Linf K F H)).codRestrict (LFK K F H) fun b => b.2
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => ?_, fun f => ?_⟩
    · have h' := congrArg Subtype.val h
      exact Subtype.ext (incB_injective h')
    obtain ⟨b, hb⟩ := exists_incB_eq hH f.2
    exact ⟨⟨b, show incB K F b ∈ LFK K F H from hb ▸ f.2⟩, Subtype.ext hb⟩
  exact (LinearEquiv.ofBijective φ hφ).finrank_eq

end RRk

section AlgClosed

end AlgClosed

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenDiv =====
section

/-!
# S4-JacLaw, file O9d (G3b GenDiv): divisors of sections with reduced zero sets, and the rank condition

* `div_of_card`: `s ≠ 0` with exact pole divisor `Hn` and a zero set `Z` of size `deg Hn` has
  `div s = Zdiv Z - Hn` (all zeros simple).
* `hrank_of_const`: if moreover `Z \ A` is nonspecial (`ℓ = 1`), every `t ∈ L(Hn) ∩ B` vanishing on `A` is a
  multiple of `s` (the `hrank` hypothesis of `exists_nuData`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section GenDiv

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {s : Places.Rfin K F} {Hn : Places.Divisor K F}

/-- **Divisor of a section with a full reduced zero set**: `div s = Zdiv Z - Hn`. -/
theorem div_of_card (hs0 : s ≠ 0) (hHn : IsInf Hn) (hs : ExactPoleH s Hn)
    {Z : Finset (Places.Rfin K F →ₐ[K] K)} (hZ : ∀ φ, φ ∈ Z ↔ φ s = 0) (hcard : (Z.card : ℤ) = Hn.deg) :
    PlacesK.div (incB K F s) = Zdiv Z - Hn := by
  have hnot : ∀ φ, φ ∉ Z → Places.cnt (ptP φ) s = 0 := fun φ hφ => by
    by_contra h
    exact hφ ((hZ φ).2 (mem_ptP.1 ((cnt_ne_zero_iff _ hs0).1 h)))
  have hpos : ∀ φ ∈ Z, Places.cnt (ptP φ) s ≠ 0 := fun φ hφ =>
    (cnt_ne_zero_iff _ hs0).2 (mem_ptP.2 ((hZ φ).1 hφ))
  have hT : (PlacesK.finite_cnt hs0).toFinset = Z.image ptP := by
    ext P
    obtain ⟨φ, rfl⟩ := exists_ptP P
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
    constructor
    · intro h
      exact ⟨φ, by_contra fun hφ => h (hnot φ hφ), rfl⟩
    · rintro ⟨ψ, hψ, e⟩
      rw [← e]
      exact hpos ψ hψ
  have hsum : ∑ φ ∈ Z, Places.cnt (ptP φ) s = Z.card := by
    have h1 := PlacesK.finrank_quot_span (K := K) hs0
    have h2 := finrank_quot_of_exactPoleH hs0 hHn hs
    rw [hT, Finset.sum_image (fun a _ b _ e => ptP_injective e)] at h1
    simp only [deg_eq_one, mul_one] at h1
    have h3 : ((∑ φ ∈ Z, Places.cnt (ptP φ) s : ℕ) : ℤ) = Z.card := by rw [← h1, h2, ← hcard]
    exact_mod_cast h3
  have hone : ∀ φ ∈ Z, Places.cnt (ptP φ) s = 1 := by
    intro φ hφ
    by_contra hne
    have hlt : 1 < Places.cnt (ptP φ) s := by have := hpos φ hφ; omega
    have := Finset.sum_lt_sum (f := fun _ => 1) (g := fun ψ => Places.cnt (ptP ψ) s)
      (s := Z) (fun ψ hψ => Nat.one_le_iff_ne_zero.2 (hpos ψ hψ)) ⟨φ, hφ, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, hsum] at this
    exact lt_irrefl _ this
  ext (P | P)
  · obtain ⟨φ, rfl⟩ := exists_ptP P
    have e1 : PlacesK.div (incB K F s) (Sum.inl (ptP φ)) = Places.ord (ptP φ) (incB K F s) :=
      PlacesK.div_apply _ _
    rw [e1, incB_apply, PlacesK.ord_algebraMap _ hs0, Finsupp.coe_sub, Pi.sub_apply, Zdiv_inl_ptP, hHn (ptP φ)]
    split_ifs with h
    · rw [hone φ h]; simp
    · rw [hnot φ h]; simp
  · have e1 : PlacesK.div (incB K F s) (Sum.inr P) = Places.ord P (incB K F s) :=
      PlacesK.div_apply _ _
    rw [e1, Finsupp.coe_sub, Pi.sub_apply, Zdiv_inr, hs P]
    simp

end GenDiv

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_AJCo =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`

`X1 K F = SymX K x 1` (`x = algebraMap K[X] F X`): the charts `Spec Sym¹ B_A` glued (JacSymB).
* `diag1 : B →ₐ Sym¹ B` (the single tensor factor) and its naturality `symMap_diag1`;
* `isReduced_X1`; `plA A θ`, the center of a `K`-point `θ` of `B_A` (`isCenter_plA`, `plA_restrict`);
* `chartAJ P0 A : chart A ⟶ J` (`Rfin (SynF c) ≅ B_{c} ⊆ B_A → Sym¹ B_A`, then `ajChart P0 c`), value `chartAJ_kpt`;
* **`ajX1 P0 : X1 K F ⟶ J`** glued (`JacChunk.glueY`); `ajX1_over`, **`ajX1_apply`**: the value at the closed
  point `colimit.ι A (kpt ψ)` is `ajPt P0 (plA A (ψ.comp diag1))` (class `[Q] - [P0]`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
-- the instance diamonds on the nested localizations need nested synthPending (diagnostics, session 20)
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Diag

end Diag

section AJ1

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The chart `A` of `X1`, `Spec Sym¹ B_A`. -/
noncomputable abbrev cht (A : (ChartIdx K)ᵒᵖ) : Scheme.{u} :=
  Spec (.of (SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1))

instance isReduced_cht (A : (ChartIdx K)ᵒᵖ) : IsReduced (cht K F A) := by
  show IsReduced (Spec (CommRingCat.of (SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1)))
  infer_instance

end AJ1

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_Proper =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**

Route AJ (NOTES, session 6 decision): the Abel-Jacobi map `ajX1 P0 : X1 = Sym¹ X ⟶ J` (AJCo) gives
`Φ_n : X1^n ⟶ J`, `(Q_1, …, Q_n) ↦ Σ ([Q_i] - [P0])` (products in `Over (Spec K)`, hom-group law of `J`).
* `exists_inl`, `exists_plc`, `exists_chartPt`: every place of `F` is the center of a `K`-point of a chart of `X1`;
* `X1O`, `ιO`, `ajO P0 : X1O ⟶ J`, `exists_kX1`: every `ajK P0 Q` is the image of a `K`-point of `X1`;
* `PP n = X1^n` (`isProper_PP`), `PhiN P0 n : PP n ⟶ J`, `exists_pt`: the value `Σ ajCls P0 (t i)` is attained;
* `surjective_PhiN`: `Φ_g` is surjective (closed image, contains every closed point by `exists_eff_rep`, `J` Jacobson);
* **`isProper_Jac : IsProper (Jac K F).hom`** (`UniversallyClosed.of_comp_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Proper

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isProper_PP (n : ℕ) : IsProper (PP K F n).hom := by
  induction n with
  | zero =>
    show IsProper (𝟙 (Spec (.of K)))
    infer_instance
  | succ n ih =>
    haveI : IsProper (toSpecK K (algebraMap K[X] F X) 1) := inferInstance
    show IsProper (pullback.fst (PP K F n).hom (toSpecK K (algebraMap K[X] F X) 1) ≫ (PP K F n).hom)
    infer_instance

end Proper

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_Def =====
section

/-!
# Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)

* `irreducibleSpace_X1`, `isIntegral_X1`: the curve `X1 = Sym¹ X` is integral (its charts are domains and pairwise meet);
* `isIntegral_PP n`: `X1^n` is integral (`IntersectA.isIntegral_pullback`);
* `W P0 := Φ_{g-1}(X1^{g-1}) ⊆ J` (`isClosed_W`, `isIrreducible_W`), `zTheta P0` its generic point;
* `Theta P0 : AlgebraicCycle J ℤ`, the prime cycle `[W_{g-1}]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Def

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isIntegral_cht (A : (ChartIdx K)ᵒᵖ) : IsIntegral (cht K F A) := by
  show IsIntegral (Spec (CommRingCat.of (SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1)))
  infer_instance

end Def

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_PlusJ =====
section

/-!
# Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula

For `g` points `a_i` of `Rfin` and a slot `i0`, `plusR = plusMap inclR a i0 : Sym^g Rfin → R1`; with `h = plusR(u0)`
and `R2 = R1[1/h]` it induces **`lawMapPlus : LawRing → R2`**, whose `K`-points have class
`[P] + [E] - [Θ]` (`psiJ_lawMapPlus`), `P` the point of `Rfin` under `x`, `E = Σ_{i ≠ i0} a_i` (`plusE`).
Also: the center of a `K`-point `y` of `R1` restricted to `B_{c0}` is the finite place of `y|Rfin` (`isCenter_R1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.RR

universe u

section PlusJ

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

variable [IsAlgClosed K]

variable (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

/-- The plus-curve on `R1`. -/
noncomputable abbrev plusR : SymRing K (Rfin K F) (genusFK K F) →ₐ[K] R1 F c0 := plusMap (inclR c0) a i0

/-- `E = Σ_{i ≠ i0} [a_i]`. -/
noncomputable def plusE : Places.Divisor K F :=
  ∑ i ∈ Finset.univ.erase i0, Finsupp.single (Sum.inl (ptP (a i))) 1

end PlusJ

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve3 =====
section

/-!
# Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)

* `div_pow_of_div`, `le_ell_single`: if `div f = [Q'] - [Q]` with `Q ≠ Q'` then `ℓ(n[Q]) ≥ n + 1` for all `n`;
* **`eq_of_clsK_single`** (Abel for one point, `g ≥ 1`): `[Q] ~ [Q'] ⇒ Q = Q'`; `ajK_injective`;
* `kPl_kptO_plusX`: the place of the plus-curve point at `x` is `ptR2 x`; `kPl_chart`: the place of a chart point;
* **`exists_chart0`**: every `K`-point `q` of `X1` lies in a chart `{c0}`, at a point centered at `kPl q`;
  `xcR_ne_of_isCenter`: then `x - c0` does not vanish at that place;
* **`eq_iota2`**: if `ptR2 x` is the place of `q` (chart `{c0}` from `exists_chart0`), then `q = ι2 (kpt x)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Abel

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem div_pow_of_div {f : F} (hf : f ≠ 0) {Q Q' : Place K F}
    (hd : (PlacesK.div f : Places.Divisor K F) = -Finsupp.single Q 1 + Finsupp.single Q' 1) (n : ℕ) :
    (PlacesK.div (f ^ n) : Places.Divisor K F) = Finsupp.single Q' (n : ℤ) - Finsupp.single Q (n : ℤ) := by
  induction n with
  | zero => rw [pow_zero, divK_one, Nat.cast_zero, Finsupp.single_zero, Finsupp.single_zero, sub_self]
  | succ n ih =>
    rw [pow_succ, PlacesK.div_mul (pow_ne_zero n hf) hf, ih, hd]
    push_cast
    rw [Finsupp.single_add, Finsupp.single_add]
    abel

end Abel

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Geom

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve4 =====
section

/-!
# Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))

* `exists_of_Zdiv_pos`: a place in the support of `Zdiv S` is a point of `S`;
* `exists_mem_X0`: if `ℓ(W0 - G + 2[v]) = 1` and that class contains the reduced divisor `Zdiv S`, then `v ∈ S`;
* `exists_R2pt`: a point `φ` of an `X0` point with `φ(x - c0) ≠ 0` is `ptR2 x` for a `K`-point `x` of a plus chart;
* `Zdiv_image_eq`, `eq_cE`: class bookkeeping (`e = cE · c_φ⁻¹`);
* **`Dc_eq_one`**: for `e` of class `[W0 - G] - (g-2)[P0]` and `q` with `1 ≤ G (kPl q)`, `D_e` is `1` at `q`
  (hypotheses: `ℓ(W0 - G + 2[kPl q]) = 1`, an `X0` point in that class, `f_e` avoids `Θ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Curve4

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical

theorem Zdiv_image_eq (t : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (ht : Function.Injective t)
    (i0 : Fin (genusFK K F)) :
    Zdiv (Finset.univ.image t) = Finsupp.single (Sum.inl (ptP (t i0))) 1 + plusE t i0 := by
  rw [Zdiv, Finset.sum_image (fun i _ j _ h => ht h), ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), plusE]

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Geom

end Curve4

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Lines =====
section

/-!
# S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection

For objects `W`, `C` over `Spec K` (`K` a field):
* `isOpenMap_fst`: the projection `W ⊗ C ⟶ W` is open (Mathlib: every morphism to `Spec K` is universally open);
* `cline W C w : C ⟶ W ⊗ C`, `c ↦ (w, c)` for a `K`-point `w` of `W`; `isPullback_cline`: it is the fibre of the
  projection over `w`; **`mem_range_cline`**: every point of `W ⊗ C` over `w` lies on it.
For `PP n = X1^n` (unit JacComplete):
* `line n i p : X1 ⟶ X1^n`, the `i`-th coordinate line through the `K`-point `p`; `line_val`: it passes through `p`;
  `line_castSucc_fst`: projecting a line of `X1^(n+1)` in a direction `< n` gives a line of `X1^n`;
  `mem_range_line_last`: the fibre of `X1^(n+1) ⟶ X1^n` through `p` is the last line through `p`;
* `exists_kpt_of_closed`: every closed point of `X1^n` is the value of a `K`-point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacComplete
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

universe u

section CLine

end CLine

section Lines

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Every closed point of `X1^n` is the value of a `K`-point.** -/
theorem exists_kpt_of_closed (n : ℕ) {z : (PP K F n).left} (hz : IsClosed {z}) :
    ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n, p.left (IsLocalRing.closedPoint K) = z :=
  ⟨Over.homMk (pointOfClosedPoint (PP K F n).hom z hz) (pointOfClosedPoint_comp _ _ _),
    pointOfClosedPoint_apply (PP K F n).hom z hz _⟩

end Lines

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Reach =====
section

/-!
# S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`

**`reach`**: let `Z ⊆ X1^n` be closed and irreducible and `U` open with `Z ∩ U ≠ ∅`. If for every `K`-point `p`
with `p ∈ Z ∩ U` every coordinate line through `p` lies in `Z`, then `Z = X1^n`.
Proof by induction, `X1^(n+1) = X1^n ⊗ X1` with the open projection `π`: the fibre of `π` through a closed point
of `Z ∩ U` is the last line through it (`mem_range_line_last`), so `Z = π⁻¹(closure (π (Z ∩ U ∩ closed)))` (open
map + Jacobson); the image satisfies the hypothesis on `X1^n` (the other lines project to lines).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

universe u

section Reach

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

lemma isClosed_kpt (n : ℕ) (q : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) :
    IsClosed ({q.left (IsLocalRing.closedPoint K)} : Set (PP K F n).left) :=
  (pointEquivClosedPoint (PP K F n).hom ⟨q.left, Over.w q⟩).2

end Reach

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Ord =====
section

/-!
# S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders

* `val_chart_algebraMap`: on a singleton chart, the stalk valuation at `kpt ψ0` is `≤ 1` on the chart ring
  and `< 1` exactly on `ker ψ0`;
* `ord_chart_kpt`: `ord_{kpt ψ0} h = P.ord (psiA h)` for the center `P` of `ψ0`;
* **`ord_kpt`**: `ord_{q} g = (kPl q).ord (PsiX g)`; `ord_phiX_kpt`; `ord_genericPoint_X1 = 0`;
* `isClosed_of_coheight_X1`; **`eq_of_kpt_X1`**: Weil divisors on `X1` agree if they agree at `K`-points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.JacLaw RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Ord

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isLocallyNoetherian_cht_single (c : K) : IsLocallyNoetherian (cht K F (Ac K c)) :=
  (inferInstance : IsLocallyNoetherian (Spec (.of (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1))))

end Ord

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_EtCompact_ParNec =====
section

/-!
# S4-EtCompact, (c) T7d: necessity -- `H¹(P¹, j_* G)` lands in `H¹_par`

* `shortExact_endMod`, **`extClass_endMod`** (generic abelian): changing the ends of a short exact sequence by
  isomorphisms `a : X₁ ≅ B₁`, `b : X₃ ≅ B₃` changes its class by `mk₀ b⁻¹ ∘ - ∘ mk₀ a`;
* **`h1Equiv_resPush_mem`**: for `j : Spec A ⟶ P¹` open and `G` lisse on `Spec A`, the image of
  `e ∈ H¹(P¹, j_* G)` in `H¹_cont(π₁, G_η̄)` (via `resPush` and `h1Equiv`) is unramified at every boundary point:
  it lies in `H1par (fibRep G) ⊤ (s ↦ inertP1 K j s)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParNec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact

section Gen

universe w v u

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **(T7d) Necessity**: classes coming from `H¹(P¹, j_* G)` are unramified at the boundary. -/
theorem h1Equiv_resPush_mem {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    (e : H Λ ((push j Λ).obj G) 1) :
    h1Equiv A K hG (ParInj.resPush j G e) ∈ CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
      (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1) := by
  obtain ⟨s0, rfl⟩ := exists_extClass_eq e
  have hS := pbSES_shortExact s0
  have hSU := shortExact_endMod (hS.map_of_exact (res j Λ)) (B₁ := G)
    (B₃ := unitSh Λ (Spec (CommRingCat.of A))) ((asIso (resAdj j Λ).counit).app G) (resUnitIsoOf (Λ := Λ) j)
  have hcls : ParInj.resPush j G (pbSES_shortExact s0).extClass = hSU.extClass := by
    rw [ParInj.resPush_apply, ParInj.resH_apply, Ext.mapExactFunctor_extClass]
    exact extClass_endMod (hS.map_of_exact (res j Λ)) (B₁ := G)
      (B₃ := unitSh Λ (Spec (CommRingCat.of A))) ((asIso (resAdj j Λ).counit).app G) (resUnitIsoOf (Λ := Λ) j)
  have hP : IsLisse Λ ((res j Λ).obj (pbSES s0).X₂) := isLisse_of_ext hG hSU
  have hep : Epi (((geomPtAt (genPt A)).stalkF Λ).map
      ((res j Λ).map (pbSES s0).g ≫ (resUnitIsoOf (Λ := Λ) j).hom)) :=
    (epi_iff_stalk Λ _).1 hSU.epi_g (genPt A)
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective _).1 hep (oneStalk Λ (genPt A))
  have hR := isRepExt_fibRep A K hG hP hSU
  have hc := isCocycle_extCocycle hR w
  have hcl : IsLocallyConstant (extCocycle hR w) := by
    refine isLocallyConstant_of_rep A K _ (EssSurj.isOpen_ker_fibRep A K _ hP) _ fun τ τ' h => ?_
    apply hR.inj
    rw [i_extCocycle, i_extCocycle, h]
  have hk : (hSU.extClass : H Λ G 1) = kappa A K hG (extCocycle hR w) hc hcl :=
    kappa_eq A K hG hc hcl hSU (w := w) ⟨hw, fun σ =>
      (congrArg (· - w) (LinearMap.congr_fun (EssSurj.fibRep_genToPi1 A K _ hP σ) w)).symm.trans
        (i_extCocycle hR w _).symm⟩
  let z : CurveCoh.Z1 (EssSurj.fibRep A K G hG) ⊤ := ⟨fun g => extCocycle hR w g.1, (CurveCoh.mem_Z1 _ _ _).2
    ⟨hcl.comp_continuous continuous_subtype_val, fun g h => hc g.1 h.1⟩⟩
  have h2 : (h1Equiv A K hG).symm (CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ z) =
      ParInj.resPush j G (pbSES_shortExact s0).extClass := by
    rw [h1Equiv_symm_mk, kappaZ_apply, hcls, hk]
    exact kappa_congr A K hG _ _ _ _ (funext fun _ => rfl)
  rw [← h2, AddEquiv.apply_symm_apply]
  have hEpi : Epi (pbSES s0).g := hS.epi_g
  refine Submodule.mem_map.2 ⟨z, ⟨z.2, fun s => ?_⟩, rfl⟩
  obtain ⟨w', hw'I, hw'1⟩ := FixLift.exists_fixed_lift j s.1 (PushStk.isClosed_of_not_mem_range j s.1 s.2) K
    (pbSES s0).g hP (resUnitIsoOf (Λ := Λ) j)
  obtain ⟨b, hb⟩ := ParCoc.extCocycle_cobdry_of_fixed hR w w'
    (congrArg (unitCoord Λ (genPt A)) (hw'1.trans hw.symm)) (Inert.inertP1 K j s.1) (fun τ hτ => hw'I τ hτ)
  exact ⟨b, fun g hg => hb g.1 hg⟩

end P1

end RamanujanPetersson.EtCompact.ParNec

end

end

-- ===== S4.Def_RP_Lefschetz_ChartE =====
section

/-!
# S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`

`K` is a function field over `𝔽_q` (S3-Places coordinates), `E ⊆ K_U` a finite subextension inside `K̄`,
`k' = Kc 𝔽_q E` its full constant field. CP4 for `E` lives on `K_U(E) = maxUnram (R_fin(k', E)) E` (inside `Ē`)
and `π₁(E) = Pi1 (R_fin(k', E)) E`; the base lives on `maxUnram (R_fin(𝔽_q, K)) K` (inside `K̄`).
* `uE : K_U(E) ≃+* K_U` with values `ι_E` (`uE_val`);
* `thetaE : π₁(E) →* π₁(U)` (= `pi1Congr ∘ theta ∘ pi1Kc`; equivariance `uE (σ y) = thetaE σ (uE y)` is part 2);
* the tower `O_∞ → R_∞(K) → K_U` and `IsIntegral R_∞(K) x ↔ IsIntegral O_∞ (x : K̄)` (`isIntegral_chartK_iff`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ChartE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

include hE in
theorem mem_uE (y : maxUnram (Rfin (Kc Fq E) E) E) :
    ιE K E (y : AlgebraicClosure E) ∈ maxUnram (Rfin Fq K) K := by
  have key : ∀ z : AlgebraicClosure E, z ∈ maxUnram (Rfin (Kc Fq E) E) E → z ∈ maxUnram Fq[X] E := by
    intro z hz
    rwa [maxUnram_rfin_Kc Fq E] at hz
  have h1 : (y : AlgebraicClosure E) ∈ maxUnram Fq[X] E := key _ y.2
  rw [maxUnram_rfin Fq K]
  exact (mem_maxUnram_iff_of_sub Fq[X] K E hE (ιE K E) _).1 h1

/-! ### The chart of `K` over `∞` in terms of `O_∞(𝔽_q)` -/

end ChartE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtE =====
section

/-!
# S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count

* `mem_range_thetaE_iff_fix`: `range thetaE` = the automorphisms of `K_U` fixing `E` pointwise;
* `resPt_mem_fix_iff`: `resPt x ∈ Gal(L/E) ↔ x` fixes `E`;
* `rfixE`: the `Gal(L/E)`-invariants of the integral closure of `R_fin` in `L`; `rfixEquiv : R_E ≃+* rfixE`;
* `kcInc`, `toStar`, `kappaE`: the constants of `E` in `K_U`, in `kStar`, in `rfixE`;
* `frob_apply_kStar`: a normalized Frobenius acts on `kStar` as `x ↦ x^Q`;
* `hGH_ptE`, `hcond_ptE`, `hRpG_ptE`, `hRpD_ptE`: the hypotheses of `card_fixed_blk_lift`;
* `card_pt_blk`: the `k_E`-points of `R_E` over a point `u` of `U` = `#{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {K}

section RFix

variable {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L)

/-- **`R_E ≃ (R_L)^{Gal(L/E)}`**. -/
def rfixEquiv [FiniteDimensional K E] [Algebra.IsSeparable K E] [FiniteDimensional K L] [IsGalois K L] :
    Rfin (Kc Fq E) E ≃+* rfixE Fq hEL :=
  (rfinKcEquiv Fq E).trans
    (RingEquiv.ofBijective (rfixMap Fq hEL) ⟨rfixMap_injective Fq hEL, rfixMap_surjective Fq hEL⟩)

end RFix

section Hyp

end Hyp

end PtE

end

end Lefschetz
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

set_option synthInstance.maxHeartbeats 400000 in
/-- **`I_∞` for `A¹`**: `σ ∈ inertP1 FK (chartA1 k) ∞ ↔ rA1 σ ∈ I(primeA1)`. -/
theorem mem_inertP1_A1_iff (σ : Pi1 k[X] FK) :
    σ ∈ inertP1 FK (chartA1 k) (P1.infPt k) ↔ rA1 p Fq k FK σ ∈ inertiaP (primeA1 p Fq k FK) :=
  mem_inertP1_inf_iff FK (chartA1 k) Fq (iotaR p Fq k FK) (hgenA p Fq k FK) (hevA p Fq k FK)
    (hrA1 p Fq k FK) σ

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- **PI1-CMP for `A¹` at the `R_fin` level**: `π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`. -/
def cmpR : Pi1 k[X] FK ≃ₜ* pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) :=
  (cmpA1 p Fq k FK).trans (geoCongr Fq)

theorem coe_cmpR (σ : Pi1 k[X] FK) :
    ((cmpR p Fq k FK σ : _) : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) = rA1 p Fq k FK σ := rfl

/-- `φ = subtype ∘ cmpR : π₁(k[X], FK) →* π₁(R_fin, 𝔽_q(T))`. -/
def phiG : Pi1 k[X] FK →* Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) :=
  (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).subtype.comp
    (cmpR p Fq k FK).toMulEquiv.toMonoidHom

theorem phiG_apply (σ : Pi1 k[X] FK) : phiG p Fq k FK σ = rA1 p Fq k FK σ := rfl

/-- `⊤ ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`, `g ↦ cmpR g`. -/
def eTop : (⊤ : Subgroup (Pi1 k[X] FK)) ≃ₜ* pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) where
  toFun g := cmpR p Fq k FK (g : Pi1 k[X] FK)
  invFun g := ⟨(cmpR p Fq k FK).symm g, Subgroup.mem_top _⟩
  left_inv g := Subtype.ext ((cmpR p Fq k FK).symm_apply_apply (g : Pi1 k[X] FK))
  right_inv g := (cmpR p Fq k FK).apply_symm_apply g
  map_mul' a b := map_mul (cmpR p Fq k FK) (a : Pi1 k[X] FK) b
  continuous_toFun := (cmpR p Fq k FK).continuous.comp continuous_subtype_val
  continuous_invFun := (cmpR p Fq k FK).symm.continuous.subtype_mk _

/-- The boundary point of `𝔽_q(T)` over `∞` (the class of `primeA1`). -/
def sInf : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)) :=
  Quotient.mk _ ⟨primeA1 p Fq k FK, isBdryPrime_primeA1 p Fq k FK⟩

/-- **The boundary bijection** `Bd (chartA1 k) ≃ BdryS` (both are the single point `∞`). -/
def bdA1 : Bd (chartA1 k) ≃
    BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)) where
  toFun _ := sInf p Fq k FK
  invFun _ := ⟨P1.infPt k, infPt_notMem k⟩
  left_inv b := Subtype.ext (bd_eq_inf k b).symm
  right_inv s := (bdryS_subsingleton_A1 p Fq).elim _ _

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end


