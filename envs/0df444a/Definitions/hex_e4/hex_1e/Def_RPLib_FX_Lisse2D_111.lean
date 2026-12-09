-- Prove2me | Definitions.hex_e4.hex_1e.Def_RPLib_FX_Lisse2D_111
-- name    : RPLib_FX_Lisse2D_111
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:45:57.983953+00:00
-- url     : https://prove2.me/theorems/e41e2e0f-3a1f-5ba4-93a7-f92dbe9d6532
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 111
-- statement:
--   File 111 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
--   * `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
--   * `S4.Def_RP_JacLaw_Nu`: S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacLaw_Assoc`: S4-JacLaw, file O8e: associativity of the law
--   * `S4.Def_RP_JacLaw_GenCfg`: S4-JacLaw, file O9g (G5 GenCfg): the configuration
--   * `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_JacFrob_BrPsi`: S4-JacFrob, part BrPsi (bridge 5): `Pic(X-bar) ≃ Pic(F-bar / k-bar)`
--   * `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
--   * `S4.Def_RP_EtLin_RelD`: S4-EtLin, RelD: **`h1cEquiv` is `Λ`-linear**
--   * `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
--   * `S4.Def_RP_Lefschetz_PDiv1b`: S4-Lefschetz, L6e (1b): any divisor is `l^n`-divisible modulo principal divisors at the finite places
--   * `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_c7.hex_45.Def_RPLib_FX_Lisse2D_109
import Definitions.hex_62.hex_84.Def_RPLib_FX_Lisse2D_110

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 111

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
* `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
* `S4.Def_RP_JacLaw_Nu`: S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacLaw_Assoc`: S4-JacLaw, file O8e: associativity of the law
* `S4.Def_RP_JacLaw_GenCfg`: S4-JacLaw, file O9g (G5 GenCfg): the configuration
* `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_JacFrob_BrPsi`: S4-JacFrob, part BrPsi (bridge 5): `Pic(X-bar) ≃ Pic(F-bar / k-bar)`
* `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
* `S4.Def_RP_EtLin_RelD`: S4-EtLin, RelD: **`h1cEquiv` is `Λ`-linear**
* `S4.Def_RP_GOS_B_FF`: S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`
* `S4.Def_RP_Lefschetz_PDiv1b`: S4-Lefschetz, L6e (1b): any divisor is `l^n`-divisible modulo principal divisors at the finite places
* `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
-/

set_option autoImplicit false

-- ===== S3.SB_Transport =====
section

/-!
# Transport of places along automorphisms of a function field (obligation O1)

`σ : F ≃ₐ[RatFunc Fq] F` restricts to ring automorphisms of `Rfin` and `Rinf`, hence permutes the
places (`placeMap σ`), preserving degrees and valuations: `v_{σ P} (σ f) = v_P f`. These are the
hypotheses `hτ`, `hπ` of `twisted_stepanov` (SB_Core) for `τ = σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The twisted Stepanov bound for an automorphism `σ` of `F` over `RatFunc Fq`. -/
theorem twisted_stepanovF [DecidableEq (Places.Place Fq F)] (σ : F ≃ₐ[RatFunc Fq] F) (p : ℕ) [Fact p.Prime] [CharP F p]
    (k Q0 : ℕ) (hQ0def : Q0 = p ^ k) (P0 : Places.Place Fq F) (hP0 : P0.deg = ellF Fq F 0) (B : ℕ)
    (hB : ellF Fq F 0 * Q0 + 2 * genusF Fq F ≤ ellF Fq F 0 * B)
    (hQ0 : (genusF Fq F + ellF Fq F 0) ^ 2 < ellF Fq F 0 ^ 2 * Q0) (T : Finset (Places.Place Fq F))
    (hT : ∀ P ∈ T, P ≠ P0 → ∀ f : F, ffv Fq F P f ≤ 1 → ffv Fq F P (σ f - f ^ (Q0 ^ 2)) < 1) :
    Q0 * ∑ P ∈ T.erase P0, P.deg ≤ ellF Fq F 0 * (Q0 * (Q0 - 1) + Q0 ^ 2 * B) := by
  exact twisted_stepanov ffData_axioms p k Q0 hQ0def (σ : F →+* F) (placeMap σ)
    (fun P f => ffv_placeMap σ P f) (fun P => deg_placeMap σ P) P0 hP0 B hB hQ0 T hT

end FF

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

theorem ellF_of_mem (hk : constField Fq F = ⊥) {n : ℕ} (hn : 2 * (genusF Fq F : ℤ) - 1 ≤ n)
    {E : Divisor Fq F} (hE : E ∈ effDivs Fq F n) : ellF Fq F E = n + 1 - genusF Fq F := by
  have hd := (mem_effDivs.mp hE).2
  have := ellF_eq_of_deg hk (D := E) (by rw [hd]; exact hn)
  rw [hd] at this
  omega

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_CoreA_ZInt =====
section

/-!
# S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function

For a function field `F / Fq` with full constant field, `q = #Fq`, `g = genusF Fq F`, `A_n = numEff Fq F n`, and
ANY multiset `c ⊆ ℂ` with `N_m = 1 + q^m - Σ_i c_i^m` (`m ≥ 1`):
* `prod_eq_zeta_F` (Z1): `Π_i (1 - c_i X) = (1 - X)(1 - q X) Σ_n A_n X^n` in `ℂ⟦X⟧`;
* `exists_int_poly` (Z1): `Π_i (1 - c_i X)` has integer coefficients;
* `numEff_top'` (Z2): `(q - 1) A_{2g-2} = h (q^(g-1) - 1) + q^g - q^(g-1)` (`g ≥ 1`, `h = #Pic⁰`), from Riemann-Roch:
  a class of degree `2g - 2` has `ℓ = g` if it is canonical and `ℓ = g - 1` otherwise;
* **`card_eq_two_genus`** (Z2): if moreover `#c ≤ 2g`, then `#c = 2g`, `Π_i c_i = q^g`, and `Π_i (1 - c_i X)` is the
  image of an integer polynomial.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.CoreA

open Places RR ZetaSB PicDescent

section PS

open PowerSeries

end PS

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- A divisor in the canonical class has `ℓ = g`. -/
theorem ellF_of_cls_eq (hk : constField Fq F = ⊥) {W E : Divisor Fq F} (hW : IsCanonicalF Fq F W)
    (h : cls Fq F E = cls Fq F W) : ellF Fq F E = genusF Fq F := by
  obtain ⟨f, hf, hdiv⟩ := (mem_princ Fq F).mp (QuotientAddGroup.eq.mp h.symm)
  have hE : E = W + Places.div f := by rw [hdiv]; abel
  rw [hE]
  exact ellF_canonical hk (isCanonicalF_add_div hW hf)

/-- A divisor of degree `2g - 2` outside the canonical class has `ℓ = g - 1`. -/
theorem ellF_of_cls_ne (hk : constField Fq F = ⊥) {W E : Divisor Fq F} (hW : IsCanonicalF Fq F W)
    (hE : Divisor.deg E = 2 * (genusF Fq F : ℤ) - 2) (h : cls Fq F E ≠ cls Fq F W) :
    (ellF Fq F E : ℤ) = genusF Fq F - 1 := by
  have hRR := riemannRochF' hk hW E
  have h0 : ellF Fq F (W - E) = 0 := by
    by_contra hne
    obtain ⟨f, hfL, hf0⟩ := Data.exists_ne_zero_of_ell_pos (Nat.pos_of_ne_zero hne)
    have hnn := (mem_LF hf0).mp hfL
    have hdeg : Divisor.deg (Places.div f + (W - E)) = 0 := by
      rw [Divisor.deg_add, Places.deg_div hf0, Divisor.deg_sub, degF_canonical hk hW, hE]
      ring
    have hz := eq_zero_of_deg_eq_zero hnn hdeg
    rw [← add_sub_assoc] at hz
    apply h
    rw [← sub_eq_zero.mp hz, cls_div_add hf0]
  rw [h0, hE] at hRR
  push_cast at hRR
  linarith

end Concrete

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_PicDescent_E3 =====
section

/-!
# S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers

`X̄ = F̄ ⊗ K` is modelled inside `Ω` (algebraically closed) as the union of the constant field extensions
`F_n = Fc Fq F Ω n`; the levels `lev j = (j+1)!` are cofinal for divisibility.
* `PicBar Ω hk`: the direct limit of `Pic(F_{lev j})` along the conorm maps `tr` (= `conNN`), i.e. `Pic(X̄)`;
* `piBar`: the arithmetic Frobenius `π` (`x ↦ x ^ q` on the constants) acting on `Pic(X̄)`;
* `degBar`, `PicBar0 = ker degBar` (`Pic⁰(X̄)`);
* `toBar m : Pic(F_m) →+ Pic(X̄)`, injective, with image `fixedBar m = Pic(X̄)^(π^m)`:
  **`picBarEquiv m : Pic(F_m) ≃+ Pic(X̄)^(π^m)`**, **`pic0BarEquiv m : Pic⁰(F_m) ≃+ Pic⁰(X̄)^(π^m)`**;
* the base level: `picBaseEquiv : Pic(F) ≃+ Pic(X̄)^π`, `pic0BaseEquiv : Pic⁰(F) ≃+ Pic⁰(X̄)^π`;
* `classNumber_bar`: `#Pic⁰(X̄)^(π^m) = h_m = L_m(1) = Π (1 - ω_i ^ m)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Bar

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable (hk : constField Fq F = ⊥)

instance directedSystem_tr : DirectedSystem (PicL Fq F Ω) (fun i j h => tr Ω hk i j h) where
  map_self i x := by
    have : Fact (lev i ∣ lev i) := ⟨dvd_rfl⟩
    rw [tr_apply hk le_rfl x]
    exact conNN_self hk (lev i) x
  map_map k j i hij hjk x := by
    have : Fact (lev i ∣ lev j) := ⟨lev_dvd hij⟩
    have : Fact (lev j ∣ lev k) := ⟨lev_dvd hjk⟩
    have : Fact (lev i ∣ lev k) := ⟨lev_dvd (hij.trans hjk)⟩
    rw [tr_apply hk hij x, tr_apply hk hjk, tr_apply hk (hij.trans hjk) x]
    exact conNN_trans hk x

/-! ### The arithmetic Frobenius on `Pic(X̄)` -/

/-! ### Degree and `Pic⁰(X̄)` -/

/-! ### `Pic(F_m) → Pic(X̄)` and descent -/

section Descent

/-! ### The base level `m = 1` and class numbers -/

end Descent

end Bar

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacLaw_Nu =====
section

/-!
# S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`

For choice data `D : NuData K F d` (`N = d + g`), `D.Rg = Sym^d(B)[1/good]` is the coordinate ring of the basic
open `D(good)`. At a point `x` of it with image `y = yOf x` in `Sym^d`, `A = liftTuple y` are `d` distinct
points, `s = sec y` spans `L(N P∞ - A)` and has `N` simple zeros `zeroFin s ⊇ A`; `ν(A) = Z(s) - A` is the
finset `nuSet x` of `g` points. The norms `N(w)(ν(A)) = ∏_{P ∈ ν(A)} w(P)` are the regular functions
`nrm w = (-1)^g coeff_0 ((Δ_1⁻¹ Δ_{X-w}) /ₘ ∏_{i}(X - w(a_i)))` on `D(good)` (`apply_nrm`), so the morphism
criterion (`liftPts`) gives `nuMap : Sym^g(B) →ₐ D.Rg` with points `nuPt x = ν(A)` (`comp_nuMap`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Nu

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

variable {d : ℕ} (D : NuData K F d)

theorem isUnit_pres (w : Places.Rfin K F) : IsUnit (algebraMap _ D.Rg (D.pres w)) :=
  isUnit_of_forall_ne_zero (k := K) _ fun x => pres_ne_zero (D.yOf_good x) w

/-- The regular function `N(w) ∘ ν` on `D(good)`. -/
noncomputable def nrm (w : Places.Rfin K F) : D.Rg :=
  (-1) ^ genusFK K F * ((C (↑(D.isUnit_pres w).unit⁻¹ : D.Rg) * (D.det w).map (algebraMap _ D.Rg)) /ₘ
    (monPoly (k := K) (g := d) w).map (algebraMap _ D.Rg)).coeff 0

theorem image_sub_zeroFin (x : D.Rg →ₐ[K] K) [DecidableEq (Places.Rfin K F →ₐ[K] K)] :
    Finset.univ.image (liftTuple (D.yOf x)) ⊆ zeroFin (k := K) (D.sec (D.yOf x)) := by
  intro φ hφ
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hφ
  exact lift_mem_zeroFin (D.yOf_good x) i

theorem card_nuSet (x : D.Rg →ₐ[K] K) : (D.nuSet x).card = genusFK K F := by
  classical
  have hy := D.yOf_good x
  rw [nuSet, Finset.card_sdiff_of_subset (D.image_sub_zeroFin x), (zero_spec hy).2.1,
    Finset.card_image_of_injective _ (injective_lift hy), Finset.card_univ, Fintype.card_fin]
  omega

theorem map_det_Rg (x : D.Rg →ₐ[K] K) (w : Places.Rfin K F) :
    ((D.det w).map (algebraMap _ D.Rg)).map x.toRingHom =
      C (x ↑(D.isUnit_pres w).unit) * ∏ φ ∈ zeroFin (k := K) (D.sec (D.yOf x)), (X - C (φ w)) := by
  rw [Polynomial.map_map, comp_algebraMap, map_det (D.yOf_good x) w, yOf_apply, IsUnit.unit_spec]

/-- The point `ν(A) ∈ Sym^g` at the point `x` of `D(good)`. -/
noncomputable def nuPt (x : D.Rg →ₐ[K] K) : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] K :=
  symPt (enumF (D.nuSet x) (D.card_nuSet x))

theorem nuPt_normS (x : D.Rg →ₐ[K] K) (w : Places.Rfin K F) :
    D.nuPt x (normS K w) = ∏ φ ∈ D.nuSet x, φ w := by
  rw [nuPt, symPt_normS]
  exact prod_enumF (D.nuSet x) (D.card_nuSet x) (fun φ => φ w)

end NuData

end Nu

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Uniq =====
section

/-!
# S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps

* `ptSet y`: the support of a `k`-point `y` of `Sym^n` (a finset); `symPt_eq_of_image_eq` (reduced points with the same
  support are equal).
* `padMap φ c hd : Sym^d → R` with points `x ↦ φ(x) + c` and `sumMap φ ψ : Sym^(n+m) → R` with points
  `x ↦ φ(x) + ψ(x)`, both by the morphism criterion `liftPts`.
* `span_h`: the basis `h` of a `NuData` spans `L(Hn) ∩ B`; `nu_unique`: the zero set of the kernel section does not
  depend on the choice data, only on `Hn` and on any `d` of its zeros; `nuSet_eq_of_sub`: `ν(A') = Z \ A'` whenever
  `A' ⊆ Z = Z(s)` for a good section `s` with the same pole divisor.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Pts

open Classical

end Pts

section Morph

end Morph

section Uniq

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

variable {d : ℕ}

variable {D : NuData K F d} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

/-- **ν-uniqueness.** Two good sections with the same pole divisor, the second vanishing... share their zero sets. -/
theorem nu_unique {D' : NuData K F d} (hd : genusFK K F ≤ d + 1) (hHn : D'.Hn = D.Hn) (hy : y D.good ≠ 0)
    {y' : SymRing K (Places.Rfin K F) d →ₐ[K] K} (hy' : y' D'.good ≠ 0)
    (hz : ∀ i, liftTuple y' i (D.sec y) = 0) :
    zeroFin (k := K) (D'.sec y') = zeroFin (k := K) (D.sec y) :=
  (zeroFin_eq_of_mem hd hy' (hHn ▸ D.sec_mem y) (sec_ne_zero hy) hz).symm

open Classical in
theorem ptSet_nuPt (D : NuData K F d) (x : D.Rg →ₐ[K] K) : ptSet (D.nuPt x) = D.nuSet x := by
  rw [nuPt, ptSet_symPt, image_enumF]

end NuData

end Uniq

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Step =====
section

/-!
# S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`

* `nuF D y = Z(sec y) \ A` for a point `y = A` of `Sym^d` (the negation `ν` as a finset); `card_nuF`,
  `zeroFin_eq_union`, `disjoint_nuF`.
* `swap_step`: if `A = P ⊔ Q` and `A' = P ∪ ν(A)` then `ν'(A') = Q` (any choice data with the same `Hn`): every law
  identity `r(a, m(a,b)) = b`, `m(a, r(a,c)) = c`, ... is two applications of it.
* `nuStep D ψ : Sym^g → T[1/ψ(good)]` for any `ψ : Sym^d → T` (`T` reduced f.g.): the composite of `ψ` and `ν`;
  `ptSet_nuStep` (its points are `nuF D (ψ x)`), `baseAway`, `exists_baseAway`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Away

end Away

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

variable {d : ℕ}

variable {D : NuData K F d} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

theorem card_nuF (hy : y D.good ≠ 0) : (D.nuF y).card = genusFK K F := by
  classical
  rw [nuF, Finset.card_sdiff_of_subset (ptSet_sub_zeroFin hy), (zero_spec hy).2.1, card_ptSet hy]
  omega

open Classical in
theorem nuF_eq_of_sub {D' : NuData K F d} (hd : genusFK K F ≤ d + 1) (hHn : D'.Hn = D.Hn) (hy : y D.good ≠ 0)
    {y' : SymRing K (Places.Rfin K F) d →ₐ[K] K} (hy' : y' D'.good ≠ 0)
    (hz : ptSet y' ⊆ zeroFin (k := K) (D.sec y)) : D'.nuF y' = zeroFin (k := K) (D.sec y) \ ptSet y' := by
  have hz' : ∀ i, liftTuple y' i (D.sec y) = 0 := fun i =>
    ((zero_spec hy).1 _).1 (hz ((mem_ptSet _ _).2 ⟨i, rfl⟩))
  rw [nuF, nu_unique hd hHn hy hy' hz']

open Classical in
/-- **Swap step.** `A = P ⊔ Q`, `A' = P ∪ ν(A)` ⇒ `ν'(A') = Q`. -/
theorem swap_step {D' : NuData K F d} (hd : genusFK K F ≤ d + 1) (hHn : D'.Hn = D.Hn) (hy : y D.good ≠ 0)
    {y' : SymRing K (Places.Rfin K F) d →ₐ[K] K} (hy' : y' D'.good ≠ 0) {P Q : Finset (Places.Rfin K F →ₐ[K] K)}
    (hPQ : ptSet y = P ∪ Q) (hdisj : Disjoint P Q) (h' : ptSet y' = P ∪ D.nuF y) : D'.nuF y' = Q := by
  have hR : Disjoint (P ∪ Q) (D.nuF y) := hPQ ▸ D.disjoint_nuF y
  have hz : ptSet y' ⊆ zeroFin (k := K) (D.sec y) := by
    rw [h', zeroFin_eq_union hy, hPQ]
    intro φ hφ
    simp only [Finset.mem_union] at hφ ⊢
    tauto
  rw [nuF_eq_of_sub hd hHn hy hy' hz, zeroFin_eq_union hy, hPQ, h']
  ext φ
  have h1 : φ ∈ P → φ ∉ Q := fun h => Finset.disjoint_left.1 hdisj h
  have h2 : φ ∈ P ∪ Q → φ ∉ D.nuF y := fun h => Finset.disjoint_left.1 hR h
  simp only [Finset.mem_sdiff, Finset.mem_union] at h1 h2 ⊢
  tauto

end NuData

section Step

namespace NuData

end NuData

end Step

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Assoc =====
section

/-!
# S4-JacLaw, file O8e: associativity of the law

* `const_of_mem` (`ℓ(ν(y)) = 1`): at a good `y`, every `f ∈ L(Zdiv (nuF y))` is constant
  (`f · sec y ∈ L(Hn) ∩ B` vanishes on the points of `y`, so it is a multiple of `sec y`).
* `eq_nuF_of_div`: `div u = Zdiv S - Zdiv (nuF y)` with `u ≠ 0` forces `S = nuF y`.
* `div_sec3`, `div_sec2`: the divisor of a good section split along a decomposition of the support.
* **`assoc_sets`**: four `m`-instances with the same data, `m(m(a,b),c)` and `m(a,m(b,c))` have the same support
  (`u = t3 t1 s4 s2 / (s3 s1 t4 t2)` has `div u = Zdiv f - Zdiv f'`).
* **`assoc_mOut`**: associativity at points of the targets of `mOut`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Assoc

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

variable {d : ℕ} {D : NuData K F d} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

/-- **`ℓ(ν(y)) = 1`**: the complement of a good support is nonspecial. -/
theorem const_of_mem (hd : genusFK K F ≤ d + 1) (hy : y D.good ≠ 0) {f : F}
    (hf : f ∈ LFK K F (Zdiv (D.nuF y))) : ∃ c : K, f = algebraMap K F c := by
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  have hs' := incB_sec_ne_zero hy
  have hfs : f * incB K F (D.sec y) ≠ 0 := mul_ne_zero hf0 hs'
  rw [mem_LFK hf0] at hf
  have hdiv : PlacesK.div (f * incB K F (D.sec y)) + D.Hn =
      (PlacesK.div f + Zdiv (D.nuF y)) + Zdiv (ptSet y) := by
    rw [PlacesK.div_mul hf0 hs', div_sec' hy]; abel
  have hmem : f * incB K F (D.sec y) ∈ LFK K F D.Hn := by
    rw [mem_LFK hfs, hdiv]; exact add_nonneg hf (Zdiv_nonneg _)
  obtain ⟨t, ht⟩ := exists_incB_eq D.Hn_inf hmem
  have ht0 : t ≠ 0 := by rintro rfl; rw [map_zero] at ht; exact hfs ht.symm
  have htL : t ∈ Linf K F D.Hn := by rw [mem_Linf, ht]; exact hmem
  have hz : ∀ i, liftTuple y i t = 0 := by
    intro i
    have hφ : liftTuple y i ∈ ptSet y := (mem_ptSet _ _).2 ⟨i, rfl⟩
    apply apply_eq_zero_of_ord ht0
    have h1 := congrArg (fun E : Places.Divisor K F => E (Sum.inl (ptP (liftTuple y i)))) hdiv
    have h2 := (Finsupp.le_def.1 hf) (Sum.inl (ptP (liftTuple y i)))
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 h2
    rw [Zdiv_inl_ptP (ptSet y), if_pos hφ, D.Hn_inf (ptP (liftTuple y i)), add_zero, ← ht] at h1
    have e1 : PlacesK.div (incB K F t) (Sum.inl (ptP (liftTuple y i))) =
        Places.ord (ptP (liftTuple y i)) (incB K F t) := PlacesK.div_apply _ _
    rw [e1] at h1
    omega
  obtain ⟨c, hc⟩ := exists_eq_smul_sec hd hy htL hz
  refine ⟨c, mul_right_cancel₀ hs' ?_⟩
  rw [← ht, ← hc, map_smul, Algebra.smul_def]

theorem div_sec3 {r : ℕ} {D : NuData K F (genusFK K F + genusFK K F + r)}
    {y : SymRing K (Places.Rfin K F) (genusFK K F + genusFK K F + r) →ₐ[K] K} (hy : y D.good ≠ 0)
    {P Q R : Finset (Places.Rfin K F →ₐ[K] K)} (hP : P.card ≤ genusFK K F) (hQ : Q.card ≤ genusFK K F)
    (hR : R.card ≤ r) (e : ptSet y = P ∪ Q ∪ R) :
    PlacesK.div (incB K F (D.sec y)) = Zdiv P + Zdiv Q + Zdiv R + Zdiv (D.nuF y) - D.Hn := by
  have hc := card_ptSet hy
  rw [e] at hc
  have hPQ : (P ∪ Q).card ≤ genusFK K F + genusFK K F := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨h1, h2, -⟩ := disjoint_of_card_union hPQ hR hc
  obtain ⟨h3, -, -⟩ := disjoint_of_card_union hP hQ h2
  rw [div_sec' hy, e, Zdiv_union h1, Zdiv_union h3]

theorem div_sec2 {r : ℕ} {D : NuData K F (genusFK K F + r)}
    {y : SymRing K (Places.Rfin K F) (genusFK K F + r) →ₐ[K] K} (hy : y D.good ≠ 0)
    {P R : Finset (Places.Rfin K F →ₐ[K] K)} (hP : P.card ≤ genusFK K F) (hR : R.card ≤ r) (e : ptSet y = P ∪ R) :
    PlacesK.div (incB K F (D.sec y)) = Zdiv P + Zdiv R + Zdiv (D.nuF y) - D.Hn := by
  have hc := card_ptSet hy
  rw [e] at hc
  obtain ⟨h1, -, -⟩ := disjoint_of_card_union hP hR hc
  rw [div_sec' hy, e, Zdiv_union h1]

end NuData

section Pt

end Pt

end Assoc

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenCfg =====
section

/-!
# S4-JacLaw, file O9g (G5 GenCfg): the configuration

* `role_sub`, `role_card`, `role_sdiff`: finset bookkeeping for one role `X ∪ (Z \ U)` with `X ∪ W = U`.
* `RoleOn D A W`: `D` is good on every point with point set `A`, and `ν = W` there.
* `exists_role_of`: `exists_role` in the configuration shape.
* `exists_pool`: fibre sections over any finset of good points, and a pool of `≥ 5g - 1` good points.
* **`exists_cfg`**: a `LawData` with point tuples `ta`, `tb` and the six roles of the law at `(ta, tb)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Sets

end Sets

section GenCfg

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **One role in configuration shape**: `A = X ∪ (Z \ U)`, `ν(A) = W` where `X ∪ W = U`. -/
theorem exists_role_of {d : ℕ} (hdg : genusFK K F ≤ d + 1) {Hn : Places.Divisor K F} (hHn : IsInf Hn)
    (hHn0 : 0 ≤ Hn) (hdeg : Places.Divisor.deg Hn = ((d + genusFK K F : ℕ) : ℤ))
    {s : Places.Rfin K F} (hs0 : s ≠ 0) (hs : ExactPoleH s Hn)
    {Z U X W : Finset (Places.Rfin K F →ₐ[K] K)} (hZ : ∀ φ, φ ∈ Z ↔ φ s = 0)
    (hZc : Z.card = d + genusFK K F) (hU : U ⊆ Z) (hXW : X ∪ W = U) (hd : Disjoint X W)
    (hXc : X.card + (Z \ U).card = d) (hNS : IsNS K F W) :
    ∃ D : NuData K F d, D.Hn = Hn ∧ RoleOn D (X ∪ (Z \ U)) W := by
  have hsd := role_sdiff hU hXW hd
  obtain ⟨D, hD, h⟩ := exists_role hdg hHn hHn0 hdeg hs0 hs hZ hZc (role_sub hU hXW)
    ((role_card hXW).trans hXc) (by rw [hsd]; exact hNS)
  exact ⟨D, hD, fun y hy => ⟨(h y hy).1, (h y hy).2.trans hsd⟩⟩

/-- **The configuration**: a `LawData` and point tuples `ta`, `tb` with point sets `a`, `b`, such that
`m(a,b) = c` (via `ν3(a+b+c0) = E`, `ν2(E+c1) = c`), `ν2(c+c1) = E`, `ν3(a+E+c0) = b`, `ν3(b+E+c0) = a`,
each data good there. -/
theorem exists_cfg : ∃ L : LawData K F, ∃ ta tb : Fin (genusFK K F) → (Places.Rfin K F →ₐ[K] K),
    ∃ a b E c : Finset (Places.Rfin K F →ₐ[K] K),
      ptSet (symPt ta) = a ∧ ptSet (symPt tb) = b ∧
      RoleOn L.Dm3 (a ∪ b ∪ Finset.univ.image L.c0) E ∧
      RoleOn L.Dm2 (E ∪ Finset.univ.image L.c1) c ∧
      RoleOn L.Dr2 (c ∪ Finset.univ.image L.c1) E ∧
      RoleOn L.Dl2 (c ∪ Finset.univ.image L.c1) E ∧
      RoleOn L.Dr3 (a ∪ E ∪ Finset.univ.image L.c0) b ∧
      RoleOn L.Dl3 (b ∪ E ∪ Finset.univ.image L.c0) a := by
  obtain ⟨a0, hfib, T, hT, hTa⟩ := exists_pool (K := K) (F := F)
  obtain ⟨a, b, E, c, haT, hbT, hET, hcT, ha, hb, hE, hc, hab, haE, -, hbE, -, hEc, hNa, hNb, hNE, hNc⟩ :=
    exists_four_nonspecial T hT
  obtain ⟨s3, Z3, hs30, hs3, hdeg3, hZ3, hU3⟩ := hfib (a ∪ b ∪ E) (fun φ hφ => hTa φ (by
    simp only [Finset.mem_union] at hφ
    rcases hφ with (h | h) | h
    exacts [haT h, hbT h, hET h]))
  obtain ⟨s2, Z2, hs20, hs2, hdeg2, hZ2, hU2⟩ := hfib (E ∪ c) (fun φ hφ => hTa φ (by
    rcases Finset.mem_union.1 hφ with h | h
    exacts [hET h, hcT h]))
  obtain ⟨r3, hr3⟩ : ∃ r, (Z3 \ (a ∪ b ∪ E)).card = r := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r, (Z2 \ (E ∪ c)).card = r := ⟨_, rfl⟩
  obtain ⟨c0, -, hc0⟩ := exists_enum _ hr3
  obtain ⟨c1, -, hc1⟩ := exists_enum _ hr2
  obtain ⟨ta, -, hta⟩ := exists_enum a ha
  obtain ⟨tb, -, htb⟩ := exists_enum b hb
  have hab' : (a ∪ b).card = genusFK K F + genusFK K F := by
    rw [Finset.card_union_of_disjoint hab, ha, hb]
  have haE' : (a ∪ E).card = genusFK K F + genusFK K F := by
    rw [Finset.card_union_of_disjoint haE, ha, hE]
  have hbE' : (b ∪ E).card = genusFK K F + genusFK K F := by
    rw [Finset.card_union_of_disjoint hbE, hb, hE]
  have hU3c : (a ∪ b ∪ E).card = genusFK K F + genusFK K F + genusFK K F := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨haE, hbE⟩), hab', hE]
  have hU2c : (E ∪ c).card = genusFK K F + genusFK K F := by
    rw [Finset.card_union_of_disjoint hEc, hE, hc]
  have hZ3c : Z3.card = genusFK K F + genusFK K F + r3 + genusFK K F := by
    rw [← Finset.card_sdiff_add_card_eq_card hU3, hr3, hU3c]
    omega
  have hZ2c : Z2.card = genusFK K F + r2 + genusFK K F := by
    rw [← Finset.card_sdiff_add_card_eq_card hU2, hr2, hU2c]
    omega
  have hd3 : (poleDiv (K := K) (incB K F s3)).deg =
      ((genusFK K F + genusFK K F + r3 + genusFK K F : ℕ) : ℤ) := by rw [hdeg3, hZ3c]
  have hd2 : (poleDiv (K := K) (incB K F s2)).deg = ((genusFK K F + r2 + genusFK K F : ℕ) : ℤ) := by
    rw [hdeg2, hZ2c]
  have hI3 := isInf_poleDiv (K := K) (F := F) s3
  have hI2 := isInf_poleDiv (K := K) (F := F) s2
  have h03 : (0 : Places.Divisor K F) ≤ poleDiv (K := K) (incB K F s3) := le_sup_right
  have h02 : (0 : Places.Divisor K F) ≤ poleDiv (K := K) (incB K F s2) := le_sup_right
  obtain ⟨Dm3, hHm3, hm3⟩ := exists_role_of (by omega) hI3 h03 hd3 hs30 hs3 hZ3 hZ3c hU3
    (X := a ∪ b) (W := E) rfl (Finset.disjoint_union_left.2 ⟨haE, hbE⟩) (by rw [hab', hr3]) hNE
  obtain ⟨Dr3, hHr3, hr3'⟩ := exists_role_of (by omega) hI3 h03 hd3 hs30 hs3 hZ3 hZ3c hU3
    (X := a ∪ E) (W := b) (Finset.union_right_comm a E b) (Finset.disjoint_union_left.2 ⟨hab, hbE.symm⟩)
    (by rw [haE', hr3]) hNb
  obtain ⟨Dl3, hHl3, hl3'⟩ := exists_role_of (by omega) hI3 h03 hd3 hs30 hs3 hZ3 hZ3c hU3
    (X := b ∪ E) (W := a) (by rw [Finset.union_comm (b ∪ E) a, ← Finset.union_assoc])
    (Finset.disjoint_union_left.2 ⟨hab.symm, haE.symm⟩) (by rw [hbE', hr3]) hNa
  obtain ⟨Dm2, hHm2, hm2⟩ := exists_role_of (by omega) hI2 h02 hd2 hs20 hs2 hZ2 hZ2c hU2
    (X := E) (W := c) rfl hEc (by rw [hE, hr2]) hNc
  obtain ⟨Dr2, hHr2, hr2'⟩ := exists_role_of (by omega) hI2 h02 hd2 hs20 hs2 hZ2 hZ2c hU2
    (X := c) (W := E) (Finset.union_comm c E) hEc.symm (by rw [hc, hr2]) hNE
  have e0 := image_enum c0 _ hc0
  have e1 := image_enum c1 _ hc1
  have ea : ptSet (symPt ta) = a := by rw [ptSet_symPt]; exact image_enum ta a hta
  have eb : ptSet (symPt tb) = b := by rw [ptSet_symPt]; exact image_enum tb b htb
  rw [← e0] at hm3 hr3' hl3'
  rw [← e1] at hm2 hr2'
  exact ⟨⟨r3, r2, c0, c1, Dm3, Dr3, Dl3, Dm2, Dr2, Dr2, hHr3.trans hHm3.symm, hHl3.trans hHm3.symm,
    hHr2.trans hHm2.symm, hHr2.trans hHm2.symm⟩, ta, tb, a, b, E, c, ea, eb, hm3, hm2, hr2', hr2', hr3', hl3'⟩

end GenCfg

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_AJLoc =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point

* `exists_secE`: through a closed point `φ0` and any finite `E` avoiding the roots of some `b ≠ 0` (in `x`),
  a section `s` with exact poles, only simple zeros, and zero set `Z ⊇ E ∪ {φ0}` of any size.
* `exists_nuE`: `ν`-data `D` with `ν(Z \ E) = E` (`exists_role`), `Z \ E = {φ0} ∪ c`.
* `pieceF D c` (`good` at `Q + c`), `PieceR D c = B[1/pieceF]`, **`pieceMap D c : Sym^g B → B[1/pieceF]`**
  (points `Q ↦ ν(Q + c)`, `ptSet_pieceMap`); `clsK_nuF`: `[ν(A)] = [Hn] - [A]`.
* **`exists_piece`**: the package for a closed point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AJLoc

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {r : ℕ} (D : NuData K F (1 + r)) (c : Fin r → (Rfin K F →ₐ[K] K))

/-- The coordinate ring `B[1/f]` of a piece. -/
abbrev PieceR : Type u := Localization.Away (pieceF D c)

/-- `B → B[1/f]`. -/
noncomputable abbrev pieceι : Rfin K F →ₐ[K] PieceR D c := IsScalarTower.toAlgHom K (Rfin K F) (PieceR D c)

theorem isUnit_pieceGood : IsUnit (((pieceι D c).comp (padMap phi1 c rfl)) D.good) :=
  IsLocalization.Away.algebraMap_isUnit (pieceF D c)

/-- `D(good) ← D(f)`, `Q ↦ Q + c`. -/
noncomputable def pieceLift : D.Rg →ₐ[K] PieceR D c :=
  IsLocalization.Away.liftAlgHom D.good (isUnit_pieceGood D c)

theorem yOf_pieceLift (x : PieceR D c →ₐ[K] K) :
    D.yOf (x.comp (pieceLift D c)) = padPt phi1 c rfl (x.comp (pieceι D c)) := by
  rw [← comp_padMap]
  ext t
  rw [NuData.yOf_apply, AlgHom.comp_apply, pieceLift, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  rfl

theorem good_padPt (x : PieceR D c →ₐ[K] K) : padPt phi1 c rfl (x.comp (pieceι D c)) D.good ≠ 0 := by
  rw [← apply_pieceF, AlgHom.comp_apply]
  exact ((IsLocalization.Away.algebraMap_isUnit (pieceF D c)).map x).ne_zero

end AJLoc

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacFrob_BrD =====
section

/-!
# S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count

* generic: `deg_eq_one_of_const` (a place all of whose residues are constants has degree `1`),
  `exists_const_of_isAlgClosed` (over an algebraically closed field every residue is a constant);
* generic (constant field extensions): `exists_sum_fin/inf` (`A' = Σ L · A`), `const_of_base_fin/inf`;
* `degOne`: every place of `F-bar` contracts to a degree-1 place at all large levels;
* `sepB`, `contB_ne_mono`: places of `F-bar` are separated by their contractions;
* `uniqB`, `fibreB`, `exists_fibreB_singleton`: over a degree-1 level place there is exactly one place of `F-bar`;
* **`card_fibreB`**: `#{P | contB j P = Q} = deg Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section GenDeg

end GenDeg

section Gen

end Gen

section DegOne

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

include hk in
/-- **Degree 1 at large levels**: every place of `F-bar` contracts to degree-1 places. -/
theorem degOne (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) :
    ∃ M0, ∀ M, M0 ≤ M → (contB Fq F Ω hk M P).deg = 1 := by
  rcases P with w | w
  · obtain ⟨M0, h⟩ := degOne_fin Fq F Ω hk w
    exact ⟨M0, fun M hM => by rw [contB_inl, Place.deg_inl]; exact h M hM⟩
  · obtain ⟨M0, h⟩ := degOne_inf Fq F Ω hk w
    exact ⟨M0, fun M hM => by rw [contB_inr, Place.deg_inr]; exact h M hM⟩

/-- **Separation**: distinct places of `F-bar` have distinct contractions at some level. -/
theorem sepB {P1 P2 : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)} (h12 : P1 ≠ P2) :
    ∃ j, contB Fq F Ω hk j P1 ≠ contB Fq F Ω hk j P2 := by
  have hside : P1.isLeft ≠ P2.isLeft → ∃ j, contB Fq F Ω hk j P1 ≠ contB Fq F Ω hk j P2 := fun hs =>
    ⟨0, fun he => hs (by rw [← isLeft_contB Fq F Ω hk 0 P1, he, isLeft_contB])⟩
  rcases P1 with w1 | w1 <;> rcases P2 with w2 | w2
  · have hw : w1 ≠ w2 := fun he => h12 (congrArg Sum.inl he)
    obtain ⟨z, hz1, hz2⟩ := exists_not_mem_of_ne hw
    obtain ⟨j, y, rfl⟩ := exists_finR Fq F Ω z
    refine ⟨j, fun he => hz2 ?_⟩
    rw [contB_inl, contB_inl] at he
    rw [← mem_contFinB Fq F Ω hk, ← Sum.inl.inj he, mem_contFinB]
    exact hz1
  · exact hside (by simp)
  · exact hside (by simp)
  · have hw : w1 ≠ w2 := fun he => h12 (congrArg Sum.inr he)
    obtain ⟨z, hz1, hz2⟩ := exists_not_mem_of_ne hw
    obtain ⟨j, y, rfl⟩ := exists_infR Fq F Ω z
    refine ⟨j, fun he => hz2 ?_⟩
    rw [contB_inr, contB_inr] at he
    rw [← mem_contInfB Fq F Ω hk, ← Sum.inr.inj he, mem_contInfB]
    exact hz1

theorem contB_ne_mono {P1 P2 : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)} {j M : ℕ} (hjM : j ≤ M)
    (h : contB Fq F Ω hk j P1 ≠ contB Fq F Ω hk j P2) : contB Fq F Ω hk M P1 ≠ contB Fq F Ω hk M P2 := by
  haveI : Fact (lev j ∣ lev M) := ⟨lev_dvd_lev hjM⟩
  intro he
  apply h
  rw [← contractNN_contB Fq F Ω hk (i := j) (j := M) P1, he, contractNN_contB]

/-- The (finite) fibre of the contraction to level `lev j`. -/
noncomputable def fibreB (j : ℕ) (Q : Places.Place (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    Finset (Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) :=
  (finite_contB Fq F Ω hk j Q).toFinset

theorem mem_fibreB (j : ℕ) (Q : Places.Place (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)))
    (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) : P ∈ fibreB Fq F Ω hk j Q ↔ contB Fq F Ω hk j P = Q := by
  rw [fibreB, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

end DegOne

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrPsi =====
section

/-!
# S4-JacFrob, part BrPsi (bridge 5): `Pic(X-bar) ≃ Pic(F-bar / k-bar)`

* `psiD j`: pull a level divisor back to `F-bar` (`psiD j D P = D (contB j P)`); injective, compatible with conorm,
  `psiD j (div f) = div f`, degree preserving (`card_fibreB`);
* `psiPic j`: the induced map on classes; `Psi0 : PicBar →+ PicK` (direct-limit lift);
* **`Psi : PicBar ≃+ PicK (kbar) (Fbar)`**, `degPicK_Psi`, **`Psi0Equiv : PicBar0 ≃+ Pic0K`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places ZetaSB RamanujanPetersson.JacComplete

section Psi

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- Pull a level divisor back to `F-bar`: `psiD j D P = D (contB j P)`. -/
noncomputable def psiD (j : ℕ) :
    Places.Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)) →+ Places.Divisor (kbar Fq Ω) (Fbar Fq F Ω) where
  toFun D := by
    classical
    exact Finsupp.onFinset (D.support.biUnion (fibreB Fq F Ω hk j)) (fun P => D (contB Fq F Ω hk j P))
      (fun P hP => Finset.mem_biUnion.2 ⟨contB Fq F Ω hk j P, Finsupp.mem_support_iff.2 hP,
        (mem_fibreB Fq F Ω hk _ _ _).2 rfl⟩)
  map_zero' := by ext; simp
  map_add' D E := by ext; simp

theorem psiD_apply (j : ℕ) (D : Places.Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)))
    (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) : psiD Fq F Ω hk j D P = D (contB Fq F Ω hk j P) := by
  simp [psiD]

include hk in
theorem psiD_injective (j : ℕ) : Function.Injective (psiD Fq F Ω hk j) := by
  refine (injective_iff_map_eq_zero _).2 fun D hD => ?_
  ext Q
  obtain ⟨P, rfl⟩ := exists_contB_eq Fq F Ω hk j Q
  rw [← psiD_apply Fq F Ω hk j D P, hD]
  rfl

theorem psiD_conormNN {i j : ℕ} [Fact (lev i ∣ lev j)] (D : Places.Divisor (Lc Fq Ω (lev i)) (Fc Fq F Ω (lev i))) :
    psiD Fq F Ω hk j (conormNN Ω hk (lev i) (lev j) D) = psiD Fq F Ω hk i D := by
  ext P
  rw [psiD_apply, psiD_apply, conormNN_apply, contractNN_contB Fq F Ω hk (i := i) (j := j) P]

theorem psiD_div (j : ℕ) (f : Fc Fq F Ω (lev j)) :
    psiD Fq F Ω hk j (Places.div f) = PlacesK.div (incF Fq F Ω j f) := by
  ext P
  rw [psiD_apply, Places.div_apply, PlacesK.div_apply, ord_contB]

theorem psiD_single (j : ℕ) (Q : Places.Place (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (n : ℤ) :
    psiD Fq F Ω hk j (Finsupp.single Q n) = ∑ P ∈ fibreB Fq F Ω hk j Q, Finsupp.single P n := by
  classical
  ext P
  rw [psiD_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases h : contB Fq F Ω hk j P = Q
  · rw [if_pos h.symm, if_pos ((mem_fibreB Fq F Ω hk j Q P).2 h)]
  · rw [if_neg (Ne.symm h), if_neg (fun h' => h ((mem_fibreB Fq F Ω hk j Q P).1 h'))]

end Psi

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrSig =====
section

/-!
# S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions

* `sig_incF`: on a level, `σ` is the level Frobenius `frobF`;
* `plE_contB`: `frob⁻¹ (contB j P) = contB j (σ⁻¹ P)`;
* `psiD_actD`, **`Psi_piBar`**: `Ψ ∘ π = σ_* ∘ Ψ` on `Pic(X-bar)`; `Psi_symm_sigPic`, `Psi0Equiv_piBar`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places ZetaSB RamanujanPetersson.JacComplete

section BrSig

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- `frob⁻¹ (contB j P) = contB j (σ⁻¹ P)`. -/
theorem plE_contB (j : ℕ) (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) :
    plE (isConstExt_Fc Fq F Ω hk (lev j)) (frobL Fq (Lc Fq Ω (lev j))) (contB Fq F Ω hk j P) =
      contB Fq F Ω hk j ((sigPl Fq F Ω hk).symm P) := by
  apply placeN_ext Ω (lev j)
  · rw [isLeft_plE, isLeft_contB, isLeft_contB, isLeft_sigPl_symm]
  · intro f
    rw [ord_plE, ← frobF_apply, ord_contB, ord_contB, ord_sigPl_symm, sig_incF]

end BrSig

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_EtLin_RelD =====
section

/-!
# S4-EtLin, RelD: **`h1cEquiv` is `Λ`-linear**

**`h1cEquivL`**: `H¹_c(U, G) ≃ₗ[Λ] H1c(ρ_G, ⊤, I)` (`H¹_c` via the compactification `U ⊆ P¹`), the composite of
`CurveHn.P1.hcLshEquivL` and `h1LshEquivL`; its underlying map is S4-EtCompact's `h1cEquiv` (`h1cEquivL_apply`, `rfl`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

variable [IsNoetherianRing A]

/-- **`h1cEquiv` is `Λ`-linear**: `H¹_c(U, G) ≃ₗ[Λ] H1c(ρ_G, ⊤, I)` with `H¹_c` via `U ⊆ P¹`. -/
def h1cEquivL (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j) (hη : P1.genPt k ∈ Set.range j) :
    (CurveHn.P1.cptOf j).Hc Λ Set.univ G 1 ≃ₗ[Λ]
    CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  (CurveHn.P1.hcLshEquivL j G 1).trans (h1LshEquivL j K hG S hS hη)

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_GOS_B_FF =====
section

/-!
# S4-GOS-B, part FF: Riemann-Hurwitz for an extension of function fields over `Fq`

For function fields `K → L` over `Fq` (both with the `Fq[X] ⊆ RatFunc Fq` package, compatible towers):
the chart instances (`Rfin`, `Rinf`), the cotrace `ffCotrace`, the different divisor `diffDiv` and
**`riemannHurwitz`**: `2 g_L - 2 ℓ_L(0) = [L:K] (2 g_K - 2 ℓ_K(0)) + deg Diff(L/K)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)
open RamanujanPetersson.RR
open RamanujanPetersson.CupDuality

section FF

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]

/-- **Riemann-Hurwitz** for an extension `L / K` of function fields over `Fq`:
`2 g_L - 2 ℓ_L(0) = [L:K] (2 g_K - 2 ℓ_K(0)) + deg Diff(L/K)`. -/
theorem riemannHurwitz :
    2 * (genusF Fq L : ℤ) - 2 * ellF Fq L 0 =
      (Module.finrank K L : ℤ) * (2 * (genusF Fq K : ℤ) - 2 * ellF Fq K 0) + (diffDiv Fq K L).deg := by
  rw [← ffData_degD, ← ffCotrace_d]
  exact (ffCotrace Fq K L).riemannHurwitz_data ffData_axioms ffData_axioms (ffCotrace_hdeg Fq K L)

end FF

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Lefschetz_PDiv1b =====
section

/-!
# S4-Lefschetz, L6e (1b): any divisor is `l^n`-divisible modulo principal divisors at the finite places

* `exists_fin_div_level`: for any divisor `D` on `F_m` and `l ∤ q`, at some level `(j+1)!` (`m ≤ j`) the conorm of
  `D` agrees with `l^n • z + div f` at every finite place. A degree-one place at infinity (at a large level,
  `JacFrob.degOne`) absorbs the degree of `D`, and `exists_div_level` handles the degree-zero remainder.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places ZetaSB

section PicFin

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

include hk in
/-- **A place at infinity of degree one** at a finite level `lev M0`. -/
theorem exists_inf_degOne :
    ∃ M0 : ℕ, ∃ Q : Place (Lc Fq Ω (lev M0)) (Fc Fq F Ω (lev M0)), Q.isLeft = false ∧ Q.deg = 1 := by
  obtain ⟨w0⟩ := Places.nonempty_infPlace (Lc Fq Ω (lev 0)) (Fc Fq F Ω (lev 0))
  obtain ⟨P, hP⟩ := JacFrob.exists_contB_eq Fq F Ω hk 0 (Sum.inr w0)
  obtain ⟨M0, hM0⟩ := JacFrob.degOne Fq F Ω hk P
  refine ⟨M0, JacFrob.contB Fq F Ω hk M0 P, ?_, hM0 M0 le_rfl⟩
  rw [JacFrob.isLeft_contB, ← JacFrob.isLeft_contB Fq F Ω hk 0 P, hP]
  rfl

end PicFin

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_C_RAT =====
section

/-!
# S4-GOS-C, part RAT: the projective line `𝔽_q(x)`

For `F = 𝔽_q(x)`: `Σ_{P | ∞} ord_P(1/x) deg P = 1` (`degS_rat`), so there is exactly one place over `∞`
(`Subsingleton`), of degree one (`deg_PinfR`); `ℓ(0) = 1` (`ellF_zero_rat`); polynomials of degree `≤ k` lie in
`L(k P_∞)` (`le_ellF_DkR`), so Riemann-Roch gives **`genus_rat : g = 0`** and **`chiC_rat : χ_c(𝔸¹) = 1`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places ZetaSB RR CP4a.Hyp2

section RAT

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

/-- **`𝔽_q(x)` has genus 0.** -/
theorem genus_rat : genusF Fq (RatFunc Fq) = 0 := by
  have h := ellF_eq_of_deg (constField_rat Fq) (D := DkR Fq (2 * genusF Fq (RatFunc Fq) + 1))
    (by rw [deg_DkR]; push_cast; omega)
  have h2 := le_ellF_DkR Fq (2 * genusF Fq (RatFunc Fq) + 1)
  rw [deg_DkR] at h
  push_cast at h
  omega

end RAT

end

end RamanujanPetersson.GOS


end


