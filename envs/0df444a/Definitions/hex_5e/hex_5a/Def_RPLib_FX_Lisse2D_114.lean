-- Prove2me | Definitions.hex_5e.hex_5a.Def_RPLib_FX_Lisse2D_114
-- name    : RPLib_FX_Lisse2D_114
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:01:02.62652+00:00
-- url     : https://prove2.me/theorems/5e5aded8-e8b7-5865-b9ee-7703e7140d42
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 114
-- statement:
--   File 114 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.HasseWeil_A`: S3-ZetaSB, O6b part A: the two-sided bound along a progression
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S3.HasseWeil_B`: S3-ZetaSB, O6b part B: `δ = 1`, `|α_i| ≤ √q` and the Hasse-Weil bound
--   * `S4.Def_RP_CoreA_Pic`: S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`
--   * `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
--   * `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
--   * `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
--   * `S4.Def_RP_JacLaw_GenRole`: S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps
--   * `S4.Def_RP_CoreB_Zeta`: Core B, O4: the zeta link
--   * `S4.Def_RP_CoreB_Div`: Core B, O5 (CB1): `Pic(X̄)[l^∞]` is `l`-divisible
--   * `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
--   * `S4.Def_RP_GOS_B_Rec`: S4-GOS-B, part Rec: the Cayley–Hamilton recurrence for twisted traces, and the scaled character criterion
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_d3.hex_78.Def_RPLib_FX_Lisse2D_113

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 114

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.HasseWeil_A`: S3-ZetaSB, O6b part A: the two-sided bound along a progression
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S3.HasseWeil_B`: S3-ZetaSB, O6b part B: `δ = 1`, `|α_i| ≤ √q` and the Hasse-Weil bound
* `S4.Def_RP_CoreA_Pic`: S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`
* `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
* `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
* `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
* `S4.Def_RP_JacLaw_GenRole`: S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps
* `S4.Def_RP_CoreB_Zeta`: Core B, O4: the zeta link
* `S4.Def_RP_CoreB_Div`: Core B, O5 (CB1): `Pic(X̄)[l^∞]` is `l`-divisible
* `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
* `S4.Def_RP_GOS_B_Rec`: S4-GOS-B, part Rec: the Cayley–Hamilton recurrence for twisted traces, and the scaled character criterion
-/

set_option autoImplicit false

-- ===== S3.HasseWeil_A =====
section

/-!
# S3-ZetaSB, O6b part A: the two-sided bound along a progression

For a function field `F / Fq` with full constant field, `N_m(F) = q ^ m + O(q ^ (m/2))` along `m ∈ D·ℕ`, `D > 0`:
take the Galois closure `E = GalE Fq F n` with a place of degree `ℓ = ℓ_E(0)` (`exists_galE_place`), `D = 2ℓ`,
`Q0 = q ^ (ℓ j)` (so `q ^ m = Q0 ^ 2`), a finite field `L` of large degree, and combine `lower_bound_core` (SB_GalC)
with `upper_bound_core` (SB_Upper).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section HWA

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **O6b (A)**: `|N_{Dj}(F) - q ^ (Dj)| ≤ C √q ^ (Dj)` for all `j ≥ j0`, some `D > 0`. -/
theorem two_sided (hk : Places.constField Fq F = ⊥) :
    ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
      |(Places.numPoints Fq F (D * j) : ℝ) - (Fintype.card Fq : ℝ) ^ (D * j)| ≤
        C * Real.sqrt (Fintype.card Fq) ^ (D * j) := by
  classical
  obtain ⟨n, P0, hP0⟩ := exists_galE_place Fq F
  obtain ⟨p, hchar, r, hp, hcard⟩ := FiniteField.card' Fq
  haveI := hchar
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (GalE Fq F n) p := (Algebra.charP_iff Fq (GalE Fq F n) p).mp hchar
  set ℓ := ellF Fq (GalE Fq F n) 0 with hℓdef
  set gE := genusF Fq (GalE Fq F n) with hgE
  set G := Nat.card (GalE Fq F n ≃ₐ[RatFunc Fq] GalE Fq F n) with hG
  set Ci := Cinf Fq F with hCi
  have hℓ1 : 1 ≤ ℓ := by rw [← hP0]; exact P0.deg_pos
  have hr1 : 1 ≤ (r : ℕ) := r.pos
  refine ⟨2 * ℓ, by omega, (G * (2 * gE + 1) + (2 * gE + 1) + Ci : ℕ), (gE + ℓ) ^ 2 + 1, fun j hj => ?_⟩
  set m := 2 * ℓ * j with hm
  set Q0 := p ^ ((r : ℕ) * (ℓ * j)) with hQ0
  have hj1 : 1 ≤ j := by omega
  have hm0 : m ≠ 0 := by positivity
  have hq : Fintype.card Fq ^ m = Q0 ^ 2 := by
    rw [hcard, ← pow_mul, ← pow_mul]; congr 1; rw [hm]; ring
  have h2j : 2 ^ j ≤ Q0 := by
    calc 2 ^ j ≤ 2 ^ ((r : ℕ) * (ℓ * j)) :=
          Nat.pow_le_pow_right two_pos (by nlinarith)
      _ ≤ Q0 := Nat.pow_le_pow_left hp.two_le _
  have hQ1 : 1 ≤ Q0 := le_trans Nat.one_le_two_pow h2j
  have hQ0lt : (gE + ℓ) ^ 2 < ℓ ^ 2 * Q0 := by
    have h1 : (gE + ℓ) ^ 2 < 2 ^ j := lt_of_lt_of_le (by omega) (j.lt_two_pow_self).le
    have h2 : Q0 ≤ ℓ ^ 2 * Q0 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hℓm : finrank Fq (Places.constField Fq (GalE Fq F n)) ∣ m := by
    rw [← RR.ellF_zero]; exact Dvd.intro (2 * j) (by rw [hm]; ring)
  set M := m * (finrank Fq[X] (Places.Rfin Fq (GalE Fq F n))).factorial with hM
  haveI : NeZero M := ⟨mul_ne_zero hm0 (Nat.factorial_ne_zero _)⟩
  have hL : M ∣ finrank Fq (FiniteField.Extension Fq p M) := by rw [FiniteField.finrank_extension]
  have hlo := lower_bound_core (FiniteField.Extension Fq p M) (closureEmb Fq F n) p ((r : ℕ) * (ℓ * j)) Q0 m
    hm0 rfl hq hℓm hL P0 hP0 hQ0lt
  have hup := upper_bound_core (FiniteField.Extension Fq p M) hk (closureEmb Fq F n) p ((r : ℕ) * (ℓ * j)) Q0 m
    hm0 rfl hq hℓm hL P0 hP0 hQ0lt
  have hsq : Real.sqrt (Fintype.card Fq) ^ m = (Q0 : ℝ) := by
    rw [show m = 2 * (ℓ * j) by rw [hm]; ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), hcard, hQ0]
    push_cast
    rw [← pow_mul]
  have hqm : (Fintype.card Fq : ℝ) ^ m = (Q0 : ℝ) ^ 2 := by exact_mod_cast hq
  rw [hsq, hqm]
  have hlo' : (Q0 : ℝ) ^ 2 ≤ Places.numPoints Fq F m + G * ((2 * gE + 1) * Q0) := by exact_mod_cast hlo
  have hup' : (Places.numPoints Fq F m : ℝ) ≤ Q0 ^ 2 + (2 * gE + 1) * Q0 + Ci := by exact_mod_cast hup
  have hQ1' : (1 : ℝ) ≤ Q0 := by exact_mod_cast hQ1
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ gE := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ Ci := Nat.cast_nonneg _
  push_cast
  rw [abs_sub_le_iff]
  constructor
  · nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hQ1'), mul_nonneg (mul_nonneg hG0 (by positivity : (0 : ℝ) ≤ 2 * gE + 1))
      (by positivity : (0 : ℝ) ≤ Q0)]
  · nlinarith [mul_nonneg hC0 (by positivity : (0 : ℝ) ≤ Q0), mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * gE + 1)
      (by positivity : (0 : ℝ) ≤ Q0)]

end HWA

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

end Classes

section Formula

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The linear recurrence `A_{n+2δ} + q^δ A_n = (1 + q^δ) A_{n+δ}` for `δ ∣ n`, `n ≥ 2g - 1`. -/
theorem numEff_rec (hk : constField Fq F = ⊥) {n : ℕ} (hdvd : delta Fq F ∣ n)
    (hn : 2 * (genusF Fq F : ℤ) - 1 ≤ n) :
    (numEff Fq F (n + 2 * delta Fq F) : ℤ) + (Fintype.card Fq : ℤ) ^ delta Fq F * numEff Fq F n =
      (1 + (Fintype.card Fq : ℤ) ^ delta Fq F) * numEff Fq F (n + delta Fq F) := by
  obtain ⟨h, hh⟩ := numEff_formula hk
  have h0 := hh n hdvd hn
  have h1 := hh (n + delta Fq F) (dvd_add hdvd dvd_rfl) (by push_cast; omega)
  have h2 := hh (n + 2 * delta Fq F) (dvd_add hdvd (dvd_mul_left _ _)) (by push_cast; omega)
  rw [show n + delta Fq F + 1 - genusF Fq F = (n + 1 - genusF Fq F) + delta Fq F by omega, pow_add] at h1
  rw [show n + 2 * delta Fq F + 1 - genusF Fq F = (n + 1 - genusF Fq F) + delta Fq F + delta Fq F by omega,
    pow_add, pow_add] at h2
  have hq : (Fintype.card Fq : ℤ) - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  apply mul_left_cancel₀ hq
  linear_combination h2 + (Fintype.card Fq : ℤ) ^ delta Fq F * h0 -
    (1 + (Fintype.card Fq : ℤ) ^ delta Fq F) * h1

end Formula

end RamanujanPetersson.ZetaSB


end

-- ===== S3.HasseWeil_B =====
section

/-!
# S3-ZetaSB, O6b part B: `δ = 1`, `|α_i| ≤ √q` and the Hasse-Weil bound

For a function field `F / Fq` with full constant field (`q = #Fq`, `g = genusF Fq F`):
* `delta_eq_one`: the least positive divisor degree is `1` (F.K. Schmidt). By `numPoints_powerSum` (any `δ`),
  `δ + Q ^ k - N_{δk} = Σ_z e(z) z ^ k` with `Q = q ^ δ`, `e = δ · count_c - (δ - 1)·[z = Q]`; the two-sided bound
  `two_sided` makes this `O(√Q ^ k)` along `k ∈ D·ℕ`, so (ExpSum) the grouped coefficient at `Q` (`|Q| > √Q`)
  vanishes: `δ · a = δ - 1` with `a ∈ ℕ`, hence `δ = 1`.
* `zeta_shape`: `N_m = 1 + q ^ m - Σ_i α_i ^ m` for all `m ≥ 1`, at most `2g` numbers `α_i`, each `|α_i| ≤ √q`.
* `hasse_weil`: `|N_m - q ^ m - 1| ≤ 2 g √q ^ m` for all `m ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Filter Asymptotics

namespace RamanujanPetersson.ZetaSB

open Places RR

section HWB

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `A_1 = q + 1` in genus `0` (from `numEff_formula` at `n = 0, 1`). -/
theorem numEff_one_of_genus_zero (hk : constField Fq F = ⊥) (hg : genusF Fq F = 0)
    (hδ1 : delta Fq F = 1) : numEff Fq F 1 = 1 + Fintype.card Fq := by
  obtain ⟨h, hh⟩ := numEff_formula hk
  have hq1 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hq0 : ((Fintype.card Fq : ℤ) - 1) ≠ 0 := by omega
  have h0 := hh 0 (by rw [hδ1]; exact one_dvd 0) (by rw [hg]; norm_num)
  have h1 := hh 1 (by rw [hδ1]) (by rw [hg]; norm_num)
  rw [numEff_zero, hg] at h0
  rw [hg] at h1
  simp only [Nat.cast_one, mul_one, Nat.sub_zero, zero_add, pow_one] at h0
  have hfac : ((h : ℤ) - 1) * ((Fintype.card Fq : ℤ) - 1) = 0 := by linear_combination -h0
  have hh1 : (h : ℤ) = 1 := by
    rcases mul_eq_zero.mp hfac with h' | h'
    · linarith
    · exact absurd h' hq0
  have hfac2 : ((numEff Fq F 1 : ℤ) - (1 + Fintype.card Fq)) * ((Fintype.card Fq : ℤ) - 1) = 0 := by
    simp only [Nat.sub_zero] at h1
    linear_combination h1 + ((Fintype.card Fq : ℤ) ^ 2 - 1) * hh1
  rcases mul_eq_zero.mp hfac2 with h' | h'
  · have : (numEff Fq F 1 : ℤ) = 1 + Fintype.card Fq := by linarith
    exact_mod_cast this
  · exact absurd h' hq0

end HWB

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_CoreA_Pic =====
section

/-!
# S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`

`A = Pic(X̄)[l^∞]` (`AddCommGroup.primaryComponent`, automatically inside `Pic⁰(X̄)`: `primary_le_PicBar0`),
`π = piBar` restricted to it (`piA`). The fixed points of `π ^ m` on `A` are the `l`-primary part of
`Pic⁰(X̄)^(π^m) = Pic⁰(X_m)`, of order `l ^ v_l(h_m)` (`card_fix_piA`, from `card_primaryComponent`).
With `card c = 2g`, `Π c_i = q^g` (`card_eq_two_genus`) and the valuation growth of `h_m = Π (1 - c_i^m)`
(`valuation_growth_padic`), the abstract `tate_rank` gives **`tate_rank_Pic`**: `T_l` of the divisible part of
`A` is free of rank `2g` over `ℤ_[l]`, with the Frobenius matrix `M`, `v det (1 - M^n)` equal to `v_l(h_n)` up to the
bounded contribution of the finite part `Phi = A ⧸ D`, and `Phi = 0 ↔ A` divisible `↔ #A[l] = l ^ 2g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial Matrix

namespace RamanujanPetersson.CoreA

open Places ZetaSB PicDescent RR

section Pic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable (hk : constField Fq F = ⊥)

section Descent

variable [IsAlgClosed Ω]

/-- **`A^(π^m)` is the `l`-primary part of `Pic⁰(X_m)`**, of order `l ^ v_l(h_m)`. -/
theorem card_fix_piA (l : ℕ) [hl : Fact l.Prime] (m : ℕ) [NeZero m]
    [Finite (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk))] :
    Nat.card {x : Aℓ Ω hk l // (piA Ω hk l)^[m] x = x} =
      l ^ padicValNat l (Nat.card (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk))) := by
  rw [← card_primaryComponent]
  refine Nat.card_congr
    { toFun := fun x => ⟨⟨x.1.1, AddSubgroup.mem_inf.mpr ⟨?_, primary_le_PicBar0 hk hl.out.ne_zero x.1.2⟩⟩, ?_⟩
      invFun := fun y => ⟨⟨y.1.1, ?_⟩, ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · rw [mem_fixedBar, ← piA_iterate_coe, x.2]
  · obtain ⟨k, hx⟩ := AddCommGroup.mem_primaryComponent.mp x.1.2
    exact AddCommGroup.mem_primaryComponent.mpr ⟨k, Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact hx)⟩
  · obtain ⟨k, hy⟩ := AddCommGroup.mem_primaryComponent.mp y.2
    have := congrArg Subtype.val hy
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at this
    exact AddCommGroup.mem_primaryComponent.mpr ⟨k, this⟩
  · exact Subtype.ext (by rw [piA_iterate_coe]; exact (AddSubgroup.mem_inf.mp y.1.2).1)

end Descent

end Pic

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_Kummer_PicA =====
section

/-!
# S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`

Generic function field `F / Fq` (PicDescent setting), any `Ω` with `F ⊆ Ω`.
* `divN Fq N f`: the divisor `div(f) / N` (integer division of every order); `zsmul_divN` (`N • div(f)/N = div f` when
  `N` divides every order), `divN_pow` (`div(f^N)/N = div f`), `divN_mul`, `div_pow_eq`.
* `conormNN_divN`, `toBar_conNN` (level independence), `psiAt Ω hk N m a = [div(a)/N] ∈ Pic(X̄)`, `psiAt_algebraMap`,
  `psiAt_congr` (only the element of `Ω` matters), `psiAt_mul`, `nsmul_psiAt` (`N`-torsion), `psiAt_mem_PicBar0`.
* `PicBar0N Ω hk N = Pic⁰(X̄)[N]`; `ofBar_eq_toBar`, `exists_lev_toBar`; `exists_psiAt_eq` (every `N`-torsion class of
  `Pic(F_m)` is `[div(a)/N]`), `exists_of_psiAt_eq_zero` (`[div(a)/N] = 0` ⇒ `a / b ^ N` is a constant).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open PicDescent Places ZetaSB
open scoped Polynomial

noncomputable section

section DivN

end DivN

section Lev

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable (hk : constField Fq F = ⊥)

theorem psiAt_algebraMap (N : ℕ) {n n' : ℕ} [NeZero n] [NeZero n'] [Fact (n ∣ n')] (a : Fc Fq F Ω n) :
    psiAt Ω hk N n' (algebraMap (Fc Fq F Ω n) (Fc Fq F Ω n') a) = psiAt Ω hk N n a := by
  rw [psiAt, psiAt, ← conormNN_divN hk, ← conNN_mk, toBar_conNN]

/-- `psiAt` depends only on the element of `Ω`. -/
theorem psiAt_congr (N : ℕ) {n n' : ℕ} [NeZero n] [NeZero n'] (a : Fc Fq F Ω n) (a' : Fc Fq F Ω n')
    (h : (a : Ω) = a') : psiAt Ω hk N n a = psiAt Ω hk N n' a' := by
  have : NeZero (n * n') := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne n')⟩
  have : Fact (n ∣ n * n') := ⟨dvd_mul_right n n'⟩
  have : Fact (n' ∣ n * n') := ⟨dvd_mul_left n' n⟩
  rw [← psiAt_algebraMap hk N (n' := n * n') a, ← psiAt_algebraMap hk N (n' := n * n') a']
  exact congrArg _ (Subtype.ext (by rw [coe_algebraMap_FF, coe_algebraMap_FF, h]))

end Lev

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_PicMap =====
section

/-!
# S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`

Session 10 (compiled). `Psi hk N α = [div(α ^ N) / N]`; parabolic radicals have `N ∣ ord` everywhere
(`dvd_ord_of_par`: finite places by Lev, infinite places by InfMain); `Psi_mul`, `Psi_congr` (depends only on the class),
`Psi_mem`, `mem_fixUnits_of_Psi_eq_zero` (kernel), `exists_Psi_eq` (surjective), `exists_kummerPicEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial PicDescent Places

noncomputable section

section Generic

end Generic

section Curve

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)

theorem Psi_eq {N m : ℕ} [NeZero m] (α : (maxUnram (Rfin Fq F) F)ˣ) (a : Fc Fq F (AlgebraicClosure F) m)
    (haα : ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N = a) :
    Psi hk N α = psiAt (AlgebraicClosure F) hk N m a := by
  have h : ∃ m : ℕ, 0 < m ∧
      ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N ∈ Fc Fq F (AlgebraicClosure F) m :=
    ⟨m, NeZero.pos m, by rw [haα]; exact a.2⟩
  have : NeZero h.choose := ⟨h.choose_spec.1.ne'⟩
  rw [Psi, dif_pos h]
  exact psiAt_congr hk N _ a haα

theorem Psi_of_mem_Fc {N m : ℕ} [NeZero N] [NeZero m] (α : (maxUnram (Rfin Fq F) F)ˣ)
    (b : Fc Fq F (AlgebraicClosure F) m) (hb : ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) = b) :
    Psi hk N α = 0 := by
  have hb0 : b ≠ 0 := by
    have := coe_unit_ne_zero α
    rw [hb] at this
    exact_mod_cast this
  rw [Psi_eq hk α (b ^ N) (by rw [hb, SubmonoidClass.coe_pow]), psiAt_pow hk hb0]

section PsiMap

variable {p e : ℕ} [Fact p.Prime] [CharP F p]

theorem Psi_eq_zero_of_mem_fixUnits (hq : Fintype.card Fq = p ^ e) (he : 0 < e) {N : ℕ} [NeZero N]
    {α : (maxUnram (Rfin Fq F) F)ˣ} (hα : α ∈ fixUnits (pi1geo (Rfin Fq F) F (Fintype.card Fq))) :
    Psi hk N α = 0 := by
  obtain ⟨m, hm, h⟩ := exists_Fc_of_fixed hq he ((mem_fixUnits _ α).1 hα)
  have : NeZero m := ⟨hm.ne'⟩
  exact Psi_of_mem_Fc hk α ⟨_, h⟩ rfl

variable (hq : Fintype.card Fq = p ^ e) (he : 0 < e) {N : ℕ} [NeZero N]
  (hNf : IsUnit (N : Rfin Fq F)) (hNi : IsUnit (N : Rinf Fq F))
  {ζ : maxUnram (Rfin Fq F) F} (hζ : IsPrimitiveRoot ζ N)
  (hζΓ : ∀ σ ∈ pi1geo (Rfin Fq F) F (Fintype.card Fq), σ ζ = ζ) {S : Type}
  (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S)
  (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q) (hlift : BdryLift (Rfin Fq F) F (Rinf Fq F))
  (hNF : (N : F) ≠ 0)

include hk hq he hNf hNi hDB hlift

theorem Psi_mul {α β : (maxUnram (Rfin Fq F) F)ˣ} (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N)
    (hβ : β ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N)
    (hpar : kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D) :
    Psi hk N (α * β) = Psi hk N α + Psi hk N β := by
  obtain ⟨m1, hm1, h1⟩ := exists_Fc_of_rad hq he hα
  obtain ⟨m2, hm2, h2⟩ := exists_Fc_of_rad hq he hβ
  have : NeZero (m1 * m2) := ⟨(Nat.mul_pos hm1 hm2).ne'⟩
  obtain ⟨a, ha_eq⟩ : ∃ a : Fc Fq F (AlgebraicClosure F) (m1 * m2),
      (a : AlgebraicClosure F) = ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N :=
    ⟨⟨_, Fc_le (Fq := Fq) (F := F) (Ω := AlgebraicClosure F) (hnN := dvd_mul_right m1 m2) h1⟩, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b : Fc Fq F (AlgebraicClosure F) (m1 * m2),
      (b : AlgebraicClosure F) = ((β : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N :=
    ⟨⟨_, Fc_le (Fq := Fq) (F := F) (Ω := AlgebraicClosure F) (hnN := dvd_mul_left m2 m1) h2⟩, rfl⟩
  have ha := kFc_ne_zero ha_eq (pow_ne_zero _ (coe_unit_ne_zero α))
  have hb := kFc_ne_zero hb_eq (pow_ne_zero _ (coe_unit_ne_zero β))
  have hdiv := dvd_ord_of_par hk hq he hNf hNi hζ hζΓ D hDB hlift (m1 * m2) ha hα ha_eq.symm hpar
  rw [Psi_eq hk (α * β) (a * b) ?_, Psi_eq hk α a ha_eq.symm, Psi_eq hk β b hb_eq.symm, psiAt_mul hk ha hb hdiv]
  simp only [Units.val_mul, MulMemClass.coe_mul, mul_pow]
  rw [ha_eq, hb_eq]

theorem Psi_congr {α β : (maxUnram (Rfin Fq F) F)ˣ} (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N)
    (hβ : β ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N)
    (hβpar : kclass hζ hζΓ hβ ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D)
    (h : kclass hζ hζΓ hα = kclass hζ hζΓ hβ) : Psi hk N α = Psi hk N β := by
  have hc : β⁻¹ * α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N := mul_mem (inv_mem hβ) hα
  have h1 : kclass hζ hζΓ hα = kclass hζ hζΓ hβ + kclass hζ hζΓ hc := by
    rw [← kclass_mul]
    exact kclass_congr hζ hζΓ (mul_inv_cancel_left β α).symm hα _
  have h0 : kclass hζ hζΓ hc = 0 := by
    have h2 : kclass hζ hζΓ hβ + kclass hζ hζΓ hc = kclass hζ hζΓ hβ + 0 := by rw [add_zero, ← h1, h]
    exact add_left_cancel h2
  have hfix := (kclass_eq_zero_iff hζ hζΓ hc).1 h0
  calc Psi hk N α = Psi hk N (β * (β⁻¹ * α)) := by rw [mul_inv_cancel_left]
    _ = Psi hk N β + Psi hk N (β⁻¹ * α) := Psi_mul hk hq he hNf hNi hζ hζΓ D hDB hlift hβ hc hβpar
    _ = Psi hk N β := by rw [Psi_eq_zero_of_mem_fixUnits hk hq he hfix, add_zero]

theorem Psi_mem_PicBar0N {α : (maxUnram (Rfin Fq F) F)ˣ}
    (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N)
    (hpar : kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D) :
    Psi hk N α ∈ PicBar0N (AlgebraicClosure F) hk N := by
  obtain ⟨m, hm, h1⟩ := exists_Fc_of_rad hq he hα
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, ha_eq⟩ : ∃ a : Fc Fq F (AlgebraicClosure F) m,
      (a : AlgebraicClosure F) = ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N := ⟨⟨_, h1⟩, rfl⟩
  have ha := kFc_ne_zero ha_eq (pow_ne_zero _ (coe_unit_ne_zero α))
  have hdiv := dvd_ord_of_par hk hq he hNf hNi hζ hζΓ D hDB hlift m ha hα ha_eq.symm hpar
  rw [Psi_eq hk α a ha_eq.symm]
  exact ⟨psiAt_mem_PicBar0 hk ha hdiv, nsmul_psiAt hk ha hdiv⟩

include hNF in
/-- **Kernel**: a parabolic radical with `Ψ α = 0` is a `π₁^geo`-fixed unit (`α = u · b`, `u` constant, `b ∈ F_m`). -/
theorem mem_fixUnits_of_Psi_eq_zero {α : (maxUnram (Rfin Fq F) F)ˣ}
    (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N)
    (hpar : kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D)
    (h0 : Psi hk N α = 0) : α ∈ fixUnits (pi1geo (Rfin Fq F) F (Fintype.card Fq)) := by
  obtain ⟨m, hm, h1⟩ := exists_Fc_of_rad hq he hα
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, ha_eq⟩ : ∃ a : Fc Fq F (AlgebraicClosure F) m,
      (a : AlgebraicClosure F) = ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N := ⟨⟨_, h1⟩, rfl⟩
  have hα0 := coe_unit_ne_zero α
  have ha := kFc_ne_zero ha_eq (pow_ne_zero _ hα0)
  have hdiv := dvd_ord_of_par hk hq he hNf hNi hζ hζΓ D hDB hlift m ha hα ha_eq.symm hpar
  rw [Psi_eq hk α a ha_eq.symm] at h0
  obtain ⟨b, hb, c, hc⟩ := exists_of_psiAt_eq_zero hk ha hdiv h0
  have hb0 : (b : AlgebraicClosure F) ≠ 0 := fun h => hb (Subtype.ext (h.trans (ZeroMemClass.coe_zero _).symm))
  have hcΩ : ((c : Lc Fq (AlgebraicClosure F) m) : AlgebraicClosure F) =
      ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N / (b : AlgebraicClosure F) ^ N := by
    have h3 := congrArg Subtype.val hc
    rw [coe_algebraMap_LF, IntermediateField.coe_div, IntermediateField.coe_pow, ha_eq] at h3
    exact h3
  have hu : (((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) / (b : AlgebraicClosure F)) ^ N =
      ((c : Lc Fq (AlgebraicClosure F) m) : AlgebraicClosure F) := by rw [div_pow, hcΩ]
  have hc0 : ((c : Lc Fq (AlgebraicClosure F) m) : AlgebraicClosure F) ≠ 0 := by
    rw [hcΩ]; exact div_ne_zero (pow_ne_zero _ hα0) (pow_ne_zero _ hb0)
  have hrN : Nat.Coprime (Fintype.card Fq) N := by rw [hq]; exact coprime_q F p N hNF
  have hconst := isConst_of_pow_eq Fintype.one_lt_card hm hrN (mem_Lc.1 c.2) hc0 hu
  have hconst' : IsConst (p ^ e) (((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) / (b : AlgebraicClosure F)) := by
    rw [← hq]; exact hconst
  have huU := mem_maxUnram_of_isConst (Rfin Fq F) he hconst'
  have hFc : Fc Fq F (AlgebraicClosure F) m ≤ maxUnram (Rfin Fq F) F := by
    rw [maxUnram_eq_sSup]; exact le_sSup (Fc_mem_unramSet hq he m)
  have hbU := hFc b.2
  have hconstU : IsConst (Fintype.card Fq) (⟨_, huU⟩ : maxUnram (Rfin Fq F) F) := by
    obtain ⟨n, hn, hpow⟩ := hconst
    exact ⟨n, hn, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hpow)⟩
  have hαeq : (α : maxUnram (Rfin Fq F) F) = ⟨_, huU⟩ * ⟨_, hbU⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul]
    exact (div_mul_cancel₀ _ hb0).symm
  refine (mem_fixUnits _ α).2 fun σ hσ => ?_
  rw [hαeq, map_mul, (mem_pi1geo _ _ _ σ).1 hσ _ hconstU, fixed_of_mem_Fc hq he m σ hσ ⟨_, hbU⟩ b.2]

/-- **Surjectivity**: every `z ∈ Pic⁰(X̄)[N]` is `Ψ α` for a parabolic radical `α`. -/
theorem exists_Psi_eq {z : PicBar (AlgebraicClosure F) hk} (hz : z ∈ PicBar0N (AlgebraicClosure F) hk N) :
    ∃ α : (maxUnram (Rfin Fq F) F)ˣ, ∃ hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N,
      kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D ∧ Psi hk N α = z := by
  obtain ⟨j, y, rfl⟩ := exists_lev_toBar hk z
  obtain ⟨a, ha, hdiv, hpsi⟩ := exists_psiAt_eq hk y hz.2
  have ha0 : (a : AlgebraicClosure F) ≠ 0 := fun h => ha (Subtype.ext (h.trans (ZeroMemClass.coe_zero _).symm))
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (a : AlgebraicClosure F) (NeZero.pos N)
  have hγU : γ ∈ maxUnram (Rfin Fq F) F :=
    (forall_dvd_ord_iff hk hq he (lev j) hNf ha).1 (fun v => hdiv (Sum.inl v)) γ hγ
  have hγ0 : (⟨γ, hγU⟩ : maxUnram (Rfin Fq F) F) ≠ 0 := by
    intro h
    have hγ' : γ = 0 := (congrArg Subtype.val h).trans (ZeroMemClass.coe_zero _)
    apply ha0
    rw [← hγ, hγ', zero_pow (NeZero.ne N)]
  have haα : (((Units.mk0 _ hγ0 : (maxUnram (Rfin Fq F) F)ˣ) : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N =
      a := hγ
  have hα : Units.mk0 _ hγ0 ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N := by
    refine (mem_rad _ _ _).2 fun σ hσ => fixed_of_mem_Fc hq he (lev j) σ hσ _ ?_
    rw [SubmonoidClass.coe_pow, haα]
    exact a.2
  refine ⟨_, hα, (kclass_mem_curveH1par_iff_ord hk hq he (lev j) hNi hζ hζΓ D hDB hlift ha hα haα).2.2
    (fun v => hdiv (Sum.inr v)), ?_⟩
  rw [Psi_eq hk _ a haα, hpsi]

include hNF in
/-- **K5d**: `H¹_par(π₁^geo, Z/N) ≃+ Pic⁰(X̄)[N]`, `[kchar α] ↦ [div(α ^ N) / N]`. -/
theorem exists_kummerPicEquiv :
    ∃ Φ : curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D ≃+ PicBar0N (AlgebraicClosure F) hk N,
      ∀ (α : (maxUnram (Rfin Fq F) F)ˣ) (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N)
        (hpar : kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D),
        (Φ ⟨kclass hζ hζΓ hα, hpar⟩ : PicBar (AlgebraicClosure F) hk) = Psi hk N α := by
  choose r hr hrx using fun x : curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D =>
    kclass_surjective hζ hζΓ x.1
  have hrpar : ∀ x, kclass hζ hζΓ (hr x) ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D :=
    fun x => by rw [hrx x]; exact x.2
  let f : curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D →+ PicBar0N (AlgebraicClosure F) hk N :=
    AddMonoidHom.mk'
      (fun x => ⟨Psi hk N (r x), Psi_mem_PicBar0N hk hq he hNf hNi hζ hζΓ D hDB hlift (hr x) (hrpar x)⟩)
      (fun x y => Subtype.ext (by
        show Psi hk N (r (x + y)) = Psi hk N (r x) + Psi hk N (r y)
        rw [← Psi_mul hk hq he hNf hNi hζ hζΓ D hDB hlift (hr x) (hr y) (hrpar x)]
        refine Psi_congr hk hq he hNf hNi hζ hζΓ D hDB hlift (hr (x + y)) (mul_mem (hr x) (hr y)) ?_ ?_
        · rw [kclass_mul hζ hζΓ (hr x) (hr y), hrx x, hrx y]; exact add_mem x.2 y.2
        · exact ((hrx (x + y)).trans (Submodule.coe_add x y)).trans
            ((congrArg₂ (· + ·) (hrx x) (hrx y)).symm.trans (kclass_mul hζ hζΓ (hr x) (hr y)).symm)))
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : Psi hk N (r x) = 0 := congrArg Subtype.val hx
    have hfix := mem_fixUnits_of_Psi_eq_zero hk hq he hNf hNi hζ hζΓ D hDB hlift hNF (hr x) (hrpar x) h0
    exact Subtype.ext ((hrx x).symm.trans ((kclass_eq_zero_iff hζ hζΓ (hr x)).2 hfix))
  have hsurj : Function.Surjective f := by
    intro z
    have key := exists_Psi_eq hk hq he hNf hNi hζ hζΓ D hDB hlift z.2
    obtain ⟨α, hα, hpar, hΨ⟩ := key
    exact ⟨⟨kclass hζ hζΓ hα, hpar⟩, Subtype.ext
      ((Psi_congr hk hq he hNf hNi hζ hζΓ D hDB hlift (hr _) hα hpar (hrx _)).trans hΨ)⟩
  exact ⟨AddEquiv.ofBijective f ⟨hinj, hsurj⟩, fun α hα hpar =>
    Psi_congr hk hq he hNf hNi hζ hζΓ D hDB hlift (hr _) hα hpar (hrx _)⟩

end PsiMap

end Curve

end

end Kummer
end RamanujanPetersson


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

end DivFrob

section FrobPic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable (hk : constField Fq F = ⊥)

/-- `[div(π a)/N] = π [div(a)/N]`. -/
theorem psiAt_frobF (N m : ℕ) [NeZero m] (a : Fc Fq F Ω m) :
    psiAt Ω hk N m (frobF (isConstExt_Fc Fq F Ω hk m) a) = piBar Ω hk (psiAt Ω hk N m a) := by
  unfold psiAt
  rw [piBar_toBar, divN_frobF, ← frobN_mk]

end FrobPic

section Curve

section PsiFrob

end PsiFrob

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_Bridge =====
section

/-!
# S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)

* `tatePicN`: the CoreA Tate coordinates at level `n` as a map `(ℤ/l^n)^s → Pic⁰(X̄)[l^n]`; bijective when
  `A = Pic(X̄)[l^∞]` is divisible (CB1), and `π` acts by `M mod l^n` (`tatePic_frob`).
* `CoreBHyp`: Core B (CB1 + CB2) as an explicit `Prop`: `A` is `l`-divisible, and every CoreA Tate matrix of `π`
  has characteristic polynomial `Π (X - ω_i) ∈ ℤ[X]` for the zeta roots `ω`.
* `trace_of_picEquiv`: for any `ZMod (l^n)`-module `H` with an additive `Φ : H ≃ Pic⁰(X̄)[l^n]` such that
  `π (Φ (f x)) = q Φ x`, `Tr(f^m | H) = 1 + q^m - N_m` (via `exists_tateEquivN`, `coords_key`, `trace_pow_of_coords`).
* `trace_frobPar` (review R4): with the F-equivariant Kummer isomorphism `H¹_par ≃ Pic⁰(X̄)[l^n]` (S4-Kummer),
  `Tr(F^m | H¹_par(Ū, ℤ/l^n)) = 1 + q^m - N_m` for the geometric Frobenius `F`, all `m ≥ 1`.
-/

set_option autoImplicit false

open Polynomial Matrix

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer

section LinAlg

end LinAlg

section Abstract

end Abstract

section Tate

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable (hk : constField Fq F = ⊥)
variable {l : ℕ} [Fact l.Prime] {k0 : ℕ}
  (hdiv : ∀ y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, ∃ z, l • z = y) {s : ℕ}
  (b1 : Fin s → (smulHom (Aℓ Ω hk l) (l ^ k0)).range) (hb1 : ∀ i, l • b1 i = 0)

theorem tatePic_mem (n : ℕ) (cb : Fin s → ZMod (l ^ n)) :
    tatePic hk hdiv b1 hb1 n cb ∈ PicBar0N Ω hk (l ^ n) := by
  refine ⟨primary_le_PicBar0 hk (Fact.out : l.Prime).ne_zero (tateMap hdiv b1 hb1 n cb : Aℓ Ω hk l).2, ?_⟩
  have h := congrArg (fun y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range => ((y : Aℓ Ω hk l) : PicBar Ω hk))
    (tateMap_smul_eq_zero hdiv b1 hb1 n cb)
  simpa [tatePic] using h

/-- Level-`n` Tate coordinates of `Pic⁰(X̄)[l^n]`. -/
noncomputable def tatePicN (n : ℕ) : (Fin s → ZMod (l ^ n)) →+ PicBar0N Ω hk (l ^ n) :=
  (tatePic hk hdiv b1 hb1 n).codRestrict _ (tatePic_mem hk hdiv b1 hb1 n)

theorem coe_tatePicN (n : ℕ) (cb : Fin s → ZMod (l ^ n)) :
    (tatePicN hk hdiv b1 hb1 n cb : PicBar Ω hk) = tatePic hk hdiv b1 hb1 n cb := rfl

/-- With `A` divisible (`D = A`), the Tate coordinates give `(ℤ/l^n)^s ≅ Pic⁰(X̄)[l^n]`. -/
theorem tatePicN_bijective (hinj : ∀ N, Function.Injective (tateMap hdiv b1 hb1 N))
    (hsurj : ∀ N (x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range), l ^ N • x = 0 → ∃ cb, tateMap hdiv b1 hb1 N cb = x)
    (htop : (smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤) (n : ℕ) :
    Function.Bijective (tatePicN hk hdiv b1 hb1 n) := by
  refine ⟨fun a b hab => hinj n ?_, fun z => ?_⟩
  · have h := congrArg (fun z : PicBar0N Ω hk (l ^ n) => (z : PicBar Ω hk)) hab
    exact Subtype.ext (Subtype.ext h)
  · obtain ⟨-, hzn⟩ : (z : PicBar Ω hk) ∈ PicBar0 Ω hk ∧ l ^ n • (z : PicBar Ω hk) = 0 := z.2
    have hA : (z : PicBar Ω hk) ∈ AddCommGroup.primaryComponent (PicBar Ω hk) l := ⟨n, hzn⟩
    have hy : (⟨z, hA⟩ : Aℓ Ω hk l) ∈ (smulHom (Aℓ Ω hk l) (l ^ k0)).range := htop ▸ AddSubgroup.mem_top _
    obtain ⟨cb, hcb⟩ := hsurj n ⟨⟨z, hA⟩, hy⟩ (Subtype.ext (Subtype.ext (by simpa using hzn)))
    refine ⟨cb, Subtype.ext ?_⟩
    rw [coe_tatePicN]
    simp only [tatePic, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, hcb]

/-- With `A` divisible: an additive `(ℤ/l^n)^s ≃ Pic⁰(X̄)[l^n]` on which `π` acts by `M mod l^n`. -/
theorem exists_tateEquiv (hinj : ∀ N, Function.Injective (tateMap hdiv b1 hb1 N))
    (hsurj : ∀ N (x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range), l ^ N • x = 0 → ∃ cb, tateMap hdiv b1 hb1 N cb = x)
    (htop : (smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤) {M : Matrix (Fin s) (Fin s) ℤ_[l]}
    (hM : IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M) (n : ℕ) :
    ∃ E : (Fin s → ZMod (l ^ n)) ≃+ PicBar0N Ω hk (l ^ n), ∀ v,
      piBar Ω hk (E v : PicBar Ω hk) = (E (M.map (PadicInt.toZModPow n) *ᵥ v) : PicBar Ω hk) :=
  ⟨AddEquiv.ofBijective _ (tatePicN_bijective hk hdiv b1 hb1 hinj hsurj htop n),
    fun v => tatePic_frob hk hdiv b1 hb1 hM n v⟩

/-- `exists_tateEquiv` at a level `N = l ^ n`, with the reduced matrix's characteristic polynomial. -/
theorem exists_tateEquivN (hinj : ∀ N, Function.Injective (tateMap hdiv b1 hb1 N))
    (hsurj : ∀ N (x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range), l ^ N • x = 0 → ∃ cb, tateMap hdiv b1 hb1 N cb = x)
    (htop : (smulHom (Aℓ Ω hk l) (l ^ k0)).range = ⊤) {M : Matrix (Fin s) (Fin s) ℤ_[l]}
    (hM : IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M) (n N : ℕ) (hN : N = l ^ n) (P0 : ℤ[X])
    (hMP : M.charpoly = P0.map (Int.castRingHom ℤ_[l])) :
    ∃ (E : (Fin s → ZMod N) ≃+ PicBar0N Ω hk N) (Mn : Matrix (Fin s) (Fin s) (ZMod N)),
      Mn.charpoly = P0.map (Int.castRingHom (ZMod N)) ∧
      ∀ v, piBar Ω hk (E v : PicBar Ω hk) = (E (Mn *ᵥ v) : PicBar Ω hk) := by
  subst hN
  obtain ⟨E, hE⟩ := exists_tateEquiv hk hdiv b1 hb1 hinj hsurj htop hM n
  refine ⟨E, M.map (PadicInt.toZModPow n), ?_, hE⟩
  rw [Matrix.charpoly_map, hMP, Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

end Tate

section Frob

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p]
variable {N : ℕ} [NeZero N] {S : Type} (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S)

/-- The geometric Frobenius `F` on `H¹_par(Ū, ℤ/N) = H¹(X̄, ℤ/N)`. -/
noncomputable def frobPar (φ : Pi1 (Rfin Fq F) F) :
    Module.End (ZMod N) (curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D) :=
  (geomFrobH1 (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) φ).restrict
    (fun _ hx => geomFrobH1_mem_curveH1par _ D φ hx)

end Frob

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacLaw_Law =====
section

/-!
# S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities

* `eq_of_ptSet_eq`: reduced points of `Sym^n` with the same support are equal.
* `back_mr`, `back_rm` (supports, two swap steps each): `r(a, m(a,b)) = b` and `m(a, r(a,c)) = c`.
* Generic source `T` (reduced, f.g.): `mOut D3 D2 c0 c1 φa φb : Sym^g → T[1/u3][1/u2]` with points
  `ν2(ν3(a + b + c0) + c1)`, and `rOut D3 D2 c0 c1 φa φc` with points `ν3(a + ν2(c + c1) + c0)` (the inverse
  `l(c,b)` of the other translation is `rOut` with `φa := φb` and its own data); point lemmas `pts_mOut`, `pts_rOut`.
* Composite identities at points: `r_mOut`, `l_mOut`, `m_rOut`, `m_lOut`.
* `LawData K F`: padding tuples and six choice data (roles m, r, l at levels 3 and 2, same `Hn` per level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

end NuData

section Maps

variable {T : Type*} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]

/-- Inner step of `m`: `ν3(a + b + c0)` on `T[1/u3]`. -/
noncomputable def mIn {r3 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3))
    (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)) (φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T) :
    SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] Localization.Away (padMap (sumMap φa φb) c0 rfl D3.good) :=
  D3.nuStep (padMap (sumMap φa φb) c0 rfl)

/-- **The law** `m(a,b) = ν2(ν3(a + b + c0) + c1)` on `T[1/u3][1/u2]`. -/
noncomputable def mOut {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3))
    (D2 : NuData K F (genusFK K F + r2)) (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K))
    (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K)) (φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T) :
    SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K]
      Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) :=
  D2.nuStep (padMap (mIn D3 c0 φa φb) c1 rfl)

/-- Inner step of `r`: `ν2(c + c1)` on `T[1/v2]`. -/
noncomputable def rIn {r2 : ℕ} (D2 : NuData K F (genusFK K F + r2)) (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K))
    (φc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T) :
    SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] Localization.Away (padMap φc c1 rfl D2.good) :=
  D2.nuStep (padMap φc c1 rfl)

end Maps

section Comp

end Comp

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenRole =====
section

/-!
# S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps

* `exists_enum`: an injective tuple enumerating a finset.
* **`exists_role`**: from a section `s` with exact pole divisor `Hn` and full reduced zero set `Z`, and `A ⊆ Z`
  with `#A = d` and `Z \ A` nonspecial: a `NuData` with `Hn` that is good on `A` with `ν(A) = Z \ A`.
* `ne_u3`, **`ne_numA_m`**, **`ne_numA_r`**: a point `z` of `T` where the inner and outer units of `mOut` /
  `rOut` do not vanish (so `z` lifts to `D(numA _)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section GenRole

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

section Wit

variable {T : Type u} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]
  {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3)) (D2 : NuData K F (genusFK K F + r2))
  (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)) (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K))

/-- **The units of `m` at a point**: `z(u3) ≠ 0` and `z(num u2) ≠ 0`. -/
theorem ne_numA_m (φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T) (z : T →ₐ[K] K)
    {A3 E : Finset (Places.Rfin K F →ₐ[K] K)}
    (hA : ptSet (z.comp φa) ∪ ptSet (z.comp φb) ∪ Finset.univ.image c0 = A3)
    (h3 : ∀ y : SymRing K (Places.Rfin K F) (genusFK K F + genusFK K F + r3) →ₐ[K] K, ptSet y = A3 →
      y D3.good ≠ 0 ∧ D3.nuF y = E)
    (h2 : ∀ y : SymRing K (Places.Rfin K F) (genusFK K F + r2) →ₐ[K] K, ptSet y = E ∪ Finset.univ.image c1 →
      y D2.good ≠ 0) :
    z (numA (padMap (mIn D3 c0 φa φb) c1 rfl D2.good)) ≠ 0 := by
  have hu := ne_u3 D3 c0 φa φb z hA fun y hy => (h3 y hy).1
  obtain ⟨x, hx⟩ := exists_baseAway _ z hu
  have key : x (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) ≠ 0 := by
    have e : x (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) =
        (x.comp (padMap (mIn D3 c0 φa φb) c1 rfl)) D2.good := rfl
    rw [e, comp_padMap]
    refine h2 _ ?_
    rw [ptSet_padPt]
    have e2 : ptSet (x.comp (mIn D3 c0 φa φb)) = E := by
      rw [mIn, NuData.ptSet_nuStep, hx]
      exact (h3 _ (by rw [comp_padMap, ptSet_padPt, comp_sumMap, ptSet_sumPt, hA])).2
    rw [e2]
  have h := (numA_pt (K := K) _ x).2 key
  have hx' : x.comp (awayι (K := K) (padMap (sumMap φa φb) c0 rfl D3.good)) = z := hx
  rwa [hx'] at h

end Wit

end GenRole

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_CoreB_Zeta =====
section

/-!
# Core B, O4: the zeta link

* `multiset_eq_of_powerSum_le`: `#c ≤ #ω`, `0 ∉ ω` and equal power sums force `c = ω`.
* `coe_piBar0_pow`, `card_ker_one_sub_X_pow_piBar0`: `ker (1 - π^m) = Pic⁰(X̄)^(π^m)`.
* `piBar0_injective`: the Frobenius is injective on `Pic⁰(X̄)`.
* `zeta_link D`: for degree data `D` on `ℤ[π]`, `gD = g` and `χ_D = P0` with `P0 ∈ ℤ[X]` the zeta polynomial
  `Π (X - ω_i)` (for any `c` with `#c ≤ 2g` and the point-count formula).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

theorem piBar0_injective : Function.Injective (piBar0 Fq F Ω hk) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨m, hm, hfix⟩ := CoreA.exists_piBar_iterate_eq hk (z : PicBar Ω hk)
  have h1 : piBar Ω hk (z : PicBar Ω hk) = 0 := by rw [← coe_piBar0, hz, ZeroMemClass.coe_zero]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_fixed (map_zero (piBar Ω hk)) k] at hfix
  exact Subtype.ext hfix.symm

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_CoreB_Div =====
section

/-!
# Core B, O5 (CB1): `Pic(X̄)[l^∞]` is `l`-divisible

* `not_ringChar_dvd`: `p ∤ l` for a prime `l ∤ q`.
* `torsEquiv`: `Aℓ[l] ≃ Pic⁰(X̄)[l]`.
* `divisible_Aℓ` (CB1): `#Pic⁰(X̄)[l] = l^(2g)` (degree data) and CoreA's `tate_rank_Pic` give divisibility.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- `Aℓ[l] ≃ Pic⁰(X̄)[l]`. -/
noncomputable def torsEquiv (l : ℕ) [hl : Fact l.Prime] :
    {x : Aℓ Ω hk l // l • x = 0} ≃ Tors (PicBar0 Ω hk) l where
  toFun x := ⟨⟨x.1.1, primary_le_PicBar0 hk hl.out.ne_zero x.1.2⟩, by
    have h0 : l • (x.1.1 : PicBar Ω hk) = 0 := congrArg Subtype.val x.2
    ext; exact h0⟩
  invFun y := ⟨⟨y.1.1, by
      have h0 : l • (y.1.1 : PicBar Ω hk) = 0 := congrArg Subtype.val y.2
      exact AddCommGroup.mem_primaryComponent.2 ⟨1, by rw [pow_one]; exact h0⟩⟩, by
    have h0 : l • (y.1.1 : PicBar Ω hk) = 0 := congrArg Subtype.val y.2
    ext; exact h0⟩
  left_inv _ := rfl
  right_inv _ := rfl

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_CoreB_Key =====
section

/-!
# Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)

* Tate matrices are closed under `0`, `-`, `+`, integer constants and polynomial evaluation (`isTateMat_aeval`).
* `h1inj_of_injective`, `h1span_of_card`: the basis hypotheses of CoreA from injectivity of `tateMap 1` and the count
  `#D[l] ≤ l^s`.
* `iotaG`: `D = l^k0 A ↪ Pic⁰(X̄)`, `π`-equivariant; `card_kerD`: `#ker F(π|D) = l ^ v_l(#ker F(π))`.
* `norm_deg_eq_norm_det` (hkey for `deg F ≠ 0`).
-/

set_option autoImplicit false

open Polynomial
open scoped Matrix

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

section Gen

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- `D = l^k0 A ↪ Pic⁰(X̄)`. -/
noncomputable def iotaG (l k0 : ℕ) [hl : Fact l.Prime] :
    (smulHom (Aℓ Ω hk l) (l ^ k0)).range →+ PicBar0 Ω hk :=
  (AddSubgroup.inclusion (primary_le_PicBar0 (Ω := Ω) hk hl.out.ne_zero)).comp
    (smulHom (Aℓ Ω hk l) (l ^ k0)).range.subtype

variable (l k0 : ℕ) [hl : Fact l.Prime]

omit [IsAlgClosed Ω] in
theorem coe_iotaG (x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range) :
    ((iotaG Fq F Ω hk l k0 x : PicBar0 Ω hk) : PicBar Ω hk) = ((x : Aℓ Ω hk l) : PicBar Ω hk) := rfl

omit [IsAlgClosed Ω] in
theorem iotaG_injective : Function.Injective (iotaG Fq F Ω hk l k0) :=
  fun _ _ h => Subtype.ext (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))

theorem iotaG_endD (x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range) :
    iotaG Fq F Ω hk l k0 (endD (piA Ω hk l) (l ^ k0) x) = piBar0 Fq F Ω hk (iotaG Fq F Ω hk l k0 x) :=
  Subtype.ext rfl

theorem iotaG_aeval (P : ℤ[X]) (x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range) :
    iotaG Fq F Ω hk l k0 (aeval (endD (piA Ω hk l) (l ^ k0)) P x) =
      aeval (piBar0 Fq F Ω hk) P (iotaG Fq F Ω hk l k0 x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have e : (aeval (endD (piA Ω hk l) (l ^ k0)) (P + Q)) x =
        aeval (endD (piA Ω hk l) (l ^ k0)) P x + aeval (endD (piA Ω hk l) (l ^ k0)) Q x := by
      rw [map_add]; rfl
    rw [e, map_add, hP, hQ, map_add, LinearMap.add_apply]
  | monomial n a =>
    have e1 : ∀ y, (aeval (endD (piA Ω hk l) (l ^ k0)) (monomial n a)) y =
        a • (endD (piA Ω hk l) (l ^ k0))^[n] y := fun y => by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
        Int.coe_castRingHom]
      show (a : AddMonoid.End _) ((endD (piA Ω hk l) (l ^ k0) ^ n) y) = _
      rw [AddMonoid.End.intCast_apply, AddMonoid.End.coe_pow]
    have e2 : ∀ y, (aeval (piBar0 Fq F Ω hk) (monomial n a)) y = a • (piBar0 Fq F Ω hk)^[n] y := fun y => by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
        Int.coe_castRingHom, Module.End.mul_apply, Module.End.intCast_apply, Module.End.coe_pow]
    rw [e1, e2, map_zsmul,
      Function.Semiconj.iterate_right (fun y => iotaG_endD Fq F Ω hk l k0 y) n x]

/-- `#ker F(π|D) = #(ker F(π) on Pic⁰(X̄))[l^∞] = l ^ v_l(#ker F(π))` (`A` divisible, so `D = A`). -/
theorem card_kerD (hA : ∀ y : Aℓ Ω hk l, ∃ z, l • z = y) (P : ℤ[X])
    [Finite (LinearMap.ker (aeval (piBar0 Fq F Ω hk) P))] :
    Nat.card {x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range // aeval (endD (piA Ω hk l) (l ^ k0)) P x = 0} =
      l ^ padicValNat l (Nat.card (LinearMap.ker (aeval (piBar0 Fq F Ω hk) P))) := by
  rw [← card_primaryComponent l]
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨⟨iotaG Fq F Ω hk l k0 x.1, ?_⟩, ?_⟩) ⟨?_, ?_⟩)
  · rw [LinearMap.mem_ker, ← iotaG_aeval, x.2]
    exact map_zero _
  · obtain ⟨k, hx⟩ := AddCommGroup.mem_primaryComponent.mp x.1.1.2
    exact AddCommGroup.mem_primaryComponent.mpr ⟨k, Subtype.ext (Subtype.ext (by
      simp only [AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero]; exact hx))⟩
  · intro a b h
    exact Subtype.ext (iotaG_injective Fq F Ω hk l k0 (congrArg (fun z => z.1.1) h))
  · intro y
    have hyA : (y.1.1.1 : PicBar Ω hk) ∈ AddCommGroup.primaryComponent (PicBar Ω hk) l := by
      obtain ⟨k, hy⟩ := AddCommGroup.mem_primaryComponent.mp y.2
      have h1 := congrArg (fun z => (z.1.1 : PicBar Ω hk)) hy
      simp only [AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero] at h1
      exact AddCommGroup.mem_primaryComponent.mpr ⟨k, h1⟩
    let w : (smulHom (Aℓ Ω hk l) (l ^ k0)).range := ⟨⟨y.1.1.1, hyA⟩, mem_range_pow hA k0 _⟩
    have hw : iotaG Fq F Ω hk l k0 w = y.1.1 := Subtype.ext rfl
    refine ⟨⟨w, ?_⟩, ?_⟩
    · apply iotaG_injective Fq F Ω hk l k0
      rw [iotaG_aeval, hw, LinearMap.mem_ker.mp y.1.2, map_zero (iotaG Fq F Ω hk l k0)]
    · exact Subtype.ext (Subtype.ext hw)

end Spec

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_GOS_B_Rec =====
section

/-!
# S4-GOS-B, part Rec: the Cayley–Hamilton recurrence for twisted traces, and the scaled character criterion

* `comp_pow_of_comm` / `comp_aeval_of_comm`: `d ∘ F^j = F'^j ∘ d` and `d ∘ b(F) = b(F') ∘ d` for a chain map;
* **`sum_coeff_twisted_eq_zero`**: on a three-term complex over a field, if `b(F)` (`b ∈ ℤ[X]`) induces `0` on
  cohomology and `ρ(g)` is a chain map, then `Σ_j b_j χ(ρ(g) ∘ F^j) = 0` (Hopf);
* **`eq_mul_Phi_of_congr`**: the version of `eq_Phi_of_congr` scaled by `b₀ : ℤ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial LinearMap

namespace RamanujanPetersson.GOS

section RecAlg

end RecAlg

section Ass

open Classical

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G (RatFunc Fq) L]

/-- **Scaled character criterion**: `r = b₀ Φ` from Fermat congruences and the `b₀`-scaled cyclic subgroup sums. -/
theorem eq_mul_Phi_of_congr (hfin : letI := actRfin Fq (RatFunc Fq) L G;
      ∀ Q : IsDedekindDomain.HeightOneSpectrum (Places.Rfin Fq L), Q.asIdeal.inertia G = ⊥)
    (b0 : ℤ) (r : G → ℤ) (N0 : ℕ)
    (h1 : ∀ σ : G, ∀ l : ℕ, l.Prime → N0 < l → ((r (σ ^ l) : ZMod l) = (r σ : ZMod l)))
    (h2 : ∀ τ : G, ∑ h : Subgroup.zpowers τ, r h =
      b0 * ((Nat.card (Subgroup.zpowers τ) : ℤ) * chiC Fq (fixF Fq L G (Subgroup.zpowers τ)))) :
    ∀ σ : G, r σ = b0 * Phi Fq (RatFunc Fq) L G σ := by
  have key := eq_zero_of_sum_pow (G := G) (R := ℤ) Set.univ (fun _ _ _ => Set.mem_univ _)
    (fun τ _ => isOfFinOrder_of_finite τ) (fun σ => r σ - b0 * Phi Fq (RatFunc Fq) L G σ)
    (fun τ _ => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_zpowers_eq_sum_range r τ,
        ← sum_zpowers_eq_sum_range (Phi Fq (RatFunc Fq) L G) τ, h2 τ,
        sum_Phi_subgroup Fq L G _ hfin, sub_self])
    (fun τ _ c hc => by
      rw [pow_eq_of_prime_congr r N0 h1 τ hc, Phi_pow_of_coprime Fq (RatFunc Fq) L G τ hc])
  intro σ
  have := key σ (Set.mem_univ _)
  omega

end Ass

end RamanujanPetersson.GOS

end

end


