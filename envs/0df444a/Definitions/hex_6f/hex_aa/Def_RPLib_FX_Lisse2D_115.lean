-- Prove2me | Definitions.hex_6f.hex_aa.Def_RPLib_FX_Lisse2D_115
-- name    : RPLib_FX_Lisse2D_115
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:03:45.775645+00:00
-- url     : https://prove2.me/theorems/6faae4aa-1994-5f75-84f0-d93658835910
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 115
-- statement:
--   File 115 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
--   * `S3.HasseWeil_B`: S3-ZetaSB, O6b part B: `δ = 1`, `|α_i| ≤ √q` and the Hasse-Weil bound
--   * `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
--   * `S4.Def_RP_JacLaw_Assoc`: S4-JacLaw, file O8e: associativity of the law
--   * `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
--   * `S4.Def_RP_JacLaw_GenRole`: S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps
--   * `S4.Def_RP_JacLaw_GenWit`: S4-JacLaw, file O9h (G5 GenWit): a witness point for the law data
--   * `S4.Def_RP_JacComplete_PicLw`: The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)
--   * `S4.Def_RP_JacComplete_CommLaw`: The Jacobian (unit S4-JacComplete), part `CommLaw` (L22: Weil's law is commutative at points)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_5e.hex_5a.Def_RPLib_FX_Lisse2D_114

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 115

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
* `S3.HasseWeil_B`: S3-ZetaSB, O6b part B: `δ = 1`, `|α_i| ≤ √q` and the Hasse-Weil bound
* `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
* `S4.Def_RP_JacLaw_Assoc`: S4-JacLaw, file O8e: associativity of the law
* `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
* `S4.Def_RP_JacLaw_GenRole`: S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps
* `S4.Def_RP_JacLaw_GenWit`: S4-JacLaw, file O9h (G5 GenWit): a witness point for the law data
* `S4.Def_RP_JacComplete_PicLw`: The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)
* `S4.Def_RP_JacComplete_CommLaw`: The Jacobian (unit S4-JacComplete), part `CommLaw` (L22: Weil's law is commutative at points)
-/

set_option autoImplicit false

-- ===== S3.Zeta_C =====
section

/-!
# S3-ZetaSB, O5 part C: the power-series argument

* `powerSum_of_newton` (abstract): a sequence `a` with `a 0 = 1`, the Newton identity
  `(k + 1) a_{k+1} = Σ_{j=0}^{k} b_{j+1} a_{k-j}` and the recurrence `a_{k+2} + Q a_k = (1 + Q) a_{k+1}` for
  `k + 2 ≥ K` has `b_k = 1 + Q^k - Σ_i c_i^k` (`k ≥ 1`) for a multiset `c ⊆ ℂ` with at most `K - 1` elements.
  Proof: `P := (1 - X)(1 - Q X) Σ a_k X^k` is a polynomial of degree `< K` with `P(0) = 1`, so
  `P = Π (1 - c_i X)` over `ℂ`; compare the logarithmic derivatives `P' = P · G` (no logarithms, no inverses).
* `numPoints_powerSum`: for a function field with full constant field, with `δ = delta Fq F`,
  `N_{δk} = δ (1 + q^{δk} - Σ_i c_i^k)` for all `k ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.ZetaSB

section PS

open PowerSeries

end PS

section Concrete

open Polynomial Places RR

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **Point counts as power sums.** With `δ = delta Fq F` and full constant field, there is a multiset
`c ⊆ ℂ` with at most `K - 1` elements such that `N_{δk} = δ (1 + q^{δk} - Σ_i c_i^k)` for all `k ≥ 1`. -/
theorem numPoints_powerSum (hk : constField Fq F = ⊥) (K : ℕ) (hK : 1 ≤ K)
    (hKg : ∀ k : ℕ, K ≤ k + 2 → 2 * (genusF Fq F : ℤ) - 1 ≤ ((delta Fq F * k : ℕ) : ℤ))
    (h1 : K ≤ 1 → numEff Fq F (delta Fq F) = 1 + Fintype.card Fq ^ delta Fq F) :
    ∃ c : Multiset ℂ, Multiset.card c ≤ K - 1 ∧ ∀ k : ℕ, 1 ≤ k →
      (numPoints Fq F (delta Fq F * k) : ℂ) =
        delta Fq F * (1 + (Fintype.card Fq : ℂ) ^ (delta Fq F * k) - (c.map (· ^ k)).sum) := by
  have hδ : (delta Fq F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (delta_pos Fq F).ne'
  obtain ⟨c, hc, hb⟩ := powerSum_of_newton (fun k => (numEff Fq F (delta Fq F * k) : ℂ))
    (fun j => (numPoints Fq F (delta Fq F * j) : ℂ) / delta Fq F) ((Fintype.card Fq : ℂ) ^ delta Fq F) K hK
    (by simp [numEff_zero])
    (by
      intro k
      have h := congrArg (Nat.cast : ℕ → ℂ) (newton_delta' Fq F k)
      push_cast at h
      rw [Finset.sum_congr rfl (fun j _ => div_mul_eq_mul_div _ _ _), ← Finset.sum_div, eq_div_iff hδ]
      linear_combination h)
    (by
      intro k hk2
      have h := congrArg (Int.cast : ℤ → ℂ) (numEff_rec hk (dvd_mul_right (delta Fq F) k) (hKg k hk2))
      push_cast at h
      rw [show delta Fq F * (k + 2) = delta Fq F * k + 2 * delta Fq F by ring,
        show delta Fq F * (k + 1) = delta Fq F * k + delta Fq F by ring]
      linear_combination h)
    (by
      intro hK1
      simp only [mul_one, mul_zero, numEff_zero, h1 hK1]
      push_cast
      ring)
  refine ⟨c, hc, fun k hk1 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := hb k
  rw [div_eq_iff hδ] at h
  rw [h, pow_mul]
  ring

end Concrete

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

/-- **F.K. Schmidt**: a function field with full constant field has a divisor of degree one. -/
theorem delta_eq_one (hk : constField Fq F = ⊥) : delta Fq F = 1 := by
  classical
  have hδ := delta_pos Fq F
  obtain ⟨c, -, hN⟩ := numPoints_powerSum hk (2 * genusF Fq F + 2) (by omega)
    (fun k hk2 => by
      have h1 : k ≤ delta Fq F * k := Nat.le_mul_of_pos_left k hδ
      generalize delta Fq F * k = t at h1 ⊢
      omega)
    (fun h => absurd h (by omega))
  obtain ⟨D, hD, C, j0, hb⟩ := two_sided Fq F hk
  set δ := delta Fq F with hδdef
  set q := Fintype.card Fq with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = (q : ℂ) ^ δ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt q ^ δ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ pow_nonneg (Real.sqrt_nonneg _) _
  have hR1 : 1 ≤ R := hR ▸ one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hq1.le))
  have hexp : ∀ k, 1 ≤ k → ∑ z ∈ insert Q c.toFinset,
      ((δ : ℂ) * (c.count z : ℂ) - if z = Q then (δ : ℂ) - 1 else 0) * z ^ k =
        (δ : ℂ) + Q ^ k - (Places.numPoints Fq F (δ * k) : ℂ) := by
    intro k hk1
    rw [hN k hk1]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
    rw [← ExpSum.powerSum_eq_sum_count_of_subset c (Finset.subset_insert _ _), hQ, ← pow_mul]
    ring
  have hbig : (fun N : ℕ => ∑ z ∈ insert Q c.toFinset,
      ((δ : ℂ) * (c.count z : ℂ) - if z = Q then (δ : ℂ) - 1 else 0) * z ^ (D * N + 0)) =O[atTop]
        (fun N : ℕ => R ^ (D * N)) := by
    refine Asymptotics.IsBigO.of_bound ((δ : ℝ) + |C|)
      (Filter.eventually_atTop.mpr ⟨max j0 1, fun N hN => ?_⟩)
    have hN1 : 1 ≤ N := le_of_max_le_right hN
    have hNj : j0 ≤ δ * N := le_trans (le_of_max_le_left hN) (Nat.le_mul_of_pos_left N hδ)
    have hk1 : 1 ≤ D * N := Nat.mul_pos hD hN1
    rw [add_zero, hexp (D * N) hk1]
    have hb' := hb (δ * N) hNj
    rw [show D * (δ * N) = δ * (D * N) by ring] at hb'
    have hcast : (δ : ℂ) + Q ^ (D * N) - (Places.numPoints Fq F (δ * (D * N)) : ℂ) =
        (((δ : ℝ) + (q : ℝ) ^ (δ * (D * N)) - Places.numPoints Fq F (δ * (D * N)) : ℝ) : ℂ) := by
      rw [hQ, ← pow_mul]; push_cast; ring
    have hRk : Real.sqrt q ^ (δ * (D * N)) = R ^ (D * N) := by rw [hR, ← pow_mul]
    rw [hRk] at hb'
    have hR1k : 1 ≤ R ^ (D * N) := one_le_pow₀ hR1
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hR0 _)]
    obtain ⟨h1, h2⟩ := abs_le.mp hb'
    have hCa := le_abs_self C
    have hCa' := neg_abs_le C
    have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    have p1 := mul_le_mul_of_nonneg_right hCa (le_trans zero_le_one hR1k)
    have p2 := mul_le_mul_of_nonneg_right hCa' (le_trans zero_le_one hR1k)
    have p3 := mul_le_mul_of_nonneg_left hR1k hδ0
    rw [abs_le]
    constructor <;> nlinarith
  have hQs : Q ∈ insert Q c.toFinset := Finset.mem_insert_self _ _
  have hkey := ExpSum.norm_le_of_expSum_isBigO_ap (insert Q c.toFinset) _ hR0 hD 0 hbig Q hQs
  have hQR : R < ‖Q‖ := by
    rw [hQ, hR, norm_pow, Complex.norm_natCast]
    exact pow_lt_pow_left₀ (Real.sqrt_lt_self_iff.mpr (by exact_mod_cast hq1)) (Real.sqrt_nonneg _) hδ.ne'
  have hfib : ∑ w ∈ insert Q c.toFinset with w ^ D = Q ^ D,
      ((δ : ℂ) * (c.count w : ℂ) - if w = Q then (δ : ℂ) - 1 else 0) * w ^ 0 = 0 := by
    by_contra h
    exact absurd (hkey h) (not_le.mpr hQR)
  have hQt : Q ∈ (insert Q c.toFinset).filter (fun w => w ^ D = Q ^ D) :=
    Finset.mem_filter.mpr ⟨hQs, rfl⟩
  set a := ∑ w ∈ insert Q c.toFinset with w ^ D = Q ^ D, c.count w with ha
  have hcalc : ∑ w ∈ insert Q c.toFinset with w ^ D = Q ^ D,
      ((δ : ℂ) * (c.count w : ℂ) - if w = Q then (δ : ℂ) - 1 else 0) * w ^ 0 =
        (δ : ℂ) * (a : ℂ) - ((δ : ℂ) - 1) := by
    simp only [pow_zero, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, Nat.cast_sum]
    rw [Finset.sum_ite_eq', if_pos hQt]
  rw [hcalc] at hfib
  have hnat : δ * a + 1 = δ := by
    have : ((δ * a + 1 : ℕ) : ℂ) = (δ : ℂ) := by push_cast; linear_combination hfib
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · rw [ha0, mul_zero, zero_add] at hnat
    exact hnat.symm
  · exfalso
    nlinarith

/-- **Shape of the zeta function**: `N_m = 1 + q ^ m - Σ_i α_i ^ m` (`m ≥ 1`) with at most `2g` numbers `α_i`,
all of modulus at most `√q`. -/
theorem zeta_shape (hk : constField Fq F = ⊥) :
    ∃ c : Multiset ℂ, Multiset.card c ≤ 2 * genusF Fq F ∧
      (∀ x ∈ c, ‖x‖ ≤ Real.sqrt (Fintype.card Fq)) ∧
      ∀ m : ℕ, 1 ≤ m →
        (Places.numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum := by
  classical
  have hδ1 := delta_eq_one Fq F hk
  obtain ⟨c, hc, hN⟩ := numPoints_powerSum hk (2 * genusF Fq F + 1) (by omega)
    (fun k hk2 => by rw [hδ1, one_mul]; omega)
    (fun h => by
      have hg : genusF Fq F = 0 := by omega
      rw [hδ1, pow_one]
      exact numEff_one_of_genus_zero Fq F hk hg hδ1)
  have hN' : ∀ m : ℕ, 1 ≤ m →
      (Places.numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum := by
    intro m hm
    have := hN m hm
    simpa only [hδ1, one_mul, Nat.cast_one] using this
  refine ⟨c, by omega, ?_, hN'⟩
  obtain ⟨D, hD, C, j0, hb⟩ := two_sided Fq F hk
  have hR0 : 0 ≤ Real.sqrt (Fintype.card Fq) := Real.sqrt_nonneg _
  have hR1 : 1 ≤ Real.sqrt (Fintype.card Fq) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (Fintype.one_lt_card (α := Fq)).le)
  refine ExpSum.multiset_norm_le_of_powerSum_isBigO_ap c hR0 hD ?_
  refine Asymptotics.IsBigO.of_bound (1 + |C|) (Filter.eventually_atTop.mpr ⟨max j0 1, fun N hN => ?_⟩)
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hk1 : 1 ≤ D * N := Nat.mul_pos hD hN1
  have hb' := hb N (le_of_max_le_left hN)
  have hS : (c.map (· ^ (D * N))).sum = (((1 : ℝ) + (Fintype.card Fq : ℝ) ^ (D * N) -
      Places.numPoints Fq F (D * N) : ℝ) : ℂ) := by
    push_cast; rw [hN' (D * N) hk1]; ring
  have hR1k : 1 ≤ Real.sqrt (Fintype.card Fq) ^ (D * N) := one_le_pow₀ hR1
  rw [hS, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hR0 _)]
  obtain ⟨h1, h2⟩ := abs_le.mp hb'
  have p1 := mul_le_mul_of_nonneg_right (le_abs_self C) (le_trans zero_le_one hR1k)
  have p2 := mul_le_mul_of_nonneg_right (neg_abs_le C) (le_trans zero_le_one hR1k)
  rw [abs_le]
  constructor <;> nlinarith

end HWB

end RamanujanPetersson.ZetaSB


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

end FrobPic

section Curve

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

section PsiFrob

variable {N : ℕ} [NeZero N]

include hq he in
/-- **`Ψ(φ α) = π Ψ(α)`** for an arithmetic Frobenius lift `φ`. -/
theorem Psi_frob {φ : Pi1 (Rfin Fq F) F} (hφ : IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ)
    {α : (maxUnram (Rfin Fq F) F)ˣ} (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N) :
    Psi hk N (Units.map (φ : maxUnram (Rfin Fq F) F →* maxUnram (Rfin Fq F) F) α) =
      piBar (AlgebraicClosure F) hk (Psi hk N α) := by
  obtain ⟨m, hm, h1⟩ := exists_Fc_of_rad hq he hα
  have : NeZero m := ⟨hm.ne'⟩
  have hfa := frobLift_Fc hk hq he hφ m ⟨_, h1⟩
  rw [Psi_eq hk α ⟨_, h1⟩ rfl, ← psiAt_frobF hk N m]
  refine Psi_eq hk _ _ ?_
  have hx : (⟨((⟨_, h1⟩ : Fc Fq F (AlgebraicClosure F) m) : AlgebraicClosure F), Fc_le_maxUnram hq he m h1⟩ :
      maxUnram (Rfin Fq F) F) = (α : maxUnram (Rfin Fq F) F) ^ N :=
    Subtype.ext (SubmonoidClass.coe_pow _ _).symm
  rw [← hfa, hx, map_pow, SubmonoidClass.coe_pow]
  rfl

end PsiFrob

end Curve

end

end Kummer
end RamanujanPetersson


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

/-- The point of `T` below a point of the target of `mOut`. -/
noncomputable def mBase {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3))
    (D2 : NuData K F (genusFK K F + r2)) (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K))
    (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K)) (φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T)
    (x : Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) →ₐ[K] K) : T →ₐ[K] K :=
  baseAway _ (baseAway _ x)

/-- The point `a + ν2(c + c1)` of `Sym^(g+g)` over `T[1/v2]`. -/
noncomputable def rSum {r2 : ℕ} (D2 : NuData K F (genusFK K F + r2)) (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K))
    (φa φc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T) :
    SymRing K (Places.Rfin K F) (genusFK K F + genusFK K F) →ₐ[K] Localization.Away (padMap φc c1 rfl D2.good) :=
  sumMap ((IsScalarTower.toAlgHom K T _).comp φa) (rIn D2 c1 φc)

/-- **The inverse law** `r(a,c) = ν3(a + ν2(c + c1) + c0)` on `T[1/v2][1/v3]`. -/
noncomputable def rOut {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3))
    (D2 : NuData K F (genusFK K F + r2)) (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K))
    (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K)) (φa φc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T) :
    SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K]
      Localization.Away (padMap (rSum D2 c1 φa φc) c0 rfl D3.good) :=
  D3.nuStep (padMap (rSum D2 c1 φa φc) c0 rfl)

variable {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3)) (D2 : NuData K F (genusFK K F + r2))
  (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)) (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K))

open Classical in
theorem pts_mOut (φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T)
    (x : Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) →ₐ[K] K) :
    ∃ (y3 : SymRing K (Places.Rfin K F) (genusFK K F + genusFK K F + r3) →ₐ[K] K)
      (y2 : SymRing K (Places.Rfin K F) (genusFK K F + r2) →ₐ[K] K), y3 D3.good ≠ 0 ∧ y2 D2.good ≠ 0 ∧
      ptSet y3 = ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φa) ∪ ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φb) ∪
        Finset.univ.image c0 ∧
      ptSet y2 = D3.nuF y3 ∪ Finset.univ.image c1 ∧
      ptSet (x.comp (mOut D3 D2 c0 c1 φa φb)) = D2.nuF y2 := by
  refine ⟨(baseAway _ (baseAway _ x)).comp (padMap (sumMap φa φb) c0 rfl),
    (baseAway _ x).comp (padMap (mIn D3 c0 φa φb) c1 rfl),
    D3.good_base (padMap (sumMap φa φb) c0 rfl) (baseAway _ x),
    D2.good_base (padMap (mIn D3 c0 φa φb) c1 rfl) x, ?_, ?_,
    D2.ptSet_nuStep (padMap (mIn D3 c0 φa φb) c1 rfl) x⟩
  · rw [comp_padMap, ptSet_padPt, comp_sumMap, ptSet_sumPt]
    rfl
  · rw [comp_padMap, ptSet_padPt]
    exact congrArg (· ∪ Finset.univ.image c1) (D3.ptSet_nuStep (padMap (sumMap φa φb) c0 rfl) (baseAway _ x))

end Maps

section Comp

end Comp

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

end NuData

section Pt

variable {T1 T2 T3 T4 : Type*} [CommRing T1] [Algebra K T1] [IsReduced T1] [Algebra.FiniteType K T1]
  [CommRing T2] [Algebra K T2] [IsReduced T2] [Algebra.FiniteType K T2]
  [CommRing T3] [Algebra K T3] [IsReduced T3] [Algebra.FiniteType K T3]
  [CommRing T4] [Algebra K T4] [IsReduced T4] [Algebra.FiniteType K T4]
  {r3 r2 : ℕ} {D3 : NuData K F (genusFK K F + genusFK K F + r3)} {D2 : NuData K F (genusFK K F + r2)}
  {c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)} {c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K)}

/-- **Associativity at points**: `m(m(a,b),c) = m(a,m(b,c))` (`x1 : m(a,b)`, `x2 : m(b,c)`, `x3 : m(m(a,b),c)`,
`x4 : m(a,m(b,c))`, glued by the base relations). -/
theorem assoc_mOut {φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T1}
    {φb' φc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T2}
    {ψab ψc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T3}
    {χa χbc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T4}
    (x1 : Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) →ₐ[K] K)
    (x2 : Localization.Away (padMap (mIn D3 c0 φb' φc) c1 rfl D2.good) →ₐ[K] K)
    (x3 : Localization.Away (padMap (mIn D3 c0 ψab ψc) c1 rfl D2.good) →ₐ[K] K)
    (x4 : Localization.Away (padMap (mIn D3 c0 χa χbc) c1 rfl D2.good) →ₐ[K] K)
    (ha : (mBase D3 D2 c0 c1 χa χbc x4).comp χa = (mBase D3 D2 c0 c1 φa φb x1).comp φa)
    (hb : (mBase D3 D2 c0 c1 φb' φc x2).comp φb' = (mBase D3 D2 c0 c1 φa φb x1).comp φb)
    (hc : (mBase D3 D2 c0 c1 ψab ψc x3).comp ψc = (mBase D3 D2 c0 c1 φb' φc x2).comp φc)
    (hab : (mBase D3 D2 c0 c1 ψab ψc x3).comp ψab = x1.comp (mOut D3 D2 c0 c1 φa φb))
    (hbc : (mBase D3 D2 c0 c1 χa χbc x4).comp χbc = x2.comp (mOut D3 D2 c0 c1 φb' φc)) :
    x3.comp (mOut D3 D2 c0 c1 ψab ψc) = x4.comp (mOut D3 D2 c0 c1 χa χbc) := by
  obtain ⟨y31, y21, h31, h21, e31, e21, em1⟩ := pts_mOut D3 D2 c0 c1 φa φb x1
  obtain ⟨y32, y22, h32, h22, e32, e22, em2⟩ := pts_mOut D3 D2 c0 c1 φb' φc x2
  obtain ⟨y33, y23, h33, h23, e33, e23, em3⟩ := pts_mOut D3 D2 c0 c1 ψab ψc x3
  obtain ⟨y34, y24, h34, h24, e34, e24, em4⟩ := pts_mOut D3 D2 c0 c1 χa χbc x4
  rw [hb] at e32
  rw [hab, em1, hc] at e33
  rw [ha, hbc, em2] at e34
  have key := NuData.assoc_sets h31 h32 h33 h34 h21 h22 h23 h24 (card_ptSet_le _) (card_ptSet_le _)
    (card_ptSet_le _) (card_image_tuple c0) (card_image_tuple c1) e31 e21 e32 e22 e33 e23 e34 e24
  exact eq_of_ptSet_eq (by rw [em3, em4, key]) (by rw [em3, NuData.card_nuF h23])

end Pt

end Assoc

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Inst =====
section

/-!
# S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`

* `nestK v : T[1/w][1/v] → T[1/(w·num v)]` (`numA v`), `nestK_base`; `nestC f`, `tgtW f` read `v` off the type of `f`.
* `TT K S := S ⊗[K] S` with `iLg`, `iRg`: every `S`-instance through `CommRing S` (the path of `PreChunk K S`;
  a tensor product elaborated directly at `S_g` takes Subalgebra instances and its defeq checks time out).
* `LawData`: `mOutL rOutL lOutL`, `mU rU lU`, `ωm μm ωr ρr ωl lal`, bases `mB rB lB`.
  Base lemmas are in `Def_RP_JacLaw_InstBase`, the point relations in `Def_RP_JacLaw_InstL`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Nest

end Nest

section NestC

end NestC

section TT

end TT

section Inst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace LawData

variable (L : LawData K F)

/-- The law `m(a,b)` of `L` on `T0[1/u3][1/u2]`. -/
noncomputable abbrev mOutL := mOut (T := T0 K F) L.Dm3 L.Dm2 L.c0 L.c1 (iL K F) (iR K F)

noncomputable abbrev mU := tgtW L.mOutL

noncomputable abbrev μm := nestC L.mOutL

end LawData

end Inst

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

/-- **The units of `r` at a point**: `z(v2) ≠ 0` and `z(num v3) ≠ 0`. -/
theorem ne_numA_r (φa φc : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T) (z : T →ₐ[K] K)
    {C2 A3 E : Finset (Places.Rfin K F →ₐ[K] K)}
    (hC : ptSet (z.comp φc) ∪ Finset.univ.image c1 = C2)
    (h2 : ∀ y : SymRing K (Places.Rfin K F) (genusFK K F + r2) →ₐ[K] K, ptSet y = C2 →
      y D2.good ≠ 0 ∧ D2.nuF y = E)
    (hA : ptSet (z.comp φa) ∪ E ∪ Finset.univ.image c0 = A3)
    (h3 : ∀ y : SymRing K (Places.Rfin K F) (genusFK K F + genusFK K F + r3) →ₐ[K] K, ptSet y = A3 →
      y D3.good ≠ 0) :
    z (numA (padMap (rSum D2 c1 φa φc) c0 rfl D3.good)) ≠ 0 := by
  have hv : z (padMap φc c1 rfl D2.good) ≠ 0 := by
    have e : z (padMap φc c1 rfl D2.good) = (z.comp (padMap φc c1 rfl)) D2.good := rfl
    rw [e, comp_padMap]
    exact (h2 _ (by rw [ptSet_padPt, hC])).1
  obtain ⟨x, hx⟩ := exists_baseAway _ z hv
  have key : x (padMap (rSum D2 c1 φa φc) c0 rfl D3.good) ≠ 0 := by
    have e : x (padMap (rSum D2 c1 φa φc) c0 rfl D3.good) =
        (x.comp (padMap (rSum D2 c1 φa φc) c0 rfl)) D3.good := rfl
    rw [e, comp_padMap]
    refine h3 _ ?_
    rw [ptSet_padPt]
    have e1 : x.comp ((IsScalarTower.toAlgHom K T (Localization.Away (padMap φc c1 rfl D2.good))).comp φa) =
        z.comp φa := by
      rw [← AlgHom.comp_assoc]
      exact congrArg (fun w => w.comp φa) hx
    have e2 : ptSet (x.comp (rIn D2 c1 φc)) = E := by
      rw [rIn, NuData.ptSet_nuStep, hx]
      exact (h2 _ (by rw [comp_padMap, ptSet_padPt, hC])).2
    show ptSet (x.comp (sumMap ((IsScalarTower.toAlgHom K T _).comp φa) (rIn D2 c1 φc))) ∪
      Finset.univ.image c0 = A3
    rw [comp_sumMap, ptSet_sumPt, e1, e2, hA]
  have h := (numA_pt (K := K) _ x).2 key
  have hx' : x.comp (awayι (K := K) (padMap φc c1 rfl D2.good)) = z := hx
  rwa [hx'] at h

end Wit

end GenRole

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenWit =====
section

/-!
# S4-JacLaw, file O9h (G5 GenWit): a witness point for the law data

* `wit_mu_gen`: the point set of `m(a,b)` at a point of the `mOut` target, from the two `m`-roles (any `T`).
* `pair_iL`, `pair_iR`; `wit_m`, `wit_mu`, `wit_r`, `wit_l`: the four steps at `T0 = S_g ⊗ S_g`.
* **`exists_lawData_wit`**: `∃ L : LawData K F, ∃ x, x (phiS L.μm L.ωr) ≠ 0 ∧ x (psiS L.μm L.ωl) ≠ 0`
  (the hypothesis `hw` of `LawData.toPre` / `LawData.chunk`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section GenWit

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

section Gen

variable {T : Type u} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]

/-- **The point set of `m(a,b)`** at a point `y` of the target of `mOut`, from the two `m`-roles. -/
theorem wit_mu_gen {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3))
    (D2 : NuData K F (genusFK K F + r2)) (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K))
    (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K)) (φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T)
    (y : Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) →ₐ[K] K)
    {a b E c : Finset (Places.Rfin K F →ₐ[K] K)}
    (ha : ptSet ((mBase D3 D2 c0 c1 φa φb y).comp φa) = a) (hb : ptSet ((mBase D3 D2 c0 c1 φa φb y).comp φb) = b)
    (hm3 : RoleOn D3 (a ∪ b ∪ Finset.univ.image c0) E) (hm2 : RoleOn D2 (E ∪ Finset.univ.image c1) c) :
    ptSet (y.comp (mOut D3 D2 c0 c1 φa φb)) = c := by
  obtain ⟨y3, y2, -, -, h3, h2, hout⟩ := pts_mOut D3 D2 c0 c1 φa φb y
  rw [ha, hb] at h3
  rw [(hm3 y3 h3).2] at h2
  exact hout.trans (hm2 y2 h2).2

end Gen

end GenWit

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_PicLw =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)

* `cls_mOut`: `[m(a,b)] = [a] + [b] - [Θ]` (`Θ = ThetaD = Hn3 - Hn2 - c0 + c1`), from `div_sec3`, `div_sec2`;
  `card_mBase_L`: inputs of the law are reduced of degree `g`.
* `psiL L y = [supp y] - [Θ]`: additive for the law (`lawData_add`) and (`lawData_rigid` is in `PicLr`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Pt

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {T : Type*} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]
  {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3)) (D2 : NuData K F (genusFK K F + r2))
  (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)) (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K))

/-- **The law in `Pic`**: `[m(a,b)] = [a + b - Θ]`. -/
theorem cls_mOut (φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T)
    (x : Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) →ₐ[K] K) :
    clsK K F (Zdiv (ptSet (x.comp (mOut D3 D2 c0 c1 φa φb)))) =
      clsK K F (Zdiv (ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φa)) +
        Zdiv (ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φb)) - ThetaD D3 D2 c0 c1) := by
  obtain ⟨y3, y2, h3, h2, e3, e2, em⟩ := pts_mOut D3 D2 c0 c1 φa φb x
  have d3 := NuData.div_sec3 h3 (card_ptSet_le _) (card_ptSet_le _) (card_image_tuple c0) e3
  have d2 := NuData.div_sec2 h2 (NuData.card_nuF h3).le (card_image_tuple c1) e2
  rw [clsK_eq_iff, em]
  have key : -Zdiv (D2.nuF y2) + (Zdiv (ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φa)) +
      Zdiv (ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φb)) - ThetaD D3 D2 c0 c1) =
      PlacesK.div (incB K F (D3.sec y3)) - PlacesK.div (incB K F (D2.sec y2)) := by
    rw [d3, d2, ThetaD]; abel
  rw [key]
  exact sub_mem (div_mem_PrincK K F (incB_sec_ne_zero h3)) (div_mem_PrincK K F (incB_sec_ne_zero h2))

/-- Every input of the law is reduced of degree `g`. -/
theorem card_mBase_L (φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T)
    (x : Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) →ₐ[K] K) :
    (ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φa)).card = genusFK K F := by
  obtain ⟨y3, -, h3, -, e3, -, -⟩ := pts_mOut D3 D2 c0 c1 φa φb x
  have hc := NuData.card_ptSet h3
  rw [e3] at hc
  have h1 := Finset.card_union_le (ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φa) ∪
    ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φb)) (Finset.univ.image c0)
  have h2 := Finset.card_union_le (ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φa))
    (ptSet ((mBase D3 D2 c0 c1 φa φb x).comp φb))
  have h4 := card_ptSet_le ((mBase D3 D2 c0 c1 φa φb x).comp φa)
  have h5 := card_ptSet_le ((mBase D3 D2 c0 c1 φa φb x).comp φb)
  have h6 := card_image_tuple c0
  omega

end Pt

section Law

end Law

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_CommLaw =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `CommLaw` (L22: Weil's law is commutative at points)

* `comm_mOut`: `m(a,b) = m(b,a)` at points: the support of `a + b + c0` is symmetric in `a, b`, so both sides run
  through the same points of `Sym^(2g+r3)` and `Sym^(g+r2)` (`pts_mOut`, `eq_of_ptSet_eq`).
* `lawData_law_comm`, `lawData_rel_comm`: the same for the law `μm` of a `LawData` at points of `D(ωm)`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacLaw
open CategoryTheory AlgebraicGeometry

section Pt

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {T1 T2 : Type*} [CommRing T1] [Algebra K T1] [IsReduced T1] [Algebra.FiniteType K T1]
  [CommRing T2] [Algebra K T2] [IsReduced T2] [Algebra.FiniteType K T2]
  {r3 r2 : ℕ} {D3 : NuData K F (genusFK K F + genusFK K F + r3)} {D2 : NuData K F (genusFK K F + r2)}
  {c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)} {c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K)}

open Classical in
/-- **Commutativity at points**: `m(a,b) = m(b,a)` (`x1 : m(a,b)`, `x2 : m(b,a)`). -/
theorem comm_mOut {φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T1}
    {φa' φb' : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T2}
    (x1 : Localization.Away (padMap (mIn D3 c0 φa φb) c1 rfl D2.good) →ₐ[K] K)
    (x2 : Localization.Away (padMap (mIn D3 c0 φa' φb') c1 rfl D2.good) →ₐ[K] K)
    (ha : (mBase D3 D2 c0 c1 φa' φb' x2).comp φa' = (mBase D3 D2 c0 c1 φa φb x1).comp φb)
    (hb : (mBase D3 D2 c0 c1 φa' φb' x2).comp φb' = (mBase D3 D2 c0 c1 φa φb x1).comp φa) :
    x1.comp (mOut D3 D2 c0 c1 φa φb) = x2.comp (mOut D3 D2 c0 c1 φa' φb') := by
  obtain ⟨y31, y21, h31, h21, e31, e21, em1⟩ := pts_mOut D3 D2 c0 c1 φa φb x1
  obtain ⟨y32, y22, -, -, e32, e22, em2⟩ := pts_mOut D3 D2 c0 c1 φa' φb' x2
  rw [ha, hb] at e32
  have h3 : y31 = y32 := eq_of_ptSet_eq
    (by rw [e31, e32, Finset.union_comm (ptSet ((mBase D3 D2 c0 c1 φa φb x1).comp φa))])
    (NuData.card_ptSet h31)
  have h2 : y21 = y22 := eq_of_ptSet_eq (by rw [e21, e22, h3]) (NuData.card_ptSet h21)
  exact eq_of_ptSet_eq (by rw [em1, em2, h2]) (by rw [em1, NuData.card_nuF h21])

end Pt

universe u

section Law

end Law

end RamanujanPetersson.JacComplete


end


