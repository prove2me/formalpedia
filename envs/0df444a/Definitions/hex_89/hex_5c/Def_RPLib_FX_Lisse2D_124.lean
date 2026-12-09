-- Prove2me | Definitions.hex_89.hex_5c.Def_RPLib_FX_Lisse2D_124
-- name    : RPLib_FX_Lisse2D_124
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:04:06.017247+00:00
-- url     : https://prove2.me/theorems/895c6f63-8731-5cfd-a4a2-1688fb3fda30
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 124
-- statement:
--   File 124 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
--   * `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
--   * `S4.Def_RP_JacLaw`: Weil's birational group law on `Sym^g X` (unit S4-JacLaw), umbrella
--   * `S4.Def_RP_JacComplete_Def`: The Jacobian (unit S4-JacComplete), part `Def`
--   * `S4.Def_RP_JacComplete_PicLaw`: The Jacobian (unit S4-JacComplete), part `PicLaw` (L20: the class map of Weil's law)
--   * `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
--   * `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
--   * `S4.Def_RP_ThetaSquare_Codim`: Unit S4-ThetaSquare, file Codim: `Θ` is a prime Weil divisor (`coheight (zTheta P0) = 1`)
--   * `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
--   * `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
--   * `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
--   * `S4.Def_RP_ThetaCube_TrPP`: S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
--   * `S4.Def_RP_JacFrob_MorR`: S4-JacFrob, part MorR: the ring map `rho φ : S_g[1/u0] → S_g[1/u0][1/φ u0]`
--   * `S4.Def_RP_JacFrob_PiJ0`: S4-JacFrob, part PiJ0: `π_J⁰ = mor (PhiS hk g)`
--   * `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
--   * `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
--   * `S4.Def_RP_JacFrob_Tan`: S4-JacFrob, part Tan: **`dπ_J = 1`**
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_1a.hex_38.Def_RPLib_FX_Lisse2D_123

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 124

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
* `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
* `S4.Def_RP_JacLaw`: Weil's birational group law on `Sym^g X` (unit S4-JacLaw), umbrella
* `S4.Def_RP_JacComplete_Def`: The Jacobian (unit S4-JacComplete), part `Def`
* `S4.Def_RP_JacComplete_PicLaw`: The Jacobian (unit S4-JacComplete), part `PicLaw` (L20: the class map of Weil's law)
* `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
* `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
* `S4.Def_RP_ThetaSquare_Codim`: Unit S4-ThetaSquare, file Codim: `Θ` is a prime Weil divisor (`coheight (zTheta P0) = 1`)
* `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
* `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
* `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
* `S4.Def_RP_ThetaCube_TrPP`: S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
* `S4.Def_RP_JacFrob_MorR`: S4-JacFrob, part MorR: the ring map `rho φ : S_g[1/u0] → S_g[1/u0][1/φ u0]`
* `S4.Def_RP_JacFrob_PiJ0`: S4-JacFrob, part PiJ0: `π_J⁰ = mor (PhiS hk g)`
* `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
* `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
* `S4.Def_RP_JacFrob_Tan`: S4-JacFrob, part Tan: **`dπ_J = 1`**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_PicDescent_A =====
section

/-!
# S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`

* `Pic Fq F := Divisor Fq F ⧸ princ Fq F`, `degPic`, `Pic0 Fq F := ker degPic`.
* `exists_deg_one` (**F. K. Schmidt**, from S3-ZetaSB's `delta_eq_one`): with full constant field there is a
  divisor of degree `1`.
* `finite_Pic0`, `card_Pic0_eq_hcl`: `Pic⁰` is finite and its order is the number of classes of any degree
  `N ≥ 2g - 1`; `card_Pic0_mul`: `A_N (q - 1) = h (q ^ (N + 1 - g) - 1)` with `h = #Pic⁰`.
* `prod_eq_of_newton` (abstract power-series lemma) and **`classNumber_eq_prod`**: for EVERY multiset `c ⊆ ℂ` with
  `N_m = 1 + q^m - Σ_i c_i^m` for all `m ≥ 1`, `#Pic⁰(F) = Π_i (1 - c_i)`, i.e. `h = L(1)`.
* `classNumber_zeta`: the same together with S3-ZetaSB's `zeta_shape` (`#c ≤ 2g`, `‖c_i‖ ≤ √q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places RR ZetaSB

section PS

open PowerSeries

end PS

section Pic

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

/-- **Class number = `L(1)`.** For every multiset `c ⊆ ℂ` with `N_m = 1 + q^m - Σ_i c_i^m` (`m ≥ 1`),
`#Pic⁰(F) = Π_i (1 - c_i)`. -/
theorem classNumber_eq_prod (hk : constField Fq F = ⊥) (c : Multiset ℂ)
    (hc : ∀ m : ℕ, 1 ≤ m →
      (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum) :
    (Nat.card (Pic0 Fq F) : ℂ) = (c.map fun z => 1 - z).prod := by
  classical
  have hδ1 := delta_eq_one Fq F hk
  have hq1 : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have hp1 : ∀ e : ℕ, 1 ≤ Fintype.card Fq ^ e := fun e => Nat.one_le_pow _ _ Fintype.card_pos
  have hq : (Fintype.card Fq : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fintype.one_lt_card (α := Fq)).ne')
  have key : ∀ n : ℕ, 2 * (genusF Fq F : ℤ) - 1 ≤ n →
      (numEff Fq F n : ℂ) * ((Fintype.card Fq : ℂ) - 1) =
        (Nat.card (Pic0 Fq F) : ℂ) * ((Fintype.card Fq : ℂ) ^ (n + 1 - genusF Fq F) - 1) := by
    intro n hn
    have h := congrArg (Nat.cast : ℕ → ℂ) (card_Pic0_mul hk hn)
    push_cast [Nat.cast_sub hq1, Nat.cast_sub (hp1 _)] at h
    exact h
  symm
  refine prod_eq_of_newton (fun k => (numEff Fq F k : ℂ)) (fun j => (numPoints Fq F j : ℂ))
    (Fintype.card Fq : ℂ) (Nat.card (Pic0 Fq F) : ℂ) c (2 * genusF Fq F) (by simp [numEff_zero]) ?_
    (fun k => hc (k + 1) (Nat.succ_pos k)) ?_
  · intro k
    have h := newton_delta' Fq F k
    simp only [hδ1, one_mul] at h
    have h' := congrArg (Nat.cast : ℕ → ℂ) h
    push_cast at h'
    linear_combination h'
  · intro n hn
    have e1 := key n (by omega)
    have e2 := key (n + 1) (by push_cast; omega)
    rw [show n + 1 + 1 - genusF Fq F = (n + 1 - genusF Fq F) + 1 by omega, pow_succ] at e2
    apply mul_left_cancel₀ hq
    linear_combination e2 - (Fintype.card Fq : ℂ) * e1

end Pic

end RamanujanPetersson.PicDescent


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

/-- Z2: `(q - 1) A_{2g-2} = h (q^(g-1) - 1) + q^g - q^(g-1)` for `g ≥ 1`, `h = #Pic⁰`. -/
theorem numEff_top' (hk : constField Fq F = ⊥) (hg : 1 ≤ genusF Fq F) :
    ((Fintype.card Fq : ℤ) - 1) * numEff Fq F (2 * genusF Fq F - 2) =
      Nat.card (Pic0 Fq F) * ((Fintype.card Fq : ℤ) ^ (genusF Fq F - 1) - 1) +
        ((Fintype.card Fq : ℤ) ^ genusF Fq F - (Fintype.card Fq : ℤ) ^ (genusF Fq F - 1)) := by
  classical
  obtain ⟨W, hW⟩ := exists_isCanonicalF (Fq := Fq) (F := F)
  rw [numEff_top hk hW hg]
  rcases Nat.lt_or_ge (genusF Fq F) 2 with h2 | h2
  · rw [show genusF Fq F - 1 = 0 by omega, pow_zero, sub_self, mul_zero, mul_zero]
  · rw [hcl_top hk h2]

/-- **Z2.** If `N_m = 1 + q^m - Σ c_i^m` for all `m ≥ 1` and `#c ≤ 2g`, then `#c = 2g`, `Π c_i = q^g`, and
`Π (1 - c_i X)` has integer coefficients. -/
theorem card_eq_two_genus (hk : constField Fq F = ⊥) (c : Multiset ℂ)
    (hc : ∀ m : ℕ, 1 ≤ m →
      (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum)
    (hcard : Multiset.card c ≤ 2 * genusF Fq F) :
    Multiset.card c = 2 * genusF Fq F ∧ c.prod = (Fintype.card Fq : ℂ) ^ genusF Fq F ∧
      ∃ L : ℤ[X], L.map (Int.castRingHom ℂ) = (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod := by
  classical
  have hP := prod_eq_zeta_F hk c hc
  have hL : ∃ L : ℤ[X], L.map (Int.castRingHom ℂ) = (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod :=
    exists_int_poly (fun k => (numEff Fq F k : ℤ)) (Fintype.card Fq : ℤ) c (by simpa using hP)
  rcases Nat.eq_zero_or_pos (genusF Fq F) with hg0 | hg1
  · have hc0 : c = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hc0
    exact ⟨by simp [hg0], by simp [hg0], hL⟩
  have hq1 : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have hp1 : ∀ e : ℕ, 1 ≤ Fintype.card Fq ^ e := fun e => Nat.one_le_pow _ _ Fintype.card_pos
  have hq : (Fintype.card Fq : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fintype.one_lt_card (α := Fq)).ne')
  have key : ∀ n : ℕ, 2 * (genusF Fq F : ℤ) - 1 ≤ n →
      (numEff Fq F n : ℂ) * ((Fintype.card Fq : ℂ) - 1) =
        (Nat.card (Pic0 Fq F) : ℂ) * ((Fintype.card Fq : ℂ) ^ (n + 1 - genusF Fq F) - 1) := by
    intro n hn
    have h := congrArg (Nat.cast : ℕ → ℂ) (card_Pic0_mul hk hn)
    push_cast [Nat.cast_sub hq1, Nat.cast_sub (hp1 _)] at h
    exact h
  obtain ⟨g', hg'⟩ : ∃ g', genusF Fq F = g' + 1 := ⟨genusF Fq F - 1, by omega⟩
  have e2 := key (2 * g' + 1 + 1) (by omega)
  have e1 := key (2 * g' + 1) (by omega)
  have e0 := congrArg (Int.cast : ℤ → ℂ) (numEff_top' hk (by omega))
  rw [hg', show 2 * (g' + 1) - 2 = 2 * g' by omega, show g' + 1 - 1 = g' by omega] at e0
  rw [hg', show 2 * g' + 1 + 1 + 1 - (g' + 1) = g' + 2 by omega] at e2
  rw [hg', show 2 * g' + 1 + 1 - (g' + 1) = g' + 1 by omega] at e1
  push_cast at e0
  set p : ℂ[X] := (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod with hpdef
  have hcoef : p.coeff (2 * g' + 1 + 1) = (Fintype.card Fq : ℂ) ^ (g' + 1) := by
    have h2 := congrArg (PowerSeries.coeff (2 * g' + 1 + 1)) hP
    rw [← coe_prod_one_sub, ← hpdef, Polynomial.coeff_coe, coeff_succ_one_sub_mul, coeff_succ_one_sub_mul,
      coeff_succ_one_sub_mul] at h2
    simp only [PowerSeries.coeff_mk] at h2
    rw [h2]
    apply mul_left_cancel₀ hq
    linear_combination e2 - (1 + (Fintype.card Fq : ℂ)) * e1 + (Fintype.card Fq : ℂ) * e0
  have hpdeg : p.natDegree ≤ Multiset.card c := natDegree_prod_one_sub_le c
  have hcard' : Multiset.card c = 2 * genusF Fq F := by
    by_contra hne
    have hlt : p.natDegree < 2 * g' + 1 + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt] at hcoef
    exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hcoef.symm
  refine ⟨hcard', ?_, hL⟩
  have h3 := coeff_card_prod_one_sub c
  have hev : (-1 : ℂ) ^ (2 * g' + 1 + 1) = 1 := Even.neg_one_pow ⟨g' + 1, by ring⟩
  rw [← hpdef, hcard', hg', show 2 * (g' + 1) = 2 * g' + 1 + 1 by ring, hcoef, hev, one_mul] at h3
  rw [hg', h3]

end Concrete

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_JacLaw =====
section

/-!
# Weil's birational group law on `Sym^g X` (unit S4-JacLaw), umbrella

Milne III.7.1-7.2 (lemmas L15-L16 of `S4_COREB_ROUTE.md`). `S = S_g = SymRing K (Rfin K F) g` is the coordinate
ring of (an affine open of) `Sym^g X`.
* L15: `exists_lawData_wit` (files `Gen*`) produces law data `lawData K F`: the rule `(D, D') ↦ E` with
  `D + D' - g P0 ~ E` as a rational map `m` (`μm` on `D(ωm) ⊆ Sym^g × Sym^g`), and `r` (`ρr`) for the inverse,
  each well defined and unique on a dense open (files `Nu`, `Uniq`, `Step`, `Law`).
* L16: `lawPre K F : PreChunk K S` packages `m`, `r`, `l` with associativity and the inverse relations
  (`InstL*`, `InstR`, `InstA`, `Assoc`); `lawChunk K F` is the resulting strict group chunk on the dense open
  `D(u0) = Spec S[1/u0]` (`Shrink*`, `Sch`), stated in the form `StrictChunk (X ↘ Spec k)` used by S4-JacChunkB.
* The instances S4-JacChunkB needs on `X = Spec S[1/u0]`: reduced, irreducible, separated, locally of finite type,
  geometrically reduced; `dense_basicOpen_u0`: `D(u0)` is dense in `Spec S`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk

universe u

section Umb

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem lawPre_u0_ne : (lawPre K F).u0 ≠ 0 := (lawPre K F).u0_ne

end Umb

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_Def =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Def`

Weil's group chunk theorem (S4-JacChunkA/B) applied to Weil's birational group law (S4-JacLaw):
* `X0 K F = Spec S_g[1/u0]`, the dense open of `Sym^g X` carrying the chunk `lawChunk K F`;
* `Jac K F : Over (Spec K)`, a group object (`grpObj_Jac`), smooth, separated, reduced, irreducible, lft;
* `jX0 : X0 ⟶ J`, the open immersion with dense range, compatible with the law (`jX0_mu`);
* `kptEquiv : J(K) ≃* H`, the `K`-points of `J` with the group law of `GrpObj` are the group `H` of
  birational maps generated by the left translations of the chunk.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Def

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The dense open `X0 = Spec S_g[1/u0]` of `Sym^g X` carrying Weil's group chunk. -/
noncomputable abbrev X0 : Scheme.{u} := Spec (.of (LawRing K F))

end Def

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicLaw =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicLaw` (L20: the class map of Weil's law)

* `psiJ K F : X0 → PicK`, additive (`chunkAdd_lawChunk`) and rigid (`chunkRigid_lawChunk`); `card_lawPt`, `deg_psiJ`;
* **`jacPic0 K F : H →* Multiplicative (Pic0K K F)`**, `jacPic0_injective`, `jacPic0_lamB`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Jac

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **The class function** `ψ : X0 → Pic`, `ψ(D) = [D] - [Θ]` at closed points. -/
noncomputable def psiJ : X0 K F → PicK K F := psiS (psiA (lawPre K F) (psiL (lawData K F)))

end Jac

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJPiece =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`

In `F' = SynF K F c0` (coordinate `x' = 1/(x - c0)`), the `ν`-piece `pieceMap D c : Sym^g(B') → B'[1/f]` of
`AJLoc` is localized at `N(x')` (`ConvR`), converted to `F`-coordinates by `convSym` (`convS`), and localized at
the image of `u0` (`LocR`). This gives **`lawMapP : LawRing K F → LocR`**, i.e. `Spec LocR → X0`, on the open
`Spec LocR ⊆ Spec B'` (`pieceIn`), with the class formula **`psiJ_lawMapP`**: `ψ(piece(Q)) = κ - [Θ] - [Q]`.
`exists_pieceIn`: a point `Q` of `B'` lies on the piece when `f`, `N(x')` and `u0` do not vanish there.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AwayPt

end AwayPt

section AJPiece

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K) {r : ℕ} (D : NuData K (SynF K F c0) (1 + r))
  (c : Fin r → (Rfin K (SynF K F c0) →ₐ[K] K))

/-- `u0` on the piece. -/
noncomputable def convU : ConvR c0 D c := convS c0 D c (lawPre K F).u0

theorem isUnit_convU : IsUnit (((awayι (K := K) (convU c0 D c)).comp (convS c0 D c)) (lawPre K F).u0) :=
  IsLocalization.Away.algebraMap_isUnit (convU c0 D c)

end AJPiece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGen =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`

* `exists_pool`: arbitrarily large finite sets of points off the roots of `b(x)`.
* `PtY K F c0` (points of `B' = Rfin F'` off `x = ∞`), `tpY` (their `F`-points, injective).
* `goodY_ext`: nonspecial `b`-generic sets of such points extend off any finite set.
* `symPt_convPt_eq`: the converted point depends only on the support.
* **`exists_piece_through`**: every closed point `Q0` of `B'` lies on some piece `Spec LocR c0 D c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AJGen

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

theorem convU_ne_zero {r : ℕ} (D : NuData K (SynF K F c0) (1 + r)) (c : Fin r → (Rfin K (SynF K F c0) →ₐ[K] K))
    (y : ConvR c0 D c →ₐ[K] K) (a : Fin (genusFK K F) → PtY K F c0) (ha : Function.Injective a)
    (hpt : ptSet (y.comp (convφ c0 D c)) = (Finset.univ.image a).map (Function.Embedding.subtype _))
    (hau : symPt (tpY c0 ∘ a) (lawPre K F).u0 ≠ 0) : y (convU c0 D c) ≠ 0 := by
  have e := AlgHom.congr_fun (comp_convS c0 D c y) (lawPre K F).u0
  rw [symPt_convPt_eq c0 _ _ _ y a ha hpt] at e
  rw [← e] at hau
  exact hau

end AJGen

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_Codim =====
section

/-!
# Unit S4-ThetaSquare, file Codim: `Θ` is a prime Weil divisor (`coheight (zTheta P0) = 1`)

`coheight_zTheta_le_one` (Krull on the chart `X0 = Spec LawRing`): pick a chart point `y0`, one of its points `φ0`
and `u = x - x(φ0) ∈ Rfin` (nonzero: `exists_pool`), `N = Nm(u) ∈ LawRing`; a minimal prime `q` of `(N)` has height
`≤ 1` (Krull's principal ideal theorem). Every closed point `A'` of `V(N)` contains a zero `φ` of `u`, so
`jX0 A' - c_φ ∈ W` (`mem_transl_W`); `V(N)` is closed in the Jacobson `X0` and the finite union of the translates
`W + c_φ` is closed, so `jX0 q` lies in one of them, whence `coheight zTheta ≤ coheight (jX0 q) = ht q ≤ 1`.
`theta_mem_weilDivisors`: with `one_le_coheight_zTheta`, `Θ ∈ weilDivisors J`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section Codim

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The value of `Nm(u)` at a chart point is `∏_l φ_l(u)`. -/
theorem eval_normS (u : Rfin K F) (yR : LawRing K F →ₐ[K] K) :
    yR (awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) u)) =
      ∏ l, liftTuple (yR.comp (awayι (K := K) (lawPre K F).u0)) l u := by
  show (yR.comp (awayι (K := K) (lawPre K F).u0)) (normS K u) = _
  conv_lhs => rw [← symPt_liftTuple (yR.comp (awayι (K := K) (lawPre K F).u0))]
  exact symPt_normS _ u

end Codim

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_ThetaX0 =====
section

/-!
# Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`

* `pullback_openImm`: the pull-back of a Weil divisor along an open immersion is its restriction;
* `tauX d`, an open immersion, dominant; `pullback_tauX_apply`: `τ_d^* Θ` is the indicator of `τ_d⁻¹ (zTheta)`;
* `exists_eta`: if `τ_d y ∈ W`, then `zTheta = τ_d η'` for some `η' ⤳ y`;
* `exists_sep`: finitely many `K`-points of `Rfin` off a finite set `S` are common zeros of an `s` that has no zero on `S`;
* `normS_mem_eta` (the upper-bound input of the plus-curve trick): if `φ(t) = 0` and some chart point `A` contains `φ`
  but no other zero of `t`, then `Nm(t)` vanishes at the point `η'` with `τ_{c_φ⁻¹} η' = zTheta`. Proof: a minimal prime
  `q ⊆ m_A` of `(Nm t)` has height `≤ 1` (Krull); every closed point of `V(Nm t)` contains a zero of `t`, so it lies on
  `τ⁻¹ W` (if that zero is `φ`, `mem_transl_W`) or on `V(Nm s)` (`s` vanishing at the other zeros, none on `A`); by
  Jacobson `q ∈ τ⁻¹ W`, and `coheight zTheta = 1` forces `τ q = zTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section General

open CategoryTheory AlgebraicGeometry

end General

section ThetaX0

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isNoetherianRing_lawRingT : IsNoetherianRing (LawRing K F) := Algebra.FiniteType.isNoetherianRing K _

end ThetaX0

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

/-- `h = plus(u0)`. -/
noncomputable def plusH : R1 F c0 := plusR c0 a i0 (lawPre K F).u0

theorem isUnit_plusH :
    IsUnit (((awayι (K := K) (plusH c0 a i0)).comp (plusR c0 a i0)) (lawPre K F).u0) :=
  IsLocalization.Away.algebraMap_isUnit (plusH c0 a i0)

end PlusJ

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

set_option maxSynthPendingDepth 1 in
theorem yR_u0_ne_zero (yR : LawRing K F →ₐ[K] K) :
    (yR.comp (awayι (K := K) (lawPre K F).u0)) (lawPre K F).u0 ≠ 0 :=
  ((IsLocalization.Away.algebraMap_isUnit (lawPre K F).u0).map yR).ne_zero

open Classical

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Geom

end Curve4

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_TrPP =====
section

/-!
# S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
* `blk n β S := {k | β k ∈ S}` (the coordinates multiplied in `psiS P0 n β S`);
* `trace_val`: at a `K`-point `yR` of the chart, `yR (tr f) = Σ_{ψ ∈ ptSet yR} ψ f`;
* `trPP_val`: at a `K`-point `p` of `X1^n` such that `p ≫ ψ_S` lies on the translated chart at `yR` and the block points
  `p ≫ pr_k` (`k ∈ blk`) are the distinct points of `yR`, both sides of the identity are regular with equal values;
* **`trPP`**: if this holds on a nonempty open, `ψ_S^* (trJ d f) = Σ_{k ∈ blk} pr_k^* (phiX f)` in `K(X1^n)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR RamanujanPetersson.JacLaw
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section TrPP

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical in
/-- The trace at a `K`-point of the chart is the sum over its points. -/
theorem trace_val (yR : LawRing K F →ₐ[K] K) (f : Places.Rfin K F) :
    yR (awayι (K := K) (lawPre K F).u0 (traceS K f)) =
      ∑ ψ ∈ ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)), ψ f := by
  have hc := card_lawPt (K := K) (F := F) yR
  have hinj : Set.InjOn (liftTuple (yR.comp (awayι (K := K) (lawPre K F).u0)))
      ((Finset.univ : Finset (Fin (genusFK K F))) : Set (Fin (genusFK K F))) := by
    apply Finset.injOn_of_card_image_eq
    rw [Finset.card_fin]
    exact hc
  have h1 := symPt_traceS (liftTuple (yR.comp (awayι (K := K) (lawPre K F).u0))) f
  rw [symPt_liftTuple] at h1
  rw [ptSet, Finset.sum_image hinj]
  exact h1

end TrPP

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_MorR =====
section

/-!
# S4-JacFrob, part MorR: the ring map `rho φ : S_g[1/u0] → S_g[1/u0][1/φ u0]`

Generic (JacComplete context): for a `K`-algebra map `φ : S_g → S_g`, `vA φ = φ u0` in `S_g[1/u0]`,
`BRing φ = S_g[1/u0][1/φ u0]`, `gB φ : S_g → BRing φ`, `rho φ` (`rho_algebraMap`), and `vA_ne` (`φ u0 ≠ 0 → vA φ ≠ 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Mor

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

/-- `φ u0` in `S_g[1/u0]`. -/
noncomputable abbrev vA : LawRing K F := algebraMap _ (LawRing K F) (φ (lawPre K F).u0)

/-- The ring `S_g[1/u0][1/φ u0]`. -/
abbrev BRing : Type u := Localization.Away (vA φ)

/-- `S_g → S_g[1/u0][1/φ u0]`, `s ↦ φ s`. -/
noncomputable def gB : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] BRing φ :=
  (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ)).comp ((IsScalarTower.toAlgHom K _ (LawRing K F)).comp φ)

theorem gB_apply (s : SymRing K (Places.Rfin K F) (genusFK K F)) :
    gB φ s = algebraMap (LawRing K F) (BRing φ) (algebraMap _ (LawRing K F) (φ s)) := rfl

theorem isUnit_gB : IsUnit (gB φ (lawPre K F).u0) := IsLocalization.Away.algebraMap_isUnit (vA φ)

/-- `rho φ : S_g[1/u0] → S_g[1/u0][1/φ u0]`, `s / u0^n ↦ φ s / (φ u0)^n`. -/
noncomputable def rho : LawRing K F →ₐ[K] BRing φ :=
  IsLocalization.Away.liftAlgHom (A := K) (S := LawRing K F) (lawPre K F).u0 (isUnit_gB φ)

theorem rho_algebraMap (s : SymRing K (Places.Rfin K F) (genusFK K F)) :
    rho φ (algebraMap _ (LawRing K F) s) = gB φ s := by
  rw [rho, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  rfl

end Mor

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_PiJ0 =====
section

/-!
# S4-JacFrob, part PiJ0: `π_J⁰ = mor (PhiS hk g)`

* `PhiS_u0_ne`: `Φ_S u0 ≠ 0` (`symMap_injective` + `PhiR_injective`);
* `piJ0 hk : J ⟶ J` over `k-bar` (`J = Jac k-bar F-bar`), the morphism induced by `Φ = (·)^q ∘ σ⁻¹` on `S_g`;
* `eJ_piJ0`: on `D(Φ_S u0) ⊆ X0` it is `Spec (rho Φ_S)` followed by `jX0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

section PiJ0

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
theorem PhiS_u0_ne :
    PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω)) (lawPre (kbar Fq Ω) (Fbar Fq F Ω)).u0 ≠ 0 :=
  (map_ne_zero_iff _ (symMap_injective _ (PhiR_injective Fq F Ω hk))).2 (lawPre_u0_ne _ _)

end PiJ0

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Val =====
section

/-!
# S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`

Generic (JacComplete context `K F : Type u`, `[IsAlgClosed K]`):
* `kptEquiv_of_jX0`, `jacPicEquiv_of_jX0`: a `K`-point `a` of `J` with closed point `jX0 x` (`x` closed in `X0`) has value
  `lamB x` in `H` and class `psiJ x` in `Pic⁰`;
* `eJ_kpt`, `mor_kpt`: `mor φ hφ` sends `jX0 (kpt (z ∘ ι))` to `jX0 (kpt (z ∘ rho φ))` for `z : S_g[1/u0][1/φ u0] →ₐ[K] K`;
* `jacPicEquiv_mor`: the class of `a ≫ mor φ hφ` is `psiJ (kpt (z ∘ rho φ))`;
* `zOf`, `zOf_comp`: every `y` with `y (φ u0) ≠ 0` factors through `S_g[1/u0][1/φ u0]`;
* `comp_rho_S`: on `S_g`, `z ∘ rho φ` is `(z ∘ ι) ∘ φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Val

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

/-- On `S_g`: `z ∘ rho φ` restricts to `(z ∘ ι) ∘ φ`. -/
theorem comp_rho_S (z : BRing φ →ₐ[K] K) :
    (z.comp (rho φ)).comp (IsScalarTower.toAlgHom K _ (LawRing K F)) =
      ((z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ))).comp
        (IsScalarTower.toAlgHom K _ (LawRing K F))).comp φ := by
  ext s
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', rho_algebraMap, gB_apply]

end Val

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_TanG =====
section

/-!
# S4-JacFrob, part TanG: the differential of `mor φ` (generic)

For `φ : S_g →ₐ S_g` with `φ u0 ≠ 0` and `W = jX0(D(φ u0)) ⊆ J`:
* `eJ_over`: `eJ φ` lies over `Spec K` via `Spec (algebraMap K BRing)`;
* `exists_lift_DS`: a `K[ε]`-point of `J` whose closed point lies in `W` comes from a `K`-algebra map `BRing φ → K[ε]`;
* `comp_mor_const`: if every `f : BRing φ →ₐ[K] K[ε]` kills the `ε`-part of `φ(S_g)`, such a point composed with
  `mor φ` is constant;
* `tan_eq_one_of_const`: a constant tangent vector is `1`;
* **`dφ_eq_one`**: then `dψ = 1` for `ψ = mor φ · (translation)` a homomorphism.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section TanG

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

theorem rho_comp_eq (f : BRing φ →ₐ[K] DualNumber K)
    (H : ∀ s : SymRing K (Places.Rfin K F) (genusFK K F), (f (gB φ s)).snd = 0) :
    f.comp (rho φ) =
      (Algebra.ofId K (DualNumber K)).comp ((TrivSqZeroExt.fstHom K K K).comp (f.comp (rho φ))) := by
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (lawPre K F).u0) (RingHom.ext fun s => ?_)
  show f (rho φ (algebraMap _ (LawRing K F) s)) =
    algebraMap K (DualNumber K) (f (rho φ (algebraMap _ (LawRing K F) s))).fst
  rw [rho_algebraMap]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]
  · rw [H s, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]

end TanG

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Tan =====
section

/-!
# S4-JacFrob, part Tan: **`dπ_J = 1`**

`Φ_S = symMap Φ_R` with `Φ_R b = (σ⁻¹ b)^q`, so every element of `Φ_S(S_g)` is a `q`-th power (`PhiS_pow_root`) and
every `K[ε]`-point of `D(Φ_S u0)` kills its `ε`-part (`snd_PhiS`, `q = 0` in `k-bar`). Hence `π_J` is constant on
tangent vectors: **`dφ_piJ : dφ π_J = 1`** (the hypothesis `hπ` of `IsogDegB.dφ_polyEnd`, `polyEnd_separable`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- If every `φ s` is a `p^n`-th power (`n ≠ 0`, `char K = p`), every `f : BRing φ → K[ε]` kills the `ε`-part. -/
theorem snd_gB_of_pow (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))
    (p n : ℕ) [CharP K p] (hn : n ≠ 0) (hφ : ∀ s, ∃ y, φ s = y ^ p ^ n)
    (f : BRing φ →ₐ[K] DualNumber K) (s : SymRing K (Places.Rfin K F) (genusFK K F)) :
    (f (gB φ s)).snd = 0 := by
  obtain ⟨y, hy⟩ := hφ s
  rw [gB_apply, hy, map_pow, map_pow, map_pow]
  exact snd_pow_char p n hn _

end Gen

section Tan

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Every `K[ε]`-point of `D(Φ_S u0)` kills the `ε`-part of `Φ_S(S_g)`. -/
theorem snd_PhiS
    (f : BRing (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) →ₐ[kbar Fq Ω] DualNumber (kbar Fq Ω))
    (s : SymRing (kbar Fq Ω) (Places.Rfin (kbar Fq Ω) (Fbar Fq F Ω)) (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) :
    (f (gB (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) s)).snd = 0 := by
  obtain ⟨n, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (kbar Fq Ω) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap Fq (kbar Fq Ω)).injective _
  exact snd_gB_of_pow _ (ringChar Fq) n n.ne_zero (PhiS_pow_root Fq F Ω hk n hq) f s

end Tan

end RamanujanPetersson.JacFrob


end


