-- Prove2me | Definitions.hex_d3.hex_78.Def_RPLib_FX_Lisse2D_113
-- name    : RPLib_FX_Lisse2D_113
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:54:35.307589+00:00
-- url     : https://prove2.me/theorems/d378a551-823c-56ac-a523-e25ba9e8e5a7
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 113
-- statement:
--   File 113 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
--   * `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_CoreA_Pic`: S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`
--   * `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
--   * `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
--   * `S4.Def_RP_JacFrob_BrPsi`: S4-JacFrob, part BrPsi (bridge 5): `Pic(X-bar) ≃ Pic(F-bar / k-bar)`
--   * `S4.Def_RP_CoreB_Triv`: Core B, O2: the genus 0 case
--   * `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
--   * `S4.Def_RP_JacFrob_Poly`: S4-JacFrob, part Poly: `ℤ[π] → End(J)` for `J = J_{F-bar}` and the kernel/degree bridge to `Pic⁰(X-bar)` (L23)
--   * `S4.Def_RP_CoreB_Zeta`: Core B, O4: the zeta link
--   * `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
--   * `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_9c.hex_4e.Def_RPLib_FX_Lisse2D_112

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 113

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
* `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_CoreA_Pic`: S4-CoreA part Pic (G1a): the Tate module of `Pic⁰(X̄)` is free of rank `2g`
* `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
* `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_Kummer_Frob`: S4-Kummer K5e: Frobenius equivariance of `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
* `S4.Def_RP_JacFrob_BrPsi`: S4-JacFrob, part BrPsi (bridge 5): `Pic(X-bar) ≃ Pic(F-bar / k-bar)`
* `S4.Def_RP_CoreB_Triv`: Core B, O2: the genus 0 case
* `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
* `S4.Def_RP_JacFrob_Poly`: S4-JacFrob, part Poly: `ℤ[π] → End(J)` for `J = J_{F-bar}` and the kernel/degree bridge to `Pic⁰(X-bar)` (L23)
* `S4.Def_RP_CoreB_Zeta`: Core B, O4: the zeta link
* `S4.Def_RP_CupDuality_KumPicDiv`: S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`
* `S4.Def_RP_GOS_B_TowH`: S4-GOS-B, part TowH: the tower identity for a subgroup
-/

set_option autoImplicit false

-- ===== S3.SB_GalC =====
section

/-!
# S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`, group `G`, `Hs = Gal(E/F)` as the fixing subgroup of `ι F`):
* `constRes : G →* Aut(k'/Fq)` (restriction to the constant field `k'` of `E`) has range of size `ℓ0 = [k' : Fq]`
  (`card_gal_eq : |G| = ℓ0 |ker|`), and `|Hs| ≤ ℓ0 |Hs ⊓ ker|`;
* the `F`-side count `Σ_{h ∈ Hs} N(h) ≤ |Hs| · N_m(F)` and the `K`-side count `|G| q ^ m ≤ Σ_{g ∈ G} N(g)`;
* `lower_bound_core`: `q ^ m ≤ N_m(F) + |G| (2 g_E + 1) q ^ (m/2)` when `q ^ m = Q0 ^ 2` is large and `E` has a
  place of degree `ℓ0`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- **Galois-twist lower bound (core).** For `F ⊆ E` with `E / K` Galois, `ℓ0 ∣ m`, `q ^ m = Q0 ^ 2` large and
a place of `E` of degree `ℓ0`: `q ^ m ≤ N_m(F) + |G| (2 g_E + 1) q ^ (m/2)`. -/
theorem lower_bound_core [IsGalois (RatFunc Fq) E] (ι : F →ₐ[RatFunc Fq] E)
    (p : ℕ) [Fact p.Prime] [CharP E p] (k Q0 m : ℕ) (hm : m ≠ 0) (hQ0def : Q0 = p ^ k)
    (hq : Fintype.card Fq ^ m = Q0 ^ 2) (hℓ : finrank Fq (Places.constField Fq E) ∣ m)
    (hL : m * (finrank Fq[X] (Places.Rfin Fq E)).factorial ∣ finrank Fq L)
    (P0 : Places.Place Fq E) (hP0 : P0.deg = ellF Fq E 0)
    (hQ0 : (genusF Fq E + ellF Fq E 0) ^ 2 < ellF Fq E 0 ^ 2 * Q0) :
    Q0 ^ 2 ≤ Places.numPoints Fq F m + Nat.card (E ≃ₐ[RatFunc Fq] E) * ((2 * genusF Fq E + 1) * Q0) := by
  classical
  haveI : CharP Fq p := (Algebra.charP_iff Fq E p).mpr inferInstance
  letI : Fintype (E ≃ₐ[RatFunc Fq] E) := Fintype.ofFinite _
  haveI : Finite (Places.Rfin Fq E →ₐ[Fq] L) :=
    finite_algHom_of_pow (fun N hN => Places.X_pow_ne_self Fq E hN) L
  letI : Fintype (Places.Rfin Fq E →ₐ[Fq] L) := Fintype.ofFinite _
  haveI : Finite (Places.Rfin Fq F →ₐ[Fq] L) :=
    finite_algHom_of_pow (fun N hN => Places.X_pow_ne_self Fq F hN) L
  letI : Fintype (Places.Rfin Fq F →ₐ[Fq] L) := Fintype.ofFinite _
  set φ : L →ₐ[Fq] L := FiniteField.frobeniusAlgHom Fq L ^ m with hφdef
  have hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m) := frob_pow_apply L m
  have hφ' : ∀ x, φ x = x ^ (Q0 ^ 2) := fun x => by rw [hφ, hq]
  set Hs := ι.fieldRange.fixingSubgroup with hHs
  set N : (E ≃ₐ[RatFunc Fq] E) → ℕ := fun g =>
    (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card with hN
  have hU : ∀ g, N g ≤ ellF Fq E 0 * (Q0 ^ 2 + (2 * genusF Fq E + 1) * Q0) := fun g =>
    card_twisted_le L g p k Q0 hQ0def φ hφ' P0 hP0 hQ0
  have h0 : ∀ g, ¬ (g ∈ (constRes Fq E).ker) → N g = 0 := by
    intro g hg
    by_contra hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hy
    exact hg ((mem_ker_constRes g).mpr fun c => fix_const_of_twist L hℓ g φ hφ y hy.2 c)
  have hG : Fintype.card (E ≃ₐ[RatFunc Fq] E) * Q0 ^ 2 ≤ ∑ g, N g := by
    rw [← hq]; exact card_gal_mul_le_sum L p m hm hL φ hφ
  have hH : ∑ g ∈ Finset.univ.filter (· ∈ Hs), N g ≤
      (Finset.univ.filter (· ∈ Hs)).card * Places.numPoints Fq F m :=
    (sum_twisted_H_le L ι φ).trans (Nat.mul_le_mul_left _ (card_fixed_le_numPoints L hm φ hφ))
  have hG0 : Fintype.card (E ≃ₐ[RatFunc Fq] E) =
      ellF Fq E 0 * (Finset.univ.filter (· ∈ (constRes Fq E).ker)).card := by
    rw [← Nat.card_eq_fintype_card, card_gal_eq, RR.ellF_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hH0 : (Finset.univ.filter (· ∈ Hs)).card ≤
      ellF Fq E 0 * (Finset.univ.filter fun g => g ∈ Hs ∧ g ∈ (constRes Fq E).ker).card := by
    have h1 := card_le_mul_card_inf_ker (constRes Fq E) Hs
    rw [IsGalois.card_aut_eq_finrank, ← RR.ellF_zero, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    refine h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun g hg => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.mem_inf] at hg ⊢
    exact hg
  have hmain := count_assembly N (· ∈ Hs) (· ∈ (constRes Fq E).ker) (ellF Fq E 0) (Q0 ^ 2)
    ((2 * genusF Fq E + 1) * Q0) (Places.numPoints Fq F m) hU h0 hG hH hG0 hH0
  have hH1 : 1 ≤ (Finset.univ.filter (· ∈ Hs)).card :=
    Finset.card_pos.mpr ⟨1, by simp [Hs.one_mem]⟩
  rw [← Nat.card_eq_fintype_card] at hmain
  generalize (Finset.univ.filter (· ∈ Hs)).card = H at hmain hH1
  by_contra hcon
  push_neg at hcon
  have h1 := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hcon)
  have h2 : Nat.card (E ≃ₐ[RatFunc Fq] E) * ((2 * genusF Fq E + 1) * Q0) ≤
      H * (Nat.card (E ≃ₐ[RatFunc Fq] E) * ((2 * genusF Fq E + 1) * Q0)) := Nat.le_mul_of_pos_left _ hH1
  nlinarith

end FF

end RamanujanPetersson.ZetaSB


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

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- **Galois-twist upper bound (core).** For `F ⊆ E` with `E / K` Galois, `F` with full constant field,
`ℓ0 ∣ m`, `q ^ m = Q0 ^ 2` large and a place of `E` of degree `ℓ0`:
`N_m(F) ≤ q ^ m + (2 g_E + 1) q ^ (m/2) + C_∞`. -/
theorem upper_bound_core [IsGalois (RatFunc Fq) E] (hk : Places.constField Fq F = ⊥)
    (ι : F →ₐ[RatFunc Fq] E)
    (p : ℕ) [Fact p.Prime] [CharP E p] (k Q0 m : ℕ) (hm : m ≠ 0) (hQ0def : Q0 = p ^ k)
    (hq : Fintype.card Fq ^ m = Q0 ^ 2) (hℓ : finrank Fq (Places.constField Fq E) ∣ m)
    (hL : m * (finrank Fq[X] (Places.Rfin Fq E)).factorial ∣ finrank Fq L)
    (P0 : Places.Place Fq E) (hP0 : P0.deg = ellF Fq E 0)
    (hQ0 : (genusF Fq E + ellF Fq E 0) ^ 2 < ellF Fq E 0 ^ 2 * Q0) :
    Places.numPoints Fq F m ≤ Q0 ^ 2 + (2 * genusF Fq E + 1) * Q0 + Cinf Fq F := by
  classical
  haveI : CharP Fq p := (Algebra.charP_iff Fq E p).mpr inferInstance
  letI : Fintype (E ≃ₐ[RatFunc Fq] E) := Fintype.ofFinite _
  haveI : Finite (Places.Rfin Fq E →ₐ[Fq] L) :=
    finite_algHom_of_pow (fun N hN => Places.X_pow_ne_self Fq E hN) L
  letI : Fintype (Places.Rfin Fq E →ₐ[Fq] L) := Fintype.ofFinite _
  haveI : Finite (Places.Rfin Fq F →ₐ[Fq] L) :=
    finite_algHom_of_pow (fun N hN => Places.X_pow_ne_self Fq F hN) L
  letI : Fintype (Places.Rfin Fq F →ₐ[Fq] L) := Fintype.ofFinite _
  set φ : L →ₐ[Fq] L := FiniteField.frobeniusAlgHom Fq L ^ m with hφdef
  have hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m) := frob_pow_apply L m
  have hφ' : ∀ x, φ x = x ^ (Q0 ^ 2) := fun x => by rw [hφ, hq]
  set Hs := ι.fieldRange.fixingSubgroup with hHs
  set U := ellF Fq E 0 * (Q0 ^ 2 + (2 * genusF Fq E + 1) * Q0) with hUdef
  set N : (E ≃ₐ[RatFunc Fq] E) → ℕ := fun g =>
    (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card with hN
  have hU : ∀ g, N g ≤ U := fun g => card_twisted_le L g p k Q0 hQ0def φ hφ' P0 hP0 hQ0
  have h0 : ∀ g, ¬ (g ∈ (constRes Fq E).ker) → N g = 0 := by
    intro g hg
    by_contra hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hy
    exact hg ((mem_ker_constRes g).mpr fun c => fix_const_of_twist L hℓ g φ hφ y hy.2 c)
  set b := (Finset.univ.filter fun g => g ∈ Hs ∧ g ∈ (constRes Fq E).ker).card with hb
  set W := (Finset.univ.filter fun w : Places.Rfin Fq F →ₐ[Fq] L => φ.comp w = w).card with hW
  have hsum : ∑ g ∈ Finset.univ.filter (· ∈ Hs), N g = (Finset.univ.filter (· ∈ Hs)).card * W :=
    sum_twisted_H_eq L ι m hL φ hφ
  have hle : ∑ g ∈ Finset.univ.filter (· ∈ Hs), N g ≤ b * U := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ∈ Hs)) (· ∈ (constRes Fq E).ker),
      Finset.sum_eq_zero (fun g hg => h0 g (Finset.mem_filter.mp hg).2), add_zero, Finset.filter_filter]
    calc _ ≤ ∑ g ∈ Finset.univ.filter (fun g => g ∈ Hs ∧ g ∈ (constRes Fq E).ker), U :=
          Finset.sum_le_sum fun g _ => hU g
      _ = b * U := by rw [Finset.sum_const, smul_eq_mul]
  have hcardHs : (Finset.univ.filter (· ∈ Hs)).card = ellF Fq E 0 * b := by
    have h1 := card_Hs_eq hk ι
    rw [← RR.ellF_zero, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at h1
    rw [h1, hb]
    congr 2
    exact Finset.filter_congr fun g _ => Subgroup.mem_inf
  have hpos : 0 < (Finset.univ.filter (· ∈ Hs)).card := Finset.card_pos.mpr ⟨1, by simp [Hs.one_mem]⟩
  have hWU : W ≤ Q0 ^ 2 + (2 * genusF Fq E + 1) * Q0 := by
    have key : (ellF Fq E 0 * b) * W ≤ (ellF Fq E 0 * b) * (Q0 ^ 2 + (2 * genusF Fq E + 1) * Q0) := by
      calc (ellF Fq E 0 * b) * W = ∑ g ∈ Finset.univ.filter (· ∈ Hs), N g := by rw [hsum, hcardHs]
        _ ≤ b * U := hle
        _ = _ := by rw [hUdef]; ring
    rw [hcardHs] at hpos
    exact Nat.le_of_mul_le_mul_left key hpos
  have hdvd : m ∣ finrank Fq L := (Dvd.intro _ rfl).trans hL
  calc Places.numPoints Fq F m ≤ W + Cinf Fq F := numPoints_le_fixed_add p L hm hdvd φ hφ
    _ ≤ _ := Nat.add_le_add_right hWU _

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

end Classes

section Formula

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **Counting formula**: there is `h` with `(q - 1) A_n = h (q ^ (n + 1 - g) - 1)` for all `n ≥ 2g - 1`
with `δ ∣ n`. -/
theorem numEff_formula (hk : constField Fq F = ⊥) :
    ∃ h : ℕ, ∀ n : ℕ, delta Fq F ∣ n → 2 * (genusF Fq F : ℤ) - 1 ≤ n →
      ((Fintype.card Fq : ℤ) - 1) * numEff Fq F n =
        h * ((Fintype.card Fq : ℤ) ^ (n + 1 - genusF Fq F) - 1) := by
  classical
  obtain ⟨-, D0, hD0⟩ := delta_mem Fq F
  set N0 := delta Fq F * (2 * genusF Fq F) with hN0
  have hK : 2 * (genusF Fq F : ℤ) - 1 ≤ N0 := by
    have : 2 * genusF Fq F ≤ N0 := Nat.le_mul_of_pos_left _ (delta_pos Fq F)
    omega
  refine ⟨hcl Fq F N0, fun n hdvd hn => ?_⟩
  obtain ⟨c, rfl⟩ := hdvd
  have hdeg : ∀ a b : ℕ, Divisor.deg (((a : ℤ) - b) • D0) =
      ((delta Fq F * a : ℕ) : ℤ) - ((delta Fq F * b : ℕ) : ℤ) := by
    intro a b
    rw [deg_zsmul, hD0]
    push_cast
    ring
  have heq : hcl Fq F (delta Fq F * c) = hcl Fq F N0 :=
    le_antisymm (hcl_le hk hK _ (hdeg c (2 * genusF Fq F))) (hcl_le hk hn _ (hdeg (2 * genusF Fq F) c))
  have h := numEff_mul hk hn
  rw [heq] at h
  have hq : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have hq2 : 1 ≤ Fintype.card Fq ^ (delta Fq F * c + 1 - genusF Fq F) := Nat.one_le_pow _ _ Fintype.card_pos
  zify [hq, hq2] at h
  linear_combination h

end Formula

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

variable (Ω) in
/-- **`A = Pic(X̄)[l^∞]`**, the `l`-primary torsion of `Pic(X̄)` (inside `Pic⁰(X̄)`). -/
abbrev Aℓ (l : ℕ) : Type _ := AddCommGroup.primaryComponent (PicBar Ω hk) l

theorem primary_le_PicBar0 {l : ℕ} (hl : l ≠ 0) :
    AddCommGroup.primaryComponent (PicBar Ω hk) l ≤ PicBar0 Ω hk := by
  intro x hx
  obtain ⟨k, hx⟩ := AddCommGroup.mem_primaryComponent.mp hx
  rw [mem_PicBar0]
  have h := congrArg (degBar Ω hk) hx
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero k hl))

variable (Ω) in
/-- The Frobenius `π` on `A = Pic(X̄)[l^∞]`. -/
noncomputable def piA (l : ℕ) : Aℓ Ω hk l →+ Aℓ Ω hk l :=
  ((piBar Ω hk).comp (AddCommGroup.primaryComponent (PicBar Ω hk) l).subtype).codRestrict _ fun x => by
    obtain ⟨k, hx⟩ := AddCommGroup.mem_primaryComponent.mp x.2
    exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by
      rw [AddMonoidHom.comp_apply, ← map_nsmul, AddSubgroup.coe_subtype, hx, map_zero]⟩

theorem piA_iterate_coe (l m : ℕ) (x : Aℓ Ω hk l) :
    (((piA Ω hk l)^[m] x : Aℓ Ω hk l) : PicBar Ω hk) = (piBar Ω hk)^[m] x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

section Descent

variable [IsAlgClosed Ω]

/-- Every class of `Pic(X̄)` is fixed by some power of `π` (it is defined over some `F_(q^n)`). -/
theorem exists_piBar_iterate_eq (z : PicBar Ω hk) : ∃ m, 0 < m ∧ (piBar Ω hk)^[m] z = z := by
  refine AddCommGroup.DirectLimit.induction_on z fun j y => ⟨lev j, NeZero.pos _, ?_⟩
  show (piBar Ω hk)^[lev j] (ofBar Ω hk j y) = ofBar Ω hk j y
  have : Fact (lev j ∣ lev j) := ⟨dvd_rfl⟩
  have h1 := frobN_iterate_conNN (Ω := Ω) hk (n := lev j) (N := lev j) y
  rw [conNN_self] at h1
  rw [piBar_iterate_of, h1]

variable (Ω) in
/-- `h_n = #Pic⁰(X̄)^(π^n) = #Pic⁰(X_n)`. -/
noncomputable def hBar (n : ℕ) : ℕ := Nat.card (fixedBar Ω hk n ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk))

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

/-- `toBar` is compatible with conorm (level independence). -/
theorem toBar_conNN {n n' : ℕ} [NeZero n] [NeZero n'] [Fact (n ∣ n')] (x : Pic (Lc Fq Ω n) (Fc Fq F Ω n)) :
    toBar Ω hk n' (conNN Ω hk n n' x) = toBar Ω hk n x := by
  have hle : n ≤ n' := Nat.le_of_dvd (NeZero.pos n') Fact.out
  have : Fact (n' ∣ lev n') := ⟨dvd_lev (NeZero.pos n') le_rfl⟩
  have : Fact (n ∣ lev n') := ⟨dvd_trans (Fact.out : n ∣ n') (dvd_lev (NeZero.pos n') le_rfl)⟩
  rw [toBar_eq hk n' le_rfl, toBar_eq hk n hle, conNN_trans]

variable (Ω) in
/-- `[div(a) / N] ∈ Pic(X̄)` for `a ∈ F_m`. -/
def psiAt (N m : ℕ) [NeZero m] (a : Fc Fq F Ω m) : PicBar Ω hk :=
  toBar Ω hk m (QuotientAddGroup.mk (divN (Lc Fq Ω m) N a))

theorem psiAt_mul {N m : ℕ} [NeZero m] {a b : Fc Fq F Ω m} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ P : Place (Lc Fq Ω m) (Fc Fq F Ω m), (N : ℤ) ∣ P.ord a) :
    psiAt Ω hk N m (a * b) = psiAt Ω hk N m a + psiAt Ω hk N m b := by
  rw [psiAt, divN_mul ha hb h, QuotientAddGroup.mk_add, map_add]
  rfl

theorem nsmul_psiAt {N m : ℕ} [NeZero m] {a : Fc Fq F Ω m} (ha : a ≠ 0)
    (h : ∀ P : Place (Lc Fq Ω m) (Fc Fq F Ω m), (N : ℤ) ∣ P.ord a) : N • psiAt Ω hk N m a = 0 := by
  have h0 : (QuotientAddGroup.mk (Places.div a : Divisor (Lc Fq Ω m) (Fc Fq F Ω m)) :
      Pic (Lc Fq Ω m) (Fc Fq F Ω m)) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨a, ha, rfl⟩
  rw [psiAt, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← natCast_zsmul, zsmul_divN h, h0, map_zero]

theorem psiAt_pow {N m : ℕ} [NeZero N] [NeZero m] {b : Fc Fq F Ω m} (hb : b ≠ 0) :
    psiAt Ω hk N m (b ^ N) = 0 := by
  have h0 : (QuotientAddGroup.mk (Places.div b : Divisor (Lc Fq Ω m) (Fc Fq F Ω m)) :
      Pic (Lc Fq Ω m) (Fc Fq F Ω m)) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨b, hb, rfl⟩
  rw [psiAt, divN_pow hb, h0, map_zero]

theorem psiAt_mem_PicBar0 {N m : ℕ} [NeZero N] [NeZero m] {a : Fc Fq F Ω m} (ha : a ≠ 0)
    (h : ∀ P : Place (Lc Fq Ω m) (Fc Fq F Ω m), (N : ℤ) ∣ P.ord a) : psiAt Ω hk N m a ∈ PicBar0 Ω hk := by
  rw [psiAt, toBar_mem_PicBar0, mem_Pic0, degPic_mk]
  have h1 := congrArg Divisor.deg (zsmul_divN h)
  rw [deg_zsmul, deg_div ha] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne N))

variable (Ω) in
/-- `Pic⁰(X̄)[N]`. -/
def PicBar0N (N : ℕ) : AddSubgroup (PicBar Ω hk) where
  carrier := {z | z ∈ PicBar0 Ω hk ∧ N • z = 0}
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [nsmul_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, nsmul_zero N⟩
  neg_mem' := fun {x} hx => ⟨neg_mem hx.1, by rw [smul_neg, hx.2, neg_zero]⟩

theorem mem_PicBar0N (N : ℕ) (z : PicBar Ω hk) : z ∈ PicBar0N Ω hk N ↔ z ∈ PicBar0 Ω hk ∧ N • z = 0 := Iff.rfl

theorem ofBar_eq_toBar (j : ℕ) (y : PicL Fq F Ω j) : ofBar Ω hk j y = toBar Ω hk (lev j) y := by
  have : Fact (lev j ∣ lev (lev j)) := ⟨dvd_lev (NeZero.pos _) le_rfl⟩
  have hj : j ≤ lev j := by
    unfold lev
    exact (Nat.le_succ j).trans (Nat.self_le_factorial _)
  rw [toBar_apply hk (lev j) y, ← tr_apply hk hj]
  exact (AddCommGroup.DirectLimit.of_f hj y).symm

/-- Every class of `Pic(X̄)` comes from a finite level. -/
theorem exists_lev_toBar (z : PicBar Ω hk) : ∃ j : ℕ, ∃ y : PicL Fq F Ω j, toBar Ω hk (lev j) y = z :=
  AddCommGroup.DirectLimit.induction_on z fun j y => ⟨j, y, (ofBar_eq_toBar hk j y).symm⟩

/-- An `N`-torsion class of `Pic(F_m)` (in `Pic(X̄)`) is `[div(a) / N]` with `N ∣ div a`. -/
theorem exists_psiAt_eq {N m : ℕ} [NeZero N] [NeZero m] (x : Pic (Lc Fq Ω m) (Fc Fq F Ω m))
    (hx : N • toBar Ω hk m x = 0) : ∃ a : Fc Fq F Ω m, a ≠ 0 ∧
      (∀ P : Place (Lc Fq Ω m) (Fc Fq F Ω m), (N : ℤ) ∣ P.ord a) ∧ psiAt Ω hk N m a = toBar Ω hk m x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_zero (toBar Ω hk m)] at hx
  obtain ⟨a, ha, haD⟩ := (QuotientAddGroup.eq_zero_iff _).1 (toBar_injective hk m hx)
  have hord : ∀ P : Place (Lc Fq Ω m) (Fc Fq F Ω m), P.ord a = N * D P := fun P => by
    rw [← Places.div_apply, haD, Finsupp.smul_apply, nsmul_eq_mul]
  have hD : divN (Lc Fq Ω m) N a = D := by
    ext P
    rw [divN_apply, hord, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.2 (NeZero.ne N))]
  exact ⟨a, ha, fun P => ⟨D P, hord P⟩, by rw [psiAt, hD]⟩

/-- `[div(a) / N] = 0` ⇒ `a = c · b ^ N` with `c` a constant. -/
theorem exists_of_psiAt_eq_zero {N m : ℕ} [NeZero m] {a : Fc Fq F Ω m} (ha : a ≠ 0)
    (h : ∀ P : Place (Lc Fq Ω m) (Fc Fq F Ω m), (N : ℤ) ∣ P.ord a) (h0 : psiAt Ω hk N m a = 0) :
    ∃ b : Fc Fq F Ω m, b ≠ 0 ∧ ∃ c : Lc Fq Ω m, algebraMap (Lc Fq Ω m) (Fc Fq F Ω m) c = a / b ^ N := by
  rw [psiAt, ← map_zero (toBar Ω hk m)] at h0
  obtain ⟨b, hb, hbD⟩ := (QuotientAddGroup.eq_zero_iff _).1 (toBar_injective hk m h0)
  refine ⟨b, hb, ?_⟩
  have hdiv : (Places.div (a / b ^ N) : Divisor (Lc Fq Ω m) (Fc Fq F Ω m)) = 0 := by
    rw [Places.div_div ha (pow_ne_zero _ hb), div_pow_eq hb, hbD, zsmul_divN h, sub_self]
  have hc := (Places.div_eq_zero_iff _ _ (div_ne_zero ha (pow_ne_zero _ hb))).1 hdiv
  rw [constField_Fc Fq F Ω hk m] at hc
  exact IntermediateField.mem_bot.1 hc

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

open Classical in
/-- **Ψ**: `α ↦ [div(α ^ N) / N] ∈ Pic(X̄)` at any constant level `F_m ∋ α ^ N` (`0` if there is none). -/
def Psi (N : ℕ) (α : (maxUnram (Rfin Fq F) F)ˣ) : PicBar (AlgebraicClosure F) hk :=
  if h : ∃ m : ℕ, 0 < m ∧
      ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N ∈ Fc Fq F (AlgebraicClosure F) m then
    haveI : NeZero h.choose := ⟨h.choose_spec.1.ne'⟩
    psiAt (AlgebraicClosure F) hk N h.choose ⟨_, h.choose_spec.2⟩
  else 0

section PsiMap

include hk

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

/-- `π` on `Pic(X̄)` restricts to `frobN m` on `Pic(F_m)`. -/
theorem piBar_toBar (m : ℕ) [NeZero m] (x : Pic (Lc Fq Ω m) (Fc Fq F Ω m)) :
    piBar Ω hk (toBar Ω hk m x) = toBar Ω hk m (frobN Ω hk m x) := by
  have : Fact (m ∣ lev m) := ⟨dvd_lev (NeZero.pos m) le_rfl⟩
  rw [toBar_apply hk m x, toBar_apply hk m (frobN Ω hk m x), piBar_of, frobN_conNN]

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

/-- The level-`n` Tate coordinates, as a map into `Pic(X̄)`. -/
noncomputable def tatePic (n : ℕ) : (Fin s → ZMod (l ^ n)) →+ PicBar Ω hk :=
  (AddCommGroup.primaryComponent (PicBar Ω hk) l).subtype.comp
    (((smulHom (Aℓ Ω hk l) (l ^ k0)).range.subtype).comp (tateMap hdiv b1 hb1 n))

/-- `π` acts on the level-`n` coordinates by `M mod l^n`. -/
theorem tatePic_frob {M : Matrix (Fin s) (Fin s) ℤ_[l]}
    (hM : IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M) (n : ℕ) (cb : Fin s → ZMod (l ^ n)) :
    piBar Ω hk (tatePic hk hdiv b1 hb1 n cb) = tatePic hk hdiv b1 hb1 n (M.map (PadicInt.toZModPow n) *ᵥ cb) := by
  have h := congrArg (fun y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range => ((y : Aℓ Ω hk l) : PicBar Ω hk)) (hM n cb)
  exact h

end Tate

section Frob

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)

/-- **Core B as an explicit hypothesis** (CB1 + CB2 of `S4_COREB_ROUTE.md`): `A = Pic(X̄)[l^∞]` is `l`-divisible,
and for every CoreA Tate basis (injective at every level) the matrix `M` of the arithmetic Frobenius `π` has
`χ_M = Π (X - ω_i)` with integer coefficients, where `ω` are the zeta roots (`N_m = 1 + q^m - Σ ω_i^m`,
`#ω ≤ 2g`, which pins `ω` down). -/
def CoreBHyp (l : ℕ) [Fact l.Prime] : Prop :=
  (∀ y : Aℓ (AlgebraicClosure F) hk l, ∃ z, l • z = y) ∧
  ∀ (k0 : ℕ) (hdiv : ∀ y : (smulHom (Aℓ (AlgebraicClosure F) hk l) (l ^ k0)).range, ∃ z, l • z = y)
    (b1 : Fin (2 * genusF Fq F) → (smulHom (Aℓ (AlgebraicClosure F) hk l) (l ^ k0)).range)
    (hb1 : ∀ i, l • b1 i = 0) (M : Matrix (Fin (2 * genusF Fq F)) (Fin (2 * genusF Fq F)) ℤ_[l]),
    (∀ N, Function.Injective (tateMap hdiv b1 hb1 N)) →
    IsTateMat hdiv b1 hb1 (endD (piA (AlgebraicClosure F) hk l) (l ^ k0)) M →
    ∀ c : Multiset ℂ, Multiset.card c ≤ 2 * genusF Fq F →
      (∀ m : ℕ, 1 ≤ m → (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum) →
      ∃ P0 : ℤ[X], P0.map (Int.castRingHom ℂ) = (c.map fun r => X - Polynomial.C r).prod ∧
        M.charpoly = P0.map (Int.castRingHom ℤ_[l])

end Frob

end RamanujanPetersson.CP4a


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

end NuData

section Step

variable {T : Type*} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]

namespace NuData

variable {d : ℕ}

/-- **Step map** `Sym^g → T[1/ψ(good)]`: the composite `ν ∘ ψ` on the open where `ψ` lands in `D(good)`. -/
noncomputable def nuStep (D : NuData K F d) (ψ : SymRing K (Places.Rfin K F) d →ₐ[K] T) :
    SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] Localization.Away (ψ D.good) :=
  (Localization.awayMapₐ ψ D.good).comp D.nuMap

open Classical in
theorem ptSet_nuStep (D : NuData K F d) (ψ : SymRing K (Places.Rfin K F) d →ₐ[K] T)
    (x : Localization.Away (ψ D.good) →ₐ[K] K) :
    ptSet (x.comp (D.nuStep ψ)) = D.nuF ((baseAway (ψ D.good) x).comp ψ) := by
  rw [nuStep, ← AlgHom.comp_assoc, comp_nuMap, ptSet_nuPt, nuSet_eq_nuF, yOf_awayMap]

end NuData

end Step

end RamanujanPetersson.JacLaw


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

/-- The constant of the piece: `[Hn] - [c]` moved to `F`. -/
noncomputable def kapP : PicK K F :=
  (picMap (synEquiv K F c0)).symm
    (clsK K (SynF K F c0) D.Hn - clsK K (SynF K F c0) (Zdiv (Finset.univ.image c)))

/-- **Class of the converted piece**: `[conv ν(Q + c)] = κ - [Q]`. -/
theorem clsK_convS (y : ConvR c0 D c →ₐ[K] K) :
    clsK K F (Zdiv (ptSet (y.comp (convS c0 D c)))) = kapP c0 D c -
      clsK K F (Finsupp.single ((synPlace c0).symm
        (Sum.inl (ptP ((y.comp (awayι (K := K) (pieceN c0 D c))).comp (pieceι D c))))) 1) := by
  have h1 : divMap (synEquiv K F c0) (Zdiv (ptSet (y.comp (convS c0 D c)))) =
      Zdiv (ptSet (y.comp (convφ c0 D c))) :=
    divMap_Zdiv_convSym c0 (convφ c0 D c) (isUnit_convφ c0 D c) (genusFK_eq (synEquiv K F c0)).symm y
  have h2 := clsK_pieceMap D c (y.comp (awayι (K := K) (pieceN c0 D c)))
  rw [kapP, ← clsK_single_syn, ← map_sub, AddEquiv.eq_symm_apply, picMap_clsK, h1, convφ,
    ← AlgHom.comp_assoc, h2]
  abel

end AJPiece

end RamanujanPetersson.JacComplete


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

/-- The direct-limit lift `Pic(X-bar) → Pic(F-bar / k-bar)`. -/
noncomputable def Psi0 : PicBar Ω hk →+ PicK (kbar Fq Ω) (Fbar Fq F Ω) :=
  AddCommGroup.DirectLimit.lift (PicL Fq F Ω) (tr Ω hk) _ (psiPic Fq F Ω hk) fun _ _ h x => psiPic_tr Fq F Ω hk h x

theorem Psi0_of (j : ℕ) (y : PicL Fq F Ω j) : Psi0 Fq F Ω hk (ofBar Ω hk j y) = psiPic Fq F Ω hk j y :=
  AddCommGroup.DirectLimit.lift_of _ _ _ j y

theorem degPicK_Psi0 (z : PicBar Ω hk) : degPicK _ _ (Psi0 Fq F Ω hk z) = degBar Ω hk z := by
  refine AddCommGroup.DirectLimit.induction_on z fun j y => ?_
  change degPicK _ _ (Psi0 Fq F Ω hk (ofBar Ω hk j y)) = degBar Ω hk (ofBar Ω hk j y)
  rw [Psi0_of, degBar_of]
  induction y using QuotientAddGroup.induction_on with
  | H D => rw [psiPic_mk, degPicK_clsK, deg_psiD, degPic_mk]

theorem Psi0_injective : Function.Injective (Psi0 Fq F Ω hk) := by
  refine (injective_iff_map_eq_zero _).2 fun z => ?_
  refine AddCommGroup.DirectLimit.induction_on z fun j y => ?_
  intro hz
  change Psi0 Fq F Ω hk (ofBar Ω hk j y) = 0 at hz
  change ofBar Ω hk j y = 0
  rw [Psi0_of] at hz
  induction y using QuotientAddGroup.induction_on with
  | H D =>
    rw [psiPic_mk, clsK, QuotientAddGroup.eq_zero_iff, mem_PrincK] at hz
    obtain ⟨g, hg0, hg⟩ := hz
    obtain ⟨M, hM⟩ := exists_lev_of_mem_Fbar g.2
    have hjM : j ≤ max j M := le_max_left j M
    haveI : Fact (lev j ∣ lev (max j M)) := ⟨lev_dvd_lev hjM⟩
    have hmem : (g : Ω) ∈ Fc Fq F Ω (lev (max j M)) := Fc_le (lev_dvd_lev (le_max_right j M)) hM
    let g' : Fc Fq F Ω (lev (max j M)) := ⟨g, hmem⟩
    have hgg : incF Fq F Ω (max j M) g' = g := Subtype.ext ((coe_incF Fq F Ω (max j M) g').trans rfl)
    have hg'0 : g' ≠ 0 := fun h0 => hg0 (by rw [← hgg, h0, map_zero])
    have hc : conormNN Ω hk (lev j) (lev (max j M)) D = Places.div g' := by
      apply psiD_injective Fq F Ω hk (max j M)
      rw [psiD_conormNN, psiD_div, hgg, hg]
    have h0 : tr Ω hk j (max j M) hjM (QuotientAddGroup.mk D) = tr Ω hk j (max j M) hjM 0 := by
      rw [map_zero, tr_apply hk hjM, conNN_mk, hc, QuotientAddGroup.eq_zero_iff]
      exact ⟨g', hg'0, rfl⟩
    rw [tr_injective hk hjM h0, map_zero]

theorem Psi0_surjective : Function.Surjective (Psi0 Fq F Ω hk) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    induction D using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [map_zero]; exact (QuotientAddGroup.mk_zero _).symm⟩
    | add D E hD hE =>
      obtain ⟨z1, h1⟩ := hD
      obtain ⟨z2, h2⟩ := hE
      exact ⟨z1 + z2, by rw [map_add, h1, h2]; exact (QuotientAddGroup.mk_add _ _ _).symm⟩
    | single P n =>
      obtain ⟨M0, hM0⟩ := exists_fibreB_singleton Fq F Ω hk P
      refine ⟨ofBar Ω hk M0 (QuotientAddGroup.mk (Finsupp.single (contB Fq F Ω hk M0 P) n)), ?_⟩
      rw [Psi0_of, psiPic_mk, psiD_single, hM0 M0 le_rfl, Finset.sum_singleton]

/-- **The bridge** `Pic(X-bar) ≃ Pic(F-bar / k-bar)`. -/
noncomputable def Psi : PicBar Ω hk ≃+ PicK (kbar Fq Ω) (Fbar Fq F Ω) :=
  AddEquiv.ofBijective (Psi0 Fq F Ω hk) ⟨Psi0_injective Fq F Ω hk, Psi0_surjective Fq F Ω hk⟩

theorem Psi_apply (z : PicBar Ω hk) : Psi Fq F Ω hk z = Psi0 Fq F Ω hk z := rfl

theorem Psi_of (j : ℕ) (y : PicL Fq F Ω j) : Psi Fq F Ω hk (ofBar Ω hk j y) = psiPic Fq F Ω hk j y :=
  Psi0_of Fq F Ω hk j y

theorem degPicK_Psi (z : PicBar Ω hk) : degPicK _ _ (Psi Fq F Ω hk z) = degBar Ω hk z :=
  degPicK_Psi0 Fq F Ω hk z

theorem degBar_Psi_symm (w : PicK (kbar Fq Ω) (Fbar Fq F Ω)) :
    degBar Ω hk ((Psi Fq F Ω hk).symm w) = degPicK _ _ w := by
  rw [← degPicK_Psi, AddEquiv.apply_symm_apply]

/-- **`Pic⁰(X-bar) ≃ Pic⁰(F-bar / k-bar)`**. -/
noncomputable def Psi0Equiv : PicBar0 Ω hk ≃+ Pic0K (kbar Fq Ω) (Fbar Fq F Ω) where
  toFun z := ⟨Psi Fq F Ω hk (z : PicBar Ω hk), (mem_Pic0K _ _).2 (by rw [degPicK_Psi]; exact (mem_PicBar0 hk _).1 z.2)⟩
  invFun w := ⟨(Psi Fq F Ω hk).symm (w : PicK (kbar Fq Ω) (Fbar Fq F Ω)), (mem_PicBar0 hk _).2 (by rw [degBar_Psi_symm]; exact (mem_Pic0K _ _).1 w.2)⟩
  left_inv z := Subtype.ext ((Psi Fq F Ω hk).symm_apply_apply (z : PicBar Ω hk))
  right_inv w := Subtype.ext ((Psi Fq F Ω hk).apply_symm_apply (w : PicK (kbar Fq Ω) (Fbar Fq F Ω)))
  map_add' a b := Subtype.ext (map_add (Psi Fq F Ω hk) (a : PicBar Ω hk) (b : PicBar Ω hk))

theorem coe_Psi0Equiv (z : PicBar0 Ω hk) : (Psi0Equiv Fq F Ω hk z : PicK (kbar Fq Ω) (Fbar Fq F Ω)) = Psi Fq F Ω hk (z : PicBar Ω hk) :=
  rfl

end Psi

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_CoreB_Triv =====
section

/-!
# Core B, O2: the genus 0 case

* `degreeDataOfSubsingleton`: on a trivial group the constant degree `1` is degree data of genus `0`.
* `subsingleton_Pic0K_of_genus_zero`: for `g = 0` the group `Pic⁰(F / K)` is trivial.
* `subsingleton_PicBar0_of_genus_zero`: if `genusFK (kbar) (Fbar) = 0` then `PicBar0 Ω hk` is trivial.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg

section Pic0K

open RamanujanPetersson.JacComplete RamanujanPetersson.RR

end Pic0K

section PicBar0

open RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

theorem subsingleton_PicBar0_of_genus_zero (hg : genusFK (kbar Fq Ω) (Fbar Fq F Ω) = 0) :
    Subsingleton (PicBar0 Ω hk) := by
  have := subsingleton_Pic0K_of_genus_zero hg
  exact (Psi0Equiv Fq F Ω hk).injective.subsingleton

end PicBar0

end RamanujanPetersson.CoreB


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

/-- **`Ψ ∘ π = σ_* ∘ Ψ`**: the bridge intertwines the arithmetic Frobenius of `Pic(X-bar)` with `σ_*`. -/
theorem Psi_piBar (z : PicBar Ω hk) : Psi Fq F Ω hk (piBar Ω hk z) = sigPic Fq F Ω hk (Psi Fq F Ω hk z) := by
  refine AddCommGroup.DirectLimit.induction_on z fun j y => ?_
  change Psi Fq F Ω hk (piBar Ω hk (ofBar Ω hk j y)) = sigPic Fq F Ω hk (Psi Fq F Ω hk (ofBar Ω hk j y))
  rw [piBar_of, Psi_of, Psi_of]
  induction y using QuotientAddGroup.induction_on with
  | H D =>
    rw [frobN, actPic_mk, psiPic_mk, psiPic_mk, psiD_actD, sigPic_mk]

theorem Psi_symm_sigPic (w : PicK (kbar Fq Ω) (Fbar Fq F Ω)) :
    (Psi Fq F Ω hk).symm (sigPic Fq F Ω hk w) = piBar Ω hk ((Psi Fq F Ω hk).symm w) := by
  rw [AddEquiv.symm_apply_eq, Psi_piBar, AddEquiv.apply_symm_apply]

end BrSig

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Poly =====
section

/-!
# S4-JacFrob, part Poly: `ℤ[π] → End(J)` for `J = J_{F-bar}` and the kernel/degree bridge to `Pic⁰(X-bar)` (L23)

* `piBar_mem_PicBar0`, **`piBar0 : Module.End ℤ (PicBar0 Ω hk)`** (the arithmetic Frobenius on `Pic⁰(X-bar)`);
* `Psi0Equiv_symm_piJ` (`π_J` acts on `J(k-bar) ≃ PicBar0` as `piBar0`);
* **`cls_polyEnd_piJ`** (`F(π_J)` acts as `aeval piBar0 F`), **`polyEnd_mul_piJ`**, `polyEnd_X_piJ` (the ring map `ℤ[π] → End(J)`);
* **`kerPtsEquiv_piJ`** (`Ker F(π_J)(k-bar) ≃ ker (aeval piBar0 F)`), **`degree_polyEnd_piJ`**
  (`deg F(π_J) = #ker (aeval piBar0 F)` for `p ∤ F(0)`: the `deg_eq_card_ker` field of `JacAlg.DegreeData`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- `π` preserves `Pic⁰(X-bar)`. -/
theorem piBar_mem_PicBar0 (z : RamanujanPetersson.PicDescent.PicBar Ω hk)
    (hz : z ∈ RamanujanPetersson.PicDescent.PicBar0 Ω hk) :
    RamanujanPetersson.PicDescent.piBar Ω hk z ∈ RamanujanPetersson.PicDescent.PicBar0 Ω hk := by
  rw [← (Psi Fq F Ω hk).symm_apply_apply z, ← Psi_symm_sigPic, RamanujanPetersson.PicDescent.mem_PicBar0,
    degBar_Psi_symm, degPicK_sigPic, degPicK_Psi]
  exact (RamanujanPetersson.PicDescent.mem_PicBar0 hk z).1 hz

/-- **The arithmetic Frobenius `π` on `Pic⁰(X-bar)`** as a `ℤ`-linear endomorphism (the `π` of `JacAlg.DegreeData`). -/
noncomputable def piBar0 : Module.End ℤ (RamanujanPetersson.PicDescent.PicBar0 Ω hk) :=
  (((RamanujanPetersson.PicDescent.piBar Ω hk).comp (RamanujanPetersson.PicDescent.PicBar0 Ω hk).subtype).codRestrict
    (RamanujanPetersson.PicDescent.PicBar0 Ω hk) fun z => piBar_mem_PicBar0 Fq F Ω hk z z.2).toIntLinearMap

theorem coe_piBar0 (z : RamanujanPetersson.PicDescent.PicBar0 Ω hk) :
    (piBar0 Fq F Ω hk z : RamanujanPetersson.PicDescent.PicBar Ω hk) =
      RamanujanPetersson.PicDescent.piBar Ω hk (z : RamanujanPetersson.PicDescent.PicBar Ω hk) := rfl

end Spec

end RamanujanPetersson.JacFrob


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

theorem coe_piBar0_pow (m : ℕ) (z : PicBar0 Ω hk) :
    (((piBar0 Fq F Ω hk) ^ m) z : PicBar Ω hk) = (piBar Ω hk)^[m] (z : PicBar Ω hk) := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, coe_piBar0, ih, Function.iterate_succ_apply']

theorem card_ker_one_sub_X_pow_piBar0 (m : ℕ) :
    Nat.card (LinearMap.ker (aeval (piBar0 Fq F Ω hk) (1 - X ^ m : ℤ[X]))) =
      Nat.card (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)) := by
  have key : ∀ z : PicBar0 Ω hk, aeval (piBar0 Fq F Ω hk) (1 - X ^ m : ℤ[X]) z = 0 ↔
      (piBar Ω hk)^[m] (z : PicBar Ω hk) = z := fun z => by
    rw [map_sub, map_one, map_pow, aeval_X, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      eq_comm, Subtype.ext_iff, coe_piBar0_pow]
  exact Nat.card_congr
    { toFun := fun z => ⟨(z.1 : PicBar Ω hk),
        AddSubgroup.mem_inf.2 ⟨(key z.1).1 (LinearMap.mem_ker.1 z.2), z.1.2⟩⟩
      invFun := fun w => ⟨⟨w.1, (AddSubgroup.mem_inf.1 w.2).2⟩,
        LinearMap.mem_ker.2 ((key _).2 (AddSubgroup.mem_inf.1 w.2).1)⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl }

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_CupDuality_KumPicDiv =====
section

/-!
# S4-CurveDuality, O5b (ii): `Pic⁰(X̄)` is `l^n`-divisible for `l ∤ q`

CB1 (`CoreB.divisible_Aℓ`) divides only the `l`-primary part. Here:
* `exists_pow_smul_of_torsion` (generic): in an abelian group whose `l`-primary part is `l`-divisible, a torsion element
  of a subgroup `H ⊇ G[l^∞]` is `l^n`-divisible inside `H`;
* `ofBar_mem_fixedBar`, **`torsion_PicBar0`**: `Pic⁰(X̄)` is torsion (each class lies in the finite `Pic⁰(X̄)^(π^m)`);
* **`pic0Bar_divisible`**, **`pic0K_divisible`**: every class of `Pic⁰(X̄)`, resp. of `Pic⁰(F̄ / k̄)`, is `l^n`-divisible.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

section Gen

end Gen

section Pic

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- A level-`(j+1)!` class is fixed by `π ^ (j+1)!`. -/
theorem ofBar_mem_fixedBar (j : ℕ) (y : PicL Fq F Ω j) : ofBar Ω hk j y ∈ fixedBar Ω hk (lev j) := by
  have : Fact (lev j ∣ lev j) := ⟨dvd_rfl⟩
  have h := frobN_iterate_conNN (n := lev j) (N := lev j) hk y
  rw [conNN_self hk (lev j) y] at h
  rw [mem_fixedBar, piBar_iterate_of, h]

end Pic

end RamanujanPetersson.CupDuality


end

-- ===== S4.Def_RP_GOS_B_TowH =====
section

/-!
# S4-GOS-B, part TowH: the tower identity for a subgroup

For `IsGaloisGroup G Fq(X) L` and `H ≤ G`, with `L^H = fixF Fq L G H`:
**`Σ_{h ∈ H} Φ(h) = |H| χ_c(L^H)`** (`sum_Phi_subgroup`), where `Φ = Phi Fq (RatFunc Fq) L G` is the global
character of `G` (`Phi_subgroup`: the character of `H` on `L / L^H` is its restriction).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)

section TowH

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]

variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G (RatFunc Fq) L]
variable (H : Subgroup G)

/-- **The tower identity for a subgroup** `H ≤ G`: `Σ_{h ∈ H} Φ(h) = |H| χ_c(L^H)`. -/
theorem sum_Phi_subgroup (hfin : letI := actRfin Fq (RatFunc Fq) L G;
      ∀ Q : HeightOneSpectrum (Rfin Fq L), Q.asIdeal.inertia G = ⊥) :
    ∑ h : H, Phi Fq (RatFunc Fq) L G h = (Nat.card H : ℤ) * chiC Fq (fixF Fq L G H) := by
  rw [← sum_Phi_eq Fq (fixF Fq L G H) L H (hfin_subgroup Fq L G H hfin)]
  exact Finset.sum_congr rfl fun h _ => (Phi_subgroup Fq L G H h).symm

end TowH

end RamanujanPetersson.GOS

end

end


