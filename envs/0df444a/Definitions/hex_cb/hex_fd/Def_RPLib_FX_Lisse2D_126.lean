-- Prove2me | Definitions.hex_cb.hex_fd.Def_RPLib_FX_Lisse2D_126
-- name    : RPLib_FX_Lisse2D_126
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:08:52.936498+00:00
-- url     : https://prove2.me/theorems/cbfdf26d-66c3-59f5-a913-e2b8d2be118c
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 126
-- statement:
--   File 126 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
--   * `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
--   * `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
--   * `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
--   * `S4.Def_RP_JacComplete_AJVal2`: The Jacobian (unit S4-JacComplete), part `AJVal2`: values of the AJ piece on the chart `Spec B'`, `B' = Rfin (SynF K F c0)`
--   * `S4.Def_RP_JacComplete_AJGlue`: The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces
--   * `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_89.hex_5c.Def_RPLib_FX_Lisse2D_124
import Definitions.hex_3c.hex_c2.Def_RPLib_FX_Lisse2D_125

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 126

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
* `S4.Def_RP_CP4a_FE`: S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius
* `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
* `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
* `S4.Def_RP_JacComplete_AJVal2`: The Jacobian (unit S4-JacComplete), part `AJVal2`: values of the AJ piece on the chart `Spec B'`, `B' = Rfin (SynF K F c0)`
* `S4.Def_RP_JacComplete_AJGlue`: The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces
* `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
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

/-- `h = L(1)` with S3-ZetaSB's inverse roots: `#c ≤ 2g`, `‖c_i‖ ≤ √q`, `N_m = 1 + q^m - Σ c_i^m`,
`#Pic⁰(F) = Π (1 - c_i)`. -/
theorem classNumber_zeta (hk : constField Fq F = ⊥) :
    ∃ c : Multiset ℂ, Multiset.card c ≤ 2 * genusF Fq F ∧
      (∀ x ∈ c, ‖x‖ ≤ Real.sqrt (Fintype.card Fq)) ∧
      (∀ m : ℕ, 1 ≤ m →
        (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum) ∧
      (Nat.card (Pic0 Fq F) : ℂ) = (c.map fun z => 1 - z).prod := by
  obtain ⟨c, h1, h2, h3⟩ := zeta_shape Fq F hk
  exact ⟨c, h1, h2, h3, classNumber_eq_prod hk c h3⟩

end Pic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CP4a_FE =====
section

/-!
# S4-CP4a, part a: RH equality, the functional equation, and traces of geometric Frobenius

* `zeta_RH_FE` (function fields with full constant field): the inverse zeta roots `c` (S3-ZetaSB `zeta_shape`)
  satisfy `#c = 2g`, `‖c_i‖ = √q` (RH equality, from `Π c_i = q^g` of CoreA `card_eq_two_genus`), `0 ∉ c`,
  `conj c = c`, the functional equation `{q / c_i} = {c_i}`, and `Π (X - c_i)` is the image of a monic `P0 ∈ ℤ[X]`.
* `det_mul_charpolyRev_of_mul_eq`: `G M = q` gives `det M · det(1 - X G) = (-1)^d · χ_M(q X)`.
* `exists_trace_pow_frob` (review R4): if `χ_M = P0`, `P0 = Π (X - c_i)` over `ℂ`, `{q / c_i} = {c_i}` and
  `G M = q` with `q` a unit, then `tr(M^(k+1))`, `tr(G^(k+1))` and `Σ c_i^(k+1)` are one integer `s k`.
  (`M` = arithmetic Frobenius `π` on `T_l`, `G = q π⁻¹` = geometric Frobenius on `H^1`.)
-/

set_option autoImplicit false

open Polynomial Matrix

namespace RamanujanPetersson.CP4a

section Alg

end Alg

section Mat

end Mat

section Concrete

open Places RR ZetaSB

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **RH equality + functional equation** for a function field with full constant field: the inverse zeta roots
`c` have `#c = 2g`, `‖c_i‖ = √q`, `Π c_i = q^g`, `N_m = 1 + q^m - Σ c_i^m`, `0 ∉ c`, `conj c = c`,
`{q / c_i} = {c_i}`, and `Π (X - c_i)` is the image of a monic integer polynomial. -/
theorem zeta_RH_FE (hk : constField Fq F = ⊥) :
    ∃ c : Multiset ℂ, Multiset.card c = 2 * genusF Fq F ∧
      (∀ x ∈ c, ‖x‖ = Real.sqrt (Fintype.card Fq)) ∧ c.prod = (Fintype.card Fq : ℂ) ^ genusF Fq F ∧
      (∀ m : ℕ, 1 ≤ m →
        (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum) ∧
      (0 : ℂ) ∉ c ∧ c.map (starRingEnd ℂ) = c ∧ c.map (fun x => (Fintype.card Fq : ℂ) / x) = c ∧
      ∃ P0 : ℤ[X], P0.Monic ∧ P0.map (Int.castRingHom ℂ) = (c.map fun r => X - Polynomial.C r).prod := by
  obtain ⟨c, hcard, hle, hN⟩ := ZetaSB.zeta_shape Fq F hk
  obtain ⟨hcard2, hprod, L, hL⟩ := CoreA.card_eq_two_genus hk c hN hcard
  have hq : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hsq : 0 < Real.sqrt (Fintype.card Fq) := Real.sqrt_pos.mpr hq
  have hnorm : ∀ x ∈ c, ‖x‖ = Real.sqrt (Fintype.card Fq) := by
    refine norm_eq_of_norm_prod c _ hsq hle ?_
    rw [hprod, hcard2, norm_pow, Complex.norm_natCast, pow_mul, Real.sq_sqrt hq.le]
  have h0 : (0 : ℂ) ∉ c := by
    intro h
    have := hnorm 0 h
    rw [norm_zero] at this
    exact hsq.ne' this.symm
  have hconj := conj_stable c L hL h0
  have hfe : c.map (fun x => (Fintype.card Fq : ℂ) / x) = c := by
    have := fe_of_norm c (Fintype.card Fq) hq hnorm hconj
    simpa using this
  refine ⟨c, hcard2, hnorm, hprod, hN, h0, hconj, hfe, L.reflect (Multiset.card c), ?_, ?_⟩
  · have hmap : (L.reflect (Multiset.card c)).map (Int.castRingHom ℂ) =
        (c.map fun r => X - Polynomial.C r).prod := by
      rw [← reflect_map, hL, ← reflect_prod_X_sub_C, reflect_reflect]
    refine Polynomial.monic_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) ?_
    rw [hmap]
    exact monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  · rw [← reflect_map, hL, ← reflect_prod_X_sub_C, reflect_reflect]

end Concrete

end RamanujanPetersson.CP4a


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

variable {Fq F}

/-- **Class numbers of the constant field extensions**: `#Pic⁰(F_n) = Π (1 - c_i ^ n)`. -/
theorem classNumber_Fc (hk : Places.constField Fq F = ⊥) (c : Multiset ℂ)
    (hc : ∀ m : ℕ, 1 ≤ m →
      (Places.numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum)
    (n : ℕ) [NeZero n] :
    (Nat.card (Pic0 (Lc Fq Ω n) (Fc Fq F Ω n)) : ℂ) = (c.map fun z => 1 - z ^ n).prod := by
  rw [classNumber_eq_prod (constField_Fc Fq F Ω hk n) (c.map (· ^ n))
    (numPoints_Fc_formula Ω hk c hc n), Multiset.map_map]
  rfl

end ClassNumber

end RamanujanPetersson.PicDescent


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

/-- **The coordinate ring of the piece**. -/
abbrev LocR : Type u := Localization.Away (convU c0 D c)

/-- `B' → LocR` (`Spec LocR` is an open of `Spec B'`). -/
noncomputable def pieceIn : Rfin K (SynF K F c0) →ₐ[K] LocR c0 D c :=
  (awayι (K := K) (convU c0 D c)).comp ((awayι (K := K) (pieceN c0 D c)).comp (pieceι D c))

/-- **The piece `Spec LocR → X0`** as `LawRing K F → LocR`. -/
noncomputable def lawMapP : LawRing K F →ₐ[K] LocR c0 D c :=
  IsLocalization.Away.liftAlgHom (f := (awayι (K := K) (convU c0 D c)).comp (convS c0 D c)) (lawPre K F).u0
    (isUnit_convU c0 D c)

theorem lawMapP_comp : (lawMapP c0 D c).comp (awayι (K := K) (lawPre K F).u0) =
    (awayι (K := K) (convU c0 D c)).comp (convS c0 D c) :=
  AlgHom.ext fun t => by
    rw [AlgHom.comp_apply, awayι_apply, lawMapP, IsLocalization.Away.liftAlgHom_apply,
      IsLocalization.Away.lift_eq]
    rfl

theorem comp_lawMapP (x : LocR c0 D c →ₐ[K] K) :
    (x.comp (lawMapP c0 D c)).comp (awayι (K := K) (lawPre K F).u0) =
      (x.comp (awayι (K := K) (convU c0 D c))).comp (convS c0 D c) := by
  rw [AlgHom.comp_assoc, lawMapP_comp, ← AlgHom.comp_assoc]

/-- **A point of `B'` lies on the piece** when `f`, `N(x')` and `u0` do not vanish there. -/
theorem exists_pieceIn (Q : Rfin K (SynF K F c0) →ₐ[K] K) (hf : Q (pieceF D c) ≠ 0)
    (hN : ∀ z : PieceR D c →ₐ[K] K, z.comp (pieceι D c) = Q →
      ∀ e ∈ ptSet (z.comp (pieceMap D c)), e (xS K F c0) ≠ 0)
    (hu : ∀ y : ConvR c0 D c →ₐ[K] K, (y.comp (awayι (K := K) (pieceN c0 D c))).comp (pieceι D c) = Q →
      y (convU c0 D c) ≠ 0) :
    ∃ x : LocR c0 D c →ₐ[K] K, x.comp (pieceIn c0 D c) = Q := by
  obtain ⟨z, hz⟩ : ∃ z : PieceR D c →ₐ[K] K, z.comp (pieceι D c) = Q := exists_away_pt Q (pieceF D c) hf
  obtain ⟨y, hy⟩ := exists_away_pt z (pieceN c0 D c) (pieceN_ne_zero c0 D c z (hN z hz))
  have hyQ : (y.comp (awayι (K := K) (pieceN c0 D c))).comp (pieceι D c) = Q := by rw [hy, hz]
  obtain ⟨x, hx⟩ := exists_away_pt y (convU c0 D c) (hu y hyQ)
  refine ⟨x, ?_⟩
  have e : x.comp (pieceIn c0 D c) =
      ((x.comp (awayι (K := K) (convU c0 D c))).comp (awayι (K := K) (pieceN c0 D c))).comp (pieceι D c) := rfl
  rw [e, hx, hyQ]

end AJPiece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJVal2 =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJVal2`: values of the AJ piece on the chart `Spec B'`, `B' = Rfin (SynF K F c0)`

* `plC c0 Q` (the place of `F` at a `K`-point `Q` of `B'`), `plP c0 D c x`, `psiJ_plP`.
* **`kptO_ajPiece`**, **`ajPiece_kpt`**: the piece takes the value `ajPt P0 (plP c0 D c x)` (class `[Q] - [P0]`).
* `isOpenImmersion_pieceIn`: `Spec LocR → Spec B'` is an open immersion; `pieceIn_over`.
* **`ajChart P0 c0 : Spec B' ⟶ J`** glued (`JacChunk.glueY`) from the pieces; `ajChart_over`,
  **`ajChart_kpt`**: value `ajPt P0 (plC c0 Q)` at every closed point `kpt Q`.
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

section PlP

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

variable {r : ℕ} (D : NuData K (SynF K F c0) (1 + r)) (c : Fin r → (Rfin K (SynF K F c0) →ₐ[K] K))

/-- The place of `F` at a `K`-point of the piece. -/
noncomputable def plP (x : LocR c0 D c →ₐ[K] K) : Place K F :=
  plC c0 (x.comp (pieceIn c0 D c))

end PlP

section PieceVal

open Classical
open CategoryTheory AlgebraicGeometry

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K) {r : ℕ} (D : NuData K (SynF K F c0) (1 + r)) (c : Fin r → (Rfin K (SynF K F c0) →ₐ[K] K))

theorem pieceIn_over :
    Spec.map (CommRingCat.ofHom (pieceIn c0 D c : Rfin K (SynF K F c0) →+* LocR c0 D c)) ≫
      sR K (Rfin K (SynF K F c0)) = sR K (LocR c0 D c) :=
  SpecMap_sR _

-- (flat edition, G0 11-19) as in lib AJVal2B: the kernel check of this instance costs ~230k heartbeats under
-- Elab.async=false (whnf timeout at 200000 in RPLib_F2_044)
set_option maxHeartbeats 1000000 in
/-- `Spec LocR → Spec B'` is an open immersion (three successive localizations away from one element). -/
instance isOpenImmersion_pieceIn :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := Rfin K (SynF K F c0)) (S := LocR c0 D c)
      (pieceIn c0 D c : Rfin K (SynF K F c0) →+* LocR c0 D c))) := by
  have h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (awayι (K := K) (convU c0 D c) : ConvR c0 D c →+* LocR c0 D c))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (ConvR c0 D c)) (convU c0 D c)
  have h2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (awayι (K := K) (pieceN c0 D c) : PieceR D c →+* ConvR c0 D c))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (PieceR D c)) (pieceN c0 D c)
  have h3 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (pieceι D c : Rfin K (SynF K F c0) →+* PieceR D c))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (Rfin K (SynF K F c0))) (pieceF D c)
  have e : Spec.map (CommRingCat.ofHom (R := Rfin K (SynF K F c0)) (S := LocR c0 D c)
      (pieceIn c0 D c : Rfin K (SynF K F c0) →+* LocR c0 D c)) =
      Spec.map (CommRingCat.ofHom (awayι (K := K) (convU c0 D c) : ConvR c0 D c →+* LocR c0 D c)) ≫
        Spec.map (CommRingCat.ofHom (awayι (K := K) (pieceN c0 D c) : PieceR D c →+* ConvR c0 D c)) ≫
          Spec.map (CommRingCat.ofHom (pieceι D c : Rfin K (SynF K F c0) →+* PieceR D c)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  rw [e]
  infer_instance

end PieceVal

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGlue =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces

`B' = Rfin (SynF K F c0)`.
* `locallyOfFiniteType_sR`; the piece index `PIdx K F c0` and the open immersions `pj c0 i : Spec LocR → Spec B'`.
* `pj_kpt` (closed points), `pj_cov` (the pieces cover the closed points), `pj_over`.
The glued map `ajChart` is in part `AJGlue2`.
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

section Glue

open Classical
open CategoryTheory AlgebraicGeometry

variable {K : Type u} [Field K]

variable [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

/-- The open immersion of the piece `i` into `Spec B'`. -/
noncomputable abbrev pj (i : PIdx K F c0) :
    Spec (.of (LocR c0 i.2.1 i.2.2)) ⟶ Spec (.of (Rfin K (SynF K F c0))) :=
  Spec.map (CommRingCat.ofHom (R := Rfin K (SynF K F c0)) (S := LocR c0 i.2.1 i.2.2)
    (pieceIn c0 i.2.1 i.2.2 : Rfin K (SynF K F c0) →+* LocR c0 i.2.1 i.2.2))

end Glue

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_Curve9 =====
section

/-!
# Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)

On `X1^g` (irreducible) the three open conditions on `p`, with `e := e_M(p) = c_3 Φ_g(p)⁻¹`:
* `Ua`: `c_K e⁻¹ ∈ jX0 (X0)`; `Ub`: `e ∉ W`; `Uj j`: `AJ(p_j)² e c_2 ∈ jX0 (X0)` (each nonempty);
* `mem_Ogood_of_U`: a `K`-point `p` in all of them gives `e ∈ Ogood` (`f_e (q) ∈ W` forces `q = p_j` for some `j`);
* **`exists_kpt_Ogood`**, **`nonempty_Ogood`**, **`dense_Ogood`**: `Ogood P0 cK c2` has a `K`-point and is dense in `J`.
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

section Curve9

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem exists_y0 : Nonempty (LawRing K F →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (LawRing K F)
  obtain ⟨y0, -⟩ := JacLaw.exists_kpt (K := K) (A := LawRing K F)
    ((⟨m, hm.isPrime⟩ : PrimeSpectrum (LawRing K F)) : X0 K F)
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm)
  exact ⟨y0⟩

end Curve9

end RamanujanPetersson.ThetaSquare


end


