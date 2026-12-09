-- Prove2me | Definitions.hex_72.hex_cf.Def_RPLib_FX_Lisse2D_108
-- name    : RPLib_FX_Lisse2D_108
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:31:44.37192+00:00
-- url     : https://prove2.me/theorems/72cf91b4-49d1-566f-923d-7ff625643749
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 108
-- statement:
--   File 108 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
--   * `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
--   * `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
--   * `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
--   * `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
--   * `S4.Def_RP_JacFrob_BrO`: S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified
--   * `S4.Def_RP_EtCompact_RelIso3`: S4-EtCompact, O9c assembly A7h (RelIso3): `H¹_c(U, G) ≃ H1c`
--   * `S4.Def_RP_Lefschetz_PDiv1c`: S4-Lefschetz, L6e (1c): divisibility of base divisors at a finite constant level
--   * `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_2b.hex_b3.Def_RPLib_FX_Lisse2D_106
import Definitions.hex_d3.hex_69.Def_RPLib_FX_Lisse2D_107

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 108

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
* `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
* `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
* `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
* `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
* `S4.Def_RP_JacFrob_BrO`: S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified
* `S4.Def_RP_EtCompact_RelIso3`: S4-EtCompact, O9c assembly A7h (RelIso3): `H¹_c(U, G) ≃ H1c`
* `S4.Def_RP_Lefschetz_PDiv1c`: S4-Lefschetz, L6e (1c): divisibility of base divisors at a finite constant level
* `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
-/

set_option autoImplicit false

-- ===== S3.RR_B =====
section

/-!
# Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem

Abstract setting of part A (`RamanujanPetersson.RR.Data` with `Data.Axioms`).  Following
Stichtenoth ch. 1.4-1.5 (with `Fq`-dimensions and `Fq`-degrees; `ℓ 0 = [k : Fq]` for the full
constant field `k`, so the classical statements are the case `ℓ 0 = 1`):

* `ell_eq_zero_of_degD_neg`, `defect_le` (Riemann's bound), `gamma = max_D (deg D - ℓ D)`;
* `rI_adeles`: `[A : A(D) + F] = q ^ iota D` with `iota D = ℓ D - deg D + γ`; `genus = iota 0`;
* Weil differentials `Omega D` (linear forms on the adeles vanishing on `A(D) + F`), the `F`-action
  `wsmul`, `finrank_Omega : dim Ω(D) = iota D`, one-dimensionality over `F`
  (`exists_eq_wsmul`, `exists_weilDiff_ne_zero`), the divisor of a differential (`exists_divisor`);
* `riemannRoch`: `ℓ D - ℓ (W - D) = deg D + ℓ 0 - g` for a canonical divisor `W`, and the
  corollaries `ell_canonical`, `degD_canonical`, `ell_eq_of_large_degD`, `ell_le_degD_add`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

section General

/-! ### Definitions -/

/-! ### Weil differentials -/

end General

/-! ### Results under the axioms -/

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] [Fintype Fq] {d : Data Fq F ι}

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

/-- `ℓ W = g`. -/
theorem ell_canonical (hd : d.Axioms) {W : ι →₀ ℤ} (hW : d.IsCanonical W) : d.ell W = d.genus := by
  have := riemannRoch hd hW 0
  rw [sub_zero, degD_zero] at this
  omega

/-- `deg W = 2g - 2ℓ 0` (`= 2g - 2` for constant field `Fq`). -/
theorem degD_canonical (hd : d.Axioms) {W : ι →₀ ℤ} (hW : d.IsCanonical W) :
    d.degD W = 2 * d.genus - 2 * d.ell 0 := by
  have h1 := riemannRoch hd hW W
  have h2 := ell_canonical hd hW
  rw [sub_self] at h1
  rw [h2] at h1
  linarith

/-- `ℓ D = deg D + ℓ 0 - g` once `deg D > 2g - 2ℓ 0`. -/
theorem ell_eq_of_large_degD (hd : d.Axioms) {D : ι →₀ ℤ}
    (hD : 2 * (d.genus : ℤ) - 2 * d.ell 0 < d.degD D) :
    (d.ell D : ℤ) = d.degD D + d.ell 0 - d.genus := by
  obtain ⟨W, hW⟩ := exists_isCanonical hd
  have h1 := riemannRoch hd hW D
  have h0 : d.ell (W - D) = 0 := by
    apply ell_eq_zero_of_degD_neg hd
    rw [degD_sub, degD_canonical hd hW]; linarith
  rw [h0, Nat.cast_zero, sub_zero] at h1
  exact h1

end Data

end RamanujanPetersson.RR


end

-- ===== S3.RR_C =====
section

/-!
# Riemann-Roch, part C: the concrete instance for function fields

The abstract axioms of `RR_A` (`Data.Axioms`) hold for the places of a function field
`F / Fq` (unit S3-Places): the local index `[ball (n+1) : ball n] = q ^ deg P` (generic
Dedekind lemma `relIndex_ballG`), the product formula, `L(0)` = constants, and the Riemann
input with `B` the pole divisor of `x` and `C` the pole divisor of an integral basis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

/-! ### The local index at a place of a Dedekind domain -/

section LocalIndex

end LocalIndex

/-! ### The data of a function field -/

section FunctionField

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **Riemann-Roch** (general constant field): `ℓ(D) - ℓ(W - D) = deg D + ℓ(0) - g`. -/
theorem riemannRochF {W : Places.Divisor Fq F} (hW : IsCanonicalF Fq F W) (D : Places.Divisor Fq F) :
    (ellF Fq F D : ℤ) - ellF Fq F (W - D) = D.deg + ellF Fq F 0 - genusF Fq F :=
  Data.riemannRoch ffData_axioms hW D

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_PicDescent_E2 =====
section

/-!
# S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius

Wrappers over parts D and E1 whose only instance binders are `NeZero` and `Fact (n ∣ N)`, so that part E3 can use
them at `n = N` without instance diamonds (never apply a generic part-D lemma to a pair with `n = N`):
* `contractNN`, `conormNN`, `conNN` (conorm on `Pic`), `conNN_trans`, `conNN_self`, `conNN_injective`, `degPic_conNN`;
* `frobN N`: the arithmetic Frobenius of `L_N / Fq` acting on `Pic(F_N)`; `frobN_conNN` (compatibility);
* `actPic_rel`: the Frobenius of `L_N / L_n` acts on `Pic(F_N)` as `(frobN N)^[n]`;
  `exists_conNN_eq` (descent from level `N` to level `n`), `frobN_iterate_conNN`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Generic

end Generic

section Levels

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable (hk : constField Fq F = ⊥)

/-! ### Inclusions `F_n → F_N` -/

/-! ### Wrappers -/

variable (Ω) in
/-- **The arithmetic Frobenius** of `L_N / Fq` acting on `Pic(F_N)`. -/
noncomputable def frobN (N : ℕ) [NeZero N] : Pic (Lc Fq Ω N) (Fc Fq F Ω N) →+ Pic (Lc Fq Ω N) (Fc Fq F Ω N) :=
  actPic (isConstExt_Fc Fq F Ω hk N) (frobL Fq (Lc Fq Ω N))

section Pair

variable {n N : ℕ} [NeZero n] [NeZero N] [Fact (n ∣ N)]

theorem conNN_mk (D : Divisor (Lc Fq Ω n) (Fc Fq F Ω n)) :
    conNN Ω hk n N (QuotientAddGroup.mk D) =
      (QuotientAddGroup.mk (conormNN Ω hk n N D) : Pic (Lc Fq Ω N) (Fc Fq F Ω N)) := rfl

end Pair

/-! ### Transitivity and the identity -/

theorem contractNN_trans {n N M : ℕ} [NeZero n] [NeZero N] [NeZero M] [Fact (n ∣ N)] [Fact (N ∣ M)]
    [Fact (n ∣ M)] (P : Place (Lc Fq Ω M) (Fc Fq F Ω M)) :
    contractNN Ω hk n N (contractNN Ω hk N M P) = contractNN Ω hk n M P := by
  refine placeN_ext Ω n ?_ fun f => ?_
  · simp only [isLeft_contractNN]
  · rw [ord_contractNN, ord_contractNN, ord_contractNN, algebraMap_FFF]

/-- (The `Fact` binder comes after `P`, so that the type of `P` is elaborated without it.) -/
theorem contractNN_self (N : ℕ) [NeZero N] (P : Place (Lc Fq Ω N) (Fc Fq F Ω N)) [Fact (N ∣ N)] :
    contractNN Ω hk N N P = P := by
  refine placeN_ext Ω N (isLeft_contractNN hk P) fun f => ?_
  rw [ord_contractNN]
  congr 1

/-! ### Frobenius compatibility -/

theorem plE_contractNN {N M : ℕ} [NeZero N] [NeZero M] [Fact (N ∣ M)] (P : Place (Lc Fq Ω M) (Fc Fq F Ω M)) :
    contractNN Ω hk N M (plE (isConstExt_Fc Fq F Ω hk M) (frobL Fq (Lc Fq Ω M)) P) =
      plE (isConstExt_Fc Fq F Ω hk N) (frobL Fq (Lc Fq Ω N)) (contractNN Ω hk N M P) := by
  refine placeN_ext Ω N ?_ fun f => ?_
  · simp only [isLeft_contractNN, isLeft_plE]
  · rw [ord_contractNN, ord_plE, ord_plE, ord_contractNN]
    exact congrArg P.ord (frobF_conNN hk f)

/-! ### The Frobenius of `L_N / L_n` and descent -/

section Rel

variable [IsAlgClosed Ω] {n N : ℕ} [NeZero n] [NeZero N] [Fact (n ∣ N)]

/-- **The Frobenius of `L_N / L_n` is the `n`-th power of the Frobenius of `L_N / Fq`.** -/
theorem actPic_rel (x : Pic (Lc Fq Ω N) (Fc Fq F Ω N)) :
    actPic (isConstExt_pair Fq F Ω hk (n := n) (N := N)) (frobL (Lc Fq Ω n) (Lc Fq Ω N)) x =
      (frobN Ω hk N)^[n] x := by
  rw [frobN, ← actPic_pow]
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [actPic_mk, actPic_mk]
  congr 1
  ext P
  rw [actD_apply, actD_apply, plE_rel hk]

/-- **Descent** from level `N` to level `n`: a class fixed by `π ^ n` comes from `Pic(F_n)`. -/
theorem exists_conNN_eq (x' : Pic (Lc Fq Ω N) (Fc Fq F Ω N)) (hx : (frobN Ω hk N)^[n] x' = x') :
    ∃ x, conNN Ω hk n N x = x' :=
  exists_conormPic_eq (isConstExt_pair Fq F Ω hk (n := n) (N := N)) (constField_Fc Fq F Ω hk n) x'
    (by rw [actPic_rel]; exact hx)

theorem frobN_iterate_conNN (x : Pic (Lc Fq Ω n) (Fc Fq F Ω n)) :
    (frobN Ω hk N)^[n] (conNN Ω hk n N x) = conNN Ω hk n N x := by
  rw [← actPic_rel]
  exact actPic_conormPic (isConstExt_pair Fq F Ω hk (n := n) (N := N)) _ x

end Rel

end Levels

end RamanujanPetersson.PicDescent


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

variable (Ω) in
/-- The transition maps (conorm) of the directed system `j ↦ Pic(F_{(j+1)!})`. -/
noncomputable def tr (i j : ℕ) (h : i ≤ j) : PicL Fq F Ω i →+ PicL Fq F Ω j :=
  haveI : Fact (lev i ∣ lev j) := ⟨lev_dvd h⟩
  conNN Ω hk (lev i) (lev j)

theorem tr_apply {i j : ℕ} (h : i ≤ j) (x : PicL Fq F Ω i) [Fact (lev i ∣ lev j)] :
    tr Ω hk i j h x = conNN Ω hk (lev i) (lev j) x := rfl

theorem tr_injective {i j : ℕ} (h : i ≤ j) : Function.Injective (tr Ω hk i j h) := by
  have : Fact (lev i ∣ lev j) := ⟨lev_dvd h⟩
  intro x y hxy
  rw [tr_apply hk h x, tr_apply hk h y] at hxy
  exact conNN_injective hk hxy

/-! ### The arithmetic Frobenius on `Pic(X̄)` -/

/-! ### Degree and `Pic⁰(X̄)` -/

/-! ### `Pic(F_m) → Pic(X̄)` and descent -/

section Descent

/-! ### The base level `m = 1` and class numbers -/

end Descent

end Bar

end RamanujanPetersson.PicDescent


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

theorem conormNN_divN {n n' : ℕ} [NeZero n] [NeZero n'] [Fact (n ∣ n')] (N : ℕ) (f : Fc Fq F Ω n) :
    conormNN Ω hk n n' (divN (Lc Fq Ω n) N f) =
      divN (Lc Fq Ω n') N (algebraMap (Fc Fq F Ω n) (Fc Fq F Ω n') f) := by
  ext P
  rw [conormNN_apply, divN_apply, divN_apply, ord_contractNN]

end Lev

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_JacLaw_Good =====
section

/-!
# S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`

`NuData K F d` fixes, for `N = d + g`: an effective divisor `Hn` at infinity of degree `N`, a basis `h` of
`V_N = L(Hn) ∩ B`, test elements `χ`, an index `l0`, functionals `lam P'` killing `L(Hn - P')`, a divisor `H` at infinity
with elements `e_1..e_N ∈ L(H)`, and `w0 ∈ B`. The element `good ∈ Sym^d(B)` is the product of the
kernel coordinate `l0`, the `lam` values, `Δ_1` and the resultant of `Δ_{X - w0}` with its derivative.
At a point `y` of `Sym^d` with `y good ≠ 0`, the section `s = sec y` (the kernel line of `L(Hn - A)`)
has exact pole divisor `Hn` and `N` simple zeros, among them the `d` distinct points of `A`
(`zero_spec`, `map_det`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Abs

/-! Abstract wrappers: over an abstract `B` the `Module.Free` instances on subspaces and quotients are found at once
(over `Places.Rfin K F` instance search fails or times out), so finiteness enters as an explicit argument. -/

end Abs

section Good

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

namespace NuData

variable {d : ℕ} (D : NuData K F d)

/-- The good element: `D(good)` is the domain of `ν` for this choice. -/
noncomputable def good : SymRing K (Places.Rfin K F) d :=
  kerVec K D.χ D.h D.l0 * (∏ P' ∈ infPl K F, D.lamS P') * D.pres D.w0 *
    resultant (D.det D.w0) (derivative (D.det D.w0)) (d + genusFK K F) (d + genusFK K F)

variable {D} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

theorem good_factors (hy : y D.good ≠ 0) : y (kerVec K D.χ D.h D.l0) ≠ 0 ∧ (∀ P', y (D.lamS P') ≠ 0) ∧
    y (D.pres D.w0) ≠ 0 ∧
    y (resultant (D.det D.w0) (derivative (D.det D.w0)) (d + genusFK K F) (d + genusFK K F)) ≠ 0 := by
  simp only [good, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hy
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hy
  exact ⟨h1, fun P' => h2 P' (mem_infPl P'), h3, h4⟩

theorem kerVec_ne (hy : y D.good ≠ 0) : symPt (liftTuple y) (kerVec K D.χ D.h D.l0) ≠ 0 := by
  rw [symPt_liftTuple]; exact (good_factors hy).1

theorem sec_not_mem (hy : y D.good ≠ 0) (P' : HeightOneSpectrum (Places.Rinf K F)) :
    D.sec y ∉ Linf K F (D.Hn - ptInf P') := fun hm =>
  (good_factors hy).2.1 P' (by rw [lamS_apply]; exact D.lam_spec P' _ hm)

theorem res_ne (hy : y D.good ≠ 0) :
    resultant ((D.det D.w0).map y.toRingHom) (derivative ((D.det D.w0).map y.toRingHom)) (d + genusFK K F)
      (d + genusFK K F) ≠ 0 := by
  rw [derivative_map, resultant_map_map]
  exact (good_factors hy).2.2.2

end NuData

end Good

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenNu =====
section

/-!
# S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point

* `crossVec_ne_zero_of_finrank_ker`: an `m × (m+1)` matrix with kernel of dimension `≤ 1` has a nonzero cofactor vector.
* `crossVec_evMat_ne_zero`: if every element of `L` vanishing at `a_1..a_d` is a multiple of `s ≠ 0`, the evaluation
  matrix of a basis of `L` has a nonzero cofactor vector.
* `exists_dual_sep`, `exists_lift_li`: separating functionals, lifts of a basis of `B/(s)`.
* `NuData.good_ne_zero_of`: the four factors of `good` at `symPt a` from hyperplane, independence and separation data.
* `exists_nuData`: given `Hn ≥ 0` at infinity of degree `d + g`, `s` with exact pole divisor `Hn`, distinct points
  `a_1..a_d` such that `L(Hn) ∩ B` vanishing at them is the line of `s`, and the `d + g` zeros `Z` of `s`, there is
  `D : NuData` with `D.Hn = Hn`, `symPt a D.good ≠ 0` and `D.sec (symPt a) = c • s`, `c ≠ 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section AbsNu

end AbsNu

section GenNu

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

namespace NuData

variable {d : ℕ} (D : NuData K F d)

/-- **`good` at `symPt a`** from its four ingredients. -/
theorem good_ne_zero_of (a : Fin d → (Places.Rfin K F →ₐ[K] K))
    (hker : symPt a (kerVec K D.χ D.h D.l0) ≠ 0)
    (hlam : ∀ P', D.lam P' (fun l => symPt a (kerVec K D.χ D.h l)) ≠ 0)
    (hli : LinearIndependent K fun i => Ideal.Quotient.mkₐ K (Ideal.span {sPt a D.χ D.h}) (D.e i))
    (Z : Finset (Places.Rfin K F →ₐ[K] K)) (hZ : ∀ φ ∈ Z, φ (sPt a D.χ D.h) = 0)
    (hZc : Z.card = d + genusFK K F) (hw0 : Set.InjOn (fun φ : Places.Rfin K F →ₐ[K] K => φ D.w0) Z) :
    symPt a D.good ≠ 0 := by
  have hs0 : D.sec (symPt a) ≠ 0 := by rw [sec_symPt]; exact sPt_ne_zero D.h_li hker
  have hnot : ∀ P', D.sec (symPt a) ∉ Linf K F (D.Hn - ptInf P') := fun P' hm =>
    hlam P' (D.lam_spec P' _ hm)
  have hex : ExactPoleH (D.sec (symPt a)) D.Hn := exactPoleH_of_not_mem hs0 (D.sec_mem _) hnot
  have hfr : finrank K (Places.Rfin K F ⧸ Ideal.span {D.sec (symPt a)}) = d + genusFK K F := by
    have h := finrank_quot_of_exactPoleH hs0 D.Hn_inf hex
    rw [D.Hn_deg] at h
    exact_mod_cast h
  have hfin : Module.Finite K (Places.Rfin K F ⧸ Ideal.span {D.sec (symPt a)}) := PlacesK.FDQ.finite _ hs0
  have hpres : symPt a (D.pres D.w0) ≠ 0 := by
    rw [NuData.pres, map_famPres]
    exact presDet_ne_zero_of_linIndep (D.sec (symPt a)) _ (D.α D.w0) (D.β D.w0) (D.he D.w0) hs0 hli
  have hres : symPt a (resultant (D.det D.w0) (derivative (D.det D.w0)) (d + genusFK K F)
      (d + genusFK K F)) ≠ 0 := by
    intro h0
    have h1 : resultant ((D.det D.w0).map (symPt a).toRingHom)
        (derivative ((D.det D.w0).map (symPt a).toRingHom)) (d + genusFK K F) (d + genusFK K F) = 0 := by
      rw [derivative_map, resultant_map_map]
      exact h0
    exact famDet_res_ne_zero (kerVec K D.χ D.h) D.h (D.hhL D.w0) (D.α D.w0) (D.β D.w0) (D.he D.w0) D.w0
      (D.hw D.w0) (symPt a) hfin hpres hli hfr Z hZ hZc hw0 h1
  rw [NuData.good, map_mul, map_mul, map_mul, map_prod]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hker ?_) hpres) hres
  rw [Finset.prod_ne_zero_iff]
  intro P' _
  rw [lamS_apply]
  exact hlam P'

end NuData

end GenNu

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

/-- **Sections through `φ0` and a generic finite set `E`.** -/
theorem exists_secE (φ0 : Rfin K F →ₐ[K] K) : ∃ b : K[X], b ≠ 0 ∧
    ∀ E : Finset (Rfin K F →ₐ[K] K), (∀ e ∈ E, b.eval (e (xB K F)) ≠ 0) → ∀ m : ℕ,
      ∃ s : Rfin K F, ∃ Z : Finset (Rfin K F →ₐ[K] K), s ≠ 0 ∧
        ExactPoleH s (poleDiv (K := K) (incB K F s)) ∧ (∀ φ, φ ∈ Z ↔ φ s = 0) ∧
        (Z.card : ℤ) = (poleDiv (K := K) (incB K F s)).deg ∧ φ0 ∈ Z ∧ E ⊆ Z ∧ φ0 ∉ E ∧ m ≤ Z.card := by
  obtain ⟨g, hg0, hφ0, a, ha, N, hfam⟩ := exists_secP φ0
  obtain ⟨a1, ha1, hfib⟩ := exists_fib_data (K := K) (F := F)
  obtain ⟨b, hb⟩ : ∃ b : K[X], b = a * a1 * (X - C (φ0 (xB K F))) := ⟨_, rfl⟩
  have hb0 : b ≠ 0 := by rw [hb]; exact mul_ne_zero (mul_ne_zero ha ha1) (X_sub_C_ne_zero _)
  refine ⟨b, hb0, fun E hE m => ?_⟩
  obtain ⟨Λ1, hΛ1, hΛ1c⟩ :=
    (finite_setOfPred_isRoot hb0).infinite_compl.exists_subset_card_eq (N + m)
  have hΛ1b : ∀ c ∈ Λ1, b.eval c ≠ 0 := fun c hc h => hΛ1 (Finset.mem_coe.2 hc) h
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset K, Λ = E.image (fun e => e (xB K F)) ∪ Λ1 := ⟨_, rfl⟩
  have hΛb : ∀ c ∈ Λ, b.eval c ≠ 0 := by
    intro c hc
    rw [hΛ] at hc
    rcases Finset.mem_union.1 hc with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
      exact hE e he
    · exact hΛ1b c h
  have hΛa : ∀ c ∈ Λ, a.eval c ≠ 0 := fun c hc => by
    have h := hΛb c hc
    rw [hb, eval_mul, eval_mul] at h
    exact left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hΛ1a1 : ∀ c ∈ Λ1, a1.eval c ≠ 0 := fun c hc => by
    have h := hΛ1b c hc
    rw [hb, eval_mul, eval_mul] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hΛ1Λ : Λ1 ⊆ Λ := by rw [hΛ]; exact Finset.subset_union_right
  have hN : N ≤ Λ.card := by
    have := Finset.card_le_card hΛ1Λ
    omega
  obtain ⟨hex, h1⟩ := hfam Λ hΛa hN
  have hs0 : secOf g Λ ≠ 0 := secOf_ne_zero hg0 Λ
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Rfin K F →ₐ[K] K), ∀ φ, φ ∈ Z ↔ φ (secOf g Λ) = 0 :=
    ⟨(finite_zero hs0).toFinset, fun φ => by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]⟩
  obtain ⟨s1, Z1, -, -, -, -, hZ1x, hZ1c⟩ := hfib Λ1 hΛ1a1
  have hn : 0 < finrank K[X] (Rfin K F) :=
    (Module.finrank_pos_iff_of_free (R := K[X]) (M := Rfin K F)).2 inferInstance
  refine ⟨secOf g Λ, Z, hs0, hex, hZ, card_of_cnt_le_one hs0 (isInf_poleDiv _) hex h1 hZ, ?_, ?_, ?_, ?_⟩
  · exact (hZ φ0).2 ((apply_secOf φ0 g Λ).2 (Or.inl hφ0))
  · intro e he
    refine (hZ e).2 ((apply_secOf e g Λ).2 (Or.inr ?_))
    rw [hΛ]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  · intro h0
    have h := hE φ0 h0
    rw [hb, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero] at h
    exact h rfl
  · have hsub : Z1 ⊆ Z := fun φ hφ =>
      (hZ φ).2 ((apply_secOf φ g Λ).2 (Or.inr (hΛ1Λ ((hZ1x φ).1 hφ))))
    have h2 := Finset.card_le_card hsub
    rw [hZ1c, hΛ1c] at h2
    have h3 : N + m ≤ (N + m) * finrank K[X] (Rfin K F) := Nat.le_mul_of_pos_right _ hn
    omega

end AJLoc

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacFrob_BrC =====
section

/-!
# S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`

* generic (a constant field extension `h`): `isIntegral_algFin/Inf h` (the ring pairs are integral),
  `coe_algFin/Inf h` (the pair maps are the field inclusion);
* `coe_incF`; `finR_pair`, `infR_pair` (`finR m ∘ (pair map) = finR i` for `lev i ∣ lev m`);
* **`isIntegral_finR j`, `isIntegral_infR j`**: `Rfin(F-bar)` (`Rinf(F-bar)`) is integral over the level ring;
* generic `asIdeal_contFin/Inf h` (the level contraction is `comap` of the pair map);
* `contFinB j`, `contInfB j` (`w ↦ w ∩ Rfin_j` via `HeightOneSpectrum.under`), `asIdeal_contFinB/InfB` (`= comap (finR j)`),
  `mem_contFinB`, `mem_contInfB`; `contB_inl/inr`, `contractNN_inl/inr`;
* **`contB j : Place (F-bar) → Place (F_{lev j})`**; `isLeft_contB`; **`contractNN_contB`** (compatible with the
  contractions between levels); **`exists_contB_eq`** (lying over); **`finite_contB`** (finite fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section PairInt

end PairInt

section Cont

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (hk : constField Fq F = ⊥)

/-- Contraction of finite places of `F-bar` to the level `lev j`. -/
noncomputable def contFinB (j : ℕ) (w : HeightOneSpectrum (Rfin (kbar Fq Ω) (Fbar Fq F Ω))) :
    HeightOneSpectrum (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :=
  letI := (finR Fq F Ω j).toAlgebra
  haveI := isIntegral_finR Fq F Ω hk j
  w.under _

/-- Contraction of the places of `F-bar` over `∞` to the level `lev j`. -/
noncomputable def contInfB (j : ℕ) (w : HeightOneSpectrum (Rinf (kbar Fq Ω) (Fbar Fq F Ω))) :
    HeightOneSpectrum (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :=
  letI := (infR Fq F Ω j).toAlgebra
  haveI := isIntegral_infR Fq F Ω hk j
  w.under _

theorem asIdeal_contFinB (j : ℕ) (w : HeightOneSpectrum (Rfin (kbar Fq Ω) (Fbar Fq F Ω))) :
    (contFinB Fq F Ω hk j w).asIdeal = w.asIdeal.comap (finR Fq F Ω j) := by
  letI := (finR Fq F Ω j).toAlgebra
  haveI := isIntegral_finR Fq F Ω hk j
  show (w.under _).asIdeal = _
  rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, RingHom.algebraMap_toAlgebra]

theorem asIdeal_contInfB (j : ℕ) (w : HeightOneSpectrum (Rinf (kbar Fq Ω) (Fbar Fq F Ω))) :
    (contInfB Fq F Ω hk j w).asIdeal = w.asIdeal.comap (infR Fq F Ω j) := by
  letI := (infR Fq F Ω j).toAlgebra
  haveI := isIntegral_infR Fq F Ω hk j
  show (w.under _).asIdeal = _
  rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, RingHom.algebraMap_toAlgebra]

end Cont

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrO =====
section

/-!
# S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified

* generic: `ord_liesOver_mul` (`ord_w (x) = e(w | v) · ord_v x` for `w` over `v`, from Mathlib `valuation_liesOver`);
* `ord_contFinB_mul`, `ord_contInfB_mul` (the same for the contraction to a level);
* `placeOrd_inl_bar/inr_bar` (`Place.ord` on `F-bar`, which has no `Fintype` constants);
* **`ord_contFinB`, `ord_contInfB`, `ord_contB`**: `ord_{contB j P} f = ord_P f` for `f ∈ F_{lev j}` (a uniformizer of
  `P` lies in some level `M`, forcing `e = 1` there, and the levels are unramified over each other).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section GenOrd

end GenOrd

section Unram

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

theorem ord_contFinB_mul (j : ℕ) (w : HeightOneSpectrum (Rfin (kbar Fq Ω) (Fbar Fq F Ω))) (f : Fc Fq F Ω (lev j)) :
    letI := (finR Fq F Ω j).toAlgebra
    Places.ord w (incF Fq F Ω j f) =
      ((contFinB Fq F Ω hk j w).asIdeal.ramificationIdx' w.asIdeal : ℤ) * Places.ord (contFinB Fq F Ω hk j w) f := by
  letI := (finR Fq F Ω j).toAlgebra
  letI : Module (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) := Algebra.toModule
  haveI := isIntegral_finR Fq F Ω hk j
  haveI : Module.IsTorsionFree (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (by
      rw [RingHom.algebraMap_toAlgebra]; exact finR_injective Fq F Ω j)
  letI : Algebra (Fc Fq F Ω (lev j)) (Fbar Fq F Ω) := (incF Fq F Ω j).toAlgebra
  letI : Algebra (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fbar Fq F Ω) :=
    ((incF Fq F Ω j).comp (algebraMap (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fc Fq F Ω (lev j)))).toAlgebra
  letI : SMul (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) := Algebra.toSMul
  letI : SMul (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fbar Fq F Ω) := Algebra.toSMul
  letI : SMul (Fc Fq F Ω (lev j)) (Fbar Fq F Ω) := Algebra.toSMul
  letI : SMul (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fc Fq F Ω (lev j)) := Algebra.toSMul
  haveI : IsScalarTower (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fc Fq F Ω (lev j)) (Fbar Fq F Ω) :=
    IsScalarTower.of_algebraMap_eq' (by rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra])
  haveI : IsScalarTower (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) (Fbar Fq F Ω) :=
    IsScalarTower.of_algebraMap_eq' (by
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
      refine RingHom.ext fun a => ?_
      rw [RingHom.comp_apply, RingHom.comp_apply]
      exact (coe_finR Fq F Ω j a).symm)
  haveI : w.asIdeal.LiesOver (contFinB Fq F Ω hk j w).asIdeal :=
    ⟨by rw [asIdeal_contFinB, Ideal.under_def, RingHom.algebraMap_toAlgebra]⟩
  have h := ord_liesOver_mul (Fbar Fq F Ω) (contFinB Fq F Ω hk j w) w f
  rw [RingHom.algebraMap_toAlgebra] at h
  exact h

theorem ord_contInfB_mul (j : ℕ) (w : HeightOneSpectrum (Rinf (kbar Fq Ω) (Fbar Fq F Ω))) (f : Fc Fq F Ω (lev j)) :
    letI := (infR Fq F Ω j).toAlgebra
    Places.ord w (incF Fq F Ω j f) =
      ((contInfB Fq F Ω hk j w).asIdeal.ramificationIdx' w.asIdeal : ℤ) * Places.ord (contInfB Fq F Ω hk j w) f := by
  letI := (infR Fq F Ω j).toAlgebra
  letI : Module (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) := Algebra.toModule
  haveI := isIntegral_infR Fq F Ω hk j
  haveI : Module.IsTorsionFree (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (by
      rw [RingHom.algebraMap_toAlgebra]; exact infR_injective Fq F Ω j)
  letI : Algebra (Fc Fq F Ω (lev j)) (Fbar Fq F Ω) := (incF Fq F Ω j).toAlgebra
  letI : Algebra (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fbar Fq F Ω) :=
    ((incF Fq F Ω j).comp (algebraMap (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fc Fq F Ω (lev j)))).toAlgebra
  letI : SMul (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) := Algebra.toSMul
  letI : SMul (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fbar Fq F Ω) := Algebra.toSMul
  letI : SMul (Fc Fq F Ω (lev j)) (Fbar Fq F Ω) := Algebra.toSMul
  letI : SMul (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fc Fq F Ω (lev j)) := Algebra.toSMul
  haveI : IsScalarTower (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Fc Fq F Ω (lev j)) (Fbar Fq F Ω) :=
    IsScalarTower.of_algebraMap_eq' (by rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra])
  haveI : IsScalarTower (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) (Fbar Fq F Ω) :=
    IsScalarTower.of_algebraMap_eq' (by
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
      refine RingHom.ext fun a => ?_
      rw [RingHom.comp_apply, RingHom.comp_apply]
      exact (coe_infR Fq F Ω j a).symm)
  haveI : w.asIdeal.LiesOver (contInfB Fq F Ω hk j w).asIdeal :=
    ⟨by rw [asIdeal_contInfB, Ideal.under_def, RingHom.algebraMap_toAlgebra]⟩
  have h := ord_liesOver_mul (Fbar Fq F Ω) (contInfB Fq F Ω hk j w) w f
  rw [RingHom.algebraMap_toAlgebra] at h
  exact h

end Unram

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_EtCompact_RelIso3 =====
section

/-!
# S4-EtCompact, O9c assembly A7h (RelIso3): `H¹_c(U, G) ≃ H1c`

* `phi_surjective`, `phi_bijective`, **`h1LshEquiv`**, **`h1cEquiv`**.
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

/-- **(O9c) `H¹(P¹, j_! G) ≃ H¹_c` of the curve cone** (`U = Spec A ⊆ P¹`, `G` lisse, boundary `S`). -/
def h1LshEquiv (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) :
    H Λ ((lsh j Λ).obj G) 1 ≃+
    CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  (Hiso Λ (lshIso j G) 1).trans (AddEquiv.ofBijective (PhiHom j K hG) (phi_bijective j K hG S hS hη))

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_PDiv1c =====
section

/-!
# S4-Lefschetz, L6e (1c): divisibility of base divisors at a finite constant level

For a divisor `D` on the base `F` (constant field `Fq`, `hk`) and `l ∤ q`, at some level `(j+1)!`:
* `exists_base_fin_div`: `D ∘ contract = l^n • z + div f` at every finite place of `F_{(j+1)!}`;
* `exists_base_div0`: if `deg D = 0`, `D ∘ contract = l^n • z + div f` at every place.
Here `contract` is the contraction of the constant field extension `F_N / F` (`isConstExt_Fc`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places ZetaSB

section PicBase

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)

include hk in
/-- Contraction to the base through an intermediate level. -/
theorem contract_Fc_trans {m N : ℕ} [NeZero m] [NeZero N] [Fact (m ∣ N)] (P : Place (Lc Fq Ω N) (Fc Fq F Ω N)) :
    contract (isConstExt_Fc Fq F Ω hk m) (contractNN Ω hk m N P) = contract (isConstExt_Fc Fq F Ω hk N) P := by
  refine place_ext_ord ?_ fun f => ?_
  · rw [isLeft_contract, isLeft_contract, isLeft_contractNN]
  · rw [ord_contract, ord_contract, ord_contractNN, algebraMap_FF_F]

end PicBase

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtOrth_LineFam =====
section

/-!
# S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`

* `liftT Q` (the function `Q(T)` on `A¹_T × S`), `famSh Fn M := L_ψ(Fn) ⊗ pr_T^* M`;
* `lineMap_fst`, `lineMap_snd`, `lineMap_ι`: `1 × g` on coordinates;
* **`lineFamIso`**: `(1 × g)^* famSh Fn M ≅ lineSh P l M` when `(1 × g)^* Fn = P(T) + s·l(T)`;
* **`fovLine_fam`**: `H⁰_c(A¹_s, g^* R¹ pr_! famSh Fn M) = 0` under that hypothesis;
* `famFn P₀ Q₁ Q₂ z₁ z₂ := P₀(T) + z₁·Q₁(T) + z₂·Q₂(T)` and **`fovLine_famFn`**: the line hypothesis for every line
  `g` with `g^* z_i = a_i + s·b_i` (instances (a), (b) take `P₀ = T^N`, `Q₁ = T`, `Q₂ = T^2` or `T^3`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtLpsi

section Coord

end Coord

section Swap

end Swap

section Fam

end Fam

section Line

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]
  (hg : g ≫ gS = A1.toSpecK K) (hL : LpsiLin K Λ ψ) (M : EtSh Λ (A1 K)) (hMl : IsLisse Λ M)
  (hM : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M)))

include p hl hΛ hL hMl hM in
/-- **FOV-LINE for a family along a line**: `H⁰_c(A¹_s, g^* R¹ pr_! (L_ψ(Fn) ⊗ pr_T^* M)) = 0` when
`(1 × g)^* Fn = P(T) + s·l(T)`. -/
theorem fovLine_fam (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (P l' : Γ(A1 K, ⊤))
    (hFn : (lineMap K gS g hg).appTop.hom Fn =
      (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom.appTop.hom (linP K (A1.toSpecK K) P l')) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ
      ((pull g Λ).obj ((((A1.cpt K).baseChange gS).Rshriek Λ 1).obj (famSh Fq K Λ ψ gS Fn M))) 0) :=
  fovLine_bc K Λ p l hl m hΛ gS g hg Fq ψ hL _ P l' M hMl hM (lineFamIso Fq K Λ ψ gS g hg Fn M P l' hFn)

end Line

end RamanujanPetersson.EtOrth

end

end


