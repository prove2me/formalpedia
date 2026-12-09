-- Prove2me | Definitions.hex_87.hex_6f.Def_RPLib_FX_Lisse2D_090
-- name    : RPLib_FX_Lisse2D_090
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:04:55.376382+00:00
-- url     : https://prove2.me/theorems/876f29fa-9a61-5005-a0bd-f59e980a9cba
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 090
-- statement:
--   File 090 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
--   * `S4.Def_RP_JacLaw_RRkH`: S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
--   * `S4.Def_RP_JacComplete_PicLw`: The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)
--   * `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--   * `S4.Def_RP_ThetaSquare_Ne`: Unit S4-ThetaSquare, file Ne: `W_{g-1} ≠ J`, so `Θ` has codimension `≥ 1`
--   * `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
--   * `S4.Def_RP_ThetaCube_SmPP`: S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_EtCompact_ParHom`: S4-EtCompact, (c) T8 part 1: the comparison map `H¹(P¹, j_* G) → H¹_par(π₁, G_η̄)`
--   * `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_27.hex_c4.Def_RPLib_FX_Lisse2D_085
import Definitions.hex_3e.hex_3e.Def_RPLib_FX_Lisse2D_086
import Definitions.hex_16.hex_e6.Def_RPLib_FX_Lisse2D_087

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 090

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
* `S4.Def_RP_JacLaw_RRkH`: S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
* `S4.Def_RP_JacComplete_PicLw`: The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)
* `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
* `S4.Def_RP_ThetaSquare_Ne`: Unit S4-ThetaSquare, file Ne: `W_{g-1} ≠ J`, so `Θ` has codimension `≥ 1`
* `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
* `S4.Def_RP_ThetaCube_SmPP`: S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_EtCompact_ParHom`: S4-EtCompact, (c) T8 part 1: the comparison map `H¹(P¹, j_* G) → H¹_par(π₁, G_η̄)`
* `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
-/

set_option autoImplicit false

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

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

variable (hk : Places.constField Fq F = ⊥)
include hk

/-- Riemann's inequality `ℓ(D) ≥ deg D + 1 - g`. -/
theorem riemann_inequalityF' (D : Places.Divisor Fq F) :
    D.deg + 1 - genusF Fq F ≤ ellF Fq F D := by
  have := riemann_inequalityF (Fq := Fq) (F := F) D
  rw [ellF_zero_of_bot hk] at this
  exact_mod_cast this

end FullConstantField

end Concrete

end RamanujanPetersson.RR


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

/-- With full constant field, every divisor of degree `n ≥ 2g - 1` is equivalent to an effective one. -/
theorem exists_eff_of_deg (hk : constField Fq F = ⊥) {n : ℕ} (hn : 2 * (genusF Fq F : ℤ) - 1 ≤ n)
    (D : Divisor Fq F) (hD : Divisor.deg D = n) :
    ∃ E ∈ effDivs Fq F n, cls Fq F E = cls Fq F D := by
  have h1 := riemann_inequalityF' hk D
  rw [hD] at h1
  have hpos : 0 < ellF Fq F D := by
    have : (0 : ℤ) < ellF Fq F D := by omega
    exact_mod_cast this
  obtain ⟨f, hfL, hf0⟩ := Data.exists_ne_zero_of_ell_pos hpos
  refine ⟨Places.div f + D, mem_effDivs.mpr ⟨(mem_LF hf0).mp hfL, ?_⟩, cls_div_add hf0 D⟩
  rw [Divisor.deg_add, Places.deg_div hf0, hD, zero_add]

variable [DecidableEq (Divisor Fq F ⧸ princ Fq F)]

/-- Translation by a divisor of degree `n' - n` maps the classes of degree `n'` into those of degree `n`. -/
theorem hcl_le (hk : constField Fq F = ⊥) {n n' : ℕ} (hn : 2 * (genusF Fq F : ℤ) - 1 ≤ n)
    (B : Divisor Fq F) (hB : Divisor.deg B = (n' : ℤ) - n) : hcl Fq F n' ≤ hcl Fq F n := by
  unfold hcl
  refine (Finset.card_le_card (t := ((effDivs Fq F n).image (cls Fq F)).image (· + cls Fq F B))
    fun c hc => ?_).trans Finset.card_image_le
  obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hc
  have hdeg : Divisor.deg (E' - B) = n := by
    rw [Divisor.deg_sub, hB, (mem_effDivs.mp hE').2]
    ring
  obtain ⟨E, hE, hEc⟩ := exists_eff_of_deg hk hn (E' - B) hdeg
  refine Finset.mem_image.mpr ⟨cls Fq F E, Finset.mem_image_of_mem _ hE, ?_⟩
  rw [hEc]
  simp only [cls, QuotientAddGroup.mk_sub, sub_add_cancel]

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

/-- Every divisor of degree `n ≥ g` is equivalent to an effective one. -/
theorem exists_eff_of_deg' (hk : constField Fq F = ⊥) {n : ℕ} (hn : (genusF Fq F : ℤ) ≤ n)
    (D : Divisor Fq F) (hD : Divisor.deg D = n) :
    ∃ E ∈ effDivs Fq F n, cls Fq F E = cls Fq F D := by
  have h1 := riemann_inequalityF' hk D
  rw [hD] at h1
  have hpos : 0 < ellF Fq F D := by
    have : (0 : ℤ) < ellF Fq F D := by omega
    exact_mod_cast this
  obtain ⟨f, hfL, hf0⟩ := Data.exists_ne_zero_of_ell_pos hpos
  refine ⟨Places.div f + D, mem_effDivs.mpr ⟨(mem_LF hf0).mp hfL, ?_⟩, cls_div_add hf0 D⟩
  rw [Divisor.deg_add, Places.deg_div hf0, hD, zero_add]

theorem hcl_le' [DecidableEq (Divisor Fq F ⧸ princ Fq F)] (hk : constField Fq F = ⊥) {n n' : ℕ}
    (hn : (genusF Fq F : ℤ) ≤ n) (B : Divisor Fq F) (hB : Divisor.deg B = (n' : ℤ) - n) :
    hcl Fq F n' ≤ hcl Fq F n := by
  unfold hcl
  refine (Finset.card_le_card (t := ((effDivs Fq F n).image (cls Fq F)).image (· + cls Fq F B))
    fun c hc => ?_).trans Finset.card_image_le
  obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hc
  have hdeg : Divisor.deg (E' - B) = n := by
    rw [Divisor.deg_sub, hB, (mem_effDivs.mp hE').2]
    ring
  obtain ⟨E, hE, hEc⟩ := exists_eff_of_deg' hk hn (E' - B) hdeg
  refine Finset.mem_image.mpr ⟨cls Fq F E, Finset.mem_image_of_mem _ hE, ?_⟩
  rw [hEc]
  simp only [cls, QuotientAddGroup.mk_sub, sub_add_cancel]

end Concrete

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_JacLaw_RRkH =====
section

/-!
# S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)

* `ExactPoleH s Hn`: `ord_P s = -Hn(P)` at every infinite place `P`.
* `mem_Linf_of_exactPoleH`, `mem_Linf_sub_of_mulH` (`L(H) ∩ s B = s L(H - Hn)`),
  `finrank_quot_of_exactPoleH` (`dim_K B/(s) = deg Hn`, no degree hypothesis on the places),
  `exactPoleH_of_not_mem` (exact poles from hyperplane conditions).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section RRkH

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {s : Places.Rfin K F} {Hn : Places.Divisor K F}

/-- **Exact pole divisor from hyperplane conditions.** -/
theorem exactPoleH_of_not_mem (hs0 : s ≠ 0) (hs : s ∈ Linf K F Hn)
    (hP : ∀ P' : HeightOneSpectrum (Places.Rinf K F), s ∉ Linf K F (Hn - ptInf P')) : ExactPoleH s Hn := by
  have hs' : incB K F s ≠ 0 := fun h => hs0 (incB_injective (h.trans (map_zero _).symm))
  intro P
  rw [mem_Linf, mem_LFK hs', Finsupp.le_def] at hs
  have h1 := hs (Sum.inr P)
  by_contra hne
  apply hP P
  rw [mem_Linf, mem_LFK hs', Finsupp.le_def]
  rintro (Q | Q)
  · have h2 := hs (Sum.inl Q)
    simpa [ptInf] using h2
  · have h2 := hs (Sum.inr Q)
    by_cases hQ : Q = P
    · subst hQ
      simp [ptInf] at h1 ⊢
      omega
    · simp [ptInf, hQ] at h2 ⊢
      exact h2

end RRkH

end RamanujanPetersson.JacLaw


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

instance finiteDimensional_Linf (H : Places.Divisor K F) : FiniteDimensional K (Linf K F H) := by
  have := finiteDimensional_LFK (K := K) (F := F) H
  exact Module.Finite.of_injective (((incB K F).toLinearMap.domRestrict (Linf K F H)).codRestrict (LFK K F H)
    fun b => b.2) fun a b hab => by
      have h' := congrArg Subtype.val hab
      exact Subtype.ext (incB_injective h')

variable [IsAlgClosed K]

variable (K F) in
/-- Choice data for the negation map `ν : Sym^d ⇢ Sym^g` (`N = d + g`). -/
structure NuData (d : ℕ) where
  Hn : Places.Divisor K F
  Hn_inf : IsInf Hn
  Hn_deg : Places.Divisor.deg Hn = ((d + genusFK K F : ℕ) : ℤ)
  h : Fin (d + 1) → Places.Rfin K F
  h_mem : ∀ l, h l ∈ Linf K F Hn
  h_li : LinearIndependent K h
  χ : Fin d → Places.Rfin K F
  l0 : Fin (d + 1)
  lam : HeightOneSpectrum (Places.Rinf K F) → (Fin (d + 1) → K) →ₗ[K] K
  lam_spec : ∀ P' (y : Fin (d + 1) → K),
    ∑ l, y l • h l ∈ Linf K F (Hn - ptInf P') → lam P' y = 0
  H : Places.Divisor K F
  H_inf : IsInf H
  H_deg : 2 * (genusFK K F : ℤ) - 1 ≤ Places.Divisor.deg (H - Hn)
  e : Fin (d + genusFK K F) → Places.Rfin K F
  e_mem : ∀ i, e i ∈ Linf K F H
  w0 : Places.Rfin K F

namespace NuData

end NuData

end Good

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_PicK =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field

For a function field `F / K(x)` over an arbitrary field `K` (S4-JacRRFam's Fintype-free divisors):
* `PrincK K F`: the principal divisors; `PicK K F = Divisor ⧸ PrincK`; `clsK`; `degPicK`; `Pic0K K F := ker degPicK`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

section PicK

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- The divisor class group of `F / K`. -/
noncomputable abbrev PicK : Type _ := Places.Divisor K F ⧸ PrincK K F

/-- The class of a divisor. -/
noncomputable abbrev clsK (D : Places.Divisor K F) : PicK K F := QuotientAddGroup.mk D

theorem clsK_eq_iff {D E : Places.Divisor K F} : clsK K F D = clsK K F E ↔ -D + E ∈ PrincK K F :=
  QuotientAddGroup.eq

end PicK

end RamanujanPetersson.JacComplete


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

theorem clsK_add (D E : Places.Divisor K F) : clsK K F (D + E) = clsK K F D + clsK K F E :=
  QuotientAddGroup.mk_add _ D E

theorem clsK_sub (D E : Places.Divisor K F) : clsK K F (D - E) = clsK K F D - clsK K F E :=
  QuotientAddGroup.mk_sub _ D E

end Pt

section Law

end Law

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicMv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)

Over an algebraically closed `K`:
* `placeDeg_one`, `deg_single_one`, `eq_zero_of_nonneg_of_deg` (an effective divisor of degree `0` is `0`);
* `exists_move` (Riemann-Roch moving lemma): for a finite set `S` of places, `P ∈ S` and `Q0 ∉ S` there is `h ≠ 0` with
  `div h = E + P - (2g+1) Q0`, `E ≥ 0` vanishing on `S`;
* `pic0_le_of_gen`: a subgroup `R` of `Pic` containing `[v] - [Q0]` for all `v ∉ S` contains `Pic⁰`;
* `clsK_eq_zero_of_genus_zero`: for `g = 0` every degree-`0` class is trivial.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacLaw RamanujanPetersson.RR

section PicMv

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- `D ↦ [D] - deg D • [Q0]`. -/
noncomputable def clsQ (Q0 : Places.Place K F) : Places.Divisor K F →+ PicK K F :=
  AddMonoidHom.mk' (fun D => clsK K F D - D.deg • clsK K F (Finsupp.single Q0 1)) fun D E => by
    have h1 : clsK K F (D + E) = clsK K F D + clsK K F E := QuotientAddGroup.mk_add _ D E
    beta_reduce
    rw [h1, PlacesK.Divisor.deg_add, add_zsmul]
    abel

theorem clsQ_apply (Q0 : Places.Place K F) (D : Places.Divisor K F) :
    clsQ Q0 D = clsK K F D - D.deg • clsK K F (Finsupp.single Q0 1) := rfl

end PicMv

end RamanujanPetersson.JacComplete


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

instance isReduced_X1 : IsReduced (X1 K F) := by
  have : ∀ t : X1 K F, _root_.IsReduced ((X1 K F).presheaf.stalk t) := fun t => by
    obtain ⟨A, z, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (symDiagram K (algebraMap K[X] F X) 1) t
    have e := (asIso ((colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A).stalkMap z)).commRingCatIsoToRingEquiv
    have : IsReduced ((symDiagram K (algebraMap K[X] F X) 1).obj A) := isReduced_cht (K := K) (F := F) A
    exact isReduced_of_injective e.toRingHom e.injective
  exact isReduced_of_isReduced_stalk (X1 K F)

theorem cht_cov (t : X1 K F) (_ : IsClosed ({t} : Set (X1 K F))) :
    ∃ A : (ChartIdx K)ᵒᵖ, ∃ p : cht K F A, colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A p = t :=
  Scheme.IsLocallyDirected.ι_jointly_surjective (symDiagram K (algebraMap K[X] F X) 1) t

instance isOpenImmersion_ιX1 (A : (ChartIdx K)ᵒᵖ) :
    IsOpenImmersion (X := cht K F A) (Y := X1 K F) (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A) :=
  JacSym.isOpenImmersion_ι K (algebraMap K[X] F X) 1 A

end AJ1

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_Ne =====
section

/-!
# Unit S4-ThetaSquare, file Ne: `W_{g-1} ≠ J`, so `Θ` has codimension `≥ 1`

* `not_clsK_eq_eff`: for a nonspecial `g`-set `C` and a point `R ∉ C`, the class of `Zdiv C - [R]` (degree `g - 1`)
  contains no effective divisor (an `f` with `div f + Zdiv C - [R] ≥ 0` lies in `L(Zdiv C)`, so is constant);
* `exists_not_mem_W`: for `g ≥ 1` the `K`-point with class `Σ_{φ ∈ C} ([φ] - [P0]) - ([R] - [P0])` is not on `W`
  (Riemann's theorem `mem_W_iff`);
* `one_le_coheight_zTheta`: `1 ≤ coheight (zTheta P0)`.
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

section Ne

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem clsK_sum {α : Type*} (s : Finset α) (D : α → Places.Divisor K F) :
    clsK K F (∑ i ∈ s, D i) = ∑ i ∈ s, clsK K F (D i) :=
  map_sum (QuotientAddGroup.mk' (PrincK K F)) D s

end Ne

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

/-- If `[Q] ~ [Q']` with `Q ≠ Q'`, then `ℓ(n[Q]) ≥ n + 1` (powers of `f` have exact pole order `n` at `Q`). -/
theorem le_ell_single {f : F} (hf : f ≠ 0) {Q Q' : Place K F} (hne : Q ≠ Q')
    (hd : (PlacesK.div f : Places.Divisor K F) = -Finsupp.single Q 1 + Finsupp.single Q' 1) (n : ℕ) :
    n + 1 ≤ ellFK K F (Finsupp.single Q (n : ℤ)) := by
  induction n with
  | zero => rw [Nat.cast_zero, Finsupp.single_zero, ellFK_zero']
  | succ n ih =>
    have e : Finsupp.single Q ((n + 1 : ℕ) : ℤ) = Finsupp.single Q (n : ℤ) + Finsupp.single Q 1 := by
      push_cast; exact Finsupp.single_add _ _ _
    have hle : Finsupp.single Q (n : ℤ) ≤ Finsupp.single Q ((n + 1 : ℕ) : ℤ) := by
      rw [e]; exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
    have hlt : LFK K F (Finsupp.single Q (n : ℤ)) < LFK K F (Finsupp.single Q ((n + 1 : ℕ) : ℤ)) := by
      refine lt_of_le_of_ne ((ffDataK K F).LD_mono hle) fun heq => ?_
      have hmem : f ^ (n + 1) ∈ LFK K F (Finsupp.single Q ((n + 1 : ℕ) : ℤ)) := by
        rw [mem_LFK (pow_ne_zero _ hf), div_pow_of_div hf hd, sub_add_cancel]
        exact Finsupp.single_nonneg.2 (by positivity)
      rw [← heq, mem_LFK (pow_ne_zero _ hf), div_pow_of_div hf hd] at hmem
      have h := Finsupp.le_def.1 hmem Q
      have h2 : (0 : ℤ) ≤ 0 - ((n : ℤ) + 1) + n := by
        simpa [Finsupp.single_apply, hne, hne.symm] using h
      omega
    haveI := finiteDimensional_LFK (K := K) (F := F) (Finsupp.single Q ((n + 1 : ℕ) : ℤ))
    have h3 := Submodule.finrank_lt_finrank_of_lt hlt
    rw [ellFK_def] at ih ⊢
    omega

end Abel

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Geom

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_SmPP =====
section

/-!
# S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial

* `smooth_chart`: the singleton charts `Sym¹ B_c ≅ B_c` of `X1` are smooth over `K` (file SmDed);
* `smooth_X1O`: `X1 → Spec K` is smooth (smoothness is local on the source; singleton charts cover `X1`);
* `smooth_PP`: `X1^n → Spec K` is smooth (base change and composition);
* `ufd_PP`: the stalks of `X1^n` are factorial (`JacDivisors.uniqueFactorizationMonoid_stalk_of_smooth`), so the
  line test `eq_zero_of_lines` and `eq_zero_of_cpull_surj` hold with no extra hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section SmPP

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical in
/-- **`X1` is smooth over `K`.** -/
instance smooth_X1O : Smooth (X1O K F).hom := by
  let 𝒰 : (X1 K F).OpenCover := Scheme.Cover.mkOfCovers K
    (fun c : K => cht K F (op ⟨{c}, Finset.singleton_nonempty c⟩))
    (fun c : K => colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (op ⟨{c}, Finset.singleton_nonempty c⟩))
    (fun t => by
      obtain ⟨c, -, p, hp⟩ := JacSym.exists_mem_range_ι_single K (algebraMap K[X] F X) 1 ({0, 1} : Finset K)
        (by rw [Finset.card_pair zero_ne_one]; norm_num) t
      exact ⟨c, p, hp⟩)
    (fun c : K => isOpenImmersion_ιX1 (K := K) (F := F) _)
  refine IsZariskiLocalAtSource.of_openCover 𝒰 fun c => ?_
  show Smooth (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (op ⟨{c}, Finset.singleton_nonempty c⟩) ≫
    toSpecK K (algebraMap K[X] F X) 1)
  rw [ι_toSpecK]
  have := smooth_chart K F c
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr this)

end SmPP

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Asm1 =====
section

/-!
# S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `tauS`, `j0S`: the enumeration of the block `{k | β k ∈ S}`;
* `HS`, `YS`, `Vp`, `VS`: the correction divisors; **`cancel_VS`**: their signed cube sum is `0`;
* **`test_S`**: off `bad i0`, both sides avoid and `cpull det_S = cpull Θ_S + VS_S (p_{i0})`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Asm1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem clsK_zsmul_c (c : ℤ) (D : Places.Divisor K F) : clsK K F (c • D) = c • clsK K F D := by
  exact QuotientAddGroup.mk_zsmul _ _ _

end Asm1

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_EtCompact_ParHom =====
section

/-!
# S4-EtCompact, (c) T8 part 1: the comparison map `H¹(P¹, j_* G) → H¹_par(π₁, G_η̄)`

* `h1ParHom j K hG` (`h1Equiv ∘ resPush`, corestricted to `H1par` by `ParNec.h1Equiv_resPush_mem`);
* `h1ParHom_bijective` (injective by `ParInj.resPush_injective`, surjective by (T5) `exists_resPush_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

/-- `H¹(P¹, j_* G) → H¹_par(π₁, G_η̄)`: `h1Equiv ∘ resPush`, corestricted to `H1par` by
`ParNec.h1Equiv_resPush_mem`. -/
def h1ParHom :=
  ((h1Equiv A K hG).toAddMonoidHom.comp (ParInj.resPush j G)).codRestrict
    (CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
      (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1))
    (ParNec.h1Equiv_resPush_mem j K hG)

/-- `h1ParHom` is bijective: injective by `ParInj.resPush_injective`, surjective by (T5) `exists_resPush_eq`. -/
theorem h1ParHom_bijective : Function.Bijective (h1ParHom j K hG) :=
  ⟨fun x y h => ParInj.resPush_injective j G ((h1Equiv A K hG).injective (congrArg Subtype.val h)),
    fun x => (ParExt.exists_resPush_eq j K hG x.1 x.2).imp fun _ he => Subtype.ext he⟩

end RamanujanPetersson.EtCompact.ParExt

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

/-- `K_U(E) ≃+* K_U`, `y ↦ ι_E y` (built from values: composites of `equivOfEq` along `maxUnram` equalities hit
kernel deterministic timeouts). -/
def uE : maxUnram (Rfin (Kc Fq E) E) E ≃+* maxUnram (Rfin Fq K) K where
  toFun y := ⟨ιE K E y, mem_uE Fq K E hE y⟩
  invFun x := ⟨(ιE K E).symm x, mem_uE_symm Fq K E hE x⟩
  left_inv y := Subtype.ext ((ιE K E).symm_apply_apply _)
  right_inv x := Subtype.ext ((ιE K E).apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul (ιE K E) _ _)
  map_add' a b := Subtype.ext (map_add (ιE K E) _ _)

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

end RFix

section Hyp

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e)
variable {E L : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- The constants `k_E` in `K_U`. -/
def kcInc (hEU : E ≤ maxUnram (Rfin Fq K) K) : Kc Fq E →+* maxUnram (Rfin Fq K) K :=
  (IntermediateField.inclusion hEU).toRingHom.comp (algebraMap (Kc Fq E) E)

/-- The constants `k_E` in `kStar` (level `n`, `m ∣ n`). -/
def toStar (hEU : E ≤ maxUnram (Rfin Fq K) K) {m n : ℕ} (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m)
    (hmn : m ∣ n) : Kc Fq E →+* kStar (Rfin Fq K) K hq n :=
  (kcInc Fq hEU).codRestrict (kStar (Rfin Fq K) K hq n) fun c => by
    obtain ⟨k, hk⟩ := hmn
    rw [mem_kStar, hk, pow_mul, ← hcard, ← map_pow, FiniteField.pow_card_pow]

variable (hEL : E ≤ L) [FiniteDimensional K L] [IsGalois K L]

/-- The constants `k_E` in `rfixE`. -/
def kappaE : Kc Fq E →+* rfixE Fq hEL :=
  (rfixEquiv Fq hEL).toRingHom.comp (algebraMap (Kc Fq E) (Rfin (Kc Fq E) E))

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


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

set_option synthInstance.maxHeartbeats 400000 in
/-- **`hI` for `A¹`**: `g ∈ inertP1 FK (chartA1 k) b ↔ φ g ∈ I(primeA1)`. -/
theorem hI_A1 (b : Bd (chartA1 k)) (g : (⊤ : Subgroup (Pi1 k[X] FK))) :
    (g : Pi1 k[X] FK) ∈ inertP1 FK (chartA1 k) b.1 ↔
      phiG p Fq k FK g ∈ (fun _ => inertiaP (primeA1 p Fq k FK)) (bdA1 p Fq k FK b) := by
  rw [bd_eq_inf k b, phiG_apply]
  exact mem_inertP1_A1_iff p Fq k FK g

/-- The conjugating elements `γ_s ∈ π₁^geo` with `primeA1 = γ_s⁻¹ • P_s`. -/
def gamInf (s : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :
    pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) :=
  (exists_gamInf p Fq k FK s).choose

set_option synthInstance.maxHeartbeats 400000 in
/-- **`hJ` for `A¹`**: the inertia family of `bdryInf` is `I(primeA1)` conjugated by `gamInf`. -/
theorem hJ_A1 (s : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))
    (g : pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) :
    (g : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) ∈ (bdryInf Fq (RatFunc Fq)).inertia s ↔
      (((gamInf p Fq k FK s)⁻¹ * g * gamInf p Fq k FK s : pi1geo _ _ _) : Pi1 _ _) ∈
        (fun _ => inertiaP (primeA1 p Fq k FK)) s :=
  hJ_of _ (bdryInf Fq (RatFunc Fq)).P (primeA1 p Fq k FK) (gamInf p Fq k FK)
    (fun s => (exists_gamInf p Fq k FK s).choose_spec) s g

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end


