-- Prove2me | Definitions.hex_a0.hex_a5.Def_RPLib_FX_Lisse2D_097
-- name    : RPLib_FX_Lisse2D_097
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:12:28.971008+00:00
-- url     : https://prove2.me/theorems/a0a5535d-5fc5-5655-a134-c6eb1682d7ea
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 097
-- statement:
--   File 097 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
--   * `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
--   * `S4.Def_RP_JacComplete_Dict`: The Jacobian (unit S4-JacComplete), part `Dict` (dictionary D3 along `σ : F ≃ₐ[K] F'`)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_CoreB_Triv`: Core B, O2: the genus 0 case
--   * `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
--   * `S4.Def_RP_ThetaCube_Cover`: S4-ThetaCube, file Cover (D-A, rest): the line test on `X1^n`
--   * `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
--   * `S4.Def_RP_EtCompact_RelPhi`: S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`
--   * `S4.Def_RP_EtLin_RelB2`: S4-EtLin, RelB2: the relative class map `Φ` is `Λ`-linear
--   * `S4.Def_RP_EtCompact_RelSq2`: S4-EtCompact, O9c assembly A6c (Sq2): `Φ ∘ bdδ = -v • bdryToH1c ∘ α₁`
--   * `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_46.hex_97.Def_RPLib_FX_Lisse2D_092
import Definitions.hex_2c.hex_99.Def_RPLib_FX_Lisse2D_093
import Definitions.hex_ff.hex_02.Def_RPLib_FX_Lisse2D_094
import Definitions.hex_42.hex_fa.Def_RPLib_FX_Lisse2D_095

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 097

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Zeta_C`: S3-ZetaSB, O5 part C: the power-series argument
* `S4.Def_RP_PicDescent_B3`: S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
* `S4.Def_RP_JacComplete_Dict`: The Jacobian (unit S4-JacComplete), part `Dict` (dictionary D3 along `σ : F ≃ₐ[K] F'`)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_CoreB_Triv`: Core B, O2: the genus 0 case
* `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
* `S4.Def_RP_ThetaCube_Cover`: S4-ThetaCube, file Cover (D-A, rest): the line test on `X1^n`
* `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
* `S4.Def_RP_EtCompact_RelPhi`: S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`
* `S4.Def_RP_EtLin_RelB2`: S4-EtLin, RelB2: the relative class map `Φ` is `Λ`-linear
* `S4.Def_RP_EtCompact_RelSq2`: S4-EtCompact, O9c assembly A6c (Sq2): `Φ ∘ bdδ = -v • bdryToH1c ∘ α₁`
* `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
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

variable (Fq F) in
/-- `newton_delta` re-indexed over `range`. -/
theorem newton_delta' (k : ℕ) :
    delta Fq F * (k + 1) * numEff Fq F (delta Fq F * (k + 1)) =
      ∑ i ∈ Finset.range (k + 1), numPoints Fq F (delta Fq F * (i + 1)) * numEff Fq F (delta Fq F * (k - i)) := by
  rw [newton_delta]
  refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    omega
  · intro j _
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [show j - 1 + 1 = j by omega, show k + 1 - j = k - (j - 1) by omega]

end Concrete

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_PicDescent_B3 =====
section

/-!
# S4-PicDescent, part B3: the generic constant field extension is an `RR.IsConstExt`

In the setting of part B2 (`hk : constField Fq F = ⊥`, `hdim : [F' : F] = [L : Fq]`, same `x`):
* `isIntegral_Rfin_poly`, `isIntegral_Rinf_Oinf`: `L[x]` and `O_∞(L)` are integral over the rings `Rfin`,
  `Rinf` of `F` inside `F'`;
* `fin_iff`, `inf_iff`: an element `Σ f_j c_j` is integral over `L[x]` (resp. `O_∞(L)`) iff every `f_j` is
  integral over `Fq[x]` (resp. `O_∞(Fq)`) (trace-dual coordinates, `Algebra.isIntegral_trace`);
* `isConstExt`: hence `RR.IsConstExt Fq F L F' pb.basis`; `genusF_eq`, `constField_eq_bot`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places Polynomial RR

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

variable (pb : PowerBasis Fq L)

include pb in
theorem constField_eq_bot (hk : constField Fq F = ⊥) (hdim : Module.finrank F F' = Module.finrank Fq L)
    (hx : algebraMap F F' (xF Fq F) = xF L F') : constField L F' = ⊥ :=
  (isConstExt pb hk hdim hx).constField_eq_bot hk

end Generic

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

include h in
/-- `div f = 0` in `F'` forces `f ∈ L`. -/
theorem exists_const_of_div_eq_zero (hk : constField Fq F = ⊥) {f : F'} (hf : f ≠ 0)
    (h0 : (div f : Divisor L F') = 0) : ∃ l : L, algebraMap L F' l = f := by
  have hm := (Places.div_eq_zero_iff L F' hf).1 h0
  rw [h.constField_eq_bot hk, IntermediateField.mem_bot] at hm
  exact hm

/-! ### `Pic` -/

end Descent

end RamanujanPetersson.PicDescent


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

theorem isInf_Hw (w : Places.Rfin K F) : IsInf (D.Hw w) := D.H_inf.add (isInf_poleDiv w)

theorem isInf_Hw' (w : Places.Rfin K F) : IsInf (D.Hw w - D.Hn) :=
  (D.isInf_Hw w).sub D.Hn_inf

theorem deg_Hw' (w : Places.Rfin K F) :
    2 * (genusFK K F : ℤ) - 1 ≤ Places.Divisor.deg (D.Hw w - D.Hn) := by
  have h1 : D.Hw w - D.Hn =
      (D.H - D.Hn) + poleDiv (K := K) (incB K F w) := by
    rw [Hw]; abel
  rw [h1, PlacesK.Divisor.deg_add]
  linarith [D.H_deg, deg_poleDiv_nonneg (K := K) (incB K F w)]

end NuData

end Good

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenNS =====
section

/-!
# S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points

Pure Riemann-Roch on `L(D) = LFK K F D` (no chart algebra):
* `LFK_inf`: `L(D1 ⊓ D2) = L(D1) ⊓ L(D2)`; `ellFK_mono`; `ellFK_step`:
  `ℓ(D + P) + ℓ(D') ≤ ℓ(D' + P) + ℓ(D)` for `D ≤ D'`, `D'(P) = D(P)`.
* `Zdiv_empty`, `Zdiv_insert`, `deg_Zdiv` (`deg (Zdiv S) = #S`); `one_mem_LFK`; `const_of_ellFK_eq_one`.
* the greedy step `exists_add_nonspecial`, `exists_nonspecial_card`;
* `IsNS C` (every `f ∈ L(Zdiv C)` is a constant, the `hC` input of `hrank_of_const`);
  **`exists_nonspecial_avoid`**: a pool `T` with `2g + #X ≤ #T + 1` contains a nonspecial `g`-set disjoint from `X`;
  **`exists_four_nonspecial`**: a pool with `5g ≤ #T + 1` contains four pairwise disjoint nonspecial `g`-sets.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section GenNS

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

theorem exists_nonspecial_card (T : Finset (Places.Rfin K F →ₐ[K] K)) (hT : 2 * genusFK K F ≤ T.card + 1) :
    ∀ i ≤ genusFK K F, ∃ C ⊆ T, C.card = i ∧ ellFK K F (Zdiv C) = 1 := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by rw [Zdiv_empty]; exact ellFK_zero'⟩
  | succ i ih =>
    intro hi
    obtain ⟨C, hCT, hCc, hC1⟩ := ih (by omega)
    have hdis : Disjoint C (T \ C) := Finset.disjoint_sdiff
    have hcard : (T \ C).card + C.card = T.card := Finset.card_sdiff_add_card_eq_card hCT
    obtain ⟨P, hP, hP1⟩ := exists_add_nonspecial hdis hC1 (by omega) (by omega)
    rw [Finset.mem_sdiff] at hP
    exact ⟨insert P C, Finset.insert_subset hP.1 hCT, by rw [Finset.card_insert_of_notMem hP.2, hCc], hP1⟩

end GenNS

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkB_Grp =====
section

/-!
# Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`

* `GO := Over.mk (sG H)`; `kval a := PtT (a (closed point))` for a `k`-point `a : 𝟙_ ⟶ GO`;
* `hom_ext_kpt`: maps `B ⟶ GO` out of a reduced `B` locally of finite type agree once they agree on `k`-points;
* `kval_mul`, `kval_inv`, `kval_one'`: the values of `μ`, `ginv`, `η` on `k`-points;
* `grpObj`: `GrpObj GO` with `one := η`, `mul := μ`, `inv := ginv`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- `G` is a group scheme over `k`: `GrpObj (Over.mk (sG H))`. -/
noncomputable instance grpObj : GrpObj C.GO where
  one := C.oneO
  mul := C.mulO
  inv := C.invO
  one_mul := C.oneO_mul
  mul_one := C.mul_oneO
  mul_assoc := C.mulO_assoc
  left_inv := C.invO_left
  right_inv := C.invO_right

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_Center =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)

For `x = algebraMap K[X] F X` and a nonempty finset `A ⊆ K`, the chart ring `B_A = chartRing x A`.
* `IsCenter R ψ`: the place `R` is `≤ 1` on `B_A` and `< 1` exactly on `ker ψ` (`ψ : B_A →ₐ[K] K`).
* `isCenter_restrict` / `isCenter_extend`: centers pass between `B_A ⊆ B_A'` (`B_A' ⊆ B_A[1/w]`, `wt` lemmas).
* `rfinG c : B_{c} ≃ₐ[K] Rfin K (SynF K F c)`, `ptSyn c ψ`, **`plc c ψ`** `:= (synPlace c).symm (inl (ptP (ptSyn c ψ)))`.
* **`isCenter_plc`**, **`eq_plc_of_isCenter`** (uniqueness), `isCenter_unique`, **`plc_eq_plc`** (chart independence).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw
open RamanujanPetersson.JacSym (chartRing wt chartRing_mono)

section Center

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c : K)

variable [IsAlgClosed K]

variable {c}

theorem eq_plc_of_isCenter_of_mem [DecidableEq K] {A : Finset K} (hc : c ∈ A)
    {ψ : chartRing (algebraMap K[X] F X) A →ₐ[K] K} {R : Place K F} (hR : IsCenter R ψ) :
    R = plc c (ψ.comp (Subalgebra.inclusion (chartRing_mono _ (Finset.singleton_subset_iff.2 hc)))) :=
  eq_plc_of_isCenter c (isCenter_restrict (Finset.singleton_subset_iff.2 hc) ψ hR)

theorem isCenter_unique [DecidableEq K] {A : Finset K} (hc : c ∈ A)
    {ψ : chartRing (algebraMap K[X] F X) A →ₐ[K] K} {R R' : Place K F} (hR : IsCenter R ψ)
    (hR' : IsCenter R' ψ) : R = R' :=
  (eq_plc_of_isCenter_of_mem hc hR).trans (eq_plc_of_isCenter_of_mem hc hR').symm

end Center

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_Dict =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Dict` (dictionary D3 along `σ : F ≃ₐ[K] F'`)

For two function-field structures related by `σ : F ≃ₐ[K] F'` (e.g. `synEquiv K F c`):
* `divMap σ : Divisor K F ≃+ Divisor K F'` (along `placeEquiv σ`), `divMap_div`, `divMap_nonneg`,
  `deg_divMap` (`K` algebraically closed);
* `mem_LFK_divMap`, `LFK_divMap`, **`ellFK_divMap`**, **`genusFK_eq`**;
* `picMap σ : PicK K F ≃+ PicK K F'` with `picMap_clsK`, `degPicK_picMap`, `mem_Pic0K_picMap`, `pic0Map`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Divisor)
open RamanujanPetersson.RR

section Dict

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]
variable {F' : Type*} [Field F'] [Algebra K F'] [Algebra K[X] F'] [Algebra (RatFunc K) F']
  [IsScalarTower K[X] (RatFunc K) F'] [IsScalarTower K K[X] F'] [FunctionField K F']
  [Algebra.IsSeparable (RatFunc K) F']
variable (σ : F ≃ₐ[K] F')

include σ in
/-- **The genus is invariant under the transport.** -/
theorem genusFK_eq [IsAlgClosed K] : genusFK K F' = genusFK K F := by
  have hne : poleBK K F ≠ 0 := by
    intro h
    have h1 := degD_poleBK_pos (K := K) (F := F)
    rw [h] at h1
    simp [Places.Divisor.deg] at h1
  obtain ⟨P, -⟩ := Finsupp.ne_iff.1 hne
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = 2 * ((genusFK K F : ℤ) + genusFK K F') + 1 := ⟨_, rfl⟩
  have hdeg : Places.Divisor.deg (Finsupp.single P n : Divisor K F) = n := deg_single' P n
  have hdeg' : Places.Divisor.deg (divMap σ (Finsupp.single P n)) = n := by rw [deg_divMap, hdeg]
  have h0 : ellFK K F' 0 = ellFK K F 0 := by simpa using ellFK_divMap σ 0
  have e1 := ellFK_eq_of_large_deg (K := K) (F := F) (D := Finsupp.single P n) (by rw [hdeg]; omega)
  have e2 := ellFK_eq_of_large_deg (K := K) (F := F') (D := divMap σ (Finsupp.single P n))
    (by rw [hdeg']; omega)
  rw [ellFK_divMap, hdeg', h0] at e2
  rw [hdeg] at e1
  omega

end Dict

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJConv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`

`F' = SynF K F c0` has coordinate `x' = 1/(x - c0)`. Every `w ∈ Rfin K F` has `x'^n w ∈ Rfin K F'`
(`exists_uc_pow_mul_chartRing`), so a `K`-point `e'` of `Rfin K F'` with `e'(x') ≠ 0` gives the `K`-point
`tpH e' : w ↦ e'(x'^n w)/e'(x')^n` of `Rfin K F` (`tp_eq`: independent of `n`), with the same place
(`synPlace_tpH`). `convSym`: a map `Sym^n(Rfin F') → R` with `N(x')` a unit becomes `Sym^n(Rfin F) → R`
(`liftPts`), with `divMap_Zdiv_convSym` for the divisors of its points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym

universe u

section AJConv

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

variable (e' : Rfin K (SynF K F c0) →ₐ[K] K) (hx : e' (xS K F c0) ≠ 0)

variable [IsAlgClosed K]

section ConvSym

variable {R : Type*} [CommRing R] [Algebra K R] {n n' : ℕ}
variable (φ' : SymRing K (Rfin K (SynF K F c0)) n' →ₐ[K] R) (hu : IsUnit (φ' (normS K (xS K F c0))))

/-- The transported tuple of points. -/
noncomputable def convPt (hn : n = n') (y : R →ₐ[K] K) : Fin n → (Rfin K F →ₐ[K] K) :=
  fun i => tpH c0 (liftTuple (y.comp φ') (Fin.cast hn i)) (tuple_ne_zero c0 φ' hu y _)

omit hx in
theorem convPt_normS (hn : n = n') (w : Rfin K F) :
    ∃ r : R, ∀ y : R →ₐ[K] K, y r = symPt (convPt c0 φ' hu hn y) (normS K w) := by
  subst hn
  refine ⟨φ' (normS K (convW c0 w)) * ↑(hu.unit⁻¹) ^ convN c0 w, fun y => ?_⟩
  have e1 : ∀ b : Rfin K (SynF K F c0), y (φ' (normS K b)) = ∏ l, liftTuple (y.comp φ') l b := fun b => by
    have h := symPt_normS (liftTuple (y.comp φ')) b
    rwa [symPt_liftTuple, AlgHom.comp_apply] at h
  have hinv : y ↑(hu.unit⁻¹) = (y (φ' (normS K (xS K F c0))))⁻¹ := by
    have h0 := congrArg y hu.mul_val_inv
    rw [map_mul, map_one] at h0
    exact eq_inv_of_mul_eq_one_right h0
  rw [map_mul, map_pow, hinv, e1, e1, symPt_normS]
  simp only [convPt, tpH_apply, tpFun, Fin.cast_eq_self]
  rw [Finset.prod_div_distrib, Finset.prod_pow, div_eq_mul_inv, inv_pow]

end ConvSym

end AJConv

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

/-- Their `F`-points. -/
noncomputable def tpY (e : PtY K F c0) : Rfin K F →ₐ[K] K := tpH c0 e.1 e.2

theorem tpH_congr {e1 e2 : Rfin K (SynF K F c0) →ₐ[K] K} (h : e1 = e2) (h1 : e1 (xS K F c0) ≠ 0)
    (h2 : e2 (xS K F c0) ≠ 0) : tpH c0 e1 h1 = tpH c0 e2 h2 := by
  subst h; rfl

end AJGen

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacFrob_SigPl =====
section

/-!
# S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`

* `frK : k-bar ≃+* k-bar`, `c ↦ c ^ q`; `ratFr ρ` and `oinfMap ρ`: a ring endomorphism `ρ` of `K`
  acting coefficientwise on `K(x)` and on `O_∞(K)`;
* `sigRfin, sigRinf`: the arithmetic Frobenius `σ` preserves `Rfin` and `Rinf` (semilinearly);
* `sigPl : Place ≃ Place` with `ord_sigPl : (sigPl P).ord f = P.ord (σ⁻¹ f)` (so `sigPl = σ_*`);
* `sigD := Finsupp.domCongr sigPl` with `div_sig : div (σ f) = sigD (div f)` and `deg_sigD`;
* `sigPic : PicK ≃+ PicK` with `sigPic_mk`, `degPicK_sigPic`, `sigPic_mem_Pic0K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places RamanujanPetersson.JacComplete

section Generic

end Generic

section Frob

end Frob

section Transport

end Transport

section SigPl

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : constField Fq F = ⊥)

theorem degPicK_sigPic (x : PicK (kbar Fq Ω) (Fbar Fq F Ω)) :
    degPicK _ _ (sigPic Fq F Ω hk x) = degPicK _ _ x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  show degPicK _ _ (clsK _ _ (sigD Fq F Ω hk D)) = degPicK _ _ (clsK _ _ D)
  rw [degPicK_clsK, degPicK_clsK, deg_sigD]

end SigPl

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

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem subsingleton_Pic0K_of_genus_zero (hg : genusFK K F = 0) : Subsingleton (Pic0K K F) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ z : Pic0K K F, z = 0 := fun z => by
    obtain ⟨x, hx⟩ := z
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hD : D.deg = 0 := (mem_Pic0K K F).1 hx
    exact Subtype.ext (clsK_eq_zero_of_genus_zero hg hD)
  rw [h0 a, h0 b]

end Pic0K

section PicBar0

open RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places

end PicBar0

end RamanujanPetersson.CoreB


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

/-- **`X1^n` is integral.** -/
instance isIntegral_PP (n : ℕ) : IsIntegral (PP K F n).left := by
  induction n with
  | zero =>
    show IsIntegral (Spec (.of K))
    infer_instance
  | succ n ih =>
    haveI := ih
    show IsIntegral (pullback (PP K F n).hom (toSpecK K (algebraMap K[X] F X) 1))
    exact IntersectA.isIntegral_pullback (PP K F n).hom (toSpecK K (algebraMap K[X] F X) 1)

instance irreducibleSpace_PP (n : ℕ) : IrreducibleSpace (PP K F n).left := inferInstance

variable (K F) in
/-- `g - 1`. -/
noncomputable abbrev n0 : ℕ := genusFK K F - 1

end Def

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Cover =====
section

/-!
# S4-ThetaCube, file Cover (D-A, rest): the line test on `X1^n`

* `coheight_kpt_X1`: `K`-points of `X1` have codimension one (singleton chart, `Sym¹` regular of dimension one);
* **`eq_zero_of_lines`**: let `E` be a Weil divisor on `X1^n` (factorial stalks) and, for each direction `i`, `B i`
  a proper closed subset, saturated for the `i`-th lines, such that for every `K`-point `p ∉ B i` the `i`-th line
  through `p` avoids `E` and pulls `E` back to `0` at the parameter of `p`. Then `E = 0`.
  Proof: a point `y` of codimension one off some `B i` is handled by the curve test (`eq_zero_of_tests`) with the
  `i`-th lines through the closed points of `(B i)ᶜ`. If `y ∈ ⋂ B i`, then `Y = closure {y}` is a component of every
  `B i`; off the other components every line through a point of `Y` stays in `Y`, so `Y = X1^n` by `reach`, and `y`
  would be the generic point.
* `eq_zero_of_lines'`: the same with `ℓ^* E = 0` as a cycle.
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

section Cover

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isIntegral_X1O : IsIntegral (X1O K F).left := (inferInstance : IsIntegral (X1 K F))

end Cover

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_FF =====
section

/-!
# S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`

* `ffMap_Spec_algebraMap`: `Spec f` acts on fractions through `f`; `isIso_ffMap_openImm`.
* `rhoA A : Sym¹ B_A → F`, `psiA A : K(cht A) → F` (fractions), `PsiA A := psiA A ∘ ι_A^*`;
* `PsiA_eq`: chart independence; `PsiX := PsiA {0}`, `PsiA_eq_PsiX`; `PsiX_surjective`;
* `phiX : F ≃+* K(X1)` (inverse of `PsiX`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section FFSpec

end FFSpec

section FFX1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The chart ring `Sym¹ B_A` as a commutative ring. -/
noncomputable abbrev RA (A : (ChartIdx K)ᵒᵖ) : CommRingCat.{u} :=
  CommRingCat.of (SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1)

instance isIntegral_chtObj (A : (ChartIdx K)ᵒᵖ) :
    IsIntegral ((symDiagram K (algebraMap K[X] F X) 1).obj A) :=
  (inferInstance : IsIntegral (cht K F A))

instance isDominant_ιX1 (A : (ChartIdx K)ᵒᵖ) :
    IsDominant (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A) := by
  haveI := isOpenImmersion_ιX1 (K := K) (F := F) A
  haveI : Nonempty ((symDiagram K (algebraMap K[X] F X) 1).obj A) :=
    (inferInstance : IsIntegral (cht K F A)).nonempty
  exact isDominant_openImm _

variable (K F) in
/-- `Sym¹ B_A → F`. -/
noncomputable def rhoA (A : (ChartIdx K)ᵒᵖ) : SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1 →+* F :=
  (chartRing (algebraMap K[X] F X) A.unop.1).val.toRingHom.comp (sym1Equiv (k := K)).toAlgHom.toRingHom

end FFX1

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_EtCompact_RelPhi =====
section

/-!
# S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`

With `X₁ := (bdSC j G).X₁` (`= j_! j^* j_* G`) and the injective presentation `0 → X₁ → I → I/X₁ → 0`:

(`cls`, `relD_congr`: `Def_RP_EtCompact_RelCls`)
* **`Phi`** `e := Φ₀ (some s with cls s = e)`, **`Phi_cls`**, **`Phi_add`**, `PhiHom`.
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

theorem Phi_cls (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁)) :
    Phi j K hG (cls j s) = relD j s K hG :=
  relD_congr j K hG _ s (Classical.choose_spec (exists_extClass_eq (cls j s)))

theorem Phi_add (e₁ e₂ : H Λ (bdSC j G).X₁ 1) : Phi j K hG (e₁ + e₂) = Phi j K hG e₁ + Phi j K hG e₂ := by
  obtain ⟨s₁, rfl⟩ := exists_extClass_eq e₁
  obtain ⟨s₂, rfl⟩ := exists_extClass_eq e₂
  show Phi j K hG (cls j s₁ + cls j s₂) = Phi j K hG (cls j s₁) + Phi j K hG (cls j s₂)
  rw [← cls_add, Phi_cls, Phi_cls, Phi_cls, relD_add]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLin_RelB2 =====
section

/-!
# S4-EtLin, RelB2: the relative class map `Φ` is `Λ`-linear

**`Phi_smul`**: `Φ (r • e) = r • Φ e` (from `exists_extClass_eq`, `cls_smul`, `Phi_cls` and `relD_smul`; the same sheaf
`G`, so the same choices in `Phi`).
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

/-- **`Φ (r • e) = r • Φ e`.** -/
theorem Phi_smul (r : Λ) (e : H Λ (bdSC j G).X₁ 1) : Phi j K hG (r • e) = r • Phi j K hG e := by
  obtain ⟨s, rfl⟩ := exists_extClass_eq e
  show Phi j K hG (r • cls j s) = r • Phi j K hG (cls j s)
  rw [← cls_smul, Phi_cls, Phi_cls, relD_smul]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelSq2 =====
section

/-!
# S4-EtCompact, O9c assembly A6c (Sq2): `Φ ∘ bdδ = -v • bdryToH1c ∘ α₁`

* `alpha1_apply`; **`sq2`** (`alpha1` in RelA1d).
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

/-- **(Sq2) `Φ (bdδ z) = -(v • bdryToH1c (α₁ z))`.** -/
theorem sq2 (z : H Λ (bdQ j G) 0) :
    Phi j K hG (bdδ j G 0 z) = -(vS Λ j • CurveCoh.bdryToH1c (EssSurj.fibRep A K G hG) ⊤
      (fun b : Bd j => Inert.inertP1 K j b.1) (alpha1 j K hG z)) := by
  have hz : bdδ j G 0 z = cls j (Ext.addEquiv₀ z ≫ rbar j G) := by
    conv_lhs => rw [← Ext.mk₀_addEquiv₀_apply z]
    exact bdδ_eq_cls j (Ext.addEquiv₀ z)
  rw [hz, Phi_cls]
  obtain ⟨w, hw, hw0⟩ := exists_lift_of j (Ext.addEquiv₀ z ≫ rbar j G) 0
    ((map_zero _).trans (gs_res_zero j _ _).symm)
  rw [relD_eq j _ K hG w hw, ← LinearMap.map_smul, ← map_neg, CurveCoh.bdryToH1c_apply]
  refine congrArg (CurveCoh.H1c.mk (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1))
    (Subtype.ext ?_)
  refine RelAlg.relPair_eq_of (hR j _ K hG) w (wb j _) _ (iota j G) (iota_injective j) (phi j _) (phi_i j _)
    (Top j G K) (phi_fib j _ K hG) _ _ (fun g => ?_) (fun b => ?_)
  · simp only [hw0, map_zero, sub_zero, Pi.zero_apply]
  · rw [hw0, zero_sub, phi_wb_bd, ← map_neg]
    rfl

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_PDiv3 =====
section

/-!
# S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`

`Ω = K̄ = AlgebraicClosure K`; `F_n(M) = Fc k' M Ω n`.
* `eBase`: `integralClosure (Rfin Fq K) M ≃+* Rfin k' M` (same elements).
* `restrictScalars_Fc_eq`: `F_n(M) = M ⊔ constLevel K p (e' n)` in `Ω` (`#k' = p ^ e'`); `levEquiv`.
* `eLev`: `Rfin (L_n) (F_n(M)) ≃+* integralClosure (Rfin Fq K) (M ⊔ constLevel K p (e' n))` (same elements).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer

section Gen

end Gen

section MSetup

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem coe_levEquiv {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) (hn : 0 < e' * n)
    (x : Fc (Kc Fq M) M (AlgebraicClosure K) n) :
    ((levEquiv Fq K M hqM n hn x : (M ⊔ constLevel K p (e' * n) : IntermediateField K (AlgebraicClosure K))) :
      AlgebraicClosure K) = x := coe_ifEquiv _ _ _ x

end MSetup

end

end Lefschetz
end RamanujanPetersson


end


