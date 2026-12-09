-- Prove2me | Definitions.hex_c7.hex_45.Def_RPLib_FX_Lisse2D_109
-- name    : RPLib_FX_Lisse2D_109
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:35:54.669191+00:00
-- url     : https://prove2.me/theorems/c745f34f-d6ad-51cc-98f2-7fc5b6caadfb
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 109
-- statement:
--   File 109 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
--   * `S4.Def_RP_JacLaw_GenRole`: S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps
--   * `S4.Def_RP_JacLaw_GenCfg`: S4-JacLaw, file O9g (G5 GenCfg): the configuration
--   * `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
--   * `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_EtLin_RelC2`: S4-EtLin, RelC2: `h1LshEquiv`, `Λ`-linearly
--   * `S4.Def_RP_GOS_B_Cot3`: S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula
--   * `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_72.hex_cf.Def_RPLib_FX_Lisse2D_108

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 109

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
* `S4.Def_RP_JacLaw_GenRole`: S4-JacLaw, file O9f (G5 GenRole): one role of the configuration, and the witness steps
* `S4.Def_RP_JacLaw_GenCfg`: S4-JacLaw, file O9g (G5 GenCfg): the configuration
* `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
* `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_EtLin_RelC2`: S4-EtLin, RelC2: `h1LshEquiv`, `Λ`-linearly
* `S4.Def_RP_GOS_B_Cot3`: S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula
* `S4.Def_RP_EtOrth_LineFam`: S4-EtOrth, part 27 (named instances): FOV-LINE for families `L_ψ(Fn) ⊗ pr_T^* M` on `A¹_T × S`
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

/-- **Riemann-Roch**: `ℓ(D) - ℓ(W - D) = deg D + 1 - g`. -/
theorem riemannRochF' {W : Places.Divisor Fq F} (hW : IsCanonicalF Fq F W)
    (D : Places.Divisor Fq F) :
    (ellF Fq F D : ℤ) - ellF Fq F (W - D) = D.deg + 1 - genusF Fq F := by
  have := riemannRochF hW D
  rw [ellF_zero_of_bot hk] at this
  exact_mod_cast this

/-- `ℓ(W) = g`. -/
theorem ellF_canonical {W : Places.Divisor Fq F} (hW : IsCanonicalF Fq F W) :
    ellF Fq F W = genusF Fq F :=
  Data.ell_canonical ffData_axioms hW

/-- `deg W = 2g - 2`. -/
theorem degF_canonical {W : Places.Divisor Fq F} (hW : IsCanonicalF Fq F W) :
    W.deg = 2 * (genusF Fq F : ℤ) - 2 := by
  have := Data.degD_canonical ffData_axioms hW
  rw [ffData_degD] at this
  rw [this]
  have h1 := ellF_zero_of_bot hk
  simp only [ellF] at h1
  rw [h1]; push_cast; ring

/-- `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1`. -/
theorem ellF_eq_of_deg {D : Places.Divisor Fq F} (hD : 2 * (genusF Fq F : ℤ) - 1 ≤ D.deg) :
    (ellF Fq F D : ℤ) = D.deg + 1 - genusF Fq F := by
  have h1 := ellF_zero_of_bot hk
  simp only [ellF] at h1
  have hD' : 2 * ((ffData Fq F).genus : ℤ) - 1 ≤ D.deg := hD
  have := Data.ell_eq_of_large_degD ffData_axioms (D := D) (by
    rw [ffData_degD, h1]; push_cast; omega)
  rw [this, h1, ffData_degD]; push_cast; ring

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

section Pair

end Pair

theorem frobN_mk (N : ℕ) [NeZero N] (D : Divisor (Lc Fq Ω N) (Fc Fq F Ω N)) :
    frobN Ω hk N (QuotientAddGroup.mk D) =
      (QuotientAddGroup.mk (actD (isConstExt_Fc Fq F Ω hk N) (frobL Fq (Lc Fq Ω N)) D) :
        Pic (Lc Fq Ω N) (Fc Fq F Ω N)) := rfl

/-! ### Transitivity and the identity -/

/-- **Transitivity of conorm** for `n ∣ N ∣ M`. -/
theorem conNN_trans {n N M : ℕ} [NeZero n] [NeZero N] [NeZero M] [Fact (n ∣ N)] [Fact (N ∣ M)]
    [Fact (n ∣ M)] (x : Pic (Lc Fq Ω n) (Fc Fq F Ω n)) :
    conNN Ω hk N M (conNN Ω hk n N x) = conNN Ω hk n M x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [conNN_mk, conNN_mk, conNN_mk]
  congr 1
  ext P
  rw [conormNN_apply, conormNN_apply, conormNN_apply, contractNN_trans]

/-- **Conorm to the same level is the identity.** -/
theorem conNN_self (N : ℕ) [NeZero N] (x : Pic (Lc Fq Ω N) (Fc Fq F Ω N)) [Fact (N ∣ N)] :
    conNN Ω hk N N x = x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [conNN_mk]
  congr 1
  ext P
  rw [conormNN_apply, contractNN_self]

/-! ### Frobenius compatibility -/

/-- **Frobenius commutes with conorm.** -/
theorem frobN_conNN {N M : ℕ} [NeZero N] [NeZero M] [Fact (N ∣ M)] (x : Pic (Lc Fq Ω N) (Fc Fq F Ω N)) :
    frobN Ω hk M (conNN Ω hk N M x) = conNN Ω hk N M (frobN Ω hk N x) := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [conNN_mk, frobN_mk, frobN_mk, conNN_mk]
  congr 1
  ext P
  rw [actD_apply, conormNN_apply, conormNN_apply, actD_apply, plE_contractNN]

/-! ### The Frobenius of `L_N / L_n` and descent -/

section Rel

end Rel

end Levels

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

variable {D} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

theorem injective_lift (hy : y D.good ≠ 0) : Function.Injective (liftTuple y) := injective_of_kerVec (kerVec_ne hy)

end NuData

end Good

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

/-- Any element of `L(Hn) ∩ B` vanishing at the points of a good `y` is a multiple of `sec y`. -/
theorem exists_eq_smul_sec (hd : genusFK K F ≤ d + 1) (hy : y D.good ≠ 0) {f : Places.Rfin K F}
    (hf : f ∈ Linf K F D.Hn) (hz : ∀ i, liftTuple y i f = 0) : ∃ t : K, t • D.sec y = f := by
  rw [← D.span_h hd] at hf
  have := mem_span_sPt (kerVec_ne hy) hf hz
  rw [← sec_eq] at this
  exact Submodule.mem_span_singleton.1 this

theorem zeroFin_eq_of_mem (hd : genusFK K F ≤ d + 1) (hy : y D.good ≠ 0) {f : Places.Rfin K F}
    (hf : f ∈ Linf K F D.Hn) (hf0 : f ≠ 0) (hz : ∀ i, liftTuple y i f = 0) :
    zeroFin (k := K) f = zeroFin (k := K) (D.sec y) := by
  obtain ⟨t, rfl⟩ := exists_eq_smul_sec hd hy hf hz
  have ht : t ≠ 0 := by rintro rfl; exact hf0 (zero_smul _ _)
  exact zeroFin_congr fun φ => by rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right ht]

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

open Classical in
theorem card_ptSet (hy : y D.good ≠ 0) : (ptSet y).card = d := by
  rw [ptSet, Finset.card_image_of_injective _ (injective_lift hy), Finset.card_univ, Fintype.card_fin]

end NuData

section Step

variable {T : Type*} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]

namespace NuData

variable {d : ℕ}

theorem good_base (D : NuData K F d) (ψ : SymRing K (Places.Rfin K F) d →ₐ[K] T)
    (x : Localization.Away (ψ D.good) →ₐ[K] K) : ((baseAway (ψ D.good) x).comp ψ) D.good ≠ 0 :=
  baseAway_ne _ x

end NuData

end Step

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

end NuData

set_option maxHeartbeats 400000 in
/-- **Existence of `ν`-data good at a point** (G2). -/
theorem exists_nuData {d : ℕ} (hdg : genusFK K F ≤ d + 1) {Hn : Places.Divisor K F} (hHn : IsInf Hn)
    (hHn0 : 0 ≤ Hn) (hdeg : Places.Divisor.deg Hn = ((d + genusFK K F : ℕ) : ℤ))
    {s : Places.Rfin K F} (hs0 : s ≠ 0) (hs : ExactPoleH s Hn)
    (a : Fin d → (Places.Rfin K F →ₐ[K] K)) (ha : Function.Injective a)
    (hrank : ∀ t ∈ Linf K F Hn, (∀ i, a i t = 0) → ∃ c : K, t = c • s)
    (Z : Finset (Places.Rfin K F →ₐ[K] K)) (hZ : ∀ φ ∈ Z, φ s = 0) (hZc : Z.card = d + genusFK K F) :
    ∃ D : NuData K F d, D.Hn = Hn ∧ symPt a D.good ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧ sPt a D.χ D.h = c • s := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have hfr : finrank K (Linf K F Hn) = d + 1 := by
    have h1 := finrank_Linf_eq hk hHn (by rw [hdeg]; push_cast; omega)
    rw [hdeg] at h1
    push_cast at h1
    omega
  have hsmem : s ∈ Linf K F Hn := mem_Linf_of_exactPoleH hHn hs
  obtain ⟨h, χ, l0, hmem, hli, hker, c, hc0, hc⟩ :=
    exists_kerData (Linf K F Hn) (finiteDimensional_Linf _) hfr a ha hsmem hs0 hrank
  have hS0 : sPt a χ h ≠ 0 := sPt_ne_zero hli hker
  have hSmem : sPt a χ h ∈ Linf K F Hn := by
    rw [hc]
    exact Submodule.smul_mem _ _ hsmem
  have hnot : ∀ P', sPt a χ h ∉ Linf K F (Hn - ptInf P') := by
    intro P' hm
    apply notMem_Linf_of_exactPoleH hs0 hs P'
    have := Submodule.smul_mem _ c⁻¹ hm
    rwa [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  have hex : ExactPoleH (sPt a χ h) Hn := exactPoleH_of_not_mem hS0 hSmem hnot
  have hfin : Module.Finite K (Places.Rfin K F ⧸ Ideal.span {sPt a χ h}) := PlacesK.FDQ.finite _ hS0
  have hfrq : finrank K (Places.Rfin K F ⧸ Ideal.span {sPt a χ h}) = d + genusFK K F := by
    have h1 := finrank_quot_of_exactPoleH hS0 hHn hex
    rw [hdeg] at h1
    exact_mod_cast h1
  obtain ⟨e, he⟩ := exists_lift_li (sPt a χ h) hfin hfrq
  choose lam hlam1 hlam2 using fun P' => exists_dual_sep h (Linf K F (Hn - ptInf P'))
    (fun l => symPt a (kerVec K χ h l)) (hnot P')
  obtain ⟨w0, hw0⟩ := exists_injOn (K := K) Z
  obtain ⟨G, hG0, hGinf, hGe⟩ : ∃ G : Places.Divisor K F, 0 ≤ G ∧ IsInf G ∧
      ∀ i, poleDiv (K := K) (incB K F (e i)) ≤ G :=
    ⟨∑ i, poleDiv (K := K) (incB K F (e i)), Finset.sum_nonneg fun i _ => le_sup_right,
      Finset.sum_induction _ IsInf (fun _ _ h1 h2 => h1.add h2) (fun _ => by simp) fun i _ => isInf_poleDiv (e i),
      fun i => Finset.single_le_sum (f := fun j => poleDiv (K := K) (incB K F (e j))) (fun j _ => le_sup_right)
        (Finset.mem_univ i)⟩
  refine ⟨⟨Hn, hHn, hdeg, h, hmem, hli, χ, l0, lam, hlam2, Hn + G + (2 * genusFK K F) • Hn,
    (hHn.add hGinf).add (hHn.nsmul _), ?_, e, fun i => ?_, w0⟩, rfl, ?_, c, hc0, hc⟩
  · have e1 : Hn + G + (2 * genusFK K F) • Hn - Hn = G + (2 * genusFK K F) • Hn := by abel
    rw [e1, PlacesK.Divisor.deg_add, divDeg_nsmul, hdeg]
    have h0 := deg_nonneg_of_nonneg hG0
    push_cast
    nlinarith [sq_nonneg ((genusFK K F : ℤ) - 1), sq_nonneg (genusFK K F : ℤ),
      mul_nonneg (Nat.cast_nonneg (α := ℤ) (genusFK K F)) (Nat.cast_nonneg (α := ℤ) d)]
  · refine Linf_mono ?_ (mem_Linf_poleDiv (e i))
    have h1 : poleDiv (K := K) (incB K F (e i)) ≤ G := hGe i
    have h2 : G ≤ Hn + G := le_add_of_nonneg_left hHn0
    have h3 : Hn + G ≤ Hn + G + (2 * genusFK K F) • Hn := le_add_of_nonneg_right (nsmul_nonneg hHn0 _)
    exact h1.trans (h2.trans h3)
  · exact NuData.good_ne_zero_of _ a hker hlam1 he Z (fun φ hφ => by
      show φ (sPt a χ h) = 0
      rw [hc, map_smul, hZ φ hφ, smul_zero]) hZc hw0

end GenNu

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

/-- **One role**: a `NuData` good on `A` with `ν(A) = Z \ A`. -/
theorem exists_role {d : ℕ} (hdg : genusFK K F ≤ d + 1) {Hn : Places.Divisor K F} (hHn : IsInf Hn)
    (hHn0 : 0 ≤ Hn) (hdeg : Places.Divisor.deg Hn = ((d + genusFK K F : ℕ) : ℤ))
    {s : Places.Rfin K F} (hs0 : s ≠ 0) (hs : ExactPoleH s Hn)
    {Z A : Finset (Places.Rfin K F →ₐ[K] K)} (hZ : ∀ φ, φ ∈ Z ↔ φ s = 0) (hZc : Z.card = d + genusFK K F)
    (hA : A ⊆ Z) (hAc : A.card = d) (hNS : IsNS K F (Z \ A)) :
    ∃ D : NuData K F d, D.Hn = Hn ∧
      ∀ y : SymRing K (Places.Rfin K F) d →ₐ[K] K, ptSet y = A → y D.good ≠ 0 ∧ D.nuF y = Z \ A := by
  obtain ⟨t, ht, hti⟩ := exists_enum A hAc
  have hdiv := div_of_card hs0 hHn hs hZ (by rw [hZc, hdeg])
  have hrank : ∀ w ∈ Linf K F Hn, (∀ i, t i w = 0) → ∃ c : K, w = c • s := fun w hw hw0 =>
    hrank_of_const hs0 hHn hdiv hA hNS hw fun φ hφ => by
      obtain ⟨i, rfl⟩ := (hti φ).1 hφ
      exact hw0 i
  obtain ⟨D, hDH, hgood, c, hc0, hsec⟩ :=
    exists_nuData hdg hHn hHn0 hdeg hs0 hs t ht hrank Z (fun φ hφ => (hZ φ).1 hφ) hZc
  refine ⟨D, hDH, fun y hy => ?_⟩
  have hpt : ptSet (symPt t) = A := by
    rw [ptSet_symPt]
    ext φ
    rw [Finset.mem_image, hti φ]
    simp only [Finset.mem_univ, true_and]
  have hyt : y = symPt t := eq_of_ptSet_eq (hy.trans hpt.symm) (by rw [hy, hAc])
  subst hyt
  refine ⟨hgood, ?_⟩
  have hz : zeroFin (k := K) (D.sec (symPt t)) = Z := by
    refine zeroFin_eq fun φ => ?_
    rw [NuData.sec_symPt, hsec, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc0]
    exact hZ φ
  rw [NuData.nuF, hz, hpt]

section Wit

variable {T : Type u} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T] {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3)) (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K))

theorem ne_u3 (φa φb : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T) (z : T →ₐ[K] K)
    {A3 : Finset (Places.Rfin K F →ₐ[K] K)}
    (hA : ptSet (z.comp φa) ∪ ptSet (z.comp φb) ∪ Finset.univ.image c0 = A3)
    (h3 : ∀ y : SymRing K (Places.Rfin K F) (genusFK K F + genusFK K F + r3) →ₐ[K] K, ptSet y = A3 → y D3.good ≠ 0) :
    z (padMap (sumMap φa φb) c0 rfl D3.good) ≠ 0 := by
  have e : z (padMap (sumMap φa φb) c0 rfl D3.good) = (z.comp (padMap (sumMap φa φb) c0 rfl)) D3.good := rfl
  rw [e, comp_padMap]
  refine h3 _ ?_
  rw [ptSet_padPt, comp_sumMap, ptSet_sumPt, hA]

end Wit

end GenRole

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

/-- `D` is good on every point with point set `A`, with `ν = W` there. -/
abbrev RoleOn {d : ℕ} (D : NuData K F d) (A W : Finset (Places.Rfin K F →ₐ[K] K)) : Prop :=
  ∀ y : SymRing K (Places.Rfin K F) d →ₐ[K] K, ptSet y = A → y D.good ≠ 0 ∧ D.nuF y = W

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

/-- **`ν`-data of a piece**: `A = Z \ E = {φ0} ∪ c` has `ν(A) = E`. -/
theorem exists_nuE {s : Rfin K F} {Z E : Finset (Rfin K F →ₐ[K] K)} {φ0 : Rfin K F →ₐ[K] K}
    (hs0 : s ≠ 0) (hex : ExactPoleH s (poleDiv (K := K) (incB K F s))) (hZ : ∀ φ, φ ∈ Z ↔ φ s = 0)
    (hZc : (Z.card : ℤ) = (poleDiv (K := K) (incB K F s)).deg) (hφ0 : φ0 ∈ Z) (hEZ : E ⊆ Z)
    (hφ0E : φ0 ∉ E) (hEc : E.card = genusFK K F) (hNS : IsNS K F E) (hm : 2 * genusFK K F ≤ Z.card) :
    ∃ r : ℕ, ∃ D : NuData K F (1 + r), ∃ c : Fin r → (Rfin K F →ₐ[K] K),
      D.Hn = poleDiv (K := K) (incB K F s) ∧ insert φ0 (Finset.univ.image c) = Z \ E ∧
      ∀ y : SymRing K (Rfin K F) (1 + r) →ₐ[K] K, ptSet y = Z \ E → y D.good ≠ 0 ∧ D.nuF y = E := by
  have hA : φ0 ∈ Z \ E := Finset.mem_sdiff.2 ⟨hφ0, hφ0E⟩
  have hEle := Finset.card_le_card hEZ
  have hAc : (Z \ E).card + genusFK K F = Z.card := by
    rw [Finset.card_sdiff_of_subset hEZ, hEc]; omega
  obtain ⟨r, hr⟩ : ∃ r, (Z \ E).card = 1 + r :=
    ⟨(Z \ E).card - 1, by have := Finset.card_pos.2 ⟨φ0, hA⟩; omega⟩
  have hdeg : Places.Divisor.deg (poleDiv (K := K) (incB K F s)) = ((1 + r + genusFK K F : ℕ) : ℤ) := by
    rw [← hZc]
    exact_mod_cast (by omega : Z.card = 1 + r + genusFK K F)
  obtain ⟨D, hD, hrole⟩ := exists_role (d := 1 + r) (by omega) (isInf_poleDiv _) le_sup_right hdeg hs0 hex
    hZ (by omega) Finset.sdiff_subset hr (by rw [Finset.sdiff_sdiff_eq_self hEZ]; exact hNS)
  obtain ⟨c, -, hc⟩ := exists_enum (d := r) ((Z \ E).erase φ0) (by rw [Finset.card_erase_of_mem hA, hr]; omega)
  refine ⟨r, D, c, hD, ?_, fun y hy => ?_⟩
  · have e1 : Finset.univ.image c = (Z \ E).erase φ0 := by
      ext φ
      rw [Finset.mem_image, hc φ]
      simp only [Finset.mem_univ, true_and]
    rw [e1, Finset.insert_erase hA]
  · obtain ⟨h1, h2⟩ := hrole y hy
    exact ⟨h1, by rw [h2, Finset.sdiff_sdiff_eq_self hEZ]⟩

variable {r : ℕ} (D : NuData K F (1 + r)) (c : Fin r → (Rfin K F →ₐ[K] K))

/-- The basic function of a piece: `good` at `Q + c`. -/
noncomputable def pieceF : Rfin K F :=
  padMap (phi1 (k := K) (B := Rfin K F)) c rfl D.good

theorem apply_pieceF (Q : Rfin K F →ₐ[K] K) : Q (pieceF D c) = padPt phi1 c rfl Q D.good := by
  rw [pieceF, ← comp_padMap, AlgHom.comp_apply]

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

theorem mem_contFinB (j : ℕ) (w : HeightOneSpectrum (Rfin (kbar Fq Ω) (Fbar Fq F Ω)))
    (a : Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    a ∈ (contFinB Fq F Ω hk j w).asIdeal ↔ finR Fq F Ω j a ∈ w.asIdeal := by
  rw [asIdeal_contFinB, Ideal.mem_comap]

theorem mem_contInfB (j : ℕ) (w : HeightOneSpectrum (Rinf (kbar Fq Ω) (Fbar Fq F Ω)))
    (a : Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    a ∈ (contInfB Fq F Ω hk j w).asIdeal ↔ infR Fq F Ω j a ∈ w.asIdeal := by
  rw [asIdeal_contInfB, Ideal.mem_comap]

end Cont

end RamanujanPetersson.JacFrob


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
/-- **Degree 1 at large levels** (finite places). -/
theorem degOne_fin (w : HeightOneSpectrum (Rfin (kbar Fq Ω) (Fbar Fq F Ω))) :
    ∃ M0, ∀ M, M0 ≤ M → Places.deg (Lc Fq Ω (lev M)) (contFinB Fq F Ω hk M w) = 1 := by
  classical
  haveI : Fintype (Rfin (Lc Fq Ω (lev 0)) (Fc Fq F Ω (lev 0)) ⧸ (contFinB Fq F Ω hk 0 w).asIdeal) :=
    Fintype.ofFinite _
  choose r hr using fun x : Rfin (Lc Fq Ω (lev 0)) (Fc Fq F Ω (lev 0)) ⧸ (contFinB Fq F Ω hk 0 w).asIdeal =>
    Ideal.Quotient.mk_surjective x
  choose cst hcst using fun x => exists_const_of_isAlgClosed (L := kbar Fq Ω) w (finR Fq F Ω 0 (r x))
  choose J hJ using fun x => exists_lev_of_mem_kbar (cst x).2
  refine ⟨Finset.univ.sup J, fun M hM => ?_⟩
  haveI : Fact (lev 0 ∣ lev M) := ⟨lev_dvd_lev (Nat.zero_le M)⟩
  letI := algFin (isConstExt_pair Fq F Ω hk (n := lev 0) (N := lev M))
  have hbase : ∀ a : Rfin (Lc Fq Ω (lev 0)) (Fc Fq F Ω (lev 0)), ∃ l : Lc Fq Ω (lev M),
      algebraMap _ (Rfin (Lc Fq Ω (lev M)) (Fc Fq F Ω (lev M))) a -
        algebraMap (Lc Fq Ω (lev M)) (Rfin (Lc Fq Ω (lev M)) (Fc Fq F Ω (lev M))) l ∈
          (contFinB Fq F Ω hk M w).asIdeal := by
    intro a
    let x := Ideal.Quotient.mk (contFinB Fq F Ω hk 0 w).asIdeal a
    have hxM : J x ≤ M := le_trans (Finset.le_sup (Finset.mem_univ x)) hM
    refine ⟨⟨(cst x : Ω), Lc_le (lev_dvd_lev hxM) (hJ x)⟩, ?_⟩
    rw [mem_contFinB Fq F Ω hk, RingHom.map_sub, finR_pair Fq F Ω hk, finR_algebraMap_L Fq F Ω M _ (cst x) rfl]
    have h1 : a - r x ∈ (contFinB Fq F Ω hk 0 w).asIdeal := by
      rw [← Ideal.Quotient.eq]; exact (hr x).symm
    rw [mem_contFinB Fq F Ω hk, RingHom.map_sub] at h1
    have h2 := w.asIdeal.add_mem h1 (hcst x)
    rwa [sub_add_sub_cancel] at h2
  exact deg_eq_one_of_const _ (const_of_base_fin (isConstExt_pair Fq F Ω hk (n := lev 0) (N := lev M)) _ hbase)

include hk in
/-- **Degree 1 at large levels** (places over `∞`). -/
theorem degOne_inf (w : HeightOneSpectrum (Rinf (kbar Fq Ω) (Fbar Fq F Ω))) :
    ∃ M0, ∀ M, M0 ≤ M → Places.deg (Lc Fq Ω (lev M)) (contInfB Fq F Ω hk M w) = 1 := by
  classical
  haveI : Fintype (Rinf (Lc Fq Ω (lev 0)) (Fc Fq F Ω (lev 0)) ⧸ (contInfB Fq F Ω hk 0 w).asIdeal) :=
    Fintype.ofFinite _
  choose r hr using fun x : Rinf (Lc Fq Ω (lev 0)) (Fc Fq F Ω (lev 0)) ⧸ (contInfB Fq F Ω hk 0 w).asIdeal =>
    Ideal.Quotient.mk_surjective x
  choose cst hcst using fun x => exists_const_of_isAlgClosed (L := kbar Fq Ω) w (infR Fq F Ω 0 (r x))
  choose J hJ using fun x => exists_lev_of_mem_kbar (cst x).2
  refine ⟨Finset.univ.sup J, fun M hM => ?_⟩
  haveI : Fact (lev 0 ∣ lev M) := ⟨lev_dvd_lev (Nat.zero_le M)⟩
  letI := algInf (isConstExt_pair Fq F Ω hk (n := lev 0) (N := lev M))
  have hbase : ∀ a : Rinf (Lc Fq Ω (lev 0)) (Fc Fq F Ω (lev 0)), ∃ l : Lc Fq Ω (lev M),
      algebraMap _ (Rinf (Lc Fq Ω (lev M)) (Fc Fq F Ω (lev M))) a -
        algebraMap (Lc Fq Ω (lev M)) (Rinf (Lc Fq Ω (lev M)) (Fc Fq F Ω (lev M))) l ∈
          (contInfB Fq F Ω hk M w).asIdeal := by
    intro a
    let x := Ideal.Quotient.mk (contInfB Fq F Ω hk 0 w).asIdeal a
    have hxM : J x ≤ M := le_trans (Finset.le_sup (Finset.mem_univ x)) hM
    refine ⟨⟨(cst x : Ω), Lc_le (lev_dvd_lev hxM) (hJ x)⟩, ?_⟩
    rw [mem_contInfB Fq F Ω hk, RingHom.map_sub, infR_pair Fq F Ω hk, infR_algebraMap_L Fq F Ω M _ (cst x) rfl]
    have h1 : a - r x ∈ (contInfB Fq F Ω hk 0 w).asIdeal := by
      rw [← Ideal.Quotient.eq]; exact (hr x).symm
    rw [mem_contInfB Fq F Ω hk, RingHom.map_sub] at h1
    have h2 := w.asIdeal.add_mem h1 (hcst x)
    rwa [sub_add_sub_cancel] at h2
  exact deg_eq_one_of_const _ (const_of_base_inf (isConstExt_pair Fq F Ω hk (n := lev 0) (N := lev M)) _ hbase)

end DegOne

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_EtLin_RelC2 =====
section

/-!
# S4-EtLin, RelC2: `h1LshEquiv`, `Λ`-linearly

`h1LshEquiv_smul`, `h1LshEquivL`: `H¹(P¹, j_! G) ≃ₗ[Λ] H1c(ρ_G, ⊤, I)` (underlying map `h1LshEquiv`).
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

theorem h1LshEquiv_smul (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) (r : Λ) (x : H Λ ((lsh j Λ).obj G) 1) :
    h1LshEquiv j K hG S hS hη (r • x) = r • h1LshEquiv j K hG S hS hη x := by
  show Phi j K hG (Hiso Λ (lshIso j G) 1 (r • x)) = r • Phi j K hG (Hiso Λ (lshIso j G) 1 x)
  rw [← Phi_smul]
  exact congrArg (Phi j K hG) (Ext.smul_comp x _ (add_zero 1) r)

/-- `h1LshEquiv`, `Λ`-linearly: `H¹(P¹, j_! G) ≃ₗ[Λ] H1c(ρ_G, ⊤, I)`. -/
def h1LshEquivL (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j) (hη : P1.genPt k ∈ Set.range j) :
    H Λ ((lsh j Λ).obj G) 1 ≃ₗ[Λ]
    CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  (h1LshEquiv j K hG S hS hη).toLinearEquiv (h1LshEquiv_smul j K hG S hS hη)

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_GOS_B_Cot3 =====
section

/-!
# S4-GOS-B, part Cot3: degree of the conorm and the abstract Riemann-Hurwitz formula

* `degD_con`: if `Σ_{Q | P} e_Q deg Q = n deg P` for every `P`, then `deg (con D) = n deg D`;
* **`riemannHurwitz_data`**: `2 g_L - 2 ℓ_L(0) = n (2 g_K - 2 ℓ_K(0)) + deg d`.
-/

set_option autoImplicit false

noncomputable section

open WithZero RamanujanPetersson.RR

namespace RamanujanPetersson.GOS

variable {Fq K L ιK ιL : Type*} [Field Fq] [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
  [Algebra K L]

namespace Cotrace

variable {dK : Data Fq K ιK} {dL : Data Fq L ιL} (c : Cotrace dK dL)

variable [IsScalarTower Fq K L] [Fintype Fq]

/-- **Riemann-Hurwitz, abstract form.** -/
theorem riemannHurwitz_data (hK : dK.Axioms) (hL : dL.Axioms) {n : ℤ}
    (hdeg : ∀ P, ∑ Q ∈ (c.fib_finite P).toFinset, (c.e Q : ℤ) * dL.deg Q = n * dK.deg P) :
    2 * (dL.genus : ℤ) - 2 * dL.ell 0 = n * (2 * (dK.genus : ℤ) - 2 * dK.ell 0) + dL.degD c.d := by
  obtain ⟨W, hW⟩ := dK.exists_isCanonical hK
  have h1 := dL.degD_canonical hL (c.isCanonical_con hW)
  rw [dL.degD_add, c.degD_con hdeg, dK.degD_canonical hK hW] at h1
  rw [← h1]

end Cotrace

end RamanujanPetersson.GOS

end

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

include p hl hΛ hg hL hMl hM in
/-- **FOV-LINE for `L_ψ(P₀(T) + z₁·Q₁(T) + z₂·Q₂(T)) ⊗ pr_T^* M`** along every line `g` with
`g^* z_i = a_i + s·b_i` (instances (a), (b)). -/
theorem fovLine_famFn (P₀ Q₁ Q₂ : K[X]) (z₁ z₂ : Γ(S, ⊤)) (a₁ b₁ a₂ b₂ : K)
    (h₁ : g.appTop.hom z₁ = γA K[X] (C a₁ + X * C b₁)) (h₂ : g.appTop.hom z₂ = γA K[X] (C a₂ + X * C b₂)) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ ((pull g Λ).obj ((((A1.cpt K).baseChange gS).Rshriek Λ 1).obj
      (famSh Fq K Λ ψ gS (famFn K gS P₀ Q₁ Q₂ z₁ z₂) M))) 0) :=
  fovLine_fam Fq K Λ ψ p l hl m hΛ gS g hg hL M hMl hM _ _ _
    (lineMap_famFn K gS g hg P₀ Q₁ Q₂ z₁ z₂ a₁ b₁ a₂ b₂ h₁ h₂)

end Line

end RamanujanPetersson.EtOrth

end

end


