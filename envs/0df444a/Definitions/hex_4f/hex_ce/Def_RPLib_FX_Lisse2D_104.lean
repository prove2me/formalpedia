-- Prove2me | Definitions.hex_4f.hex_ce.Def_RPLib_FX_Lisse2D_104
-- name    : RPLib_FX_Lisse2D_104
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:24:23.205473+00:00
-- url     : https://prove2.me/theorems/4fce288c-4af0-5d57-97ed-61e04782e11a
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 104
-- statement:
--   File 104 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
--   * `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
--   * `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
--   * `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
--   * `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
--   * `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
--   * `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
--   * `S4.Def_RP_ThetaCube_Cst`: S4-ThetaCube, file Cst (D-C1, part 3): constants and values of `phiX f` at `K`-points
--   * `S4.Def_RP_EtCompact_RelIso2`: S4-EtCompact, O9c assembly A7g (RelIso2): lifting lemmas for surjectivity
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--   * `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
--   * `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
--   * `S4.Def_RP_Lefschetz_ResK`: S4-Lefschetz, L3 (i): the residue hypothesis of the total cone, with its Frobenius twist
--   * `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
--   * `S4.Def_RP_Lefschetz_PDiv5`: S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels
--   * `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_40.hex_0a.Def_RPLib_FX_Lisse2D_100
import Definitions.hex_ff.hex_1c.Def_RPLib_FX_Lisse2D_101

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 104

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
* `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
* `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
* `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
* `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
* `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
* `S4.Def_RP_ThetaCube_Cst`: S4-ThetaCube, file Cst (D-C1, part 3): constants and values of `phiX f` at `K`-points
* `S4.Def_RP_EtCompact_RelIso2`: S4-EtCompact, O9c assembly A7g (RelIso2): lifting lemmas for surjectivity
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
* `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
* `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
* `S4.Def_RP_Lefschetz_ResK`: S4-Lefschetz, L3 (i): the residue hypothesis of the total cone, with its Frobenius twist
* `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
* `S4.Def_RP_Lefschetz_PDiv5`: S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels
* `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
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

/-- `dim Ω(D) = ℓ(W - D)`. -/
theorem iota_eq_ell (hd : d.Axioms) {W : ι →₀ ℤ} (hW : d.IsCanonical W) (D : ι →₀ ℤ) :
    d.iota D = d.ell (W - D) := by
  obtain ⟨ω, hω, hWω⟩ := hW
  rw [← finrank_Omega hd, ← map_LD_eq_Omega hd hω hWω D, ell]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (d.wsmulL_injective hω) _)).symm

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_PicDescent_E1 =====
section

/-!
# S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools

* `hos_ext_ord`, `place_ext_ord`: a place is determined by its order function (and its side);
* `ringHom_ext_of_constExt`: a ring map out of `F' = L ⊗ F` is determined on `F` and on `L`;
* for `n ∣ N` (instance `Fact (n ∣ N)`): `Lc_le`, `Fc_le`, the inclusion algebras `L_n → L_N`, `F_n → F_N`,
  `L_n → F_N` with their towers, `pbLL : PowerBasis L_n L_N`, and
  **`isConstExt_pair hk : RR.IsConstExt L_n F_n L_N F_N (pbLL ..).basis`** (`F_N / F_n` is again a constant
  field extension, so all of parts C and D apply to it);
* Frobenius bookkeeping: `frobL_LL_apply` (`x ↦ x ^ (q ^ n)`), `frobL_pow_apply`, `frobL_algebraMap_LL`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section ExtTools

end ExtTools

section Pair

end Pair

section PairFF

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable {n N : ℕ} [NeZero n] [NeZero N] [Fact (n ∣ N)]

/-- **`F_N / F_n` is a constant field extension** (for `n ∣ N`). -/
theorem isConstExt_pair (hk : constField Fq F = ⊥) :
    RR.IsConstExt (Lc Fq Ω n) (Fc Fq F Ω n) (Lc Fq Ω N) (Fc Fq F Ω N) (pbLL Fq Ω n N).basis :=
  isConstExt (pbLL Fq Ω n N) (constField_Fc Fq F Ω hk n) (finrank_pair Fq F Ω hk) (hx_pair Fq F Ω)

end PairFF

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

/-- A basis of `L_w` indexed by `Fin a ⊕ Fin N`. -/
noncomputable def β (w : Places.Rfin K F) : Basis (Fin (finrank K (D.Lp w)) ⊕ Fin (d + genusFK K F)) K (D.Lw w) :=
  (finBasisSub (D.Lw w) (finiteDimensional_Linf _) (D.finrank_Lw w)).reindex finSumFinEquiv.symm

end NuData

end Good

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_SecA =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)

* `ord_add_eq_of_lt'`: strict ultrametric equality for `Place.ord`.
* `cnt_eq_ord`: `cnt` at `ptP φ` is the order of `incB`.
* `exists_cnt_eq_one`: a uniformizer at a closed point; `finite_zero`: finitely many zeros.
* `exists_avoid`: prime avoidance: an element vanishing at `φ0` but at no point of a finite `S ∌ φ0`.
* **`exists_simple`**: for every closed point `φ0` of `Rfin` there is `g ≠ 0` with `φ0 g = 0` and only simple
  zeros (`g = t + μ (t·t + w·w·w)`, `t` a uniformizer at `φ0`, `w` vanishing at `φ0` but not at the other zeros of `t`,
  `μ` generic for the fibres of `(t·t + w·w·w)/t`, which has a simple zero at `φ0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecA

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

/-- **A function with only simple zeros through a given closed point.** -/
theorem exists_simple (φ0 : Rfin K F →ₐ[K] K) :
    ∃ g : Rfin K F, g ≠ 0 ∧ φ0 g = 0 ∧ ∀ φ, Places.cnt (ptP φ) g ≤ 1 := by
  obtain ⟨t, ht0, ht1⟩ := exists_cnt_eq_one φ0
  have hφ0t : φ0 t = 0 := mem_ptP.1 ((cnt_ne_zero_iff _ ht0).1 (by omega))
  have hfin := finite_zero ht0
  obtain ⟨w, hw0, hwS⟩ := exists_avoid φ0 (hfin.toFinset.erase φ0) (Finset.notMem_erase φ0 _)
  set P0 : Place K F := Sum.inl (ptP φ0) with hP0
  set T := incB K F t with hT
  have hT0 : T ≠ 0 := incB_ne_zero ht0
  have hT1 : P0.ord T = 1 := (cnt_eq_ord φ0 ht0).symm.trans (by exact_mod_cast ht1)
  set v : Rfin K F := t * t + w * w * w with hv
  set V := incB K F v with hV
  have hVe : V = T * T + incB K F w * incB K F w * incB K F w := by rw [hV, hv, map_add, map_mul, map_mul, map_mul]
  have hTT : P0.ord (T * T) = 2 := by
    have := PlacesK.Place.ord_mul P0 hT0 hT0
    omega
  have hV2 : P0.ord V = 2 := by
    by_cases hw : w = 0
    · have e : V = T * T := by rw [hVe, hw, map_zero, mul_zero, add_zero]
      rw [e]
      exact hTT
    · have hW0 : incB K F w ≠ 0 := incB_ne_zero hw
      have hW1 : 1 ≤ P0.ord (incB K F w) := by
        have h0 : (Places.cnt (ptP φ0) w : ℤ) = P0.ord (incB K F w) := cnt_eq_ord φ0 hw
        have := (cnt_ne_zero_iff (ptP φ0) hw).2 (mem_ptP.2 hw0)
        omega
      have h3a := PlacesK.Place.ord_mul P0 hW0 hW0
      have h3 := PlacesK.Place.ord_mul P0 (mul_ne_zero hW0 hW0) hW0
      rw [hVe, ord_add_eq_of_lt' P0 (mul_ne_zero hT0 hT0) (mul_ne_zero (mul_ne_zero hW0 hW0) hW0) (by omega)]
      exact hTT
  have hV0 : V ≠ 0 := by
    intro e
    rw [e, ord_zero'] at hV2
    omega
  set h := V / T with hh
  have hh0 : h ≠ 0 := div_ne_zero hV0 hT0
  have e1 : h * T = V := div_mul_cancel₀ _ hT0
  have hh1 : P0.ord h = 1 := by
    have := PlacesK.Place.ord_mul P0 hh0 hT0
    rw [e1, hV2, hT1] at this
    omega
  obtain ⟨B, hB⟩ := exists_fib_le_one hh1
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset (insert 0 (B.image fun b : K => -b⁻¹))
  have hμ0 : μ ≠ 0 := fun e => hμ (e ▸ Finset.mem_insert_self _ _)
  have hμB : -μ⁻¹ ∉ B := fun e => hμ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨-μ⁻¹, e, by
    simp⟩))
  have hc0 : algebraMap K F μ ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).2 hμ0
  set g : Rfin K F := t + algebraMap K (Rfin K F) μ * v with hg
  have hG : incB K F g = T + algebraMap K F μ * V := by
    rw [hg, map_add, map_mul, AlgHom.commutes]
  have e2 : algebraMap K F μ * algebraMap K F μ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hμ0, map_one]
  have eG : incB K F g = T * (algebraMap K F μ * (h - algebraMap K F (-μ⁻¹))) := by
    rw [hG, map_neg]
    linear_combination (-(algebraMap K F μ)) * e1 + (-T) * e2
  have hcV : P0.ord (algebraMap K F μ * V) = 2 := by
    have := PlacesK.Place.ord_mul P0 hc0 hV0
    rw [ord_algebraMap_K P0 hμ0, hV2] at this
    omega
  have hG1 : P0.ord (incB K F g) = 1 := by
    rw [hG, ord_add_eq_of_lt' P0 hT0 (mul_ne_zero hc0 hV0) (by omega), hT1]
  have hG0 : incB K F g ≠ 0 := by
    intro e
    rw [e, ord_zero'] at hG1
    omega
  have hg0 : g ≠ 0 := by
    rintro e
    exact hG0 (by rw [e, map_zero])
  refine ⟨g, hg0, ?_, fun φ => ?_⟩
  · simp [hg, hv, hφ0t, hw0]
  have hcnt := cnt_eq_ord φ hg0
  by_cases hφ : φ = φ0
  · rw [hφ] at hcnt ⊢
    have : (Places.cnt (ptP φ0) g : ℤ) = 1 := hcnt.trans hG1
    omega
  by_cases hφt : φ t = 0
  · have hφS : φ ∈ hfin.toFinset.erase φ0 := Finset.mem_erase.2 ⟨hφ, hfin.mem_toFinset.2 hφt⟩
    have hφw := hwS φ hφS
    have hφg : φ g ≠ 0 := by
      simp [hg, hv, hφt, hμ0, hφw]
    have : Places.cnt (ptP φ) g = 0 := by
      by_contra hne
      exact hφg (mem_ptP.1 ((cnt_ne_zero_iff _ hg0).1 hne))
    omega
  · have htc : Places.cnt (ptP φ) t = 0 := by
      by_contra hne
      exact hφt (mem_ptP.1 ((cnt_ne_zero_iff _ ht0).1 hne))
    have hTφ : Places.Place.ord (Sum.inl (ptP φ) : Place K F) T = 0 := by
      have := cnt_eq_ord φ ht0
      rw [htc, Nat.cast_zero] at this
      exact this.symm
    have hm : h - algebraMap K F (-μ⁻¹) ≠ 0 := by
      intro e
      apply hG0
      rw [eG, e, mul_zero, mul_zero]
    have hle := hB (-μ⁻¹) hμB (Sum.inl (ptP φ))
    rw [eG, PlacesK.Place.ord_mul _ hT0 (mul_ne_zero hc0 hm), PlacesK.Place.ord_mul _ hc0 hm,
      ord_algebraMap_K _ hμ0, hTφ] at hcnt
    omega

end SecA

end RamanujanPetersson.JacComplete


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

/-- **Four pairwise disjoint nonspecial `g`-sets** in any pool `T` with `5g ≤ #T + 1`. -/
theorem exists_four_nonspecial (T : Finset (Places.Rfin K F →ₐ[K] K)) (hT : 5 * genusFK K F ≤ T.card + 1) :
    ∃ a b E c : Finset (Places.Rfin K F →ₐ[K] K), a ⊆ T ∧ b ⊆ T ∧ E ⊆ T ∧ c ⊆ T ∧
      a.card = genusFK K F ∧ b.card = genusFK K F ∧ E.card = genusFK K F ∧ c.card = genusFK K F ∧
      Disjoint a b ∧ Disjoint a E ∧ Disjoint a c ∧ Disjoint b E ∧ Disjoint b c ∧ Disjoint E c ∧
      IsNS K F a ∧ IsNS K F b ∧ IsNS K F E ∧ IsNS K F c := by
  obtain ⟨a, ha, -, hac, haN⟩ := exists_nonspecial_avoid T ∅ (by rw [Finset.card_empty]; omega)
  obtain ⟨b, hb, hba, hbc, hbN⟩ := exists_nonspecial_avoid T a (by omega)
  obtain ⟨E, hE, hEab, hEc, hEN⟩ := exists_nonspecial_avoid T (a ∪ b)
    (by have := Finset.card_union_le a b; omega)
  obtain ⟨c, hc, hcabE, hcc, hcN⟩ := exists_nonspecial_avoid T (a ∪ b ∪ E)
    (by have := Finset.card_union_le (a ∪ b) E; have := Finset.card_union_le a b; omega)
  simp only [Finset.disjoint_union_right] at hEab hcabE
  exact ⟨a, b, E, c, ha, hb, hE, hc, hac, hbc, hEc, hcc, hba.symm, hEab.1.symm, hcabE.1.1.symm,
    hEab.2.symm, hcabE.1.2.symm, hcabE.2.symm, haN, hbN, hEN, hcN⟩

end GenNS

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_ThetaSquare_Stab =====
section

/-!
# Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)

* `ell_add_single_le`: `ℓ(D + P) ≤ ℓ(D) + 1`;
* `card_le_ell`, `exists_ell_zero`, `exists_ell_one`: for `deg B = 0` and `ℓ(B) = 0` there is a `g`-set `C` of
  distinct points with `ℓ(B + Zdiv C) = 1` (greedy choice, as in `JacLaw_GenNS`, twisted by `B`);
* `exists_eq_of_ell_one`: if `ℓ(D) = 1`, the class of `D` contains exactly one effective divisor;
* **`mem_PrincK_of_stab`**: if `deg B = 0` and `Zdiv S + B` is equivalent to an effective divisor for every
  `(g-1)`-set `S`, then `B` is principal (each point `P` of `C` lies on the unique effective `D'' ~ B + Zdiv C`,
  so `D'' = Zdiv C`).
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

section Stab

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- Greedy step, twisted by `B` (`deg B = 0`, `ℓ(B) = 0`): `i`-sets `C` with `ℓ(B + Zdiv C) = 0` for `i < g`. -/
theorem exists_ell_zero (B : Places.Divisor K F) (hB : ellFK K F B = 0) (hd : B.deg = 0) :
    ∀ i, i + 1 ≤ genusFK K F →
      ∃ C : Finset (Rfin K F →ₐ[K] K), C.card = i ∧ ellFK K F (B + Zdiv C) = 0 := by
  obtain ⟨T, hT, -⟩ := JacComplete.exists_pool (K := K) (F := F) 1 one_ne_zero (2 * genusFK K F)
  intro i
  induction i with
  | zero => intro _; exact ⟨∅, Finset.card_empty, by rw [Zdiv_empty, add_zero, hB]⟩
  | succ i ih =>
    intro hi
    obtain ⟨C, hCc, hC0⟩ := ih (by omega)
    by_contra hne
    have hbad : ∀ φ ∈ T \ C, 1 ≤ ellFK K F (B + Zdiv C + Finsupp.single (Sum.inl (ptP φ)) 1) := by
      intro φ hφ
      have hφC : φ ∉ C := (Finset.mem_sdiff.1 hφ).2
      by_contra h0
      exact hne ⟨insert φ C, by rw [Finset.card_insert_of_notMem hφC, hCc], by
        rw [Zdiv_insert hφC, ← add_assoc]; omega⟩
    have hge := card_le_ell (B + Zdiv C) hC0 (T \ C) hbad
    have hcard := Finset.le_card_sdiff C T
    have hdeg : (B + Zdiv C + Zdiv (T \ C)).deg = ((i + (T \ C).card : ℕ) : ℤ) := by
      rw [PlacesK.Divisor.deg_add, PlacesK.Divisor.deg_add, hd, deg_Zdiv, deg_Zdiv, hCc]; push_cast; ring
    have hrr := ellFK_eq_of_deg (constField_eq_bot' (K := K) (F := F)) (D := B + Zdiv C + Zdiv (T \ C))
      (by rw [hdeg]; push_cast; omega)
    rw [hdeg] at hrr
    push_cast at hrr
    omega

/-- A `g`-set `C` with `ℓ(B + Zdiv C) = 1`, for `deg B = 0`, `ℓ(B) = 0`, `g ≥ 1`. -/
theorem exists_ell_one (hg : 0 < genusFK K F) (B : Places.Divisor K F) (hB : ellFK K F B = 0)
    (hd : B.deg = 0) :
    ∃ C : Finset (Rfin K F →ₐ[K] K), C.card = genusFK K F ∧ ellFK K F (B + Zdiv C) = 1 := by
  obtain ⟨C, hCc, hC0⟩ := exists_ell_zero B hB hd (genusFK K F - 1) (by omega)
  obtain ⟨T, hT, -⟩ := JacComplete.exists_pool (K := K) (F := F) 1 one_ne_zero (genusFK K F)
  obtain ⟨φ, -, hφC⟩ : ∃ φ ∈ T, φ ∉ C := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun x hx => h x hx)
    omega
  refine ⟨insert φ C, by rw [Finset.card_insert_of_notMem hφC, hCc]; omega, le_antisymm ?_ ?_⟩
  · have := ell_add_single_le (B + Zdiv C) (Sum.inl (ptP φ))
    rw [Zdiv_insert hφC, ← add_assoc]
    omega
  · have := riemann_inequalityFK' (constField_eq_bot' (K := K) (F := F)) (B + Zdiv (insert φ C))
    rw [PlacesK.Divisor.deg_add, hd, deg_Zdiv, Finset.card_insert_of_notMem hφC, hCc] at this
    omega

end Stab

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

theorem plA_R1 (y : R1 F c0 →ₐ[K] K) :
    plA (idx0 c0) (y.comp (inclB c0)) = (Sum.inl (ptP (y.comp (inclR c0))) : Place K F) :=
  plA_eq_of_isCenter (idx0 c0) (isCenter_R1 c0 y)

end PlusJ

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Ord =====
section

/-!
# S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders

* `val_chart_algebraMap`: on a singleton chart, the stalk valuation at `kpt ψ0` is `≤ 1` on the chart ring
  and `< 1` exactly on `ker ψ0`;
* `ord_chart_kpt`: `ord_{kpt ψ0} h = P.ord (psiA h)` for the center `P` of `ψ0`;
* **`ord_kpt`**: `ord_{q} g = (kPl q).ord (PsiX g)`; `ord_phiX_kpt`; `ord_genericPoint_X1 = 0`;
* `isClosed_of_coheight_X1`; **`eq_of_kpt_X1`**: Weil divisors on `X1` agree if they agree at `K`-points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.JacLaw RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Ord

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Orders on a singleton chart are place orders.** -/
theorem ord_chart_kpt (c : K) (ψ0 : SymRing K (chartRing (algebraMap K[X] F X) {c}) 1 →ₐ[K] K)
    {P : Place K F} (hP : IsCenter P (ψ0.comp diag1)) (h : (cht K F (Ac K c)).functionField) :
    Scheme.ord h (kpt ψ0) = P.ord (psiA K F (Ac K c) h) := by
  classical
  have hp : Order.coheight (kpt ψ0 : cht K F (Ac K c)) = 1 := coheight_chartPt c (kpt ψ0) (JacLaw.isClosed_kpt ψ0)
  haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1)))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (smooth_chart K F c))
  haveI : UniqueFactorizationMonoid ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0)) :=
    uniqueFactorizationMonoid_stalk_of_smooth
      (Spec.map (CommRingCat.ofHom (algebraMap K (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1)))) (kpt ψ0)
  haveI : IsDiscreteValuationRing ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0)) :=
    isDiscreteValuationRing_stalk hp
  let v := (IsDiscreteValuationRing.maximalIdeal ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0))).valuation
    (cht K F (Ac K c)).functionField
  have hv := val_chart_algebraMap (F := F) c ψ0
  let e : (cht K F (Ac K c)).functionField ≃+* F :=
    RingEquiv.ofBijective (psiA K F (Ac K c)) ⟨(psiA K F (Ac K c)).injective, psiA_single_surjective c⟩
  have he : ∀ r : SymRing K (chartRing (algebraMap K[X] F X) {c}) 1,
      e.symm (rhoA K F (Ac K c) r) = algebraMap (RA K F (Ac K c)) _ r := fun r =>
    e.symm_apply_eq.mpr (psiA_algebraMap (Ac K c) r).symm
  let w : Valuation F ℤᵐ⁰ := v.comap (e.symm : F →+* (cht K F (Ac K c)).functionField)
  have hw : ∀ r : SymRing K (chartRing (algebraMap K[X] F X) {c}) 1,
      w (rhoA K F (Ac K c) r) = v (algebraMap (RA K F (Ac K c)) _ r) := fun r => by
    show v (e.symm _) = _
    rw [he]
  have hK : ∀ a : K, a ≠ 0 → w (algebraMap K F a) = 1 := by
    intro a ha
    rw [← rhoA_algebraMap c a, hw]
    refine le_antisymm (hv _).1 (not_lt.mp fun hlt => ha ?_)
    have h0 := (hv _).2.mp hlt
    rwa [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h0
  obtain ⟨ϖs, hϖs⟩ := IsDiscreteValuationRing.exists_irreducible ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0))
  have hvϖ : v (algebraMap _ (cht K F (Ac K c)).functionField ϖs) = WithZero.exp (-1 : ℤ) := by
    have h1 : (v (algebraMap _ (cht K F (Ac K c)).functionField ϖs))⁻¹ = WithZero.exp 1 :=
      (Ring.ordFrac_eq_valuation_inv (R := (cht K F (Ac K c)).presheaf.stalk (kpt ψ0)) _).symm.trans
        (Ring.ordFrac_irreducible hϖs)
    rw [WithZero.exp_neg, ← h1, inv_inv]
  have hϖ : w (e (algebraMap _ (cht K F (Ac K c)).functionField ϖs)) = WithZero.exp (-1 : ℤ) := by
    show v (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    exact hvϖ
  obtain ⟨P', hP'⟩ := exists_placeVal_eq w hK hϖ
  have hc : ∀ P'' : Place K F, placeVal P'' = w → IsCenter P'' (ψ0.comp diag1) := by
    intro P'' h''
    refine ⟨fun y => ?_, fun y => ?_⟩
    · rw [h'', ← rhoA_diag1 (Ac K c) y, hw]
      exact (hv _).1
    · rw [h'', ← rhoA_diag1 (Ac K c) y, hw, AlgHom.comp_apply]
      exact (hv _).2
  have hPP : P' = P := isCenter_unique (Finset.mem_singleton_self c) (hc P' hP') hP
  have hPw : placeVal P = w := hPP ▸ hP'
  by_cases hh : h = 0
  · subst hh
    rw [JacComplete.ord_eq_neg_log, map_zero, map_zero, WithZero.log_zero, neg_zero]
    simp only [Scheme.ord_zero, Pi.zero_apply]
  · rw [Scheme.ord_eq_iff hp hh, JacComplete.ord_eq_neg_log, hPw]
    have hvh : v h ≠ 0 := (Valuation.ne_zero_iff v).mpr hh
    have e1 : Scheme.ordHom (X := cht K F (Ac K c)) (kpt ψ0) hp h = (v h)⁻¹ :=
      Ring.ordFrac_eq_valuation_inv (R := (cht K F (Ac K c)).presheaf.stalk (kpt ψ0)) h
    have e2 : w (psiA K F (Ac K c) h) = v h := by
      show v (e.symm (e h)) = v h
      rw [e.symm_apply_apply]
    rw [e1, e2, ← WithZero.exp_eq_coe_ofAdd, WithZero.exp_neg, WithZero.exp_log hvh]

end Ord

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Slice =====
section

/-!
# S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `line_prj_self`, `line_prj_ne`: a line against the projections;
* `cval q g` (the constant `g(q)` as an element of `F`), **`cval_mem`**: it lies in `K`;
* `exists_stalk_of_ord`: nonnegative place order at `q` ⇒ regular at the point `q`;
* `zPP`, `detPP` (the determinant `det_k`), `sliceRow`;
* **`slice_detPP`**: `PsiX (fpull line (detPP ..)) = det (sliceRow ..)`; **`avoid_detPP`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Slice

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance ufd_X1O (y : (X1O K F).left) : UniqueFactorizationMonoid ((X1O K F).left.presheaf.stalk y) :=
  uniqueFactorizationMonoid_stalk_of_smooth (X1O K F).hom y

/-- Constants of `X1` are constants of `F`. -/
theorem PsiX_stalkMap_hom (b : (Spec (.of K)).presheaf.stalk ((X1O K F).hom (genericPoint (X1 K F)))) :
    PsiX K F (((X1O K F).hom.stalkMap (genericPoint (X1 K F))).hom b) ∈ Set.range (algebraMap K F) := by
  haveI hD : IsDomain (CommRingCat.of K) := inferInstanceAs (IsDomain K)
  letI : Algebra (CommRingCat.of K) (Spec (.of K)).functionField :=
    @instAlgebraCarrierFunctionFieldSpec _ hD
  haveI : IsFractionRing (CommRingCat.of K) (Spec (.of K)).functionField :=
    @functionField_isFractionRing_of_affine _ hD
  obtain ⟨c, hc⟩ := (IsFractionRing.surjective_iff_isField (R := CommRingCat.of K)).mpr (Field.toIsField K)
    (algebraMap _ (Spec (.of K)).functionField b)
  have e1 : ((X1O K F).hom.stalkMap (genericPoint (X1 K F))).hom b =
      (ffMap (X1O K F).hom).hom (algebraMap _ (Spec (.of K)).functionField b) :=
    ((ffMap_algebraMap (X1O K F).hom (genericPoint (X1 K F)) b).trans (algebraMap_generic _)).symm
  rw [e1, ← hc]
  refine ⟨c, ?_⟩
  have eι := ι_toSpecK K (algebraMap K[X] F X) 1 (A0 K)
  haveI hι : IsDominant (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K) ≫
      toSpecK K (algebraMap K[X] F X) 1) := inferInstance
  haveI hS1 : IsDominant (Spec.map (CommRingCat.ofHom
      (algebraMap K (SymRing K (chartRing (algebraMap K[X] F X) (A0 K).unop.1) 1)))) := eι ▸ hι
  have e2 := (@ffMap_comp _ _ _ (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K))
    (toSpecK K (algebraMap K[X] F X) 1) _ _ _ _ (isDominant_X1Ohom (K := K) (F := F))).symm.trans (@ffMap_congr _ _ _ _ _ _ eι _ (eι ▸ hι))
  have e2' := congrArg (fun φ => φ.hom (algebraMap (CommRingCat.of K) (Spec (.of K)).functionField c)) e2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e2'
  have e3 := ffMap_Spec_algebraMap (CommRingCat.ofHom
    (algebraMap K (SymRing K (chartRing (algebraMap K[X] F X) (A0 K).unop.1) 1))) c
  have hP : ∀ z, PsiX K F z = psiA K F (A0 K)
      ((ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K))).hom z) := fun z =>
    (show PsiX K F z = (psiA K F (A0 K)).comp
      (ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K))).hom z from rfl).trans
      (RingHom.comp_apply _ _ z)
  rw [hP]
  symm
  calc psiA K F (A0 K) ((ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K))).hom
        ((ffMap (X1O K F).hom).hom (algebraMap (CommRingCat.of K) (Spec (.of K)).functionField c)))
      = psiA K F (A0 K) (algebraMap (RA K F (A0 K)) (cht K F (A0 K)).functionField
          (algebraMap K (SymRing K (chartRing (algebraMap K[X] F X) (A0 K).unop.1) 1) c)) :=
        congrArg (psiA K F (A0 K)) (e2'.trans e3)
    _ = rhoA K F (A0 K) (algebraMap K _ c) := psiA_algebraMap _ _
    _ = algebraMap K F c := rhoA_algebraMap 0 c

variable (K F) in
/-- The value `g(q)` of a rational function at a `K`-point, as an element of `F` (junk `0` if `g` has a pole). -/
noncomputable def cval (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (g : (X1 K F).functionField) : F :=
  PsiX K F (fpull (C := (X1O K F).left) (Y := (X1O K F).left) (toUnit (X1O K F) ≫ q).left g)

/-- **Values are constants.** -/
theorem cval_mem (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (g : (X1 K F).functionField) :
    cval K F q g ∈ Set.range (algebraMap K F) := by
  unfold cval
  by_cases hreg : ∃ w : (X1O K F).left.presheaf.stalk ((toUnit (X1O K F) ≫ q).left (genericPoint (X1O K F).left)),
      algebraMap _ (X1O K F).left.functionField w = g
  · obtain ⟨w, rfl⟩ := hreg
    rw [fpull_algebraMap]
    have e : ((toUnit (X1O K F) ≫ q).left.stalkMap (genericPoint (X1O K F).left)).hom w =
        ((X1O K F).hom.stalkMap (genericPoint (X1 K F))).hom
          ((q.left.stalkMap ((X1O K F).hom (genericPoint (X1 K F)))).hom w) :=
      congrArg (fun t => t.hom w) (Scheme.Hom.stalkMap_comp (X1O K F).hom q.left _)
    exact (congrArg (fun t => PsiX K F t ∈ Set.range (algebraMap K F)) e).mpr (PsiX_stalkMap_hom _)
  · rw [fpull, dif_neg hreg, map_zero]
    exact ⟨0, map_zero _⟩

lemma toUnit_comp_apply {T : Over (Spec (.of K))} (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (x : T.left) :
    (toUnit T ≫ q).left x = q.left (IsLocalRing.closedPoint K) :=
  congrArg (fun y => q.left y) (Subsingleton.elim (α := Spec (.of K)) _ _)

end Slice

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Rank =====
section

/-!
# S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
* `ord_sub_cval_pos`: `f - f(q)` vanishes at `q` (the 2 x 2 case of `ord_slice_pos`);
* `ord_pos_sum`: sums of functions vanishing at a place vanish there;
* `comb_mem_LFK`: a `K`-combination of the `h l` whose values vanish at the points lies in `L(H - Σ pts)`;
* **`det_ne_zero_of_ker`**, `det_ne_zero_of_ker0`: the linear algebra (rank-nullity).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Rank

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

lemma cval_one (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) : cval K F q (phiX K F 1) = 1 := by
  rw [cval, map_one, fpull_one, map_one]

end Rank

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Cst =====
section

/-!
# S4-ThetaCube, file Cst (D-C1, part 3): constants and values of `phiX f` at `K`-points
* `gff_eq_toStalk`, `gff_surjective` (on `Spec` of a field), `gff_sum`;
* `PsiX_stalkMap_val`, `PsiX_fpull_kff`: `PsiX` of the constant `c` pulled back to `X1` is `algebraMap K F c`;
* `fpull_phiX_val`: `phiX f` is regular at a `K`-point `q` with `0 ≤ ord f`, with value `kff c`, `cval q (phiX f) = c`;
* **`fpull_phiX_incB`**: at `q` with `kPl q = inl (ptP φ)`, `fpull q (phiX (incB r)) = kff (φ r)`.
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

section Gff

end Gff

section Cst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- `PsiX` of the constant `c` (pulled back from `Spec K`) is `c`. -/
theorem PsiX_stalkMap_val (b : (Spec (.of K)).presheaf.stalk ((X1O K F).hom (genericPoint (X1 K F)))) (c : K)
    (hc : gff c = algebraMap _ (Spec (.of K)).functionField b) :
    PsiX K F (((X1O K F).hom.stalkMap (genericPoint (X1 K F))).hom b) = algebraMap K F c := by
  haveI hD : IsDomain (CommRingCat.of K) := inferInstanceAs (IsDomain K)
  letI : Algebra (CommRingCat.of K) (Spec (.of K)).functionField :=
    @instAlgebraCarrierFunctionFieldSpec _ hD
  have hc' : algebraMap (CommRingCat.of K) (Spec (.of K)).functionField c = algebraMap _ _ b :=
    (gff_eq_toStalk c).symm.trans hc
  have e1 : ((X1O K F).hom.stalkMap (genericPoint (X1 K F))).hom b =
      (ffMap (X1O K F).hom).hom (algebraMap _ (Spec (.of K)).functionField b) :=
    ((ffMap_algebraMap (X1O K F).hom (genericPoint (X1 K F)) b).trans (algebraMap_generic _)).symm
  rw [e1, ← hc']
  have eι := ι_toSpecK K (algebraMap K[X] F X) 1 (A0 K)
  haveI hι : IsDominant (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K) ≫
      toSpecK K (algebraMap K[X] F X) 1) := inferInstance
  haveI hS1 : IsDominant (Spec.map (CommRingCat.ofHom
      (algebraMap K (SymRing K (chartRing (algebraMap K[X] F X) (A0 K).unop.1) 1)))) := eι ▸ hι
  have e2 := (@ffMap_comp _ _ _ (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K))
    (toSpecK K (algebraMap K[X] F X) 1) _ _ _ _ (isDominant_X1Ohom (K := K) (F := F))).symm.trans
      (@ffMap_congr _ _ _ _ _ _ eι _ (eι ▸ hι))
  have e2' := congrArg (fun φ => φ.hom (algebraMap (CommRingCat.of K) (Spec (.of K)).functionField c)) e2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e2'
  have e3 := ffMap_Spec_algebraMap (CommRingCat.ofHom
    (algebraMap K (SymRing K (chartRing (algebraMap K[X] F X) (A0 K).unop.1) 1))) c
  have hP : ∀ z, PsiX K F z = psiA K F (A0 K)
      ((ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K))).hom z) := fun z =>
    (show PsiX K F z = (psiA K F (A0 K)).comp
      (ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K))).hom z from rfl).trans
      (RingHom.comp_apply _ _ z)
  rw [hP]
  calc psiA K F (A0 K) ((ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K))).hom
        ((ffMap (X1O K F).hom).hom (algebraMap (CommRingCat.of K) (Spec (.of K)).functionField c)))
      = psiA K F (A0 K) (algebraMap (RA K F (A0 K)) (cht K F (A0 K)).functionField
          (algebraMap K (SymRing K (chartRing (algebraMap K[X] F X) (A0 K).unop.1) 1) c)) :=
        congrArg (psiA K F (A0 K)) (e2'.trans e3)
    _ = rhoA K F (A0 K) (algebraMap K _ c) := psiA_algebraMap _ _
    _ = algebraMap K F c := rhoA_algebraMap 0 c

theorem PsiX_fpull_kff (c : K) : PsiX K F (fpull (toUnit (X1O K F)).left (kff c)) = algebraMap K F c := by
  have hm : (X1O K F).hom (genericPoint (X1 K F)) ∈ (⊤ : (Spec (.of K)).Opens) := trivial
  have e : gff (R := K) c = algebraMap _ (Spec (.of K)).functionField
      ((Spec (.of K)).presheaf.germ ⊤ _ hm ((Scheme.ΓSpecIso (.of K)).inv.hom c)) :=
    (Scheme.algebraMap_germ_eq_germToFunctionField (Spec (.of K)) hm _).symm
  show PsiX K F (fpull (X1O K F).hom (gff (R := K) c)) = _
  rw [e, fpull_algebraMap]
  exact PsiX_stalkMap_val _ c e

end Cst

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_EtCompact_RelIso2 =====
section

/-!
# S4-EtCompact, O9c assembly A7g (RelIso2): lifting lemmas for surjectivity

* `sq2_pre`, `toQ_one_eq_zero`, `exists_phi_sub`.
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

/-- Lifting through `h1cToH1`: every `c` agrees with some `Φ e` modulo `ker h1cToH1`. -/
theorem exists_phi_sub (hη : P1.genPt k ∈ Set.range j)
    (c : CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1)) :
    ∃ e : H Λ (bdSC j G).X₁ 1, CurveCoh.h1cToH1 (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1)
      (c - Phi j K hG e) = 0 := by
  obtain ⟨a3, ha3⟩ := (ParExt.h1ParEquiv j K hG).surjective
    ⟨CurveCoh.h1cToH1 (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) c, by
      rw [← CurveCoh.range_h1cToH1]
      exact LinearMap.mem_range_self _ c⟩
  obtain ⟨e, he⟩ := bd_exact₂ j G 1 a3 (toQ_one_eq_zero j hη a3)
  refine ⟨e, ?_⟩
  rw [map_sub, sq3, he, ha3]
  exact sub_self _

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_ShapData =====
section

/-!
# S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover

Generic part (`ShapGen`): two pro-charts with boundary data `D` (of `V`) and `D'` (of `U`), an isomorphism
`f : proChart(V) ≃+* proChart(U)` equivariant along an injective `r : π₁(U) →* π₁(V)` with `r⁻¹(Γ) = Γ_U`, and
"stabiliser in `Γ` ⇒ inertia" on `V`. Then `gπ`, `gxT` (from `D.cover`), `gJ` satisfy the three Shapiro
hypotheses `InertiaLift`, `DCover`, `DDisj` of `CurveCoh_ShapiroCone` for `H = range r`.

Concrete part (`ShapE`): `V = K`, `U = E ⊆ K_U` over `k' = Kc 𝔽_q E`, `f = chartE.symm`, `r = thetaE`:
`thetaE_mem_pi1geo_iff`, `thetaE_injective`, `stab_mem_inertia_K`, the objects `bdPiE`, `bdxE`, `bdJE` and
`shap_inertiaLift`, `shap_dCover`, `shap_dDisj`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section ShapGen

end ShapGen

section ShapE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

set_option synthInstance.maxHeartbeats 400000 in
/-- The inertia at `t` (boundary point of `E`), inside `H = range thetaE`. -/
def bdJE : BdryS (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) (Rinf (Kc Fq E) E) →
    Subgroup (thetaE Fq K E hE).range :=
  gJ (bdryInf (Kc Fq E) E) (thetaE Fq K E hE)

set_option synthInstance.maxHeartbeats 400000 in
/-- **InertiaLift** for `E ⊆ K_U`. -/
theorem shap_inertiaLift :
    InertiaLift (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range (bdryInf Fq K).inertia
      (bdJE Fq K E hE) (bdPiE Fq K E hE) (bdxE Fq K E hE) :=
  gen_inertiaLift (bdryInf Fq K) (bdryInf (Kc Fq E) E) (chartE Fq K E hE).symm (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (thetaE Fq K E hE) (fun σ x => chartE_symm_smul Fq K E hE σ x)
    (thetaE_injective Fq K E hE)

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
/-- **DCover** for `E ⊆ K_U`. -/
theorem shap_dCover :
    DCover (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range (bdryInf Fq K).inertia
      (bdPiE Fq K E hE) (bdxE Fq K E hE) :=
  gen_dCover (bdryInf Fq K) (bdryInf (Kc Fq E) E) (chartE Fq K E hE).symm (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (thetaE Fq K E hE) (fun σ x => chartE_symm_smul Fq K E hE σ x)
    (thetaE_mem_pi1geo_iff Fq K E hE) (stab_mem_inertia_K Fq K hq he)

set_option synthInstance.maxHeartbeats 400000 in
/-- **DDisj** for `E ⊆ K_U`. -/
theorem shap_dDisj :
    DDisj (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range (bdryInf Fq K).inertia
      (bdPiE Fq K E hE) (bdxE Fq K E hE) :=
  gen_dDisj (bdryInf Fq K) (bdryInf (Kc Fq E) E) (chartE Fq K E hE).symm (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (thetaE Fq K E hE) (fun σ x => chartE_symm_smul Fq K E hE σ x)
    (thetaE_injective Fq K E hE) (thetaE_mem_pi1geo_iff Fq K E hE)

end ShapE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CurveTr1 =====
section

/-!
# S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups

For a finite `E ⊆ K_U` (constant field `k' = Kc Fq E`), with `H = range thetaE ≤ π₁(U)`:

* `isOpen_range_theta`, `isOpen_range_thetaE`: `H` is open;
* `thE : π₁(E) ≃ₜ* H` (compact to Hausdorff), `eE : π₁^geo(E) ≃ₜ* Γ ∩ H` (its restriction);
* `intwE`, `intwIE`: `eE` intertwines the trivial coefficients and the boundary inertia (`bdJE`);
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section RangeOpen

end RangeOpen

section CurveTr

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

theorem intwE (N : ℕ) :
    Intw (Representation.trivial (ZMod N) (Pi1 (Rfin (Kc Fq E) E) E) (ZMod N))
      (Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)) (eE Fq K E hE) := fun _ => rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem intwIE : IntwI (bdryInf (Kc Fq E) E).inertia (bdJE Fq K E hE) (eE Fq K E hE) := by
  intro t g
  constructor
  · intro hg
    exact Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨(g : Pi1 (Rfin (Kc Fq E) E) E), hg, rfl⟩)
  · intro hg
    obtain ⟨σ, hσ, hσe⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hg)
    have hσe' : thetaE Fq K E hE σ = thetaE Fq K E hE (g : Pi1 (Rfin (Kc Fq E) E) E) := hσe
    have h2 : σ = (g : Pi1 (Rfin (Kc Fq E) E) E) := thetaE_injective Fq K E hE hσe'
    rw [← h2]
    exact hσ

end CurveTr

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CurveTr2 =====
section

/-!
# S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`

* `trace_cover_eq`: `Tr(F^m | H¹_c(E))` (true Frobenius data of `E`) equals the trace on `H¹_c(Γ ∩ H; Λ)`
  (`H = range thetaE`) with the Frobenius data `rangeElt`/`geoLift` of the Shapiro setting;
* **`trace_cover_sub`**: inside any ambient `G' = H·Γ`, `Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ))` with the true
  Frobenius data of `U` at `thetaE ψ` equals `Tr(F^m | H¹_c(E))` with the true data of `E` at `ψ`
  (stated with the trace definitions `trH1Sub` / `trH1E`).

Big intermediate statements are `private` and the headline is stated through `def`s: the olean export step
(`LibrarySuggestions` symbol frequencies) folds over the type of every public theorem, and on the unwrapped
statements of this file it ran for hours (session 16).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section BdryTr

end BdryTr

section CurveTr2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

set_option synthInstance.maxHeartbeats 400000 in
def bdryCompat_eE (ψ : Pi1 (Rfin (Kc Fq E) E) E) :
    BdryCompat (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range)
      (bdJE Fq K E hE) (thEq Fq K E hE ψ) (trueTau (bdryInf (Kc Fq E) E) ψ)
      (fun t => eE Fq K E hE (trueH (bdryInf (Kc Fq E) E) ψ t)) :=
  bdryCompat_tr (intwIE Fq K E hE) (thEq Fq K E hE) (fun _ => rfl) (trueCompat (bdryInf (Kc Fq E) E) ψ)

set_option synthInstance.maxHeartbeats 400000 in
/-- The Shapiro-side Frobenius datum of the cover is boundary-compatible (stated with `bdJE`). -/
def bdryCompat_geoLift (ψ : Pi1 (Rfin (Kc Fq E) E) E) :
    BdryCompat (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range)
      (bdJE Fq K E hE) (rangeElt (thetaE Fq K E hE) ψ) (trueTau (bdryInf (Kc Fq E) E) ψ)
      (geoLift (thetaE Fq K E hE) (thetaE_mem_pi1geo_iff Fq K E hE) (trueH (bdryInf (Kc Fq E) E) ψ)) := by
  rw [← thEq_eq_rangeElt, ← eE_eq_geoLift]
  exact bdryCompat_eE Fq K E hE ψ

end CurveTr2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ResK =====
section

/-!
# S4-Lefschetz, L3 (i): the residue hypothesis of the total cone, with its Frobenius twist

For `π` cut out by a finite unramified `M` (S3 chart, true boundary permutation): `exists_resHyp_tw` gives a
`ResHyp Λ π π₁^geo I` together with the twist clause `hTW` of `h2Equiv_frob` / `trace_h2_tot` at `ψ = φ⁻¹`,
`t = trueTau`, `h = trueH`, `c = q`, for every Frobenius lift `φ` (the first half of `h2Equiv_S3`'s proof).
`trueTw_hD` and `trueTw_ht` are the other two side conditions (`hD`, `ht`), for every `ψ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Kummer CP4a Residue PerfectCx
open scoped Pointwise Polynomial

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option maxHeartbeats 1600000 in
/-- **The total cone's residue hypothesis with the Frobenius twist** (S3 chart, `π` cut out by `M`): a `ResHyp` whose
generators satisfy `hTW` of `h2Equiv_frob` at `ψ = φ⁻¹`, `trueTau`, `trueH`, `c = q` for every Frobenius lift `φ`. -/
theorem exists_resHyp_tw {l : ℕ} [Fact l.Prime] (hl : (l : F) ≠ 0) (n : ℕ)
    (hPic : PicDivX (Places.Rfin Fq F) F (Places.Rinf Fq F) p (l ^ n))
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Places.Rfin Fq F) F)))
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (D : BdryData (Places.Rfin Fq F) F (Fintype.card Fq) (Places.Rinf Fq F) S)
    (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q)
    {Λ : Type} [CommRing Λ] (hΛ : ((l ^ n : ℕ) : Λ) = 0)
    [Fintype ((pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)).map π)]
    [∀ s, Fintype ((pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ D.inertia s).map π)] :
    ∃ H : ResHyp Λ π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia,
      ∀ φ : Pi1 (Places.Rfin Fq F) F, IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq) φ →
        ∀ s (e : Z1 (regRep Λ π) (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ D.inertia (trueTau D φ⁻¹ s))),
          (e : ↥(pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ D.inertia (trueTau D φ⁻¹ s)) →
              MonoidAlgebra Λ Gf)
            (conjSub (φ⁻¹ * (trueH D φ⁻¹ s : Pi1 (Places.Rfin Fq F) F))
              (bdry_mem (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia φ⁻¹ (trueTau D φ⁻¹)
                (trueH D φ⁻¹) (trueCompat D φ⁻¹) s) (H.sg s)) =
            (Fintype.card Fq : Λ) •
              (e : ↥(pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ D.inertia (trueTau D φ⁻¹ s)) →
                MonoidAlgebra Λ Gf) (H.sg (trueTau D φ⁻¹ s)) := by
  let _ : Fintype (CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia) := Fintype.ofFinite _
  let _ : DecidableEq (CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia) := Classical.decEq _
  have hP : ∀ s, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (D.P s) := fun s => (hDB _).1 (D.mem s)
  have hcov : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q →
      ∃ s, ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), Q = g • D.P s :=
    fun Q hQ => D.cover Q ((hDB Q).2 hQ)
  have hNF : ((l ^ n : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hl
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨D', hTWD⟩ := exists_resDat_tw hq he hNF hPic hM hMU π hπM D.P hP hcov D.disj D.inertia (fun _ => rfl)
  have hMo : ∀ m : MonoidAlgebra Λ Gf, (l ^ n) • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
  refine ⟨D'.toResHyp hΛ hπ, fun φ hφ s e => ?_⟩
  have hu := fun s => trueTau_smul D φ⁻¹ s
  have hg : IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq)
      (φ⁻¹ * (trueH D φ⁻¹ s : Pi1 (Places.Rfin Fq F) F))⁻¹ := by
    rw [mul_inv_rev, inv_inv]
    exact isFrobLift_geo_mul (inv_mem (trueH D φ⁻¹ s).2) hφ
  have hc : (φ⁻¹ * (trueH D φ⁻¹ s : Pi1 (Places.Rfin Fq F) F))⁻¹ * D'.σ s *
      (φ⁻¹ * (trueH D φ⁻¹ s : Pi1 (Places.Rfin Fq F) F)) ∈ D'.J (trueTau D φ⁻¹ s) :=
    (D'.hJ _ _).2 ⟨bdry_mem _ D.inertia φ⁻¹ (trueTau D φ⁻¹) (trueH D φ⁻¹) (trueCompat D φ⁻¹) s _ (D'.hσ s),
      by rw [map_mul, map_mul, D'.hσπ s, mul_one, map_inv, inv_mul_cancel]⟩
  have h1 := hTWD s (trueTau D φ⁻¹ s) (φ⁻¹ * (trueH D φ⁻¹ s : Pi1 (Places.Rfin Fq F) F)) hg (hu s)
    (MonoidAlgebra Λ Gf) hMo (resK π _ (D'.J (trueTau D φ⁻¹ s)) (D'.hJ (trueTau D φ⁻¹ s)) e)
    (resK_lc π _ _ _ e) (resK_add π _ _ _ e) hc
  exact h1.trans (Nat.cast_smul_eq_nsmul Λ _ _).symm

end S3

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv4 =====
section

/-!
# S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds

`picDivU`: for `K` a function field over `𝔽_q` with full constant field and `l ∤ q`, `CdOne.PicDivU (Rfin Fq K) K p l`:
every divisor `D` on the finite places of a finite `M ⊆ K_U` becomes `l`-divisible up to `div a` at some constant level
`M ⊔ constLevel K p m`. Proof: view `M` as a function field over its constant field `k'` (`PDiv3`), apply
`exists_base_fin_div` (`Pic⁰(X̄_M)` is `l`-divisible, a degree-one place at infinity absorbs the degree) and transport
places and valuations along `eBase`, `eLev`, `levEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer CdOne

section GenA

end GenA

section PicU

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- `Rfin(L_n, F_n(M)) ≃ B_{M ⊔ constLevel}` with the generic instance. -/
def eLevG {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n) :
    Rfin (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n) ≃+*
      IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n)) :=
  eIC (Rfin Fq K) _ _ (levEquiv Fq K M hqM n hn) (mem_lev_Ω Fq K M hqM n hn)

theorem coe_eLevG {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n)
    (r : Rfin (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n)) :
    (((eLevG Fq K M hqM n hn r : IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n))) : ↥(M ⊔ constLevel K p (e' * n))) :
      AlgebraicClosure K) = ((r : Fc (Kc Fq M) M (AlgebraicClosure K) n) : AlgebraicClosure K) :=
  (congrArg Subtype.val (coe_eIC (Rfin Fq K) _ _ (levEquiv Fq K M hqM n hn) (mem_lev_Ω Fq K M hqM n hn) r)).trans
    (coe_levEquiv Fq K M hqM n hn _)

theorem algebraMap_eLevG {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n)
    (r : Rfin (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n)) :
    algebraMap (IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n))) ↥(M ⊔ constLevel K p (e' * n))
      (eLevG Fq K M hqM n hn r) = levEquiv Fq K M hqM n hn
        (algebraMap (Rfin (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n))
          (Fc (Kc Fq M) M (AlgebraicClosure K) n) r) :=
  coe_eIC (Rfin Fq K) _ _ (levEquiv Fq K M hqM n hn) (mem_lev_Ω Fq K M hqM n hn) r

end PicU

section PicU2

end PicU2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv5 =====
section

/-!
# S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels

The `Rinf` side of `PDiv4` (generic-instance `IC`): `eBaseInfG : IC (Rinf Fq K) M ≃+* Rinf k' M`,
`eLevInfG : Rinf (L_n) (F_n(M)) ≃+* IC (Rinf Fq K) (M ⊔ constLevel)`, `underI_eq_contInf`; and the two transport
steps of `picDivX`: `dvd_fin_of` (finite places) and `dvd_inf_of` (places over `∞`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer CdOne

section PicX

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- `Rinf(L_n, F_n(M)) ≃ B∞_{M ⊔ constLevel}` with the generic instance. -/
def eLevInfG {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n) :
    Rinf (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n) ≃+*
      IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n)) :=
  eIC (Rinf Fq K) _ _ (levEquiv Fq K M hqM n hn) (mem_levInf_Ω Fq K M hqM n hn)

theorem coe_eLevInfG {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n)
    (r : Rinf (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n)) :
    (((eLevInfG Fq K M hqM n hn r : IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n))) :
      ↥(M ⊔ constLevel K p (e' * n))) : AlgebraicClosure K) =
      ((r : Fc (Kc Fq M) M (AlgebraicClosure K) n) : AlgebraicClosure K) :=
  (congrArg Subtype.val (coe_eIC (Rinf Fq K) _ _ (levEquiv Fq K M hqM n hn) (mem_levInf_Ω Fq K M hqM n hn) r)).trans
    (coe_levEquiv Fq K M hqM n hn _)

theorem algebraMap_eLevInfG {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n)
    (r : Rinf (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n)) :
    algebraMap (IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n))) ↥(M ⊔ constLevel K p (e' * n))
      (eLevInfG Fq K M hqM n hn r) = levEquiv Fq K M hqM n hn
        (algebraMap (Rinf (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n))
          (Fc (Kc Fq M) M (AlgebraicClosure K) n) r) :=
  coe_eIC (Rinf Fq K) _ _ (levEquiv Fq K M hqM n hn) (mem_levInf_Ω Fq K M hqM n hn) r

end PicX

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtOrth_FovLine =====
section

/-!
# S4-EtOrth, part 10: FOV-LINE

On `A^1_T × A^1_s` (`pullback (A1.toSpecK K) (A1.toSpecK K)`, first factor `T`, second `s`), for `P l ∈ K[T]` and
`M` lisse on `A^1_T` with free closed stalks of positive finite rank,
`lineSh P l M := swap^* (L_psi(P(T) + s·l(T)) ⊗ pr_T^* M)` (the FOV-REL sheaf `fovSh` over `S = A^1_T`, transported by
the swap of the product compactification). Given `LpsiLin` (COUNT, `N = 1`):
* `isZero_rshriek_zero_line`: `R^0 pr_s! lineSh = 0` (fibrewise S4-EtPD2-A `H^0_c` of a lisse sheaf on `A^1`);
* `subsingleton_hc_line`: `H^n_c(A^1 × A^1, lineSh) = 0` for `n < 2` (FOV-REL + swap);
* **`fovLine`**: `H^0_c(A^1_s, R^1 pr_s! lineSh) = 0` (LOW1).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtLeray RamanujanPetersson.EtPD2A Polynomial

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **FOV-LINE**: `H^0_c(A^1_s, R^1 pr_s! (L_psi(P(T) + s·l(T)) ⊗ pr_T^* M)) = 0` (given `LpsiLin`). -/
theorem fovLine (hL : LpsiLin K Λ ψ) (P l' : Γ(A1 K, ⊤)) (M : EtSh Λ (A1 K)) (hMl : IsLisse Λ M)
    (hM : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ r : ℕ, Nonempty (Module.Basis (Fin (r + 1)) Λ (((geomPtAt x).stalkF Λ).obj M))) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ
      ((((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).obj (lineSh Fq K Λ ψ P l' M)) 0) :=
  haveI : IsNoetherian (A1.cpt K).Z := (⟨⟩ : IsNoetherian (P1 K))
  haveI : LocallyOfFiniteType ((A1.cpt K).i ≫ (A1.cpt K).fbar) :=
    (inferInstance : LocallyOfFiniteType (𝟙 (P1 K) ≫ P1.toSpecK K))
  subsingleton_hc0_rshriek_one (A1.cpt K) (A1.cpt K) ((A1.cpt K).i ≫ (A1.cpt K).fbar)
    (fun x hx _ => good_prZ_A1 K Λ p l hl m hΛ (A1.cpt K) x hx) _
    (isZero_rshriek_zero_line Fq K Λ ψ p l hl m hΛ P l' M hMl)
    (subsingleton_hc_line Fq K Λ ψ p l hl m hΛ hL P l' M hM 1 (by norm_num))

end RamanujanPetersson.EtOrth

end

end


