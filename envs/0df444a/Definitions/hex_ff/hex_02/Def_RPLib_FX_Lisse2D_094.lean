-- Prove2me | Definitions.hex_ff.hex_02.Def_RPLib_FX_Lisse2D_094
-- name    : RPLib_FX_Lisse2D_094
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:09:09.692469+00:00
-- url     : https://prove2.me/theorems/ff028266-1d2b-5b7f-80ed-c1bbc7d1f847
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 094
-- statement:
--   File 094 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
--   * `S4.Def_RP_Cone_ResTr`: S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation
--   * `S4.Def_RP_EtCompact_RelPhi`: S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`
--   * `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Cone_TwNorm`: S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation
--   * `S4.Def_RP_Lefschetz_ZFin3`: S4-Lefschetz, L6z (3): `Z¹(π₁^geo, Λ[Gf])` and `Z¹(π₁^geo ∩ I_s, Λ[Gf])` are finite
--   * `S4.Def_RP_EtPi1Geo_Asm3`: S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology
--   * `S4.Def_RP_EtOrth_LpsiT`: S4-EtOrth, part 17 (COUNT, C8): `L_ψ(f)` over `k[X]` is the pullback of `L_ψ(f)` over `R_fin`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_b3.hex_78.Def_RPLib_FX_Lisse2D_089
import Definitions.hex_87.hex_6f.Def_RPLib_FX_Lisse2D_090
import Definitions.hex_e1.hex_43.Def_RPLib_FX_Lisse2D_091

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 094

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
* `S4.Def_RP_Cone_ResTr`: S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation
* `S4.Def_RP_EtCompact_RelPhi`: S4-EtCompact, O9c assembly A4: the map `Φ : H¹(P¹, j_! G) → H¹_c(π₁, {I_b}; G_η̄)`
* `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Cone_TwNorm`: S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation
* `S4.Def_RP_Lefschetz_ZFin3`: S4-Lefschetz, L6z (3): `Z¹(π₁^geo, Λ[Gf])` and `Z¹(π₁^geo ∩ I_s, Λ[Gf])` are finite
* `S4.Def_RP_EtPi1Geo_Asm3`: S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology
* `S4.Def_RP_EtOrth_LpsiT`: S4-EtOrth, part 17 (COUNT, C8): `L_ψ(f)` over `k[X]` is the pullback of `L_ψ(f)` over `R_fin`
-/

set_option autoImplicit false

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

/-! ### `Pic` -/

theorem actPic_mk (τ : L ≃ₐ[Fq] L) (D : Divisor L F') :
    actPic h τ (QuotientAddGroup.mk D) = (QuotientAddGroup.mk (actD h τ D) : Pic L F') := rfl

theorem actPic_conormPic (τ : L ≃ₐ[Fq] L) (x : Pic Fq F) : actPic h τ (conormPic h x) = conormPic h x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [conormPic_mk, actPic_mk, actD_conorm]

/-- **Fixed classes descend** (Hilbert 90 for `F' / F` and `Br(Fq) = 0`). -/
theorem exists_conormPic_eq (hk : constField Fq F = ⊥) (x' : Pic L F') (hx : actPic h (frobL Fq L) x' = x') :
    ∃ x, conormPic h x = x' := by
  obtain ⟨D', rfl⟩ := QuotientAddGroup.mk_surjective x'
  rw [actPic_mk, QuotientAddGroup.eq] at hx
  obtain ⟨g, hg, hgD⟩ := (mem_princ L F').1 hx
  have hstep : actD h (frobL Fq L) D' = D' - div g := by
    rw [hgD]
    abel
  have hiter : ∀ n : ℕ, actD h (frobL Fq L ^ n) D' = D' - div (pnorm (frobF h) g n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, actD_one, pnorm_zero, div_one' L F', sub_zero]
    | succ n ih =>
      rw [pow_succ', actD_mul, ih, map_sub, hstep, ← div_frobF, pnorm_succ,
        Places.div_mul hg ((_root_.map_ne_zero (frobF h)).2 (pnorm_ne_zero (frobF h) hg n))]
      abel
  have hN0 : pnorm (frobF h) g (Module.finrank Fq L) ≠ 0 := pnorm_ne_zero _ hg _
  have hN : (div (pnorm (frobF h) g (Module.finrank Fq L)) : Divisor L F') = 0 := by
    have e := hiter (Module.finrank Fq L)
    rw [frobL_pow_finrank, actD_one] at e
    exact sub_eq_self.1 e.symm
  -- the norm `N = N_{F'/F}(g)` lies in `F`, has divisor `0`, hence is a constant of `Fq`
  have hNfix : frobF h (pnorm (frobF h) g (Module.finrank Fq L)) = pnorm (frobF h) g (Module.finrank Fq L) :=
    pnorm_fixed (frobF h) (frobF_pow h) hg
  obtain ⟨f0, hf0⟩ := RingHom.mem_range.1
    (mem_range_of_forall_gal h.linearIndependent h.span _ (gal_fixed_of_frob h hNfix))
  have hf00 : f0 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf0
    exact hN0 hf0.symm
  have hdf0 : (div f0 : Divisor Fq F) = 0 := by
    apply conorm_injective h
    rw [conorm_div, hf0, hN, map_zero]
  have hm := (Places.div_eq_zero_iff Fq F hf00).1 hdf0
  rw [hk, IntermediateField.mem_bot] at hm
  obtain ⟨a0, ha0⟩ := hm
  have hNa : pnorm (frobF h) g (Module.finrank Fq L) = algebraMap L F' (algebraMap Fq L a0) := by
    rw [← hf0, ← ha0, ← IsScalarTower.algebraMap_apply Fq F F', IsScalarTower.algebraMap_apply Fq L F']
  have hk0 := finrank_pos' Fq L
  have hz : pnorm (frobL Fq L) (0 : L) (Module.finrank Fq L) = 0 := by
    rw [pnorm]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hk0) (by simp)
  obtain ⟨b, hb⟩ := exists_pnorm_frob_eq Fq L a0
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hN0
    rw [hNa, ← hb]
    erw [hz]
    rw [map_zero]
  have hb' : algebraMap L F' b ≠ 0 := (_root_.map_ne_zero _).2 hb0
  have hw : pnorm (frobF h) (g / algebraMap L F' b) (Module.finrank Fq L) = 1 := by
    rw [div_eq_mul_inv, pnorm_mul, pnorm_inv, pnorm_frobF_algebraMap h]
    erw [hb]
    rw [← hNa, mul_inv_cancel₀ hN0]
  obtain ⟨e, he, hwe⟩ := hilbert90_cyclic (frobF h) (orderOf_frobF h) hk0 hw
  have hσe : frobF h e ≠ 0 := (_root_.map_ne_zero _).2 he
  have hg' : g = frobF h e / e * algebraMap L F' b := by
    rw [← hwe]
    field_simp
  have hdivg : (div g : Divisor L F') = actD h (frobL Fq L) (div e) - div e := by
    rw [hg', Places.div_mul (div_ne_zero hσe he) hb', Places.div_div hσe he, div_frobF,
      div_algebraMap_L (F' := F') hb0, add_zero]
  have hfixD : actD h (frobL Fq L) (D' + div e) = D' + div e := by
    rw [map_add, hstep, hdivg]
    abel
  obtain ⟨D, hD⟩ := exists_conorm_eq h _ (actD_forall_of_frob h hfixD)
  refine ⟨QuotientAddGroup.mk D, ?_⟩
  rw [conormPic_mk, hD, QuotientAddGroup.eq]
  refine (mem_princ L F').2 ⟨e⁻¹, inv_ne_zero he, ?_⟩
  rw [div_inv' L he]
  abel

end Descent

end RamanujanPetersson.PicDescent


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

theorem actPic_one (x : Pic L F') : actPic h 1 x = x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [actPic_mk, actD_one]

theorem actPic_pow (τ : L ≃ₐ[Fq] L) (k : ℕ) (x : Pic L F') : actPic h (τ ^ k) x = (actPic h τ)^[k] x := by
  induction k generalizing x with
  | zero => rw [pow_zero, actPic_one, Function.iterate_zero_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← ih, pow_succ]
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [actPic_mk, actPic_mk, actPic_mk, actD_mul]

end Generic

section Levels

/-! ### Inclusions `F_n → F_N` -/

/-! ### Wrappers -/

section Pair

end Pair

/-! ### Transitivity and the identity -/

/-! ### Frobenius compatibility -/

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

variable (K F) in
/-- The (finitely many) infinite places. -/
noncomputable def infPl : Finset (HeightOneSpectrum (Places.Rinf K F)) := Set.finite_univ.toFinset

theorem mem_infPl (P : HeightOneSpectrum (Places.Rinf K F)) : P ∈ infPl K F := by
  simp [infPl]

variable [IsAlgClosed K]

namespace NuData

variable {d : ℕ} (D : NuData K F d)

/-- `H_w = H + (w)_∞`. -/
noncomputable def Hw (w : Places.Rfin K F) : Places.Divisor K F := D.H + poleDiv (K := K) (incB K F w)

/-- `L_w = L(H_w) ∩ B`. -/
noncomputable abbrev Lw (w : Places.Rfin K F) : Submodule K (Places.Rfin K F) := Linf K F (D.Hw w)

/-- `L'_w = L(H_w - Hn) ∩ B`. -/
noncomputable abbrev Lp (w : Places.Rfin K F) : Submodule K (Places.Rfin K F) :=
  Linf K F (D.Hw w - D.Hn)

/-- A basis of `L'_w`. -/
noncomputable def α (w : Places.Rfin K F) : Basis (Fin (finrank K (D.Lp w))) K (D.Lp w) :=
  finBasisSub (D.Lp w) (finiteDimensional_Linf _) rfl

theorem hhL (w : Places.Rfin K F) : ∀ l, ∀ y ∈ D.Lp w, D.h l * y ∈ D.Lw w := fun l y hy => by
  have := mul_mem_Linf (D.h_mem l) hy
  have e : D.Hn + (D.Hw w - D.Hn) = D.Hw w := by abel
  rwa [e] at this

theorem he (w : Places.Rfin K F) : ∀ i, D.e i ∈ D.Lw w := fun i =>
  Linf_mono (le_add_of_nonneg_right le_sup_right) (D.e_mem i)

theorem hw (w : Places.Rfin K F) : ∀ i, w * D.e i ∈ D.Lw w := fun i => by
  have := mul_mem_Linf (mem_Linf_poleDiv w) (D.e_mem i)
  rwa [add_comm] at this

/-- The functional `lam P'` applied to the kernel vector. -/
noncomputable def lamS (P' : HeightOneSpectrum (Places.Rinf K F)) : SymRing K (Places.Rfin K F) d :=
  ∑ l, D.lam P' (fun j => if l = j then 1 else 0) • kerVec K D.χ D.h l

/-- The section `s = Σ_l y(c_l) h_l` at the point `y`. -/
noncomputable def sec (y : SymRing K (Places.Rfin K F) d →ₐ[K] K) : Places.Rfin K F :=
  secAt (kerVec K D.χ D.h) D.h y

theorem sec_symPt (a : Fin d → (Places.Rfin K F →ₐ[K] K)) : D.sec (symPt a) = sPt a D.χ D.h := rfl

theorem sec_eq (y : SymRing K (Places.Rfin K F) d →ₐ[K] K) : D.sec y = sPt (liftTuple y) D.χ D.h := by
  have := D.sec_symPt (liftTuple y)
  rwa [symPt_liftTuple] at this

theorem sec_mem (y : SymRing K (Places.Rfin K F) d →ₐ[K] K) :
    D.sec y ∈ Linf K F (D.Hn) :=
  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (D.h_mem l)

theorem lamS_apply (y : SymRing K (Places.Rfin K F) d →ₐ[K] K) (P' : HeightOneSpectrum (Places.Rinf K F)) :
    y (D.lamS P') = D.lam P' (fun l => y (kerVec K D.χ D.h l)) := by
  rw [lamS, LinearMap.pi_apply_eq_sum_univ (D.lam P')]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem apply_sec (y : SymRing K (Places.Rfin K F) d →ₐ[K] K) (i : Fin d) : liftTuple y i (D.sec y) = 0 := by
  rw [sec_eq]; exact apply_sPt _ _ _ i

end NuData

end Good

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

open Classical in
/-- The negation `ν(A) = Z(s_A) \ A` at a point `y = A` of `Sym^d`, as a finset. -/
noncomputable def nuF (D : NuData K F d) (y : SymRing K (Places.Rfin K F) d →ₐ[K] K) :
    Finset (Places.Rfin K F →ₐ[K] K) :=
  zeroFin (k := K) (D.sec y) \ ptSet y

variable {D : NuData K F d} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

open Classical in
theorem disjoint_nuF (D : NuData K F d) (y : SymRing K (Places.Rfin K F) d →ₐ[K] K) :
    Disjoint (ptSet y) (D.nuF y) :=
  Finset.disjoint_sdiff

end NuData

section Step

namespace NuData

end NuData

end Step

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_Proper =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**

Route AJ (NOTES, session 6 decision): the Abel-Jacobi map `ajX1 P0 : X1 = Sym¹ X ⟶ J` (AJCo) gives
`Φ_n : X1^n ⟶ J`, `(Q_1, …, Q_n) ↦ Σ ([Q_i] - [P0])` (products in `Over (Spec K)`, hom-group law of `J`).
* `exists_inl`, `exists_plc`, `exists_chartPt`: every place of `F` is the center of a `K`-point of a chart of `X1`;
* `X1O`, `ιO`, `ajO P0 : X1O ⟶ J`, `exists_kX1`: every `ajK P0 Q` is the image of a `K`-point of `X1`;
* `PP n = X1^n` (`isProper_PP`), `PhiN P0 n : PP n ⟶ J`, `exists_pt`: the value `Σ ajCls P0 (t i)` is attained;
* `surjective_PhiN`: `Φ_g` is surjective (closed image, contains every closed point by `exists_eff_rep`, `J` Jacobson);
* **`isProper_Jac : IsProper (Jac K F).hom`** (`UniversallyClosed.of_comp_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Proper

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- Every place is finite on some chart synonym `SynF K F c`. -/
theorem exists_inl (Q : Place K F) :
    ∃ c : K, ∃ P : HeightOneSpectrum (Rfin K (SynF K F c)), synPlace c Q = Sum.inl P := by
  have key : ∀ c : K, 1 ≤ placeVal Q (algebraMap K[X] F X - algebraMap K F c) →
      ∃ P : HeightOneSpectrum (Rfin K (SynF K F c)), synPlace c Q = Sum.inl P := by
    intro c hc
    rcases h : synPlace c Q with P | Q'
    · exact ⟨P, rfl⟩
    · exfalso
      have h1 := one_lt_placeVal_inr_x (K := K) (F := SynF K F c) Q'
      rw [synAlg_X, ← h, placeVal_synPlace, JacSym.uc, map_inv₀] at h1
      have hne : placeVal Q (algebraMap K[X] F X - algebraMap K F c) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le zero_lt_one hc)
      have h2 := le_mul_of_one_le_left' (b := placeVal Q (algebraMap K[X] F X - algebraMap K F c))
        (a := (placeVal Q (algebraMap K[X] F X - algebraMap K F c))⁻¹) hc
      rw [mul_inv_cancel₀ hne] at h2
      exact absurd h1 (not_lt.2 h2)
  by_cases hx : 1 ≤ placeVal Q (algebraMap K[X] F X)
  · exact ⟨0, key 0 (by rw [map_zero, sub_zero]; exact hx)⟩
  · refine ⟨1, key 1 ?_⟩
    have hlt : placeVal Q (algebraMap K[X] F X) < placeVal Q (algebraMap K F 1) := by
      rw [map_one, Valuation.map_one]; exact lt_of_not_ge hx
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_one, Valuation.map_one]

end Proper

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_Cone_ResTr =====
section

/-!
# S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation

* `inclU_restrict`, `exists_valuation_transport` (L3): if `τ` is the restriction of `g` to a normal level `L`, the
  place of `L` under `g • Q` is the transport of the place under `Q`, and `v_{gQ}(τ b) = v_Q(b)`.
* `norm_conj` (L4, one level): a generator normalised at `(L, Q)` conjugates by `x` (fixing `ζ_N`) to a generator
  normalised at `(L, x • Q)`.
* `NormAll`, `normAll_conj` (L4, S3 chart): the same at all constant levels `M ⊔ K(𝔽_{p^(e k)})`, `k₀ ∣ k`.
* `chi_eq_of_norm` (L5): two generators normalised at the same prime have the same value under every locally
  constant hom `Γ_H → ℤ/N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Transport

end Transport

section Conj

end Conj

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p]
variable (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **(L5)** Two generators normalised at the same boundary prime have the same value under every locally constant
hom `χ : Γ_H → ℤ/N`. -/
theorem chi_eq_of_norm {N : ℕ} [NeZero N] {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    (Γ : Subgroup (Pi1 (Places.Rfin Fq F) F)) (hζΓ : ∀ σ ∈ Γ, σ ζN = ζN)
    (hΓ : ∀ σ, σ ∈ Γ ↔ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ∧
      σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    {Q : Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))}
    (hQ : IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q)
    (J : Subgroup (Pi1 (Places.Rfin Fq F) F)) (hJΓ : J ≤ Γ) (τ τ' : J) {k₀ k₀' : ℕ} (hk₀ : 0 < k₀)
    (hk₀' : 0 < k₀') (hn : NormAll p e hζN M Q J τ k₀) (hn' : NormAll p e hζN M Q J τ' k₀')
    (χ : Γ → ZMod N) (hχc : IsLocallyConstant χ) (hχ : ∀ σ σ', χ (σ * σ') = χ σ + χ σ') :
    χ ⟨τ, hJΓ τ.2⟩ = χ ⟨τ', hJΓ τ'.2⟩ := by
  obtain ⟨α, hαr, hαχ⟩ := exists_kchar_eq hζN hζΓ χ hχc hχ
  have hfixx : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (p ^ e),
      σ ∈ (IntermediateField.restrict hMU).fixingSubgroup →
      σ ((α : maxUnram (Places.Rfin Fq F) F) ^ N) = (α : maxUnram (Places.Rfin Fq F) F) ^ N := by
    intro σ hσg hσM
    exact (mem_rad _ _ α).1 hαr σ ((hΓ σ).2 ⟨by rw [hq]; exact hσg, hσM⟩)
  obtain ⟨k1, hk1, hx1⟩ := exists_sup_constLevel_of_fixed he hMU hfixx
  obtain ⟨m, hm_def⟩ : ∃ m, m = k₀ * k₀' * k1 := ⟨_, rfl⟩
  have hm : 0 < m := hm_def ▸ Nat.mul_pos (Nat.mul_pos hk₀ hk₀') hk1
  have hdvd0 : k₀ ∣ m := ⟨k₀' * k1, by rw [hm_def]; ring⟩
  have hdvd0' : k₀' ∣ m := ⟨k₀ * k1, by rw [hm_def]; ring⟩
  have hdvd1 : k1 ∣ m := ⟨k₀ * k₀', by rw [hm_def]; ring⟩
  have hLM : M ⊔ constLevel F p (e * m) ∈ unramSet (Places.Rfin Fq F) F :=
    sup_mem_unramSet (Places.Rfin Fq F) F hM (constLevel_mem_unramSet (Places.Rfin Fq F) (Nat.mul_pos he hm))
  have hLU : M ⊔ constLevel F p (e * m) ≤ maxUnram (Places.Rfin Fq F) F := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hLM
  have hFDL : FiniteDimensional F ↥(M ⊔ constLevel F p (e * m)) := hLM.1
  have : IsGalois F ↥(M ⊔ constLevel F p (e * m)) := hLM.2.1
  have hDedI : IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))) :=
    integralClosure.isDedekindDomain (A := Places.Rinf Fq F) (K := F) (L := ↥(M ⊔ constLevel F p (e * m)))
  have hFracI : IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m)))
      ↥(M ⊔ constLevel F p (e * m)) :=
    integralClosure.isFractionRing_of_finite_extension (A := Places.Rinf Fq F) F _
  have hxL : (((α : maxUnram (Places.Rfin Fq F) F) ^ N : maxUnram (Places.Rfin Fq F) F) :
      AlgebraicClosure F) ∈ M ⊔ constLevel F p (e * m) :=
    sup_le_sup_left (constLevel_le_of_dvd (Nat.mul_pos he hm) (Nat.mul_dvd_mul_left e hdvd1)) M hx1
  let b : ↥(M ⊔ constLevel F p (e * m)) := ⟨_, hxL⟩
  let v : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))) :=
    ⟨Q.comap (inclU (Places.Rinf Fq F) hLU), Ideal.IsPrime.comap _ (hK := hQ.1), comap_inclU_ne_bot hLU hQ⟩
  have h1 := @hn m hm hdvd0 hLU hDedI hFracI v rfl α b (Subtype.ext rfl)
  have h2 := @hn' m hm hdvd0' hLU hDedI hFracI v rfl α b (Subtype.ext rfl)
  rw [← hαχ, ← hαχ]
  show kchar hζN (Γ := J) α τ = kchar hζN (Γ := J) α τ'
  rw [h1, h2]

end S3

end

end Residue
end RamanujanPetersson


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

/-- **`Φ e := Φ₀ s`** for any `s` with `[pbSES s] = e`. -/
def Phi (e : H Λ (bdSC j G).X₁ 1) : CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  relD j (Classical.choose (exists_extClass_eq e)) K hG

end RamanujanPetersson.EtCompact.RelDat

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

theorem uE_symm_val (x : maxUnram (Rfin Fq K) K) :
    (((uE Fq K E hE).symm x : maxUnram (Rfin (Kc Fq E) E) E) : AlgebraicClosure E) =
      (ιE K E).symm (x : AlgebraicClosure K) := rfl

/-! ### The chart of `K` over `∞` in terms of `O_∞(𝔽_q)` -/

end ChartE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ValGen

end ValGen

section EqVal

end EqVal

section CongrVal

end CongrVal

section ChartGen

end ChartGen

section ChartE2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

/-- Step 3 of `thetaE_val`: the argument is `uE⁻¹ x`. -/
theorem uE_symm_eq (x : maxUnram (Rfin Fq K) K) :
    (IntermediateField.equivOfEq (maxUnram_rfin_Kc Fq E)).symm
      ((jE Fq[X] K E hE).symm (eExt hE ((IntermediateField.equivOfEq (maxUnram_rfin Fq K).symm).symm x))) =
      (uE Fq K E hE).symm x := by
  apply Subtype.ext
  rw [equivOfEq_symm_val, jE_symm_val, eExt_val, equivOfEq_symm_val, uE_symm_val]

/-- Step 5 of `thetaE_val`: the inner value. -/
theorem thetaE_val_v (σ : Pi1 (Rfin (Kc Fq E) E) E) (x : maxUnram (Rfin Fq K) K) :
    ((pi1CongrEquiv (maxUnram_rfin_Kc Fq E) σ ((jE Fq[X] K E hE).symm
        (eExt hE ((IntermediateField.equivOfEq (maxUnram_rfin Fq K).symm).symm x))) : maxUnram Fq[X] E) :
          AlgebraicClosure E) =
      ((σ ((uE Fq K E hE).symm x) : maxUnram (Rfin (Kc Fq E) E) E) : AlgebraicClosure E) := by
  rw [thetaE_val_i, uE_symm_eq]

/-! ### The chart of `E` over `∞` -/

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwNorm =====
section

/-!
# S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation

The twisted forms of `kchar_conj`, `norm_conj`, `normAll_conj` and `chi_eq_of_norm` (`Def_RP_Cone_ResTr`): if `x`
acts on `ζ_N` by `x ζ_N = ζ_N ^ w` (e.g. a Frobenius lift, `w = q`), then conjugating a normalised generator by `x`
gives a generator `w`-normalised at `x • Q` (`NormAllTw`), and a `w`-normalised generator has `w` times the
`χ`-value of a normalised one at the same prime (`chi_eq_of_normTw`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section ConjTw

end ConjTw

section Conj

end Conj

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p]
variable (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Twisted (L5)**: a `w`-normalised generator has `w` times the `χ`-value of a normalised generator at the same
boundary prime, for every locally constant hom `χ : Γ_H → ℤ/N`. -/
theorem chi_eq_of_normTw {N : ℕ} [NeZero N] {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    (Γ : Subgroup (Pi1 (Places.Rfin Fq F) F)) (hζΓ : ∀ σ ∈ Γ, σ ζN = ζN)
    (hΓ : ∀ σ, σ ∈ Γ ↔ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ∧
      σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    {Q : Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))}
    (hQ : IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q)
    (J : Subgroup (Pi1 (Places.Rfin Fq F) F)) (hJΓ : J ≤ Γ) (τ τ' : J) {k₀ k₀' : ℕ} (hk₀ : 0 < k₀)
    (hk₀' : 0 < k₀') {w : ZMod N} (hn : NormAllTw p e hζN M Q J τ k₀ w) (hn' : NormAll p e hζN M Q J τ' k₀')
    (χ : Γ → ZMod N) (hχc : IsLocallyConstant χ) (hχ : ∀ σ σ', χ (σ * σ') = χ σ + χ σ') :
    χ ⟨τ, hJΓ τ.2⟩ = w * χ ⟨τ', hJΓ τ'.2⟩ := by
  obtain ⟨α, hαr, hαχ⟩ := exists_kchar_eq hζN hζΓ χ hχc hχ
  have hfixx : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (p ^ e),
      σ ∈ (IntermediateField.restrict hMU).fixingSubgroup →
      σ ((α : maxUnram (Places.Rfin Fq F) F) ^ N) = (α : maxUnram (Places.Rfin Fq F) F) ^ N := by
    intro σ hσg hσM
    exact (mem_rad _ _ α).1 hαr σ ((hΓ σ).2 ⟨by rw [hq]; exact hσg, hσM⟩)
  obtain ⟨k1, hk1, hx1⟩ := exists_sup_constLevel_of_fixed he hMU hfixx
  obtain ⟨m, hm_def⟩ : ∃ m, m = k₀ * k₀' * k1 := ⟨_, rfl⟩
  have hm : 0 < m := hm_def ▸ Nat.mul_pos (Nat.mul_pos hk₀ hk₀') hk1
  have hdvd0 : k₀ ∣ m := ⟨k₀' * k1, by rw [hm_def]; ring⟩
  have hdvd0' : k₀' ∣ m := ⟨k₀ * k1, by rw [hm_def]; ring⟩
  have hdvd1 : k1 ∣ m := ⟨k₀ * k₀', by rw [hm_def]; ring⟩
  have hLM : M ⊔ constLevel F p (e * m) ∈ unramSet (Places.Rfin Fq F) F :=
    sup_mem_unramSet (Places.Rfin Fq F) F hM (constLevel_mem_unramSet (Places.Rfin Fq F) (Nat.mul_pos he hm))
  have hLU : M ⊔ constLevel F p (e * m) ≤ maxUnram (Places.Rfin Fq F) F := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hLM
  have hFDL : FiniteDimensional F ↥(M ⊔ constLevel F p (e * m)) := hLM.1
  have : IsGalois F ↥(M ⊔ constLevel F p (e * m)) := hLM.2.1
  have hDedI : IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))) :=
    integralClosure.isDedekindDomain (A := Places.Rinf Fq F) (K := F) (L := ↥(M ⊔ constLevel F p (e * m)))
  have hFracI : IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m)))
      ↥(M ⊔ constLevel F p (e * m)) :=
    integralClosure.isFractionRing_of_finite_extension (A := Places.Rinf Fq F) F _
  have hxL : (((α : maxUnram (Places.Rfin Fq F) F) ^ N : maxUnram (Places.Rfin Fq F) F) :
      AlgebraicClosure F) ∈ M ⊔ constLevel F p (e * m) :=
    sup_le_sup_left (constLevel_le_of_dvd (Nat.mul_pos he hm) (Nat.mul_dvd_mul_left e hdvd1)) M hx1
  let b : ↥(M ⊔ constLevel F p (e * m)) := ⟨_, hxL⟩
  let v : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))) :=
    ⟨Q.comap (inclU (Places.Rinf Fq F) hLU), Ideal.IsPrime.comap _ (hK := hQ.1), comap_inclU_ne_bot hLU hQ⟩
  have h1 := @hn m hm hdvd0 hLU hDedI hFracI v rfl α b (Subtype.ext rfl)
  have h2 := @hn' m hm hdvd0' hLU hDedI hFracI v rfl α b (Subtype.ext rfl)
  rw [← hαχ, ← hαχ]
  show kchar hζN (Γ := J) α τ = w * kchar hζN (Γ := J) α τ'
  rw [h1, h2]

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ZFin3 =====
section

/-!
# S4-Lefschetz, L6z (3): `Z¹(π₁^geo, Λ[Gf])` and `Z¹(π₁^geo ∩ I_s, Λ[Gf])` are finite

For `π : π₁(U) → Gf` cut out by a finite unramified `M` (`ker π = Gal(K_U/M)`), `Λ = ℤ/l^n`:
* `finite_homLC_cover`: `Hom_lc(π₁^geo ∩ range thetaE, Λ)` is finite: pull back along `thetaE` to `π₁^geo` of the
  cover `E` over its constant field (`finite_homLC_geo` there).
* `finite_Z1_regRep_geo`: `Z¹(π₁^geo, Λ[Gf])` is finite (`finite_Z1_regRep` with `K = π₁^geo ∩ ker π`).
* `finite_Z1_regRep_inertia`: `Z¹(π₁^geo ∩ I_s, Λ[Gf])` is finite (`finite_Z1_regRep` with the normalised tame
  generators of `exists_norm_tau_fin` at the cover points `cosQA`; no `PicDiv` needed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a Residue PerfectCx

section Cover

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **`Z¹(π₁^geo ∩ I_s, ℤ/l^n[Gf])` is finite** for `π` cut out by a finite unramified `M`. -/
theorem finite_Z1_regRep_inertia [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    (l n : ℕ) [Fact l.Prime] {N : ℕ} [NeZero N] (hN : N = l ^ n)
    (hlq : ¬ l ∣ Fintype.card Fq)
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (s : BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K)) :
    Module.Finite (ZMod N)
      (Z1 (regRep (ZMod N) π) (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s)) := by
  classical
  have hNF : (N : K) ≠ 0 := by
    rw [hN]
    exact cast_ne_zero_of_not_dvd hq he hlq n
  obtain ⟨ζN, hζN, hζNg⟩ := exists_zeta_geo hq he hNF
  let _ : Fintype (CosT π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia) := Fintype.ofFinite _
  have hP : ∀ s, IsBdryPrime (Rfin Fq K) K (Rinf Fq K) ((bdryInf Fq K).P s) := fun s =>
    (bdryData_B _ _ _ _ _).1 ((bdryInf Fq K).mem s)
  have hcov : ∀ Q, IsBdryPrime (Rfin Fq K) K (Rinf Fq K) Q →
      ∃ s, ∃ g ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), Q = g • (bdryInf Fq K).P s := fun Q hQ =>
    (bdryInf Fq K).cover Q ((bdryData_B _ _ _ _ Q).2 hQ)
  have hI : ∀ s, (bdryInf Fq K).inertia s = Inert ((bdryInf Fq K).P s) := fun _ => rfl
  obtain ⟨-, -, τ, hT, -, -⟩ := exists_norm_tau_fin hq he hNF hζN hζNg hM hMU π hπM
    (cosQA π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia (bdryInf Fq K).P)
    (cosQA_bdry π _ _ _ hP) (cosQA_cover π _ _ _ hπM hcov hI)
    (cosQA_disj_S3 hq he hMU π hπM _ hP (bdryInf Fq K).disj _ hI)
    (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ π.ker) (memΓH_S3 hMU hπM)
    (jt_le π _ _ _ (fun _ hQ => inertia_le_geo_S3 hq he hQ) hP)
  obtain ⟨θ, -, -, -, -, hθ⟩ := hT (cosB π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia s)
  have hfin := finite_homLC_of_gen _ N _ θ hθ
  have := finite_Z1_regRep π (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) _
    (jt_base_iff π _ _ _ hI (ile_S3 hq he _ hP _ hI) s) hfin
  exact Module.Finite.of_finite

end Cover

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Asm3 =====
section

/-!
# S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology

For every representation `ρ` of `π₁(R_fin, 𝔽_q(T))` over any commutative ring `Λ`:
* **`h0A1 ρ : H0 (ρ ∘ φ) ⊤ ≃ₗ[Λ] curveH0 q ρ`**,
* **`h1cA1 ρ : H1c (ρ ∘ φ) ⊤ (b ↦ inertP1 FK (chartA1 k) b) ≃ₗ[Λ] curveH1c q ρ (bdryInf 𝔽_q 𝔽_q(T))`**
  (transport along `cmpR` with the inertia at `∞` matched by `hI_A1`, then the conjugation `h1cConj` onto the
  inertia family of `bdryInf`),
* **`h2cA1 ρ : H2c (ρ ∘ φ) ⊤ ≃ₗ[Λ] curveH2c q ρ`**,
with `φ = phiG = subtype ∘ cmpR` and `q = #𝔽_q`; naturality in `ρ`: **`h0A1_mapH0`**, **`h1cA1_mapH1c`**, and
`h2cA1_mk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section Asm3

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) M)

/-- **A5-CMP, `H¹_c`**: the cone over the inertia at `∞` of the chart `chartA1 k` matches the curve `H¹_c` of
`𝔽_q(T)` over `∞`. -/
def h1cA1 : H1c (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK))
      (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1) ≃ₗ[Λ]
    curveH1c (Fintype.card Fq) ρ (bdryInf Fq (RatFunc Fq)) :=
  (h1cTr ρ (phiG p Fq k FK) (eTop p Fq k FK) (he_A1 p Fq k FK) (bdA1 p Fq k FK)
    (fun _ => inertiaP (primeA1 p Fq k FK)) (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1)
    (hI_A1 p Fq k FK)).trans
  (h1cConj ρ (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (gamInf p Fq k FK)
    (fun _ => inertiaP (primeA1 p Fq k FK)) (bdryInf Fq (RatFunc Fq)).inertia (hJ_A1 p Fq k FK))

end Asm3

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtOrth_LpsiT =====
section

/-!
# S4-EtOrth, part 17 (COUNT, C8): `L_ψ(f)` over `k[X]` is the pullback of `L_ψ(f)` over `R_fin`

For `k` algebraically closed and algebraic over `𝔽_q`, `f₀ ∈ 𝔽_q[X]` and `f_R` its image in `R_fin`,
**`lpsi_phiG`**: `lpsi_{k[X]}(f₀) = lpsi_{R_fin}(f_R) ∘ phiG` (from `asVal_rA1`), hence (S4-EtPi1Geo `h1cA1`)
**`subsingleton_h1c_kX`**: `H¹_c(π₁(A¹_k), L_ψ(f₀)) = 0` as soon as the curve `H¹_c` over `𝔽_q` vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert

section T

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

include p in
/-- Transport of `H¹_c = 0` from the curve over `𝔽_q` to `π₁(A¹_k)`. -/
theorem subsingleton_h1c_kX (f0 : Fq[X]) (fR : Rfin Fq (RatFunc Fq))
    (hf : algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) fR = algebraMap Fq[X] (RatFunc Fq) f0)
    {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
    (h : Subsingleton (curveH1c (Fintype.card Fq) (lpsi Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) ψ fR)
      (bdryInf Fq (RatFunc Fq)))) :
    Subsingleton (H1c (lpsi Fq k[X] FK ψ (f0.map (algebraMap Fq k))) (⊤ : Subgroup (Pi1 k[X] FK))
      (fun b : EtCompact.RelDat.Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1)) := by
  rw [lpsi_phiG p Fq k FK f0 fR hf ψ]
  exact (h1cA1 p Fq k FK _).toEquiv.subsingleton

end T

end RamanujanPetersson.EtOrth

end

end


