-- Prove2me | Definitions.hex_40.hex_0a.Def_RPLib_FX_Lisse2D_100
-- name    : RPLib_FX_Lisse2D_100
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:21:01.34256+00:00
-- url     : https://prove2.me/theorems/400a6dff-9a29-5099-9d24-1b39c4c249fe
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 100
-- statement:
--   File 100 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacComplete_FibG`: The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)
--   * `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
--   * `S4.Def_RP_JacChunkB_Smooth`: Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`
--   * `S4.Def_RP_JacChunkB_Sep`: Group chunk B5, part 2 (unit S4-JacChunkB): `G` is separated
--   * `S4.Def_RP_JacComplete_Comm`: The Jacobian (unit S4-JacComplete), part `Comm` (L22, abstract half)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_ThetaCube_Cover`: S4-ThetaCube, file Cover (D-A, rest): the line test on `X1^n`
--   * `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
--   * `S4.Def_RP_EtCompact_RelA0a`: S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`
--   * `S4.Def_RP_EtCompact_RelIso1`: S4-EtCompact, O9c assembly A7f (RelIso1): five lemma, injectivity
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Lefschetz_BlockCov`: S4-Lefschetz, L3f2a: block data in the `Rfin` chart
--   * `S4.Def_RP_Lefschetz_BlockClose`: S4-Lefschetz, L3f3b: the alternating trace of `γ⁻¹ ∘ F^m` as a sum of block counts
--   * `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
--   * `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
--   * `S4.Def_RP_Lisse2D_Fam`: S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_a5.Def_RPLib_FX_Lisse2D_097
import Definitions.hex_ac.hex_37.Def_RPLib_FX_Lisse2D_098
import Definitions.hex_f5.hex_e7.Def_RPLib_FX_Lisse2D_099

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 100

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
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacComplete_FibG`: The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)
* `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
* `S4.Def_RP_JacChunkB_Smooth`: Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`
* `S4.Def_RP_JacChunkB_Sep`: Group chunk B5, part 2 (unit S4-JacChunkB): `G` is separated
* `S4.Def_RP_JacComplete_Comm`: The Jacobian (unit S4-JacComplete), part `Comm` (L22, abstract half)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_ThetaCube_Cover`: S4-ThetaCube, file Cover (D-A, rest): the line test on `X1^n`
* `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `S4.Def_RP_EtCompact_RelA0a`: S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`
* `S4.Def_RP_EtCompact_RelIso1`: S4-EtCompact, O9c assembly A7f (RelIso1): five lemma, injectivity
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Lefschetz_BlockCov`: S4-Lefschetz, L3f2a: block data in the `Rfin` chart
* `S4.Def_RP_Lefschetz_BlockClose`: S4-Lefschetz, L3f3b: the alternating trace of `γ⁻¹ ∘ F^m` as a sum of block counts
* `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
* `S4.Def_RP_EtOrth_FovLine`: S4-EtOrth, part 10: FOV-LINE
* `S4.Def_RP_Lisse2D_Fam`: S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise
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

/-- `Ω(D) = L(W - D) • ω` for `ω` with divisor `W`. -/
theorem map_LD_eq_Omega (hd : d.Axioms) {ω : Module.Dual Fq d.adeles} (hω : ω ≠ 0) {W : ι →₀ ℤ}
    (hW : ∀ D, ω ∈ d.Omega D ↔ D ≤ W) (D : ι →₀ ℤ) :
    (d.LD (W - D)).map (d.wsmulL ω) = d.Omega D := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact d.wsmul_mem_Omega hx ((hW W).2 le_rfl)
  · intro η hη
    obtain ⟨x, rfl⟩ := exists_eq_wsmul hd ((hW W).2 le_rfl) hη hω
    refine ⟨x, ?_, rfl⟩
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    rw [d.wsmul_mem_Omega_iff hx, hW] at hη
    rw [SetLike.mem_coe, d.mem_LD_iff_div hx, Finsupp.le_def]
    rw [Finsupp.le_def] at hη
    intro i; have := hη i
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this ⊢
    omega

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

theorem exists_isCanonicalF : ∃ W : Places.Divisor Fq F, IsCanonicalF Fq F W :=
  Data.exists_isCanonical ffData_axioms

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_PicDescent_B4 =====
section

/-!
# S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field

`Ω` any field over the finite field `Fq` (`q = #Fq`).
* `frobPow Fq Ω n`: the `n`-th power of the arithmetic (`q`-power) Frobenius, `x ↦ x ^ q ^ n`.
* `Lc Fq Ω n`: its fixed field `{x | x ^ q ^ n = x}`; finite for `n ≠ 0`; when `Ω` is algebraically closed it has
  `q ^ n` elements and `[L_n : Fq] = n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Polynomial

section Frob

end Frob

section Ext

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

section FF

variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem constField_Fc (hk : Places.constField Fq F = ⊥) (n : ℕ) [NeZero n] :
    Places.constField (Lc Fq Ω n) (Fc Fq F Ω n) = ⊥ :=
  constField_eq_bot (pbL Fq Ω n) hk (finrank_Fc Fq F Ω hk n) (hx_Fc Fq F Ω n)

end FF

end Ext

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

/-! ### `Pic` -/

/-- **Injectivity** (Hilbert 90 for `L / Fq`). -/
theorem conormPic_injective (hk : constField Fq F = ⊥) : Function.Injective (conormPic h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [conormPic_mk, QuotientAddGroup.eq_zero_iff] at hx
  obtain ⟨g, hg, hgD⟩ := (mem_princ L F').1 hx
  have hσg : frobF h g ≠ 0 := (_root_.map_ne_zero _).2 hg
  have hu0 : frobF h g / g ≠ 0 := div_ne_zero hσg hg
  have hdiv : (div (frobF h g / g) : Divisor L F') = 0 := by
    rw [Places.div_div hσg hg, div_frobF, hgD, actD_conorm, sub_self]
  obtain ⟨u, hu⟩ := exists_const_of_div_eq_zero h hk hu0 hdiv
  have hk0 := finrank_pos' Fq L
  have hnu : pnorm (frobL Fq L) u (Module.finrank Fq L) = 1 := by
    apply (algebraMap L F').injective
    rw [← pnorm_frobF_algebraMap h, hu, pnorm_div_self (frobF h) hg, frobF_pow, AlgEquiv.one_apply,
      div_self hg, map_one]
  obtain ⟨b, hb, hub⟩ := hilbert90_cyclic (frobL Fq L) (orderOf_frob Fq L) hk0 hnu
  have hb' : algebraMap L F' b ≠ 0 := (_root_.map_ne_zero _).2 hb
  have hfb : algebraMap L F' (frobL Fq L b) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hb)
  have e2 : frobF h g = algebraMap L F' u * g := by
    rw [hu]
    field_simp
  have hfix : frobF h (g / algebraMap L F' b) = g / algebraMap L F' b := by
    rw [map_div₀, frobF_algebraMap_L, e2, hub, map_div₀]
    field_simp
  obtain ⟨f, hf⟩ := RingHom.mem_range.1
    (mem_range_of_forall_gal h.linearIndependent h.span _ (gal_fixed_of_frob h hfix))
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact div_ne_zero hg hb' hf.symm
  rw [QuotientAddGroup.eq_zero_iff]
  refine (mem_princ Fq F).2 ⟨f, hf0, conorm_injective h ?_⟩
  rw [conorm_div, hf, Places.div_div hg hb', div_algebraMap_L (F' := F') hb, sub_zero, hgD]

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

theorem finrank_Lw (w : Places.Rfin K F) : finrank K (D.Lw w) = finrank K (D.Lp w) + (d + genusFK K F) := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have h1 := finrank_Linf_eq hk (D.isInf_Hw' w) (D.deg_Hw' w)
  have hdeg : Places.Divisor.deg (D.Hw w) =
      Places.Divisor.deg (D.Hw w - D.Hn) + ((d + genusFK K F : ℕ) : ℤ) := by
    rw [PlacesK.Divisor.deg_sub, D.Hn_deg]; ring
  have h2 := finrank_Linf_eq hk (D.isInf_Hw w) (by rw [hdeg]; linarith [D.deg_Hw' w])
  rw [hdeg] at h2
  zify
  push_cast at h1 h2 ⊢
  linarith

end NuData

end Good

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_FibG =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)

* `ord_zero'`, `ord_algebraMap_K`, `placeVal_eq_exp_of_ord`: small facts on `Place.ord`.
* `transcendental_of_ord_ne_zero`: a function with a nonzero order somewhere is transcendental over `K`.
* `exists_fib_le_one_gen`: for `h` with the `GenF` package, `h - μ` has only simple zeros for all but finitely many `μ`
  (fibres of the coordinate `h` of `GenF K F h`, `exists_fib_card` + `div_of_card`, transported by `ord_genPlace`).
* **`exists_fib_le_one`**: if `ord_P h = 1` for some place `P`, there is a finite `B ⊆ K` with
  `ord_R (h - μ) ≤ 1` at every place `R` for all `μ ∉ B`.
* **`exists_fib_le_one_of_pole`**: the same when `ord_P h = -1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial IntermediateField
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw

section FibG

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

section Gen

end Gen

/-- **Generic fibres through a simple zero.** -/
theorem exists_fib_le_one {h : F} {P : Place K F} (hP : P.ord h = 1) :
    ∃ B : Finset K, ∀ μ ∉ B, ∀ R : Place K F, R.ord (h - algebraMap K F μ) ≤ 1 := by
  have hh : Transcendental K h := transcendental_of_ord_ne_zero (P := P) (by omega)
  have hh0 : h ≠ 0 := fun e => hh (e ▸ isAlgebraic_zero)
  have : Fact (Transcendental K h) := ⟨hh⟩
  have : FiniteDimensional K⟮h⟯ F :=
    finiteDimensional_adjoin_of_transcendental (x := algebraMap K[X] F X) hh
  have : Algebra.IsSeparable K⟮h⟯ F :=
    isSeparable_adjoin_of_val (x := algebraMap K[X] F X) hh (placeVal P) (placeVal_eq_exp_of_ord hh0 hP)
  exact exists_fib_le_one_gen h

end FibG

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

/-- **A nonspecial `g`-set avoiding `X`** inside any pool `T` with `2g + #X ≤ #T + 1`. -/
theorem exists_nonspecial_avoid (T X : Finset (Places.Rfin K F →ₐ[K] K))
    (hT : 2 * genusFK K F + X.card ≤ T.card + 1) :
    ∃ C ⊆ T, Disjoint C X ∧ C.card = genusFK K F ∧ IsNS K F C := by
  have h := Finset.le_card_sdiff X T
  obtain ⟨C, hC, hCc, hC1⟩ := exists_nonspecial_card (T \ X) (by omega) _ le_rfl
  refine ⟨C, fun x hx => (Finset.mem_sdiff.1 (hC hx)).1,
    Finset.disjoint_left.2 fun x hx hxX => (Finset.mem_sdiff.1 (hC hx)).2 hxX, hCc,
    const_of_ellFK_eq_one (Zdiv_nonneg C) hC1⟩

end GenNS

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkB_Smooth =====
section

/-!
# Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`

* `smooth_sG`: `G` is smooth over `k` (Mathlib `smooth_of_grpObj`);
* `kptH h`: the `k`-point named by `h ∈ H`; `transitive`: right translations act transitively on `G(k)`;
* `denseRange_ι1`: the chart `ι 1 : X ⟶ G` is an open immersion with dense range;
* `mu_ι1`: on `Ω`, `μ ∘ (ι 1 × ι 1) = ι 1 ∘ m` (the group law extends the chunk law).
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

/-- `G` is smooth over `k`. -/
theorem smooth_sG : Smooth (sG C.H) := by
  haveI := C.grpObj
  exact smooth_of_grpObj (sG C.H)

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Sep =====
section

/-!
# Group chunk B5, part 2 (unit S4-JacChunkB): `G` is separated

* `grpDiv G : G ⊗ G ⟶ G`, `(a, b) ↦ a b⁻¹`, for a group object `G` of a cartesian monoidal category;
* `isPullback_diag_grp`: the diagonal of `G` is the pullback of the unit `η` along `grpDiv`;
* `isSeparated_sG`: `G → Spec k` is separated (its diagonal is a base change of the closed immersion `η`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

universe u

section General

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- `G` is separated over `k`: its diagonal is the base change of the unit section (a closed immersion) along
`(a, b) ↦ a b⁻¹`. -/
theorem isSeparated_sG : IsSeparated (sG C.H) := by
  letI := C.grpObj
  have hP := (isPullback_diag_grp C.GO).map (Over.forget (Spec (.of k)))
  have hη : IsClosedImmersion ((Over.forget (Spec (.of k))).map (MonObj.one : 𝟙_ _ ⟶ C.GO)) :=
    inferInstanceAs (IsClosedImmersion (MonObj.one : 𝟙_ _ ⟶ C.GO).left)
  have hΔ : IsClosedImmersion ((Over.forget (Spec (.of k))).map (lift (𝟙 C.GO) (𝟙 C.GO))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) hP.flip hη
  exact ⟨hΔ⟩

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_Comm =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Comm` (L22, abstract half)

`isCommMonObj_of_comm`: for any strict group chunk `C` on a geometrically reduced, integral, separated, lft `k`-scheme
(`k` algebraically closed), if the group `H` of the chunk is commutative then the group scheme `G C.H` is commutative.
`isCommMonObj_Jac_of_comm`: the same for `Jac K F`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Abstract

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- A strict group chunk with commutative `H` gives a commutative group scheme. -/
theorem isCommMonObj_of_comm (hc : ∀ a b : C.H, a * b = b * a) :
    letI := C.grpObj; IsCommMonObj C.GO := by
  letI := C.grpObj
  refine ⟨?_⟩
  refine C.hom_ext_kpt
    (by show IsReduced (pullback (sG C.H) (sG C.H)); infer_instance)
    (by show LocallyOfFiniteType (pullback.fst (sG C.H) (sG C.H) ≫ sG C.H); infer_instance) _ _ fun p => ?_
  have h1 := C.kval_mul (p ≫ (β_ C.GO C.GO).hom)
  have h2 := C.kval_mul p
  have e := congrArg Subtype.val (hc ⟨C.kval (p ≫ snd _ _), C.kval_mem _⟩ ⟨C.kval (p ≫ fst _ _), C.kval_mem _⟩)
  simp only [Subgroup.coe_mul] at e
  change C.kval ((p ≫ (β_ C.GO C.GO).hom) ≫ C.mulO) = C.kval (p ≫ C.mulO)
  rw [h1, h2, ← e, Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
    CartesianMonoidalCategory.braiding_hom_snd]

end Abstract

section Jac

end Jac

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

/-- **Conversion `Sym^n(Rfin F') → R` to `Sym^n(Rfin F) → R`** (when `N(x')` is a unit). -/
noncomputable def convSym [IsReduced R] [Algebra.FiniteType K R] (hn : n = n') :
    SymRing K (Rfin K F) n →ₐ[K] R :=
  liftPts (fun y => symPt (convPt c0 φ' hu hn y)) (convPt_normS c0 φ' hu hn)

omit hx in
theorem comp_convSym [IsReduced R] [Algebra.FiniteType K R] (hn : n = n') (y : R →ₐ[K] K) :
    y.comp (convSym c0 φ' hu hn) = symPt (convPt c0 φ' hu hn y) :=
  comp_liftPts _ _ y

omit hx in
open Classical in
/-- **The divisor of a converted point** is the transported divisor. -/
theorem divMap_Zdiv_convSym [IsReduced R] [Algebra.FiniteType K R] (hn : n = n') (y : R →ₐ[K] K) :
    divMap (synEquiv K F c0) (Zdiv (ptSet (y.comp (convSym c0 φ' hu hn)))) = Zdiv (ptSet (y.comp φ')) := by
  rw [comp_convSym, ptSet_symPt]
  apply divMap_Zdiv c0
  · intro φ hφ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hφ
    exact ⟨_, (mem_ptSet _ _).2 ⟨_, rfl⟩, synPlace_tpH c0 _ _⟩
  · intro e' he'
    obtain ⟨l, rfl⟩ := (mem_ptSet _ _).1 he'
    subst hn
    refine ⟨convPt c0 φ' hu rfl y l, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact synPlace_tpH c0 _ _

end ConvSym

end AJConv

end RamanujanPetersson.JacComplete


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

instance locallyOfFiniteType_X1O : LocallyOfFiniteType (X1O K F).hom :=
  (inferInstance : LocallyOfFiniteType (toSpecK K (algebraMap K[X] F X) 1))

instance isLocallyNoetherian_X1O : IsLocallyNoetherian (X1O K F).left :=
  LocallyOfFiniteType.isLocallyNoetherian (X1O K F).hom

instance isLocallyNoetherian_PPl (n : ℕ) : IsLocallyNoetherian (PP K F n).left :=
  LocallyOfFiniteType.isLocallyNoetherian (PP K F n).hom

set_option synthInstance.maxHeartbeats 400000 in
/-- Closed points of the singleton chart `Spec Sym¹ B_c` have codimension one. -/
theorem coheight_chartPt (c : K) (p : Spec (.of (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1)))
    (hpc : IsClosed ({p} : Set (Spec (.of (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1))))) :
    Order.coheight p = 1 := by
  let M : Ideal (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1) := p.asIdeal
  haveI : M.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hpc
  have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M)
  have h3 := (JacSym.isRegularLocalRing_chart (k := K) (F := F) (x := algebraMap K[X] F X) (g := 1)
    (transcendental_xF K F) c M).2
  rw [h3] at h2
  have h : M.height = Order.coheight p := idealHeight_eq_coheight _ p
  rw [← h]
  exact_mod_cast h2.symm

/-- Closed points of `X1` have codimension one. -/
theorem coheight_closed_X1 {t : X1 K F} (ht : IsClosed ({t} : Set (X1 K F))) : Order.coheight t = 1 := by
  obtain ⟨c, -, p, rfl⟩ := JacSym.exists_mem_range_ι_single K (algebraMap K[X] F X) 1 ({0, 1} : Finset K)
    (by rw [Finset.card_pair zero_ne_one]; norm_num) t
  let A : (ChartIdx K)ᵒᵖ := op ⟨{c}, Finset.singleton_nonempty c⟩
  haveI := isOpenImmersion_ιX1 (K := K) (F := F) A
  have hemb := (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A).isOpenEmbedding
  have hpc : IsClosed ({p} : Set (cht K F A)) := by
    have e2 : (⇑(colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A)) ⁻¹'
        {(colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A) p} = {p} := by
      rw [← Set.image_singleton, hemb.injective.preimage_image]
    exact (congrArg IsClosed e2).mp (ht.preimage hemb.continuous)
  exact (Topology.IsOpenEmbedding.coheight_eq (x := p) _ hemb).trans (coheight_chartPt c p hpc)

/-- **`K`-points of `X1` have codimension one.** -/
theorem coheight_kpt_X1 (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :
    Order.coheight (q.left (IsLocalRing.closedPoint K)) = 1 :=
  coheight_closed_X1 (pointEquivClosedPoint (X1O K F).hom ⟨q.left, Over.w q⟩).2

end Cover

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

instance isDominant_X1Ohom : IsDominant (X1O K F).hom :=
  ⟨fun _ => subset_closure ⟨genericPoint (X1O K F).left, Subsingleton.elim _ _⟩⟩

end Slice

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_EtCompact_RelA0a =====
section

/-!
# S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`

* `sq3`, `alpha0`, `alpha0_surjective`.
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

/-- **(Sq3) in terms of `Φ`**: `h1cToH1 ∘ Φ = α₃ ∘ cmp`. -/
theorem sq3 (e : H Λ (bdSC j G).X₁ 1) :
    CurveCoh.h1cToH1 (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) (Phi j K hG e) =
      (ParExt.h1ParEquiv j K hG (Hmap Λ (bdSC j G).f 1 e) : CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤) := by
  obtain ⟨s, rfl⟩ := exists_extClass_eq e
  exact (congrArg _ (Phi_cls j K hG s)).trans (sq3_relD j s K hG)

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelIso1 =====
section

/-!
# S4-EtCompact, O9c assembly A7f (RelIso1): five lemma, injectivity

* `phi_eq_zero`, **`phi_injective`**.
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

/-- **Five lemma, injectivity**: `Φ e = 0 → e = 0`. -/
theorem phi_eq_zero (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) (e : H Λ (bdSC j G).X₁ 1)
    (he : Phi j K hG e = 0) : e = 0 := by
  have h3 : Hmap Λ (bdSC j G).f 1 e = 0 := by
    have h := sq3 j K hG e
    rw [he, map_zero] at h
    exact (ParExt.h1ParEquiv j K hG).map_eq_zero_iff.1 (Submodule.coe_eq_zero.1 h.symm)
  obtain ⟨z, rfl⟩ := bd_exact₁ j G 0 e h3
  have h2 := sq2 j K hG z
  rw [he] at h2
  have h5 : vS Λ j • CurveCoh.bdryToH1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1)
      (alpha1 j K hG z) = 0 := neg_eq_zero.1 h2.symm
  have h4 : CurveCoh.bdryToH1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1)
      (alpha1 j K hG z) = 0 := by
    calc _ = (Ring.inverse (vS Λ j) * vS Λ j) • CurveCoh.bdryToH1c (EssSurj.fibRep A K G hG) ⊤
          (fun b : Bd j => Inert.inertP1 K j b.1) (alpha1 j K hG z) := by
          rw [Ring.inverse_mul_cancel _ (vS_isUnit j), one_smul]
      _ = 0 := by rw [mul_smul, h5, smul_zero]
  obtain ⟨m, hm⟩ := (CurveCoh.exact_h0ToBdry_bdryToH1c (EssSurj.fibRep A K G hG) ⊤
    (fun b : Bd j => Inert.inertP1 K j b.1) (alpha1 j K hG z)).1 h4
  obtain ⟨y, rfl⟩ := alpha0_surjective j K hG m
  rw [← sq1] at hm
  rw [← alpha1_injective j K hG S hS hη hm, bdδ_toQ]

end RamanujanPetersson.EtCompact.RelDat

end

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

/-! ### The chart of `E` over `∞` -/

theorem chartE_val (y : proChart (Rfin (Kc Fq E) E) E (Rinf (Kc Fq E) E)) :
    ((chartE Fq K E hE y : proChart (Rfin Fq K) K (Rinf Fq K)) : maxUnram (Rfin Fq K) K) =
      uE Fq K E hE (y : maxUnram (Rfin (Kc Fq E) E) E) := rfl

theorem chartE_symm_val (x : proChart (Rfin Fq K) K (Rinf Fq K)) :
    (((chartE Fq K E hE).symm x : proChart (Rfin (Kc Fq E) E) E (Rinf (Kc Fq E) E)) :
      maxUnram (Rfin (Kc Fq E) E) E) = (uE Fq K E hE).symm (x : maxUnram (Rfin Fq K) K) := rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- Cached: the `π₁(E)`-action on the chart of `E` over `∞` (the search times out at `k' = Kc 𝔽_q E`). -/
instance mulSemiringAction_chartE :
    MulSemiringAction (Pi1 (Rfin (Kc Fq E) E) E) (proChart (Rfin (Kc Fq E) E) E (Rinf (Kc Fq E) E)) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
theorem chartE_symm_smul (σ : Pi1 (Rfin (Kc Fq E) E) E) (x : proChart (Rfin Fq K) K (Rinf Fq K)) :
    (chartE Fq K E hE).symm (thetaE Fq K E hE σ • x) = σ • (chartE Fq K E hE).symm x :=
  Subtype.ext (uE_symm_smul Fq K E hE σ x.1)

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockCov =====
section

/-!
# S4-Lefschetz, L3f2a: block data in the `Rfin` chart

`coind_triv_eq_one` / `isOpen_ker_coind_triv`: the coinduced trivial representation from an open subgroup of a compact
group has open kernel. `isLocalRing_zmod_pow`: `ℤ/l^n` is local. `exists_block_c0`: a fixed block gives
`ψ^m = c0 g` with `c0 ∈ Γ`, `π g = a γ⁻¹ a⁻¹`. `exists_blockCover`: for `g = c0⁻¹ φ⁻¹^m` the cover `E` with
`#k'_E = q^m`, a Frobenius lift `σ` of `E` with `thetaE σ = g⁻¹`, and `x ∈ range thetaE ↔ π x = 1` on `Γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a Representation

section CoindKer

end CoindKer

section BlockCover

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
/-- **The block cover**: for `g = c0⁻¹ φ⁻¹^m` (`c0 ∈ Γ`), a finite separable `E ⊆ K_U` with `#k'_E = q^m`,
`thetaE σ = g⁻¹` for a Frobenius lift `σ` of `E`, and `x ∈ range thetaE ↔ π x = 1` for `x ∈ Γ`. -/
theorem exists_blockCover {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K))) {m : ℕ} (hm : 0 < m) {c0 : Pi1 (Rfin Fq K) K}
    (hc0 : c0 ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq)) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram Fq[X] K) (_ : FiniteDimensional K E)
      (_ : Algebra.IsSeparable K E) (σ : Pi1 (Rfin (Kc Fq E) E) E),
      Fintype.card (Kc Fq E) = Fintype.card Fq ^ m ∧ thetaE Fq K E hE σ = (c0⁻¹ * φ⁻¹ ^ m)⁻¹ ∧
      IsFrobLift (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) σ ∧
      (∀ x ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), x ∈ (thetaE Fq K E hE).range ↔ π x = 1) := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hg := ginv_apply hφ hc0 m
  obtain ⟨ζ, hζ⟩ := exists_zeta_level (Fq := Fq) (F := K) he (m * Fintype.card Gf)
    (Nat.mul_pos hm Fintype.card_pos)
  rw [← hq, pow_mul] at hζ
  have h1 : 1 < (Fintype.card Fq ^ m) ^ Fintype.card Gf :=
    Nat.one_lt_pow Fintype.card_pos.ne' (Nat.one_lt_pow hm.ne' hq2)
  have : NeZero ((Fintype.card Fq ^ m) ^ Fintype.card Gf - 1) := ⟨Nat.sub_ne_zero_of_lt h1⟩
  obtain ⟨z, hz⟩ := exists_zeta_level (Fq := Fq) (F := K) he m hm
  rw [← hq] at hz
  obtain ⟨E, hE, hfd, hsep, hrange, hfixH, hfixE⟩ :=
    exists_E_of_open Fq K (blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ) (isOpen_blkH π _ ζ hζ hπ)
  have hgH := g_mem_blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ
  have hcard := card_Kc_block Fq K E hE _ hfixH hfixE hgH hm hg
    (fun τ hτ y hy => blkH_fix π _ ζ hq2 hm hg hζ hτ hy) z hz
  obtain ⟨σ, hσ, hσF⟩ := exists_frobE Fq K E hE _ hrange hgH hm hg hcard
  exact ⟨E, hE, hfd, hsep, σ, hcard, hσ, hσF,
    fun x hx => (hrange x).trans (mem_blkH_geo_iff π _ ζ hq2 hm hg hζ hx)⟩

end BlockCover

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockClose =====
section

/-!
# S4-Lefschetz, L3f3b: the alternating trace of `γ⁻¹ ∘ F^m` as a sum of block counts

`exists_blockCover'`: `exists_blockCover` together with the description `range thetaE = blkH π g ζ hζ` of the
block cover (needed for the point count, L5).

`euler_eq_sum_cover`: `Σ_i (-1)^i Tr(ρPC γ⁻¹ ∘ frobPC^m | PC^i) = Σ_{ω fixed} cnt ω`, where for every block `ω` fixed
by `ω ↦ π(φ⁻¹^m) ω γ`, `cnt ω = #(R_E →ₐ[k'_E] k'_E)` for a block cover `E` of `ω` (all its data exposed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation

section BlockClose

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
/-- **The block cover, with its range**: `exists_blockCover` plus `range thetaE = blkH π g ζ hζ` for a primitive
`((q^m)^|Gf| - 1)`-th root of unity `ζ`, `g = c0⁻¹ φ⁻¹^m`. -/
def exists_blockCover' {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K))) {m : ℕ} (hm : 0 < m) {c0 : Pi1 (Rfin Fq K) K}
    (hc0 : c0 ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq)) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram Fq[X] K) (_ : FiniteDimensional K E)
      (_ : Algebra.IsSeparable K E) (σ : Pi1 (Rfin (Kc Fq E) E) E),
      Fintype.card (Kc Fq E) = Fintype.card Fq ^ m ∧ thetaE Fq K E hE σ = (c0⁻¹ * φ⁻¹ ^ m)⁻¹ ∧
      IsFrobLift (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) σ ∧
      (∀ x ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), x ∈ (thetaE Fq K E hE).range ↔ π x = 1) ∧
      ∃ (Nζ : ℕ) (_ : NeZero Nζ) (ζ : maxUnram (Rfin Fq K) K) (hζ : IsPrimitiveRoot ζ Nζ),
        Nζ = (Fintype.card Fq ^ m) ^ Fintype.card Gf - 1 ∧
        ∀ τ, τ ∈ (thetaE Fq K E hE).range ↔ τ ∈ blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hg := ginv_apply hφ hc0 m
  obtain ⟨ζ, hζ⟩ := exists_zeta_level (Fq := Fq) (F := K) he (m * Fintype.card Gf)
    (Nat.mul_pos hm Fintype.card_pos)
  rw [← hq, pow_mul] at hζ
  have h1 : 1 < (Fintype.card Fq ^ m) ^ Fintype.card Gf :=
    Nat.one_lt_pow Fintype.card_pos.ne' (Nat.one_lt_pow hm.ne' hq2)
  have hNZ : NeZero ((Fintype.card Fq ^ m) ^ Fintype.card Gf - 1) := ⟨Nat.sub_ne_zero_of_lt h1⟩
  obtain ⟨z, hz⟩ := exists_zeta_level (Fq := Fq) (F := K) he m hm
  rw [← hq] at hz
  obtain ⟨E, hE, hfd, hsep, hrange, hfixH, hfixE⟩ :=
    exists_E_of_open Fq K (blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ) (isOpen_blkH π _ ζ hζ hπ)
  have hgH := g_mem_blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ
  have hcard := card_Kc_block Fq K E hE _ hfixH hfixE hgH hm hg
    (fun τ hτ y hy => blkH_fix π _ ζ hq2 hm hg hζ hτ hy) z hz
  obtain ⟨σ, hσ, hσF⟩ := exists_frobE Fq K E hE _ hrange hgH hm hg hcard
  exact ⟨E, hE, hfd, hsep, σ, hcard, hσ, hσF,
    fun x hx => (hrange x).trans (mem_blkH_geo_iff π _ ζ hq2 hm hg hζ hx),
    _, hNZ, ζ, hζ, rfl, hrange⟩

end BlockClose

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

theorem mem_lev_Ω {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n)
    (x : Fc (Kc Fq M) M (AlgebraicClosure K) n) :
    x ∈ FunctionField.ringOfIntegers (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n) ↔
      IsIntegral (Rfin Fq K) ((levEquiv Fq K M hqM n hn x : ↥(M ⊔ constLevel K p (e' * n))) : AlgebraicClosure K) := by
  show IsIntegral _ x ↔ _
  refine (isIntegral_iff_mem_Rfin (isConstExt_Fc (Kc Fq M) M (AlgebraicClosure K) (constField_eq_bot Fq M) n)
    x).symm.trans (Iff.trans ?_ (isIntegral_tower_Ω (Rfin Fq K) Fq[X] _).symm)
  haveI : IsScalarTower (Rfin (Kc Fq M) M) (Fc (Kc Fq M) M (AlgebraicClosure K) n) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← isIntegral_algebraMap_iff (R := Rfin (Kc Fq M) M) (B := AlgebraicClosure K) Subtype.val_injective,
    IntermediateField.algebraMap_apply, coe_levEquiv]
  exact isIntegral_rfinKc_iff Fq K M _

end PicU

section PicU2

end PicU2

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
/-- `R^0 pr_s! lineSh = 0`: `H^0_c` of a lisse sheaf on `A^1` vanishes (S4-EtPD2-A). -/
theorem isZero_rshriek_zero_line (P l' : Γ(A1 K, ⊤)) (M : EtSh Λ (A1 K)) (hMl : IsLisse Λ M) :
    IsZero ((((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 0).obj (lineSh Fq K Λ ψ P l' M)) :=
  isZero_rshriek_A1_of_fib K Λ p l hl m hΛ (A1.toSpecK K) _ 0 fun _ _ =>
    P1.subsingleton_hc_zero_lisse (chartA1 K) (IsLisse.pull _ (isLisse_lineSh Fq K Λ ψ P l' M hMl))

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_Lisse2D_Fam =====
section

/-!
# S4-Lisse2D, part 2: the family sheaf `L_ψ(Fn) ⊗ pr_T^* M` on `A^1_T × S`, fibrewise

* `isLisse_famSh`; **`isZero_rshriek_zero_fam`**: `R^0 pr_! famSh = 0` (fibrewise S4-EtPD2-A `H^0_c` of a lisse
  sheaf on `A^1`); **`isZero_rshriek_fam_add_three`**: `R^(q+3) pr_! famSh = 0`;
* `fibSec_liftT`, **`fibSec_famFn`**: on the fibre at a `K`-rational `s`, `P₀ + z₁·Q₁ + z₂·Q₂ ↦ P₀ + a·Q₁ + b·Q₂`;
* **`fibFamIso`**: `fibSec^* (L_ψ(Fn) ⊗ pr_T^* Λ) ≅ L_ψ(f)` when `fibSec^* Fn = f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPD2A RamanujanPetersson.EtOrth
  RamanujanPetersson.EtPBC.EtMV

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

include p hl hΛ in
/-- **`R^0 pr_! (L_ψ(Fn) ⊗ pr_T^* M) = 0`** on `A^1_T × S ⟶ S` for `M` lisse. -/
theorem isZero_rshriek_zero_fam (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : EtSh Λ (A1 K))
    (hMl : IsLisse Λ M) :
    IsZero ((((A1.cpt K).baseChange gS).Rshriek Λ 0).obj (famSh Fq K Λ ψ gS Fn M)) :=
  isZero_rshriek_A1_of_fib K Λ p l hl m hΛ gS _ 0 fun _ _ =>
    P1.subsingleton_hc_zero_lisse (chartA1 K) (IsLisse.pull _ (isLisse_famSh Fq K Λ ψ gS Fn M hMl))

section Fib

end Fib

end RamanujanPetersson.Lisse2D

end

end


