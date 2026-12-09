-- Prove2me | Definitions.hex_17.hex_73.Def_RPLib_FX_Lisse2D_041
-- name    : RPLib_FX_Lisse2D_041
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:13:28.70128+00:00
-- url     : https://prove2.me/theorems/1773ddad-4f95-5666-84ce-a3ae499981c4
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 041
-- statement:
--   File 041 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
--   * `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
--   * `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_Kummer_Ram`: S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations
--   * `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
--   * `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
--   * `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
--   * `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
--   * `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
--   * `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
--   * `S4.Def_RP_JacSymB_Poly`: S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
--   * `S4.Def_RP_JacSymB_SymLoc`: S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)
--   * `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
--   * `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
--   * `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
--   * `S4.Def_RP_JacLaw_Add`: S4-JacLaw, file O7: addition `Sym^d × Sym^e → Sym^(d+e)`
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacLaw_Div`: S4-JacLaw, file O8d: divisors of good sections
--   * `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
--   * `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
--   * `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
--   * `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
--   * `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
--   * `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
--   * `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
--   * `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacSymB_Ker2`: S4-JacSymB, file E1: functions vanishing to high order along the fibre lie in `M^2`
--   * `S4.Def_RP_JacSymB_Height`: S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`
--   * `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
--   * `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
--   * `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_0f.hex_cb.Def_RPLib_FX_Lisse2D_031
import Definitions.hex_1d.hex_70.Def_RPLib_FX_Lisse2D_032
import Definitions.hex_a1.hex_00.Def_RPLib_FX_Lisse2D_033
import Definitions.hex_35.hex_88.Def_RPLib_FX_Lisse2D_034
import Definitions.hex_04.hex_12.Def_RPLib_FX_Lisse2D_035
import Definitions.hex_11.hex_98.Def_RPLib_FX_Lisse2D_036
import Definitions.hex_95.hex_e5.Def_RPLib_FX_Lisse2D_037
import Definitions.hex_ac.hex_34.Def_RPLib_FX_Lisse2D_038

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 041

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S3.SB_ClosA`: S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension
* `S4.Def_RP_PicDescent_B4`: S4-PicDescent, part B4a: the finite fields `L_n` inside an ambient field
* `S4.Def_RP_PicDescent_C1`: S4-PicDescent, part C1: the rings of a constant field extension are tensor products
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_Kummer_Ram`: S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations
* `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
* `S4.Def_RP_CP4a_Bridge`: S4-CP4a, part c: the trace of geometric Frobenius on `H¹(X̄, ℤ/l^n)` (Core B as a hypothesis)
* `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
* `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
* `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
* `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
* `S4.Def_RP_JacSymB_Poly`: S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
* `S4.Def_RP_JacSymB_SymLoc`: S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)
* `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
* `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
* `S4.Def_RP_JacLaw_MonPts`: S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division
* `S4.Def_RP_JacLaw_Add`: S4-JacLaw, file O7: addition `Sym^d × Sym^e → Sym^(d+e)`
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacLaw_Div`: S4-JacLaw, file O8d: divisors of good sections
* `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
* `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
* `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
* `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
* `S4.Def_RP_JacChunkA_G`: Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`
* `S4.Def_RP_JacChunkA_Pt`: Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`
* `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
* `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacSymB_Ker2`: S4-JacSymB, file E1: functions vanishing to high order along the fibre lie in `M^2`
* `S4.Def_RP_JacSymB_Height`: S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`
* `S4.Def_RP_CoreB_Key`: Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)
* `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
* `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
-/

set_option autoImplicit false

-- ===== S3.Places_A =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs -/

section CardQuot

end CardQuot

section NormCard

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

variable (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]

/-- The residue map `Fq → Oinf ⧸ (1/x)` is a bijection. -/
theorem residue_bijective :
    Function.Bijective ((Ideal.Quotient.mk (Ideal.span {piInf Fq})).comp (algebraMap Fq (Oinf Fq))) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hc
    exact (algebraMap_mem_span_piInf_iff Fq c).mp hc
  · intro w
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨c, hc⟩ := exists_sub_mem_span_piInf Fq z
    exact ⟨c, by rw [RingHom.comp_apply, Ideal.Quotient.eq]; rw [← neg_mem_iff, neg_sub]; exact hc⟩

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra Fq S]

variable {S}

variable [FiniteQuot S]

variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

variable (S) in
/-- The divisor of `f` restricted to the places of `S`. -/
def divS (f : K) : HeightOneSpectrum S →₀ ℤ :=
  Finsupp.ofSupportFinite (fun P => ord P f) (finite_ord f)

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S3.SB_ClosA =====
section

/-!
# S3-ZetaSB, E1 part A: a Galois closure of `F / K` with an arbitrary constant extension

`K = RatFunc Fq`. `GalE0 Fq F` is the splitting field of the minimal polynomial of a primitive element of `F / K`;
`GalE Fq F n` is the splitting field over `GalE0` of `X ^ (q ^ (n+1)) - X`. Both carry the function-field instance
list; `GalE Fq F n` is Galois over `K` and `closureEmb Fq F n : F →ₐ[K] GalE Fq F n`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

section Closure

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (n : ℕ)

/-- A root of the minimal polynomial of the primitive element in `E0`. -/
noncomputable def rootE0 : GalE0 Fq F :=
  rootOfSplits (SplittingField.splits (minpoly (RatFunc Fq) (primPB Fq F).gen))
    (by
      rw [degree_map]
      exact (minpoly.degree_pos (Algebra.IsIntegral.isIntegral (primPB Fq F).gen)).ne')

theorem aeval_rootE0 : aeval (rootE0 Fq F) (minpoly (RatFunc Fq) (primPB Fq F).gen) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map]
  exact eval_rootOfSplits _ _

/-- `F ↪ E0` over `K`. -/
noncomputable def embE0 : F →ₐ[RatFunc Fq] GalE0 Fq F :=
  (primPB Fq F).lift (rootE0 Fq F) (aeval_rootE0 Fq F)

/-- `F ↪ GalE n` over `K`. -/
noncomputable def closureEmb : F →ₐ[RatFunc Fq] GalE Fq F n :=
  (IsScalarTower.toAlgHom (RatFunc Fq) (GalE0 Fq F) (GalE Fq F n)).comp (embE0 Fq F)

end Closure

end RamanujanPetersson.ZetaSB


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

theorem transcendental_xc (n : ℕ) [NeZero n] : Transcendental (Lc Fq Ω n) (xc Fq F Ω n) := by
  have h1 : Transcendental Fq (xc Fq F Ω n) := by
    rw [xc, transcendental_algebraMap_iff (algebraMap F (Fc Fq F Ω n)).injective]
    exact transcendental_xF Fq F
  exact h1.extendScalars (Lc Fq Ω n)

theorem aeval_xc_injective (n : ℕ) [NeZero n] :
    Function.Injective (aeval (R := Lc Fq Ω n) (xc Fq F Ω n)) :=
  transcendental_iff_injective.1 (transcendental_xc Fq F Ω n)

noncomputable instance algebra_ratF (n : ℕ) [NeZero n] :
    Algebra (RatFunc (Lc Fq Ω n)) (Fc Fq F Ω n) :=
  (RatFunc.liftAlgHom (aeval (xc Fq F Ω n))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (aeval_xc_injective Fq F Ω n))).toRingHom.toAlgebra

theorem algebraMap_ratF (n : ℕ) [NeZero n] (g : RatFunc (Lc Fq Ω n)) :
    algebraMap (RatFunc (Lc Fq Ω n)) (Fc Fq F Ω n) g = RatFunc.liftAlgHom (aeval (xc Fq F Ω n))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_xc_injective Fq F Ω n)) g :=
  rfl

instance isScalarTower_ratF (n : ℕ) [NeZero n] :
    IsScalarTower (Lc Fq Ω n)[X] (RatFunc (Lc Fq Ω n)) (Fc Fq F Ω n) :=
  IsScalarTower.of_algebraMap_eq fun p => by
    rw [algebraMap_ratF, ← div_one (algebraMap (Lc Fq Ω n)[X] (RatFunc (Lc Fq Ω n)) p),
      ← map_one (algebraMap (Lc Fq Ω n)[X] (RatFunc (Lc Fq Ω n))), RatFunc.liftAlgHom_apply_div,
      map_one, div_one, algebraMap_polyF]

noncomputable instance decEq_ratL (n : ℕ) : DecidableEq (RatFunc (Lc Fq Ω n)) := Classical.decEq _

theorem hx_Fc (n : ℕ) [NeZero n] :
    algebraMap F (Fc Fq F Ω n) (RR.xF Fq F) = RR.xF (Lc Fq Ω n) (Fc Fq F Ω n) := by
  show xc Fq F Ω n = algebraMap (Lc Fq Ω n)[X] (Fc Fq F Ω n) X
  rw [algebraMap_polyF, aeval_X]

instance functionField_Fc (n : ℕ) [NeZero n] : FunctionField (Lc Fq Ω n) (Fc Fq F Ω n) := by
  letI : Algebra (RatFunc Fq) (Fc Fq F Ω n) :=
    ((algebraMap F (Fc Fq F Ω n)).comp (algebraMap (RatFunc Fq) F)).toAlgebra
  haveI : IsScalarTower (RatFunc Fq) F (Fc Fq F Ω n) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite (RatFunc Fq) (Fc Fq F Ω n) := Module.Finite.trans F (Fc Fq F Ω n)
  letI : Algebra (RatFunc Fq) (RatFunc (Lc Fq Ω n)) := (ratMap Fq (Lc Fq Ω n)).toAlgebra
  haveI : IsScalarTower (RatFunc Fq) (RatFunc (Lc Fq Ω n)) (Fc Fq F Ω n) :=
    IsScalarTower.of_algebraMap_eq fun g =>
      (RingHom.congr_fun (compat_rat_hom (hx_Fc Fq F Ω n)) g).symm
  exact Module.Finite.of_restrictScalars_finite (RatFunc Fq) (RatFunc (Lc Fq Ω n)) (Fc Fq F Ω n)

instance isSeparable_ratF (n : ℕ) [NeZero n] :
    Algebra.IsSeparable (RatFunc (Lc Fq Ω n)) (Fc Fq F Ω n) := by
  letI : Algebra (RatFunc Fq) (Fc Fq F Ω n) :=
    ((algebraMap F (Fc Fq F Ω n)).comp (algebraMap (RatFunc Fq) F)).toAlgebra
  haveI : IsScalarTower (RatFunc Fq) F (Fc Fq F Ω n) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (RatFunc Fq) (RatFunc (Lc Fq Ω n)) := (ratMap Fq (Lc Fq Ω n)).toAlgebra
  haveI : IsScalarTower (RatFunc Fq) (RatFunc (Lc Fq Ω n)) (Fc Fq F Ω n) :=
    IsScalarTower.of_algebraMap_eq fun g =>
      (RingHom.congr_fun (compat_rat_hom (hx_Fc Fq F Ω n)) g).symm
  haveI : Algebra.IsSeparable (RatFunc Fq) (Fc Fq F Ω n) :=
    Algebra.IsSeparable.trans (F := RatFunc Fq) (E := F) (K := Fc Fq F Ω n)
  exact Algebra.isSeparable_tower_top_of_isSeparable (RatFunc Fq) (RatFunc (Lc Fq Ω n))
    (Fc Fq F Ω n)

end FF

end Ext

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_C1 =====
section

/-!
# S4-PicDescent, part C1: the rings of a constant field extension are tensor products

For a constant field extension `F' / L` of `F / Fq` in the coordinates of `RR.IsConstExt`, the rings
of places are `Rfin L F' ≃ L ⊗[Fq] Rfin Fq F` and `Rinf L F' ≃ L ⊗[Fq] Rinf Fq F` (`tensorEquiv`, one
generic statement for both rings). Hence `B_1(F') = N_m(F)` with `m = [L : Fq]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial TensorProduct

namespace RamanujanPetersson.PicDescent

open Polynomial

section TensorIso

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']

variable (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)

/-- **`L ⊗[Fq] A ≃ A'`** for a constant field extension in coordinates. -/
noncomputable def tensorEquiv : L ⊗[Fq] A ≃ₐ[L] A' :=
  AlgEquiv.ofBijective (tensorToA' hA' hc)
    ⟨fun s t h => tensorMap_injective hA hli (by
        rw [← algebraMap_tensorToA' hA' hc, ← algebraMap_tensorToA' hA' hc, h]),
      fun y => by
        obtain ⟨t, ht⟩ := exists_tensorMap_eq hsp hc y
        exact ⟨t, hA' (by rw [algebraMap_tensorToA', ht])⟩⟩

end TensorIso

section Instances

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (L : Type*) [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable (F' : Type*) [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}

variable {Fq F L F'}

/-- `L ⊗[Fq] Rfin(F) ≃ Rfin(F')` for a constant field extension. -/
noncomputable def e1 (h : RR.IsConstExt Fq F L F' c) :
    L ⊗[Fq] Places.Rfin Fq F ≃ₐ[L] Places.Rfin L F' :=
  tensorEquiv (F := F) (F' := F') (c := c) Subtype.val_injective Subtype.val_injective
    h.linearIndependent h.span h.fin

/-- `L ⊗[Fq] Rinf(F) ≃ Rinf(F')` for a constant field extension. -/
noncomputable def e2 (h : RR.IsConstExt Fq F L F' c) :
    L ⊗[Fq] Places.Rinf Fq F ≃ₐ[L] Places.Rinf L F' :=
  tensorEquiv (F := F) (F' := F') (c := c) Subtype.val_injective Subtype.val_injective
    h.linearIndependent h.span h.inf

variable (L' : Type*) [Field L'] [Algebra L L'] [Algebra Fq L'] [IsScalarTower Fq L L']

theorem card_algHom_Rfin_constExt (h : RR.IsConstExt Fq F L F' c) :
    Nat.card (Places.Rfin L F' →ₐ[L] L') = Nat.card (Places.Rfin Fq F →ₐ[Fq] L') :=
  Nat.card_congr ((AlgEquiv.arrowCongr (e1 h) AlgEquiv.refl).symm.trans
    (AlgHom.liftEquiv Fq L (Places.Rfin Fq F) L').symm)

theorem card_algHom_Rinf_constExt (h : RR.IsConstExt Fq F L F' c) :
    Nat.card (Places.Rinf L F' →ₐ[L] L') = Nat.card (Places.Rinf Fq F →ₐ[Fq] L') :=
  Nat.card_congr ((AlgEquiv.arrowCongr (e2 h) AlgEquiv.refl).symm.trans
    (AlgHom.liftEquiv Fq L (Places.Rinf Fq F) L').symm)

end Instances

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D1 =====
section

/-!
# S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension

Generic setting of C1 (`F'` with an `F`-basis `c'_j = algebraMap L F' (c j)`, `c` an `Fq`-basis of `L`).
* `fieldEquiv : L ⊗[Fq] F ≃ₐ[L] F'`; `gal τ : F' ≃ₐ[F] F'` acts by `τ ⊗ id`; `galHom` is an injective group hom;
  `gal_algebraMap_L : gal τ l' = (τ l)'`.
* `mem_range_of_forall_gal`: the fixed field of all `gal τ` is `F` (Artin, `[F' : F] = [L : Fq] = #Gal(L/Fq)`).
* On a ring `A' ≃ L ⊗ A` (C1 `tensorEquiv`): `galA' τ` with `algebraMap_galA'`, `galA'Hom`, `toA' : A → A'`,
  `exists_toA'_eq` (fixed elements of `A'` come from `A`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace RamanujanPetersson.PicDescent

section Galois

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))

section Rings

variable {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)

theorem algebraMap_tensorEquiv (t : L ⊗[Fq] A) :
    algebraMap A' F' (tensorEquiv hA hA' hli hsp hc t) = tensorMap Fq L F F' A t :=
  algebraMap_tensorToA' hA' hc t

end Rings

end Galois

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_Ram =====
section

/-!
# S4-Kummer, part K4b: Kummer radicals inside unramified extensions have `N`-divisible valuations

* `ramificationIdx_eq_one`: every nonzero prime of `B_L` (`L ∈ unramSet A K`, `A` Dedekind with fraction field `K`, perfect
  residue fields at the maximal ideals) has ramification index `1` over `A` (trivial inertia, `Ideal.card_inertia_eq_ramificationIdxIn`).
* `dvd_log_valuation`: `M ≤ L` both in `unramSet`, `α ∈ L`, `α ^ N = a ∈ M`: `N ∣ log v(a)` at every prime `v` of
  `B_M` (tower `Ideal.ramificationIdx_tower` + `valuation_liesOver`).
* `dvd_log_valuation_of_mem_maxUnram`: the same for `α ∈ maxUnram A K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson
namespace Kummer

noncomputable section

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]

/-- The same for a Kummer radical `α ∈ K_U`. -/
theorem dvd_log_valuation_of_mem_maxUnram {M : IntermediateField K (AlgebraicClosure K)} (hM : M ∈ unramSet A K)
    (hperf : ∀ (p : Ideal A) [p.IsMaximal], PerfectField p.ResidueField)
    {N : ℕ} {α : AlgebraicClosure K} (hαU : α ∈ maxUnram A K) {a : M} (hα : α ^ N = (a : AlgebraicClosure K))
    [IsDedekindDomain (integralClosure A M)] [IsFractionRing (integralClosure A M) M]
    (v : HeightOneSpectrum (integralClosure A M)) : (N : ℤ) ∣ WithZero.log (v.valuation M a) := by
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite A K {α} (by simpa using hαU)
  refine dvd_log_valuation A (le_sup_left : M ≤ M ⊔ L) hM (sup_mem_unramSet A K hM hL) hperf ?_ hα v
  exact (le_sup_right : L ≤ M ⊔ L) (hle (IntermediateField.subset_adjoin K _ (by simp)))

end

end Kummer
end RamanujanPetersson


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

/-- A ring map out of `F'` is determined by its values on `F` and on `L`. -/
theorem ringHom_ext_of_constExt (h : RR.IsConstExt Fq F L F' c) {R : Type*} [Semiring R] {φ ψ : F' →+* R}
    (hF : ∀ a : F, φ (algebraMap F F' a) = ψ (algebraMap F F' a))
    (hL : ∀ l : L, φ (algebraMap L F' l) = ψ (algebraMap L F' l)) : φ = ψ := by
  ext f
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (h.span (Submodule.mem_top (x := f)))
  simp only [map_sum, Algebra.smul_def, map_mul, hF, hL]

end ExtTools

section Pair

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable {n N : ℕ}

variable [Fact (n ∣ N)]

instance tower_qLL : IsScalarTower Fq (Lc Fq Ω n) (Lc Fq Ω N) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl

variable (n N) in
/-- A power basis of `L_N` over `L_n`. -/
noncomputable def pbLL [NeZero n] [NeZero N] : PowerBasis (Lc Fq Ω n) (Lc Fq Ω N) :=
  Field.powerBasisOfFiniteOfSeparable (Lc Fq Ω n) (Lc Fq Ω N)

/-- `L_n` has `q ^ n` elements, so its Frobenius over `L_n` on `L_N` is `x ↦ x ^ (q ^ n)`. -/
theorem frobL_LL_apply [IsAlgClosed Ω] [NeZero n] [NeZero N] (x : Lc Fq Ω N) :
    frobL (Lc Fq Ω n) (Lc Fq Ω N) x = x ^ Fintype.card Fq ^ n := by
  rw [frobL, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  show x ^ Fintype.card (Lc Fq Ω n) = _
  rw [← Nat.card_eq_fintype_card, card_Lc Fq Ω (NeZero.ne n)]

theorem frobL_pow_apply {K : Type*} [Field K] [Fintype K] [Algebra Fq K] (m : ℕ) (x : K) :
    (frobL Fq K ^ m) x = x ^ Fintype.card Fq ^ m := by
  rw [AlgEquiv.coe_pow, frobL, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- The Frobenius of `L_N / Fq` restricts to the Frobenius of `L_n / Fq`. -/
theorem frobL_algebraMap_LL [NeZero n] [NeZero N] (x : Lc Fq Ω n) :
    frobL Fq (Lc Fq Ω N) (algebraMap (Lc Fq Ω n) (Lc Fq Ω N) x) =
      algebraMap (Lc Fq Ω n) (Lc Fq Ω N) (frobL Fq (Lc Fq Ω n) x) := by
  rw [frobL, frobL, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic, map_pow]

end Pair

section PairFF

end PairFF

end RamanujanPetersson.PicDescent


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

variable {H : Type*} [AddCommGroup H] {L : ℕ} [Module (ZMod L) H] {s : ℕ}

/-- **Trace from coordinates.** If `Ψ : H ≃ (ℤ/L)^s` and `Mn (Ψ (f x)) = q Ψ x` (so `f` is `q Mn⁻¹` in
coordinates), `χ_Mn = P0 = Π (X - c_i)`, `0 ∉ c`, `{q / c_i} = {c_i}`, then `Tr(f^(k+1))` and `Σ c_i^(k+1)`
are one integer. -/
theorem trace_pow_of_coords [Fact (1 < L)] (Ψ : H ≃+ (Fin s → ZMod L)) (f : Module.End (ZMod L) H)
    (Mn : Matrix (Fin s) (Fin s) (ZMod L)) (q0 : ℕ) (hq : IsUnit (q0 : ZMod L))
    (hkey : ∀ x, Mn *ᵥ Ψ (f x) = (q0 : ZMod L) • Ψ x) (P0 : ℤ[X]) (hP0 : P0.Monic) (c : Multiset ℂ)
    (hc : P0.map (Int.castRingHom ℂ) = (c.map fun r => X - Polynomial.C r).prod)
    (hM : Mn.charpoly = P0.map (Int.castRingHom (ZMod L))) (h0 : (0 : ℂ) ∉ c)
    (hfe : c.map (fun x => (q0 : ℂ) / x) = c) :
    ∃ sk : ℕ → ℤ, ∀ k : ℕ, LinearMap.trace (ZMod L) H (f ^ (k + 1)) = (sk k : ZMod L) ∧
      (c.map (· ^ (k + 1))).sum = (sk k : ℂ) := by
  classical
  let ΨL : H ≃ₗ[ZMod L] (Fin s → ZMod L) := Ψ.toLinearEquiv (ZMod.map_smul Ψ)
  have : Module.Free (ZMod L) H := Module.Free.of_equiv ΨL.symm
  have : Module.Finite (ZMod L) H := Module.Finite.equiv ΨL.symm
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' (ΨL.conj f) := ⟨_, rfl⟩
  have hGv : ∀ v, G *ᵥ v = Ψ (f (Ψ.symm v)) := fun v => by
    rw [← Matrix.toLin'_apply, hG, Matrix.toLin'_toMatrix', LinearEquiv.conj_apply_apply]
    rfl
  have hMG : Mn * G = (q0 : ZMod L) • 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hGv, hkey, AddEquiv.apply_symm_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨u, hu⟩ := hq
  have hGM : G * Mn = (q0 : ZMod L) • 1 := by
    have h1 : Mn * (((u⁻¹ : (ZMod L)ˣ) : ZMod L) • G) = 1 := by
      rw [Matrix.mul_smul, hMG, ← hu, smul_smul, Units.inv_mul, one_smul]
    have h2 := (mul_eq_one_comm (a := Mn)).mp h1
    have h3 := congrArg (fun X => (u : ZMod L) • X) h2
    simp only [Matrix.smul_mul, smul_smul, Units.mul_inv, one_smul] at h3
    rw [h3, hu]
  obtain ⟨-, sk, hs⟩ := exists_trace_pow_frob Mn G q0 hGM ⟨u, hu⟩ P0 hP0 c hc hM h0 hfe
  refine ⟨sk, fun k => ⟨?_, (hs k).2.2⟩⟩
  rw [← LinearMap.trace_conj' _ ΨL, conj_pow', ← Matrix.toLin'_toMatrix' (ΨL.conj f), ← hG, ← toLin'_pow',
    Matrix.trace_toLin'_eq, (hs k).2.1]

end Abstract

section Tate

end Tate

section Frob

end Frob

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacComplete_Sep2 =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)

* `fp K F p`: the field of `p`-th powers of `F`, as an intermediate field over the perfect field `K`;
* `adjoin_fp_eq_top`, `finrank_fp_le`: `F = F^p⟮x⟯` and `[F : F^p] ≤ p` when `F / K⟮x⟯` is separable;
* `exists_sum_pow`: every `y` is `Σ_{r<p} h^r c_r^p` when a valuation has `v h = exp (-1)`;
* `mem_range_of_sum_pow`, `isSeparable_of_sum_pow`: then `F` is separable over `K⟮h⟯`;
* **`isSeparable_adjoin_of_val`**: `F / K⟮h⟯` is separable for every `h` of valuation `exp (-1)` (any
  characteristic, `K` perfect, `F` finite separable over `K⟮x⟯`, `h` transcendental).
-/

set_option autoImplicit false

open IntermediateField Polynomial Module
open scoped WithZero

universe u

namespace RamanujanPetersson.JacComplete

section Fp

variable (K : Type*) (F : Type u) [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]
  [CharP K p] [PerfectRing K p] [CharP F p]

/-- **`F = F^p[h]`**: every `y` is `Σ_{r<p} h^r c_r^p`. -/
theorem exists_sum_pow (x : F) [Algebra.IsSeparable K⟮x⟯ F] (v : Valuation F ℤᵐ⁰) {h : F}
    (hv : v h = WithZero.exp (-1 : ℤ)) (y : F) :
    ∃ c : Fin p → F, ∑ r : Fin p, h ^ (r : ℕ) * c r ^ p = y := by
  have := finiteDimensional_fp K F p x
  have hli := linearIndependent_pow_fp K F p v hv
  have hcard := hli.fintype_card_le_finrank
  have hle := finrank_fp_le K F p x
  rw [Fintype.card_fin] at hcard
  have htop : Submodule.span (fp K F p) (Set.range fun r : Fin p => h ^ (r : ℕ)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin]; omega)
  have hy : y ∈ Submodule.span (fp K F p) (Set.range fun r : Fin p => h ^ (r : ℕ)) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
  choose c hc using fun r => (mem_fp K F p _).1 (g r).2
  refine ⟨c, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← hc r, mul_comm]

end Fp

section Pinsep

end Pinsep

section Main

end Main

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacRRFam_D =====
section

/-!
# Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients

`FDQ K S`: every `S ⧸ (a)`, `a ≠ 0`, is finite-dimensional over `K`. Then `deg K P = dim_K S/P > 0`,
`ord`, `divS` (Fintype-free copies of S3-Places), and `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). For `Oinf K`: `dim_K Oinf/(y) = -intDegree y` (`finrank_quot_Oinf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' coe_piInf X_ne_zero' residue_bijective piInf_ne_zero)

section Generic

variable (K : Type*) [Field K] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra K S]

variable {K S}

variable {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]

variable (S) in
/-- The divisor of `f` restricted to the places of `S`. -/
noncomputable def divS (f : L) : HeightOneSpectrum S →₀ ℤ :=
  Finsupp.ofSupportFinite (fun P => ord P f) (finite_ord f)

end Generic

section OinfDim

end OinfDim

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacComplete_GenF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)

* `ratHom K hh : K(X) →ₐ[K] F`, `X ↦ h` (`h` transcendental), `ratEquiv K hh : K(X) ≃+* K⟮h⟯`;
* bridge for the package coordinate `x`: `FiniteDimensional K⟮x⟯ F`, `Algebra.IsSeparable K⟮x⟯ F`;
* `GenF K F h`: a type synonym of `F` with the function-field package whose coordinate is `h`
  (`genAlg_apply`, `genAlg_X`, `FunctionField`, separability from `Algebra.IsSeparable K⟮h⟯ F`);
* `genEquiv`, `genPlace` (places of `F` and of `GenF K F h`, preserving `ord`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.JacComplete

section RatHom

variable (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] {h : F}

/-- Finiteness of `K(X) → F` from finiteness over `K⟮h⟯`. -/
theorem finite_ratHom (hh : Transcendental K h) [FiniteDimensional K⟮h⟯ F] :
    (ratHom K hh).toRingHom.Finite := by
  have h1 : (algebraMap K⟮h⟯ F).Finite := RingHom.finite_algebraMap.2 inferInstance
  have h2 : (ratEquiv K hh).toRingHom.Finite := RingHom.Finite.of_surjective _ (ratEquiv K hh).surjective
  have e : (ratHom K hh).toRingHom = (algebraMap K⟮h⟯ F).comp (ratEquiv K hh).toRingHom :=
    RingHom.ext fun _ => rfl
  rw [e]
  exact h1.comp h2

end RatHom

section Bridge

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacRRFam_G =====
section

/-!
# Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`

`ballK K P n = {f | v_P f ≤ exp n}` as a `K`-subspace, with codimension
`cd (ballK P n) (ballK P (n+1)) = deg P = dim_K S/P` (`cd_ballK`, the dimension version of
S3's `relIndex_ballG`). The data `ffDataK K F` of a function field `F / K(x)` over an arbitrary
field `K` satisfies the local axioms `AxiomsK0` (`ffDataK_axioms0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section LocalIndexK

variable (K : Type*) [Field K] {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra K S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [IsScalarTower K S L]

variable {K}

theorem cd_ballK_neg_one [PlacesK.FDQ K S] (P : HeightOneSpectrum S) :
    cd (ballK K (L := L) P (-1)) (ballK K P 0) = Places.deg K P := by
  let f : S →ₗ[K] L := (IsScalarTower.toAlgHom K S L).toLinearMap
  have hinj : Function.Injective f := IsFractionRing.injective S L
  have hle : ballK K (L := L) P (-1) ≤ ballK K P 0 := fun x hx =>
    (mem_ballK.1 hx).trans (exp_le_exp.2 (by norm_num))
  have hR : LinearMap.range f ≤ ballK K (L := L) P 0 := by
    rintro _ ⟨a, rfl⟩; exact P.valuation_le_one a
  rw [cd_split (LinearMap.range f) hle]
  have h1 : ballK K (L := L) P 0 ⊓ LinearMap.range f = (⊤ : Submodule K S).map f := by
    rw [inf_eq_right.2 hR, Submodule.map_top]
  have h2 : ballK K (L := L) P (-1) ⊓ LinearMap.range f = (P.asIdeal.restrictScalars K).map f := by
    ext y; constructor
    · rintro ⟨hy, ⟨a, rfl⟩⟩
      exact ⟨a, (P.valuation_lt_one_iff_mem a).1 (le_exp_neg_one_iff.1 hy), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨le_exp_neg_one_iff.2 ((P.valuation_lt_one_iff_mem a).2 ha), a, rfl⟩
  have h3 : ballK K (L := L) P 0 ≤ ballK K P (-1) ⊔ LinearMap.range f := by
    intro x hx
    obtain ⟨a, ha⟩ := P.exists_valuation_sub_lt_of_integer (mem_ballK.1 hx) 1
    have hmem : x - algebraMap S L a ∈ ballK K (L := L) P (-1) := by
      rw [mem_ballK, le_exp_neg_one_iff, Valuation.map_sub_swap]; simpa using ha
    exact Submodule.mem_sup.2 ⟨_, hmem, algebraMap S L a, ⟨a, rfl⟩, sub_add_cancel _ _⟩
  rw [h1, h2, sup_eq_left.2 hR, cd_eq_zero_iff.2 h3, add_zero, cd_map_of_injective f hinj]
  exact PlacesK.dq_asIdeal P

end LocalIndexK

/-! ### The data of a function field over an arbitrary field -/

section FunctionFieldK

end FunctionFieldK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_B =====
section

/-!
# Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)

Port of the second half of `RR_B` (S3-RR) from a finite `Fq` to an arbitrary field `K`, using the
`ℕ∞`-valued codimension `cd` and `Data.AxiomsK` of part A.  The definitions (`gamma`, `iota`,
`genus`, `Omega`, `wsmul`, `IsCanonical`) and the `General` lemmas of `RR_B` are reused unchanged.
Main results: `cd_adelesK` (`dim A/(A(D)+F) = iota D`), `finrank_OmegaK`, `exists_eq_wsmulK`,
`exists_isCanonicalK`, `riemannRochK` (`ℓ D - ℓ (W - D) = deg D + ℓ 0 - g`), `degD_canonicalK`,
`ell_eq_of_large_degDK` (`ℓ D = deg D + ℓ 0 - g` once `deg D > 2g - 2ℓ 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] {d : Data K F ι}

/-- The defect of effective divisors is bounded by the Riemann-input constant. -/
theorem defect_le_of_nonnegK (hd : d.AxiomsK) {B : ι →₀ ℤ} (hBdeg : 0 < d.degD B) {c : ℤ}
    (hc : ∀ n : ℕ, (n : ℤ) * d.degD B - c ≤ d.ell (n • B)) {A : ι →₀ ℤ} (hA : 0 ≤ A) :
    d.degD A - d.ell A ≤ c := by
  set n : ℕ := (c + d.degD A).toNat + 1 with hn
  have h1 : (n : ℤ) ≥ c + d.degD A + 1 := by omega
  have h2 : (n : ℤ) * d.degD B ≥ n := by
    have : (1 : ℤ) ≤ d.degD B := hBdeg
    nlinarith
  have hle : n • B - A ≤ n • B := sub_le_self _ hA
  have h3 := (ell_sub_leK hd.1 hle).1
  rw [degD_sub] at h3
  have hcn := hc n
  have hpos : 0 < d.ell (n • B - A) := by
    rw [degD_nsmul] at h3
    omega
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_of_ell_posK hpos
  have hdiv := (d.mem_LD_iff_div hz0).1 hz
  have hA2 : A + d.div z⁻¹ ≤ n • B := by
    rw [d.div_inv hz0, Finsupp.le_def]
    intro i
    have := Finsupp.le_def.1 hdiv i
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    omega
  have h4 := (ell_sub_leK hd.1 hA2).1
  rw [d.ell_add_div (inv_ne_zero hz0), degD_add, hd.deg_div _ (inv_ne_zero hz0), degD_nsmul] at h4
  linarith

/-- Riemann's bound: `deg D - ℓ D` is bounded above. -/
theorem defect_leK (hd : d.AxiomsK) : ∃ c : ℤ, ∀ D : ι →₀ ℤ, d.degD D - d.ell D ≤ c := by
  obtain ⟨B, _, hBdeg, C, hC, c0, hc0⟩ := hd.riemannInput
  have hc : ∀ n : ℕ, (n : ℤ) * d.degD B - (c0 + d.degD C) ≤ d.ell (n • B) := fun n => by
    have h1 := (ell_sub_leK hd.1 (le_add_of_nonneg_right hC : n • B ≤ n • B + C)).1
    rw [degD_add] at h1
    have := hc0 n
    linarith
  refine ⟨c0 + d.degD C, fun D => ?_⟩
  have h1 := (ell_sub_leK hd.1 (le_sup_left : D ≤ D ⊔ 0)).1
  have h2 := defect_le_of_nonnegK hd hBdeg hc (le_sup_right : (0 : ι →₀ ℤ) ≤ D ⊔ 0)
  linarith

theorem bddAbove_defectK (hd : d.AxiomsK) :
    BddAbove (Set.range fun D : ι →₀ ℤ => d.degD D - d.ell D) := by
  obtain ⟨c, hc⟩ := defect_leK hd
  exact ⟨c, by rintro _ ⟨D, rfl⟩; exact hc D⟩

theorem defect_le_gammaK (hd : d.AxiomsK) (D : ι →₀ ℤ) : d.degD D - d.ell D ≤ d.gamma :=
  le_csSup (bddAbove_defectK hd) ⟨D, rfl⟩

theorem exists_gammaK (hd : d.AxiomsK) : ∃ D0 : ι →₀ ℤ, d.degD D0 - d.ell D0 = d.gamma :=
  Int.csSup_mem (Set.range_nonempty _) (bddAbove_defectK hd)

theorem defect_eq_gammaK (hd : d.AxiomsK) {D0 D : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (h : D0 ≤ D) : d.degD D - d.ell D = d.gamma := by
  have h1 := (ell_sub_leK hd.1 h).1
  have h2 := defect_le_gammaK hd D
  linarith

theorem AD_le_AD_sup_FsK (hd : d.AxiomsK) {D0 D D' : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (h : D0 ≤ D) (h' : D ≤ D') : d.AD D' ≤ d.AD D ⊔ d.Fs := by
  have e1 := defect_eq_gammaK hd h0 h
  have e2 := defect_eq_gammaK hd h0 (h.trans h')
  have hle := (ell_le_of_leK hd.1 h').1
  have hr := (ell_sub_leK hd.1 h').2
  have hexp : (d.degD D' - d.degD D).toNat - (d.ell D' - d.ell D) = 0 := by omega
  rw [hexp, Nat.cast_zero, cd_eq_zero_iff] at hr
  exact le_sup_left.trans hr

/-- `A = A(D) + F` once `D ≥ D0` (`D0` of maximal defect). -/
theorem adeles_eqK (hd : d.AxiomsK) {D0 D : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (h : D0 ≤ D) : d.adeles = d.AD D ⊔ d.Fs := by
  apply le_antisymm
  · intro α hα
    obtain ⟨E, hE⟩ := d.exists_AD_of_mem_adeles hα
    exact AD_le_AD_sup_FsK hd h0 h (le_sup_left : D ≤ D ⊔ E) (d.AD_mono le_sup_right hE)
  · exact sup_le (d.AD_le_adeles D) d.Fs_le_adeles

theorem iota_eqK (hd : d.AxiomsK) (D : ι →₀ ℤ) : (d.iota D : ℤ) = d.ell D - d.degD D + d.gamma := by
  have := defect_le_gammaK hd D
  unfold iota; omega

/-- The index formula `[A : A(D) + F] = q ^ (ℓ D - deg D + γ)`. -/
theorem cd_adelesK (hd : d.AxiomsK) (D : ι →₀ ℤ) :
    cd (d.AD D ⊔ d.Fs) d.adeles = (d.iota D : ℕ∞) := by
  obtain ⟨D0, h0⟩ := exists_gammaK hd
  have hD : D ≤ D ⊔ D0 := le_sup_left
  rw [adeles_eqK hd h0 (le_sup_right : D0 ≤ D ⊔ D0), (ell_sub_leK hd.1 hD).2]
  congr 1
  have e2 := defect_eq_gammaK hd h0 (le_sup_right : D0 ≤ D ⊔ D0)
  have hle := (ell_le_of_leK hd.1 hD).1
  have h1 := (ell_sub_leK hd.1 hD).1
  have := iota_eqK hd D
  omega

/-- `A = A(D) + F` once `deg D > deg D0 + γ`. -/
theorem adeles_le_of_degDK (hd : d.AxiomsK) {D0 D : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (hD : d.degD D0 + d.gamma < d.degD D) : d.adeles ≤ d.AD D ⊔ d.Fs := by
  have hpos : 0 < d.ell (D - D0) := by
    have := defect_le_gammaK hd (D - D0); rw [degD_sub] at this; omega
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_of_ell_posK hpos
  have hzD : D0 ≤ D + d.div z := by
    have := (d.mem_LD_iff_div hz0).1 hz
    rw [Finsupp.le_def] at this ⊢
    intro i
    have := this i
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this ⊢
    omega
  intro α hα
  have hβ : (fun i => z⁻¹ * α i) ∈ d.AD (D + d.div z) ⊔ d.Fs :=
    (adeles_eqK hd h0 hzD).le (d.mul_mem_adeles z⁻¹ hα)
  have := d.mul_mem_AD_sup_Fs hz0 hβ
  rw [add_sub_cancel_right] at this
  convert this using 1
  funext i; simp [hz0]

theorem Omega_eq_bot_of_degDK (hd : d.AxiomsK) {D0 D : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (hD : d.degD D0 + d.gamma < d.degD D) : d.Omega D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ω hω
  refine LinearMap.ext fun α => ?_
  exact d.mem_Omega.1 hω α (adeles_le_of_degDK hd h0 hD α.2)

/-! ### Dimension of `Ω(D)` -/

/-- `dim A / (A(D) + F) = iota D`: the quotient is finite-dimensional of dimension `iota D`. -/
theorem finrank_quot_adelesK (hd : d.AxiomsK) (D : ι →₀ ℤ) :
    Module.Finite K (d.adeles ⧸ (d.AD D ⊔ d.Fs).comap d.adeles.subtype) ∧
    Module.finrank K (d.adeles ⧸ (d.AD D ⊔ d.Fs).comap d.adeles.subtype) = d.iota D := by
  have hc := cd_adelesK hd D
  unfold cd at hc
  rw [Cardinal.toENat_eq_natCast] at hc
  refine ⟨Module.rank_lt_aleph0_iff.1 (hc ▸ Cardinal.natCast_lt_aleph0), ?_⟩
  exact Module.finrank_eq_of_rank_eq hc

theorem finite_quot_adelesK (hd : d.AxiomsK) (D : ι →₀ ℤ) :
    Module.Finite K (d.adeles ⧸ (d.AD D ⊔ d.Fs).comap d.adeles.subtype) :=
  (finrank_quot_adelesK hd D).1

theorem finite_OmegaK (hd : d.AxiomsK) (D : ι →₀ ℤ) : Module.Finite K (d.Omega D) := by
  have := finite_quot_adelesK hd D
  exact Module.Finite.equiv
    (Submodule.dualQuotEquivDualAnnihilator ((d.AD D ⊔ d.Fs).comap d.adeles.subtype))

/-- `dim_K Ω(D) = iota D = ℓ D - deg D + γ`. -/
theorem finrank_OmegaK (hd : d.AxiomsK) (D : ι →₀ ℤ) : Module.finrank K (d.Omega D) = d.iota D := by
  have := finite_quot_adelesK hd D
  have h2 := (finrank_quot_adelesK hd D).2
  rw [← h2, ← Subspace.dual_finrank_eq]
  exact (LinearEquiv.finrank_eq
    (Submodule.dualQuotEquivDualAnnihilator ((d.AD D ⊔ d.Fs).comap d.adeles.subtype))).symm

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-- A nonzero Weil differential `ω` has a divisor `W`: `ω ∈ Ω(D) ↔ D ≤ W`. -/
theorem exists_divisorK (hd : d.AxiomsK) {ω : Module.Dual K d.adeles} (hω : ω ≠ 0) {A : ι →₀ ℤ}
    (hA : ω ∈ d.Omega A) : ∃ W : ι →₀ ℤ, ∀ D, ω ∈ d.Omega D ↔ D ≤ W := by
  obtain ⟨D0, h0⟩ := exists_gammaK hd
  have hb : ∀ D, ω ∈ d.Omega D → d.degD D ≤ d.degD D0 + d.gamma := fun D hD => by
    by_contra hlt
    push Not at hlt
    rw [Omega_eq_bot_of_degDK hd h0 hlt] at hD
    exact hω ((Submodule.mem_bot _).1 hD)
  obtain ⟨m, ⟨W, hW, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun m => ∃ D, ω ∈ d.Omega D ∧ d.degD D = m)
    ⟨d.degD D0 + d.gamma, by rintro z ⟨D, hD, rfl⟩; exact hb D hD⟩ ⟨_, A, hA, rfl⟩
  refine ⟨W, fun D => ⟨fun hD => ?_, fun hle => d.Omega_anti hle hW⟩⟩
  have hsup : ω ∈ d.Omega (D ⊔ W) := by rw [Omega_sup]; exact ⟨hD, hW⟩
  have h1 := hm _ ⟨_, hsup, rfl⟩
  have h2 : (D ⊔ W) - W = 0 := by
    apply d.eq_zero_of_degD_eq_zero hd.deg_pos (sub_nonneg.2 le_sup_right)
    have := d.degD_mono (le_sup_right : W ≤ D ⊔ W)
    rw [degD_sub]; linarith
  have : D ⊔ W = W := sub_eq_zero.1 h2
  exact le_sup_left.trans this.le

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacLaw_GenFib =====
section

/-!
# S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets

`xB = x ∈ B` (the chart coordinate), `n = rank_{K[X]} B = [F : K(x)]`.
* `finrank_quot_poly`: `dim_K B/(q(x)) = deg q · n`.
* `exactPoleH_poly`: `q(x)` has exact pole divisor `poleDiv q(x)` at infinity (no zeros there).
* `exists_fib_card`: for all but finitely many `c` the fibre `x = c` has exactly `n` points (IsogDegA).
* `exists_fib_data`: for a finset `Λ` of good values, `s = ∏_{c∈Λ} (x - c)` has exact pole divisor of degree
  `|Λ| n` and exactly `|Λ| n` zeros, namely the points with `x ∈ Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section Fib

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- `dim_K B/(q(x)) = deg q · n`. -/
theorem finrank_quot_poly {q : K[X]} (hq : q ≠ 0) :
    finrank K (Places.Rfin K F ⧸ Ideal.span {algebraMap K[X] (Places.Rfin K F) q}) =
      q.natDegree * finrank K[X] (Places.Rfin K F) := by
  have hf : algebraMap K[X] (Places.Rfin K F) q ≠ 0 :=
    (map_ne_zero_iff _ algebraMap_poly_injective).2 hq
  rw [finrank_quotient_span_eq_natDegree_norm (Module.Free.chooseBasis K[X] (Places.Rfin K F)) hf,
    Algebra.norm_algebraMap, natDegree_pow, mul_comm]

/-- `q(x)` has no zero at infinity. -/
theorem ord_inf_poly_nonpos {q : K[X]} (hq : q ≠ 0) (P : HeightOneSpectrum (Places.Rinf K F)) :
    Places.ord P (incB K F (algebraMap K[X] (Places.Rfin K F) q)) ≤ 0 := by
  have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq
  set r : RatFunc K := (algebraMap K[X] (RatFunc K) q)⁻¹ with hr
  have hr0 : r ≠ 0 := inv_ne_zero hq'
  have hrO : r ∈ Places.Oinf K := by
    rw [Places.mem_Oinf_iff' K hr0, hr, RatFunc.intDegree_inv, RatFunc.intDegree_polynomial]
    omega
  set t : Places.Rinf K F := algebraMap (Places.Oinf K) (Places.Rinf K F) ⟨r, hrO⟩ with ht
  have ht0 : t ≠ 0 := by
    intro h
    apply hr0
    have h1 : (⟨r, hrO⟩ : Places.Oinf K) = 0 :=
      PlacesK.algebraMap_Oinf_Rinf_injective K F (h.trans (map_zero _).symm)
    exact congrArg Subtype.val h1
  have htF : algebraMap (Places.Rinf K F) F t = algebraMap (RatFunc K) F r := by
    rw [ht, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Places.Oinf K) (RatFunc K) F]
    rfl
  have hprod : incB K F (algebraMap K[X] (Places.Rfin K F) q) * algebraMap (Places.Rinf K F) F t = 1 := by
    rw [incB_poly, htF, hr, ← map_mul, mul_inv_cancel₀ hq', map_one]
  have hs0 : incB K F (algebraMap K[X] (Places.Rfin K F) q) ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have htF0 : algebraMap (Places.Rinf K F) F t ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have h1 := PlacesK.ord_mul P hs0 htF0
  rw [hprod, PlacesK.ord_algebraMap P ht0] at h1
  have h2 : Places.ord P (1 : F) = 0 := by simp [Places.ord]
  rw [h2] at h1
  omega

section AlgClosed

variable [IsAlgClosed K]

/-- **Generic fibres of `x`.** For all `c` off the roots of some `a ≠ 0` the fibre `x = c` has `n` points. -/
theorem exists_fib_card : ∃ a : K[X], a ≠ 0 ∧ ∀ c : K, a.eval c ≠ 0 →
    {φ : Places.Rfin K F →ₐ[K] K | φ (xB K F) = c}.Finite ∧
      Nat.card {φ : Places.Rfin K F →ₐ[K] K // φ (xB K F) = c} = finrank K[X] (Places.Rfin K F) := by
  obtain ⟨a, ha, h⟩ := IsogDegA.exists_card_fiber_eq_finSepDegree (R := K[X]) (B := Places.Rfin K F)
    (RatFunc K) F K
  refine ⟨a, ha, fun c hc => ?_⟩
  have hχ : (Polynomial.aeval c : K[X] →ₐ[K] K) a ≠ 0 := by rwa [coe_aeval_eq_eval]
  obtain ⟨hfin, hcard⟩ := h (Polynomial.aeval c) hχ
  let E : IsogDegA.fiber K (Places.Rfin K F) (Polynomial.aeval c) ≃
      {φ : Places.Rfin K F →ₐ[K] K // φ (xB K F) = c} := Equiv.subtypeEquivRight (fib_iff c)
  have hrank : Field.finSepDegree (RatFunc K) F = finrank K[X] (Places.Rfin K F) := by
    rw [Field.finSepDegree_eq_finrank_of_isSeparable]
    exact (IsIntegralClosure.rank K[X] (RatFunc K) F (Places.Rfin K F)).symm
  refine ⟨?_, ?_⟩
  · have : Finite {φ : Places.Rfin K F →ₐ[K] K // φ (xB K F) = c} := Finite.of_equiv _ E
    exact Set.finite_coe_iff.1 this
  · rw [← Nat.card_congr E, hcard, hrank]

end AlgClosed

end Fib

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacSymA_D =====
section

/-!
# S4-JacSymA, file D: `X^g` is integral

For `k` algebraically closed and `B` a finitely generated `k`-algebra that is a domain (an affine chart of an
integral curve), the coordinate ring `XPow k B g = ⨂[k] B` of `X^g` is a domain. Proof: `B ⊗[k] A` is a domain for
every `k`-algebra domain `A` (coordinates in a `k`-basis of `A`, evaluation at `k`-points of `B` and the
Nullstellensatz), and `X^(n+1) → B ⊗ X^n` is injective (it has the left inverse `B ⊗ X^n → X^(n+1)`).
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section liftFam

end liftFam

section cons

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}

theorem consHom_comp_unconsHom :
    (consHom (k := k) (B := B) (n := n)).comp unconsHom = AlgHom.id k (XPow k B (n + 1)) := by
  apply PiTensorProduct.algHom_ext
  intro i
  change consHom.comp (unconsHom.comp (inc i)) = (AlgHom.id k _).comp (inc i)
  rw [unconsHom, liftFam_inc]
  refine Fin.cases ?_ (fun j => ?_) i
  · ext b; simp [consHom]
  · ext b; simp [consHom, liftFam_inc_apply]

theorem unconsHom_injective : Function.Injective (unconsHom (k := k) (B := B) (n := n)) := fun x y hxy => by
  have h := congrArg (consHom (k := k) (B := B) (n := n)) hxy
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, consHom_comp_unconsHom, AlgHom.id_apply, AlgHom.id_apply] at h
  exact h

end cons

section domain

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B]

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]

variable (k B) in
/-- `X^g` is integral: `XPow k B g` is a domain (`k` algebraically closed, `B` a f.g. `k`-domain). -/
theorem isDomain_xPow (g : ℕ) : IsDomain (XPow k B g) := by
  induction g with
  | zero =>
    have hinv : (Algebra.ofId k (XPow k B 0)).comp (liftFam (S := k) Fin.elim0) = AlgHom.id k _ :=
      PiTensorProduct.algHom_ext (fun i => i.elim0)
    exact Function.Injective.isDomain (liftFam (k := k) (B := B) (S := k) (n := 0) Fin.elim0)
      (Function.LeftInverse.injective (g := Algebra.ofId k (XPow k B 0))
        (fun x => DFunLike.congr_fun hinv x))
  | succ n ih =>
    have := ih
    have := isDomain_tensor (k := k) (B := B) (A := XPow k B n)
    exact Function.Injective.isDomain _ unconsHom_injective

end domain

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Poly =====
section

/-!
# S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`

`X^g` for `X = A^1` is the polynomial ring in `g` variables (`polyEquiv`), `S_g`-equivariantly (`toMv_smul`), so
`Sym^g A^1 = Spec (k[X]^⊗g)^(S_g)` is the spectrum of the symmetric polynomials, which by the fundamental theorem of
symmetric polynomials is again a polynomial ring in `g` variables (`symPolyEquiv`).
-/

set_option autoImplicit false

open scoped TensorProduct
open Polynomial

namespace RamanujanPetersson.JacSym

section Poly

variable (k : Type*) [CommRing k] (g : ℕ)

variable {k g}

theorem toMv_comp_permHom (σ : Equiv.Perm (Fin g)) :
    (toMv k g).comp (permHom σ) = (MvPolynomial.rename σ).comp (toMv k g) := by
  apply PiTensorProduct.algHom_ext
  intro i
  apply Polynomial.algHom_ext
  change toMv k g (permHom σ (inc i Polynomial.X)) = MvPolynomial.rename σ (toMv k g (inc i Polynomial.X))
  rw [← AlgHom.comp_apply (permHom σ) (inc i), permHom_comp_inc, toMv_inc, toMv_inc]
  simp

theorem toMv_smul (σ : Equiv.Perm (Fin g)) (x : XPow k k[X] g) :
    toMv k g (σ • x) = MvPolynomial.rename σ (toMv k g x) := by
  rw [perm_smul_def, ← AlgHom.comp_apply, toMv_comp_permHom, AlgHom.comp_apply]

theorem mem_symRing_iff_isSymmetric (x : XPow k k[X] g) :
    x ∈ SymRing k k[X] g ↔ (toMv k g x).IsSymmetric := by
  rw [mem_symRing, MvPolynomial.IsSymmetric]
  refine forall_congr' fun σ => ?_
  rw [← toMv_smul, (toMv_injective k g).eq_iff]

variable (k g)

theorem map_symRing_eq :
    (SymRing k k[X] g).map (toMv k g) = MvPolynomial.symmetricSubalgebra (Fin g) k := by
  ext p
  rw [Subalgebra.mem_map, MvPolynomial.mem_symmetricSubalgebra]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_symRing_iff_isSymmetric x).1 hx
  · intro hp
    refine ⟨ofMv k g p, (mem_symRing_iff_isSymmetric _).2 ?_, ?_⟩
    · rwa [← AlgHom.comp_apply, toMv_comp_ofMv, AlgHom.id_apply]
    · rw [← AlgHom.comp_apply, toMv_comp_ofMv, AlgHom.id_apply]

/-- `Sym^g A^1` is the spectrum of the symmetric polynomials. -/
noncomputable def symEquiv : SymRing k k[X] g ≃ₐ[k] MvPolynomial.symmetricSubalgebra (Fin g) k :=
  ((polyEquiv k g).subalgebraMap (SymRing k k[X] g)).trans (Subalgebra.equivOfEq _ _ (map_symRing_eq k g))

/-- **L10** `Sym^g A^1 = A^g`: the fundamental theorem of symmetric polynomials. -/
noncomputable def symPolyEquiv : SymRing k k[X] g ≃ₐ[k] MvPolynomial (Fin g) k :=
  (symEquiv k g).trans (MvPolynomial.esymmAlgEquiv (Fin g) k (Fintype.card_fin g)).symm

theorem symEquiv_apply (x : SymRing k k[X] g) : (symEquiv k g x : MvPolynomial (Fin g) k) = toMv k g x := rfl

end Poly

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Map =====
section

/-!
# S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants

`xMap f : X^g → Y^g` and `symMap f : Sym^g → Sym^g` for an algebra map `f : B → B'`. Over a field, a surjective `f` has a
linear section `s`, and `s^⊗g` is `S_g`-equivariant, so `symMap f` is surjective in every characteristic.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section Map

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

theorem xMap_comp_permHom (f : B →ₐ[k] B') (σ : Equiv.Perm (Fin g)) :
    (xMap f).comp (permHom σ) = (permHom σ).comp (xMap f) := by
  apply PiTensorProduct.algHom_ext
  intro i
  change (xMap f).comp ((permHom σ).comp (inc i)) = (permHom σ).comp ((xMap f).comp (inc i))
  rw [permHom_comp_inc, xMap_inc, xMap_inc, ← AlgHom.comp_assoc, permHom_comp_inc]

end Map

section Section

end Section

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Noeth =====
section

/-!
# S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`

`X^g` and `Sym^g X` are of finite type over `k` (Artin-Tate for the invariants), `X^g` is a finite `Sym^g X`-module,
`Sym^g X` is Noetherian, `symMap` is functorial, and the kernel of a `k`-point of a ring `≃ₐ` a polynomial ring in `g`
variables is generated by `g` elements.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Comp

end Comp

section Noeth

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] {g : ℕ}

instance : Algebra.FiniteType k (XPow k B g) := finiteType_xPow

end Noeth

section Point

end Point

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_SymLoc =====
section

/-!
# S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)

If `B → B'` is injective and `B' = B[1/w]`, then `Sym^g B' = (Sym^g B)[1/N w]` with `N w = ∏_l w_l` (over a field `k`).
So the chart maps `Spec Sym^g B_A' → Spec Sym^g B_A` are open immersions.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section SymLoc

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

/-- `X'^g = X^g[1/N w]` on elements. -/
theorem exists_xMap_eq (f : B →ₐ[k] B') (w : B) (hs : ∀ b' : B', ∃ (n : ℕ) (b : B), f b = f w ^ n * b')
    (t : XPow k B' g) : ∃ (n : ℕ) (u : XPow k B g), xMap f u = (∏ l, inc l (f w)) ^ n * t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r b' =>
    choose n b hb using fun l => hs (b' l)
    refine ⟨∑ l, n l, r • PiTensorProduct.tprod k (fun l => w ^ (∑ l, n l - n l) * b l), ?_⟩
    rw [map_smul, xMap_tprod, mul_smul_comm, ← prod_inc, ← prod_inc, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← map_pow, ← map_mul, map_mul f, map_pow f, hb l, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))]
  | add t1 t2 h1 h2 =>
    obtain ⟨n1, u1, hu1⟩ := h1
    obtain ⟨n2, u2, hu2⟩ := h2
    refine ⟨n1 + n2, (∏ l, inc l w) ^ n2 * u1 + (∏ l, inc l w) ^ n1 * u2, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hu1, hu2, xMap_prod_inc]
    ring

end SymLoc

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_Crit =====
section

/-!
# S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`

`R` reduced of finite type over an algebraically closed field `k`. A map `μ` from the `k`-points of `R` to the
`k`-points of `Sym^n(B)` comes from a (unique) `k`-algebra map `Sym^n(B) → R` as soon as the pullback of every
norm `N(w)` is a function in `R`. Reason: `R` embeds into functions on its `k`-points (Nullstellensatz), and the
norms span `Sym^n(B)` (file O1). Also: values of `N(w)` and of the generic polynomial `E(w)` at a point `symPt a`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym Polynomial

section Crit

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]

variable {S : Type*} [CommRing S] [Algebra k S]

variable {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}

/-- The norm `N(w)` at the point `a_1 + ... + a_n`. -/
theorem symPt_normS (a : Fin n → (B →ₐ[k] k)) (w : B) : symPt a (normS k w) = ∏ l, a l w := by
  rw [symPt_apply, normS_coe, map_prod]
  exact Finset.prod_congr rfl fun l _ => AlgHom.congr_fun (ptOf_inc a l) w

end Crit

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Gram =====
section

/-!
# S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line

For `χ : Fin d → B` and `h : Fin (d+1) → B` the trace matrix `M[m, l] = tr(χ_m h_l)` has entries in
`S_d = SymRing k B d`. At the point `a_1 + ... + a_d` it equals `Eᵀ F` with `E[i, m] = a_i(χ_m)`,
`F[i, l] = a_i(h_l)`, so its cofactor vector is `det E • crossVec F` (`symPt_kerVec`). The section
`sPt = Σ_l c_l(A) h_l` vanishes at every `a_i`, and when one cofactor is nonzero every combination of
the `h_l` vanishing at all `a_i` is a multiple of it (`exists_eq_smul_sPt`).
Also: Nullstellensatz units (`isUnit_of_forall_ne_zero`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym Matrix

section CrossMul

end CrossMul

section Unit

end Unit

section Trace

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {d : ℕ}

theorem symPt_traceS (a : Fin d → (B →ₐ[k] k)) (w : B) : symPt a (traceS k w) = ∑ l, a l w := by
  rw [symPt_apply]
  show ptOf a (∑ l, inc l w) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => AlgHom.congr_fun (ptOf_inc a l) w

theorem traceMat_map (a : Fin d → (B →ₐ[k] k)) (χ : Fin d → B) (h : Fin (d + 1) → B) :
    (traceMat k χ h).map (symPt a) = (evMat a χ)ᵀ * evMat a h := by
  ext m l
  simp only [traceMat, evMat, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, symPt_traceS, map_mul]

theorem symPt_kerVec (a : Fin d → (B →ₐ[k] k)) (χ : Fin d → B) (h : Fin (d + 1) → B) (l : Fin (d + 1)) :
    symPt a (kerVec k χ h l) = (evMat a χ).det * crossVec (evMat a h) l := by
  have h1 := congr_fun (crossVec_map (symPt a).toRingHom (traceMat k χ h)) l
  have h2 : (traceMat k χ h).map (symPt a).toRingHom = (evMat a χ)ᵀ * evMat a h :=
    traceMat_map a χ h
  rw [h2, crossVec_mul, det_transpose] at h1
  exact h1.symm

variable (a : Fin d → (B →ₐ[k] k)) (χ : Fin d → B) (h : Fin (d + 1) → B)

theorem apply_sPt (i : Fin d) : a i (sPt a χ h) = 0 := by
  have h0 : ∑ l, a i (h l) * crossVec (evMat a h) l = 0 := congr_fun (mulVec_crossVec (evMat a h)) i
  simp only [sPt, map_sum, map_smul, symPt_kerVec, smul_eq_mul]
  calc ∑ l, (evMat a χ).det * crossVec (evMat a h) l * a i (h l)
      = (evMat a χ).det * ∑ l, a i (h l) * crossVec (evMat a h) l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h0, mul_zero]

variable {a χ h}

theorem det_ne_zero_of_kerVec {l0 : Fin (d + 1)} (hl : symPt a (kerVec k χ h l0) ≠ 0) :
    (evMat a χ).det ≠ 0 := by
  intro h0
  rw [symPt_kerVec, h0, zero_mul] at hl
  exact hl rfl

theorem crossVec_ne_zero_of_kerVec {l0 : Fin (d + 1)} (hl : symPt a (kerVec k χ h l0) ≠ 0) :
    crossVec (evMat a h) ≠ 0 := by
  intro h0
  rw [symPt_kerVec, h0, Pi.zero_apply, mul_zero] at hl
  exact hl rfl

/-- The points of a good `A` are distinct. -/
theorem injective_of_kerVec {l0 : Fin (d + 1)} (hl : symPt a (kerVec k χ h l0) ≠ 0) :
    Function.Injective a := by
  intro i j hij
  by_contra hne
  exact det_ne_zero_of_kerVec hl
    (Matrix.det_zero_of_row_eq hne (funext fun m => by simp [evMat, hij]))

/-- **The kernel line.** A combination of the `h_l` vanishing at every `a_i` is a multiple of `s_A`. -/
theorem exists_eq_smul_sPt {l0 : Fin (d + 1)} (hl : symPt a (kerVec k χ h l0) ≠ 0) (y : Fin (d + 1) → k)
    (hy : ∀ i, a i (∑ l, y l • h l) = 0) : ∃ t : k, ∑ l, y l • h l = t • sPt a χ h := by
  have hc := crossVec_ne_zero_of_kerVec hl
  have hE := det_ne_zero_of_kerVec hl
  have hmem : y ∈ LinearMap.ker (evMat a h).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    have := hy i
    simp only [map_sum, map_smul, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, evMat, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [ker_eq_span_crossVec_self _ hc, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  refine ⟨t * ((evMat a χ).det)⁻¹, ?_⟩
  rw [← ht]
  simp only [sPt, symPt_kerVec, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  field_simp

theorem mem_span_sPt {l0 : Fin (d + 1)} (hl : symPt a (kerVec k χ h l0) ≠ 0) {f : B}
    (hf : f ∈ Submodule.span k (Set.range h)) (hz : ∀ i, a i f = 0) : f ∈ k ∙ sPt a χ h := by
  obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  obtain ⟨t, ht⟩ := exists_eq_smul_sPt hl y hz
  rw [ht]
  exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)

end Trace

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_MonPts =====
section

/-!
# S4-JacLaw, file O6c: monic generic polynomial, the zero set of a section, exact division

* `monPoly w ∈ Sym^d(B)[X]`: the monic polynomial `∏_l (X - w_l)` with symmetric coefficients
  (`map_symPt_monPoly`: its value at the point `a_1 + ... + a_d` is `∏_l (X - a_l(w))`).
* `exists_zeroSet`: for `s ∈ B` with `B/(s)` finite-dimensional over the algebraically closed `k` and
  one `w0` whose multiplication has separable characteristic polynomial, the `k`-points of `B` vanishing
  at `s` form a finset `Z` with `#Z = dim B/(s)` and `charpoly (w mod s) = ∏_{φ ∈ Z} (X - φ(w))`.
* `prod_divByMonic_sdiff`, `enumF` / `prod_enumF`, `prod_eq_sign_coeff_zero`: the exact division
  `∏_Z /ₘ ∏_A = ∏_{Z \ A}`, an enumeration of a finset, and `∏ u = (-1)^# · coeff 0 (∏ (X - u))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym Polynomial Module

section MonPoly

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

theorem map_permHom_monE (σ : Equiv.Perm (Fin g)) (w : B) :
    (monE (k := k) (g := g) w).map (permHom σ).toRingHom = monE w := by
  have h : ∀ l : Fin g, (permHom σ) (inc (k := k) l w) = inc (σ l) w := fun l => by
    rw [← AlgHom.comp_apply, permHom_comp_inc]
  simp only [monE, Polynomial.map_prod, Polynomial.map_sub, map_C, map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h]
  exact Fintype.prod_equiv σ _ _ (fun _ => rfl)

theorem monE_coeff_mem (w : B) (j : ℕ) : (monE (k := k) (g := g) w).coeff j ∈ SymRing k B g := by
  rw [mem_symRing]
  intro σ
  rw [perm_smul_def]
  have := congrArg (fun p => p.coeff j) (map_permHom_monE (k := k) σ w)
  simp only [coeff_map] at this
  exact this

theorem monE_mem_lifts (w : B) : monE (k := k) (g := g) w ∈ lifts (SymRing k B g).val.toRingHom := by
  rw [lifts_iff_coeff_lifts]
  intro j
  exact ⟨⟨_, monE_coeff_mem w j⟩, rfl⟩

/-- `∏_l (X - w_l)` with coefficients in `Sym^g(B)`. -/
noncomputable def monPoly (w : B) : (SymRing k B g)[X] :=
  Classical.choose ((mem_lifts _).mp (monE_mem_lifts (k := k) (g := g) w))

theorem map_monPoly (w : B) : (monPoly (k := k) (g := g) w).map (SymRing k B g).val.toRingHom = monE w :=
  Classical.choose_spec ((mem_lifts _).mp (monE_mem_lifts (k := k) (g := g) w))

theorem monic_monPoly (w : B) : (monPoly (k := k) (g := g) w).Monic := by
  have hinj : Function.Injective (SymRing k B g).val.toRingHom := fun _ _ h => Subtype.ext h
  rw [hinj.monic_map_iff, map_monPoly]
  exact monic_monE w

/-- The monic generic polynomial at the point `a_1 + ... + a_g`. -/
theorem map_symPt_monPoly (a : Fin g → (B →ₐ[k] k)) (w : B) :
    (monPoly (k := k) (g := g) w).map (symPt a).toRingHom = ∏ l, (X - C (a l w)) := by
  have h : (symPt a).toRingHom = (ptOf a).toRingHom.comp (SymRing k B g).val.toRingHom := rfl
  rw [h, ← Polynomial.map_map, map_monPoly, monE, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Polynomial.map_sub, map_C, map_X]
  congr 2
  exact AlgHom.congr_fun (ptOf_inc a l) w

end MonPoly

section Zero

end Zero

section Div

end Div

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Add =====
section

/-!
# S4-JacLaw, file O7: addition `Sym^d × Sym^e → Sym^(d+e)`

`addMap : Sym^(d+e)(B) →ₐ Sym^d(B) ⊗ Sym^e(B)` is the `k`-algebra map of the morphism `(A, A') ↦ A + A'`,
built by the morphism criterion `liftPts` (the norm `N(w)` pulls back to `N(w) ⊗ N(w)`). The tensor
product is a f.g. domain (`isDomain_tensor`), so `k`-points determine maps into it. Points: for tuples
`a`, `b` lifting the two factors of a point `x`, `x ∘ addMap = symPt (Fin.append a b)` (`comp_addMap_eq`);
`addMap` is symmetric (`comm_addMap`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym

section Ext

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- The norm at the point `a + b`. -/
theorem symPt_append {d e : ℕ} (a : Fin d → (B →ₐ[k] k)) (b : Fin e → (B →ₐ[k] k)) (w : B) :
    symPt (Fin.append a b) (normS k w) = symPt a (normS k w) * symPt b (normS k w) := by
  rw [symPt_normS, symPt_normS, symPt_normS, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

end Ext

section Tensor

end Tensor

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

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B]
  {R : Type*} [CommRing R] [Algebra k R] [IsReduced R] [Algebra.FiniteType k R]

theorem padPt_normS {n r d : ℕ} (φ : SymRing k B n →ₐ[k] R) (c : Fin r → (B →ₐ[k] k)) (hd : n + r = d)
    (x : R →ₐ[k] k) (w : B) : padPt φ c hd x (normS k w) = x (φ (normS k w)) * ∏ i, c i w := by
  subst hd
  rw [padPt, symPt_normS]
  simp only [Fin.cast_eq_self]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← symPt_normS, symPt_liftTuple]
  rfl

/-- **Padding map** `Sym^d → R`, points `x ↦ φ(x) + c`. -/
noncomputable def padMap {n r d : ℕ} (φ : SymRing k B n →ₐ[k] R) (c : Fin r → (B →ₐ[k] k)) (hd : n + r = d) :
    SymRing k B d →ₐ[k] R :=
  liftPts (padPt φ c hd) fun w => ⟨φ (normS k w) * algebraMap k R (∏ i, c i w), fun x => by
    rw [map_mul, AlgHom.commutes, padPt_normS]; rfl⟩

theorem comp_padMap {n r d : ℕ} (φ : SymRing k B n →ₐ[k] R) (c : Fin r → (B →ₐ[k] k)) (hd : n + r = d)
    (x : R →ₐ[k] k) : x.comp (padMap φ c hd) = padPt φ c hd x :=
  comp_liftPts _ _ x

theorem sumPt_normS {n m : ℕ} (φ : SymRing k B n →ₐ[k] R) (ψ : SymRing k B m →ₐ[k] R) (x : R →ₐ[k] k) (w : B) :
    sumPt φ ψ x (normS k w) = x (φ (normS k w)) * x (ψ (normS k w)) := by
  rw [sumPt, symPt_append, symPt_liftTuple, symPt_liftTuple]
  rfl

/-- **Sum map** `Sym^(n+m) → R`, points `x ↦ φ(x) + ψ(x)`. -/
noncomputable def sumMap {n m : ℕ} (φ : SymRing k B n →ₐ[k] R) (ψ : SymRing k B m →ₐ[k] R) :
    SymRing k B (n + m) →ₐ[k] R :=
  liftPts (sumPt φ ψ) fun w => ⟨φ (normS k w) * ψ (normS k w), fun x => by rw [map_mul, sumPt_normS]⟩

theorem comp_sumMap {n m : ℕ} (φ : SymRing k B n →ₐ[k] R) (ψ : SymRing k B m →ₐ[k] R) (x : R →ₐ[k] k) :
    x.comp (sumMap φ ψ) = sumPt φ ψ x :=
  comp_liftPts _ _ x

end Morph

section Uniq

namespace NuData

end NuData

end Uniq

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Div =====
section

/-!
# S4-JacLaw, file O8d: divisors of good sections

* `not_isField_Rfin`; `ptP φ`: the prime divisor `ker φ` of a point `φ` of the chart `B = Rfin K F`
  (`ptP_injective`, `exists_ptP`, `mem_ptP`).
* `Zdiv S = Σ_{φ ∈ S} [ptP φ]`: `Zdiv_inl_ptP`, `Zdiv_inr`, `Zdiv_union`, `Zdiv_nonneg`, `Zdiv_injective`.
* `cnt_ne_zero_iff`: `cnt P b ≠ 0 ↔ b ∈ P`; `apply_eq_zero_of_ord`.
* **`div_sec`**: at a good point the `N` zeros of `s = sec y` are simple, `div s = Zdiv Z(s) - Hn`;
  `div_sec'`: `div s = Zdiv (ptSet y) + Zdiv (nuF y) - Hn`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Div

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The prime divisor of a point of the chart. -/
noncomputable def ptP (φ : Places.Rfin K F →ₐ[K] K) : HeightOneSpectrum (Places.Rfin K F) :=
  ptDivEquiv (not_isField_Rfin K F) φ

theorem mem_ptP {φ : Places.Rfin K F →ₐ[K] K} {b : Places.Rfin K F} : b ∈ (ptP φ).asIdeal ↔ φ b = 0 := by
  rw [ptP, ptDivEquiv_asIdeal]
  exact RingHom.mem_ker

theorem ptP_injective : Function.Injective (ptP (K := K) (F := F)) := (ptDivEquiv _).injective

theorem exists_ptP (P : HeightOneSpectrum (Places.Rfin K F)) : ∃ φ : Places.Rfin K F →ₐ[K] K, ptP φ = P :=
  (ptDivEquiv _).surjective P

theorem apply_eq_zero_of_ord {φ : Places.Rfin K F →ₐ[K] K} {t : Places.Rfin K F} (ht : t ≠ 0)
    (h : 1 ≤ Places.ord (ptP φ) (incB K F t)) : φ t = 0 := by
  rw [incB_apply, PlacesK.ord_algebraMap _ ht] at h
  exact mem_ptP.1 ((cnt_ne_zero_iff _ ht).1 (by omega))

end Div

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

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecA

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

theorem finite_zero {t : Rfin K F} (ht0 : t ≠ 0) : {φ : Rfin K F →ₐ[K] K | φ t = 0}.Finite := by
  refine ((PlacesK.finite_cnt ht0).preimage ptP_injective.injOn).subset fun φ hφ => ?_
  exact (cnt_ne_zero_iff _ ht0).2 (mem_ptP.2 hφ)

end SecA

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacLaw_Law =====
section

/-!
# S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities

* `eq_of_ptSet_eq`: reduced points of `Sym^n` with the same support are equal.
* `back_mr`, `back_rm` (supports, two swap steps each): `r(a, m(a,b)) = b` and `m(a, r(a,c)) = c`.
* Generic source `T` (reduced, f.g.): `mOut D3 D2 c0 c1 φa φb : Sym^g → T[1/u3][1/u2]` with points
  `ν2(ν3(a + b + c0) + c1)`, and `rOut D3 D2 c0 c1 φa φc` with points `ν3(a + ν2(c + c1) + c0)` (the inverse
  `l(c,b)` of the other translation is `rOut` with `φa := φb` and its own data); point lemmas `pts_mOut`, `pts_rOut`.
* Composite identities at points: `r_mOut`, `l_mOut`, `m_rOut`, `m_lOut`.
* `LawData K F`: padding tuples and six choice data (roles m, r, l at levels 3 and 2, same `Hn` per level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

open Classical in
theorem eq_of_ptSet_eq {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}
    {y y' : SymRing k B n →ₐ[k] k} (h : ptSet y = ptSet y') (hc : (ptSet y).card = n) : y = y' := by
  have hi : ∀ z : SymRing k B n →ₐ[k] k, (ptSet z).card = n → Function.Injective (liftTuple z) := by
    intro z hz i j hij
    have h1 : (Finset.univ.image (liftTuple z)).card = (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hz
    exact Finset.card_image_iff.1 h1 (Finset.mem_coe.2 (Finset.mem_univ i))
      (Finset.mem_coe.2 (Finset.mem_univ j)) hij
  have e := symPt_eq_of_image_eq (hi y hc) (hi y' (h ▸ hc)) h
  rwa [symPt_liftTuple, symPt_liftTuple] at e

namespace NuData

end NuData

section Maps

end Maps

section Comp

end Comp

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Inst =====
section

/-!
# S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`

* `nestK v : T[1/w][1/v] → T[1/(w·num v)]` (`numA v`), `nestK_base`; `nestC f`, `tgtW f` read `v` off the type of `f`.
* `TT K S := S ⊗[K] S` with `iLg`, `iRg`: every `S`-instance through `CommRing S` (the path of `PreChunk K S`;
  a tensor product elaborated directly at `S_g` takes Subalgebra instances and its defeq checks time out).
* `LawData`: `mOutL rOutL lOutL`, `mU rU lU`, `ωm μm ωr ρr ωl lal`, bases `mB rB lB`.
  Base lemmas are in `Def_RP_JacLaw_InstBase`, the point relations in `Def_RP_JacLaw_InstL`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Nest

variable {K : Type u} [Field K] [IsAlgClosed K] {T : Type u} [CommRing T] [Algebra K T] [Algebra.FiniteType K T]
  {w : T} (v : Localization.Away w)

theorem nest1_comp : (nest1 v).comp (awayι w) = awayι (K := K) (numA v) := liftPt_comp _ _ _

/-- `T[1/w][1/v] → T[1/(w·num v)]`. -/
noncomputable def nestK : Localization.Away v →ₐ[K] Localization.Away (numA v) :=
  liftPt (nest1 v) v fun y => (numA_pt v (y.comp (nest1 v))).1 (by
    rw [AlgHom.comp_assoc, nest1_comp]; exact baseAway_ne (numA v) y)

theorem nestK_comp : (nestK (K := K) v).comp (awayι v) = nest1 v := liftPt_comp _ _ _

theorem nestK_base {A : Type u} [CommRing A] [Algebra K A] (y : Localization.Away (numA v) →ₐ[K] K)
    (φ : A →ₐ[K] T) :
    (baseAway w (baseAway v (y.comp (nestK v)))).comp φ = y.comp ((awayι (numA v)).comp φ) := by
  have e : (y.comp (nestK v)).comp (awayι v) = y.comp (nest1 v) := by rw [AlgHom.comp_assoc, nestK_comp]
  show (((y.comp (nestK v)).comp (awayι v)).comp (awayι w)).comp φ = _
  rw [e, AlgHom.comp_assoc y (nest1 v), nest1_comp, AlgHom.comp_assoc]

end Nest

section NestC

end NestC

section TT

end TT

section Inst

namespace LawData

end LawData

end Inst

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

variable {k : Type*} [Field k]

theorem exists_kerData {B : Type*} [CommRing B] [Algebra k B] {d : ℕ} (L : Submodule k B)
    (hL : FiniteDimensional k L) (hfr : finrank k L = d + 1) (a : Fin d → (B →ₐ[k] k)) (ha : Function.Injective a)
    {s : B} (hsL : s ∈ L) (hs0 : s ≠ 0) (hrank : ∀ t ∈ L, (∀ i, a i t = 0) → ∃ c : k, t = c • s) :
    ∃ (h : Fin (d + 1) → B) (χ : Fin d → B) (l0 : Fin (d + 1)), (∀ l, h l ∈ L) ∧ LinearIndependent k h ∧
      symPt a (kerVec k χ h l0) ≠ 0 ∧ ∃ c : k, c ≠ 0 ∧ sPt a χ h = c • s := by
  let b := finBasisSub L hL hfr
  have hcross := crossVec_evMat_ne_zero b a hsL hs0 hrank
  obtain ⟨χ, hχ⟩ := exists_delta a ha
  have hdetχ : (evMat a χ).det = 1 := by
    have he1 : evMat a χ = 1 := by
      ext i m
      rw [evMat, Matrix.of_apply, hχ, Matrix.one_apply]
    rw [he1, Matrix.det_one]
  obtain ⟨l0, hl0⟩ : ∃ l0, crossVec (evMat a (fun l => (b l : B))) l0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hcross (funext hc)
  have hker : symPt a (kerVec k χ (fun l => (b l : B)) l0) ≠ 0 := by
    rw [symPt_kerVec, hdetχ, one_mul]
    exact hl0
  have hli : LinearIndependent k (fun l => (b l : B)) :=
    b.linearIndependent.map' L.subtype (Submodule.ker_subtype _)
  have hS0 := sPt_ne_zero hli hker
  have hSmem : sPt a χ (fun l => (b l : B)) ∈ L :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (b l).2
  obtain ⟨c, hc⟩ := hrank _ hSmem (apply_sPt a χ _)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hS0 hc
  exact ⟨fun l => (b l : B), χ, l0, fun l => (b l).2, hli, hker, c, hc0, hc⟩

end AbsNu

section GenNu

namespace NuData

end NuData

end GenNu

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkA_G =====
section

/-!
# Group chunk A5 (unit S4-JacChunkA): the glued scheme `G`

For a subgroup `H` of `Bir k X`: charts `X` indexed by `H`, overlaps `V σ τ := W (τ⁻¹ σ)` and transitions
`x ↦ (τ⁻¹ σ) x` form pointwise gluing data `gD H`. `G H` is the glued scheme, `ι H σ : X ⟶ G H` the charts
(open immersions), `sG H` the structure morphism to `Spec k` (lft), `G H` is reduced and irreducible, and
`L H h` (chart `σ ↦ h σ`) is the left action of `H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

variable (H : Subgroup (Bir k X))

/-- The glued scheme. -/
noncomputable abbrev G : Scheme.{u} := (gD H).toGlueData.glued

/-- The chart of index `σ`. -/
noncomputable abbrev ι (σ : H) : X ⟶ G H := (gD H).toGlueData.ι σ

lemma ι_glue (σ τ : H) : tHH H σ τ ≫ (VH H τ σ).ι ≫ ι H τ = (VH H σ τ).ι ≫ ι H σ :=
  (gD H).toGlueData.glue_condition σ τ

/-- The structure morphism of `G H`. -/
noncomputable def sG : G H ⟶ Spec (.of k) :=
  Multicoequalizer.desc _ _ (fun _ => X ↘ Spec (.of k)) (by
    rintro ⟨σ, τ⟩
    exact ((Category.assoc _ _ _).trans (tHH_over H σ τ)).symm)

lemma ι_sG (σ : H) : ι H σ ≫ sG H = X ↘ Spec (.of k) := Multicoequalizer.π_desc _ _ _ _ _

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkA_Pt =====
section

/-!
# Group chunk A6, part 2 (unit S4-JacChunkA): the closed points of `G` are `H`

For a strict chunk `C` with `H := C.H` and `G := G C.H`:
* `ι_eq_iff_mul`: for closed `x y`, `ι σ x = ι τ y ↔ σ λ_x = τ λ_y`;
* `Pt C : {g : G // IsClosed {g}} → C.H`, `ι σ x ↦ σ λ_x` (`Pt_ι`), equivariant for the left action (`Pt_L`);
* `PtEquiv C : {g : G // IsClosed {g}} ≃ C.H`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

section Charts

variable (H : Subgroup (Bir k X))

lemma exists_chart (g : G H) : ∃ σ : H, ∃ x : X, ι H σ x = g :=
  (gD H).toGlueData.ι_jointly_surjective g

lemma ι_eq_rel (σ τ : H) (x y : X) (h : ι H σ x = ι H τ y) :
    ∃ hW : x ∈ VH H σ τ, (tHH H σ τ ⟨x, hW⟩).1 = y := by
  obtain ⟨⟨x', hx'⟩, hz1, hz2⟩ := ((gD H).toGlueData.ι_eq_iff σ τ x y).1 h
  have e1 : x' = x := hz1
  have e2 : (tHH H σ τ ⟨x', hx'⟩).1 = y := hz2
  subst e1
  exact ⟨hx', e2⟩

end Charts

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Mul =====
section

/-!
# Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`

* `G` is geometrically reduced over `k` (its charts are copies of `X`);
* `Rt τ`: a chosen right translation by `τ ∈ H`;
* `mu`: glued over the charts `G ×_k X ⟶ G ×_k G`, `(g, x) ↦ (g, ι τ x)`, from `(g, x) ↦ act (R_τ g, x)`;
  `PtT (mu t) = PtT (pr₁ t) * PtT (pr₂ t)` at closed points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

/-- `G` is geometrically reduced over `k`: base changes of its charts are base changes of `X`. -/
instance geometricallyReduced_sG (H : Subgroup (Bir k X)) : GeometricallyReduced (sG H) := by
  constructor
  intro K _ y Z fst snd h
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := (gD H).toGlueData.openCover.pullback₁ fst)
  intro σ
  have hl : IsPullback (pullback.fst fst (ι H σ)) (pullback.snd fst (ι H σ)) fst (ι H σ) :=
    IsPullback.of_hasPullback _ _
  have hp := (hl.paste_horiz h.flip).flip
  exact GeometricallyReduced.geometrically_isReduced (f := X ↘ Spec (.of k)) y _ _
    (by rw [← ι_sG H σ]; exact hp)

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_PicSurj =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)

* `phi1 : Sym¹ B → B` (identity on points), `ptSet_phi1`, `liftTuple_phi1`;
* `rangeJ K F`: the image of `jacPic0` in `Pic`; `psiJ_mem_rangeJ`; `psiJ_of_pt` (points `y` of `S_g` with `y u0 ≠ 0`);
* **`jacPic0_surjective`**: for `g ≥ 1` the points `Q + c` (`c` = all but one point of a fixed point of `X0`) give
  `[Q] - [q0] ∈ rangeJ` for all `Q` off the zeros of `f = padMap phi1 c u0`, and `pic0_le_of_gen` finishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section One

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] [IsReduced B]
  [Algebra.FiniteType k B]

/-- `Sym¹ B → B`, the identity on points. -/
noncomputable def phi1 : SymRing k B 1 →ₐ[k] B :=
  liftPts (fun x => symPt (fun _ => x)) fun w => ⟨w, fun x => by rw [symPt_normS]; simp⟩

theorem comp_phi1 (x : B →ₐ[k] k) : x.comp (phi1 (k := k) (B := B)) = symPt (fun _ => x) :=
  comp_liftPts _ _ x

end One

section Surj

end Surj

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

open RamanujanPetersson.Places (Rfin Rinf)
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

omit hx in
include hu in
theorem tuple_ne_zero (y : R →ₐ[K] K) (l : Fin n') : liftTuple (y.comp φ') l (xS K F c0) ≠ 0 := by
  have h := hu.map y
  have e := symPt_normS (liftTuple (y.comp φ')) (xS K F c0)
  rw [symPt_liftTuple, AlgHom.comp_apply] at e
  rw [e] at h
  exact Finset.prod_ne_zero_iff.1 h.ne_zero l (Finset.mem_univ l)

end ConvSym

end AJConv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Ker2 =====
section

/-!
# S4-JacSymB, file E1: functions vanishing to high order along the fibre lie in `M^2`

For a `k`-point `symPt a` of `Sym^g X` with maximal ideal `M`, and `K_n = ⋂_{ψ ∈ a} (ker ψ)^n`, the kernel of
`Sym^g B → Sym^g (B / K_n)` lies in `M^2` for `n` large (radical + Artin-Rees for the finite module `X^g`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Ker2

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

omit [IsDomain B] in
open scoped Classical in
/-- The coordinate copies of the ideal of the support lie in the radical of `M · X^g`. -/
theorem span_inc_le_radical (a : Fin g → (B →ₐ[k] k)) :
    Ideal.span (⋃ l : Fin g, inc l '' ((⨅ ψ ∈ Finset.univ.image a, RingHom.ker ψ : Ideal B) : Set B)) ≤
      (Ideal.map (algebraMap (SymRing k B g) (XPow k B g)) (RingHom.ker (symPt a))).radical := by
  classical
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  rintro Q ⟨hQ, hQp⟩
  have hc : Q.comap (algebraMap (SymRing k B g) (XPow k B g)) = RingHom.ker (symPt a) :=
    ((ker_isMaximal (symPt a)).eq_of_le (Ideal.comap_ne_top _ hQp.ne_top)
      (Ideal.map_le_iff_le_comap.1 hQ)).symm
  have hQm : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q (hc ▸ ker_isMaximal _)
  obtain ⟨ψ, hψ⟩ := exists_algHom_ker_eq (k := k) Q
  let b : Fin g → (B →ₐ[k] k) := fun l => ψ.comp (inc l)
  have hψb : ψ = ptOf b := algHom_ext_inc (fun l => (ptOf_inc b l).symm)
  have hsym : symPt b = symPt a := by
    apply algHom_eq_of_ker_eq
    rw [← hc]
    ext s
    rw [RingHom.mem_ker, Ideal.mem_comap, ← hψ, RingHom.mem_ker, hψb]
    rfl
  have hm := mset_eq_of_symPt_eq b a hsym
  rw [Ideal.span_le]
  intro t ht
  rw [Set.mem_iUnion] at ht
  obtain ⟨l, j, hj, rfl⟩ := ht
  have hbl : b l ∈ Finset.univ.image a := by
    have hmem : b l ∈ (mset b : Multiset (B →ₐ[k] k)) := by simp [mset_coe]
    rw [hm, mset_coe] at hmem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hmem
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  have hj' : j ∈ RingHom.ker (b l) := Submodule.mem_iInf _ |>.1 (Submodule.mem_iInf _ |>.1 hj (b l)) hbl
  rw [SetLike.mem_coe, ← hψ, RingHom.mem_ker]
  exact (RingHom.mem_ker).1 hj'

end Ker2

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Height =====
section

/-!
# S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`

Specialising the first `j` coordinates at a `k`-point gives a strictly increasing chain of `g + 1` primes of `X^g`
below the point; integrality (incomparability) keeps it strict on `Sym^g X`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Height

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

/-- Height of a `k`-point of `Sym^g X` is at least `g`. -/
theorem le_height_ker (hB : ¬ IsField B) (a : Fin g → (B →ₐ[k] k)) :
    (g : ℕ∞) ≤ (RingHom.ker (symPt a)).height := by
  have : IsDomain (XPow k B g) := isDomain_xPow k B g
  have hpr : ∀ j, (RingHom.ker (specHom a j)).IsPrime := fun j => RingHom.ker_isPrime _
  have key : ∀ j ≤ g, (j : ℕ∞) ≤
      ((RingHom.ker (specHom a j)).comap (algebraMap (SymRing k B g) (XPow k B g))).height := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      obtain ⟨t, ht1, ht2⟩ := exists_mem_ker_specHom_succ hB a j (by omega)
      have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := SymRing k B g) (ker_specHom_le_succ a j)
        ⟨ht1, ht2⟩ (Algebra.IsIntegral.isIntegral t)
      calc ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ ((RingHom.ker (specHom a j)).comap (algebraMap (SymRing k B g) (XPow k B g))).height + 1 := by
          gcongr
          exact ih (by omega)
        _ ≤ _ := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  refine (key g le_rfl).trans (Ideal.height_mono ?_)
  intro s hs
  rw [Ideal.mem_comap, RingHom.mem_ker, specHom_top, AlgHom.comp_apply, Algebra.ofId_apply] at hs
  rw [RingHom.mem_ker]
  exact (algebraMap k (XPow k B g)).injective (by rw [map_zero]; exact hs)

end Height

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_CoreB_Key =====
section

/-!
# Core B, O6: `‖deg F‖_l = ‖det F(M)‖_l` through Tate coordinates (for `deg F ≠ 0`)

* Tate matrices are closed under `0`, `-`, `+`, integer constants and polynomial evaluation (`isTateMat_aeval`).
* `h1inj_of_injective`, `h1span_of_card`: the basis hypotheses of CoreA from injectivity of `tateMap 1` and the count
  `#D[l] ≤ l^s`.
* `iotaG`: `D = l^k0 A ↪ Pic⁰(X̄)`, `π`-equivariant; `card_kerD`: `#ker F(π|D) = l ^ v_l(#ker F(π))`.
* `norm_deg_eq_norm_det` (hkey for `deg F ≠ 0`).
-/

set_option autoImplicit false

open Polynomial
open scoped Matrix

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

section Gen

variable {G : Type*} [AddCommGroup G] {l : ℕ} [Fact l.Prime]
variable (hdiv : ∀ y : G, ∃ z, l • z = y) {s : ℕ} (b1 : Fin s → G) (hb1 : ∀ i, l • b1 i = 0)

theorem isTateMat_aeval {φ : AddMonoid.End G} {M : Matrix (Fin s) (Fin s) ℤ_[l]}
    (h : IsTateMat hdiv b1 hb1 φ M) (P : ℤ[X]) : IsTateMat hdiv b1 hb1 (aeval φ P) (aeval M P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add]; exact isTateMat_add hdiv b1 hb1 hP hQ
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
      Int.coe_castRingHom]
    exact (isTateMat_intCast hdiv b1 hb1 a).mul hdiv b1 hb1 (h.pow hdiv b1 hb1 n)

end Gen

section Spec

end Spec

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_Cone_ResBdry =====
section

/-!
# S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level

S3 setting: a function field `F / 𝔽_q`, the chart `(Rfin, F, Rinf)` and a finite level `L ≤ K_U`.
* `hasFiniteQuotients_of_finiteQuot`: the S3 finiteness class gives Mathlib's `Ring.HasFiniteQuotients`.
* `finite_card_quot_sup`: `card_quot_sup_le` together with finiteness of the residue field.
* `exists_bdry_pow`: one `m0 > 0` with `y ^ (q ^ (m0 j)) ≡ y` modulo every boundary prime of `L`.
* `exists_prim_sup`: a level containing `K(𝔽_{p^(e m)})` contains a primitive `(q^m - 1)`-th root of unity.
* (`card_bdry_sup`, exact boundary degrees, is in `Def_RP_Cone_ResBdry2`.)
* `card_fin_level`: every finite residue field of a level containing `𝔽_{q^m}` has `q^(m k)` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section Chart

end Chart

section Level

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq}

/-- **Finite residue fields at a level containing `𝔽_{q^m}`** (the hypothesis `hdf` of `dvd_sum_bdry`). -/
theorem card_fin_level (M : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F M]
    [Algebra.IsSeparable F M] [IsDedekindDomain (integralClosure (Places.Rfin Fq F) M)] {m : ℕ} (hm : 0 < m)
    {ζ : M} (hζ : IsPrimitiveRoot ζ (Fintype.card Fq ^ m - 1))
    (y : HeightOneSpectrum (integralClosure (Places.Rfin Fq F) M)) :
    ∃ k : ℕ, Nat.card (integralClosure (Places.Rfin Fq F) M ⧸ y.asIdeal) = Fintype.card Fq ^ (m * k) := by
  have hc := card_equiv' (S' := integralClosure (Places.Rfin Fq F) M) (finEquivM Fq M) ((HeightOneSpectrum.equivOfRingEquiv (finEquivM Fq M)).symm y)
  rw [Equiv.apply_symm_apply] at hc
  haveI : Finite (integralClosure (Places.Rfin Fq F) M ⧸ y.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  haveI : y.asIdeal.IsMaximal := y.isMaximal
  exact card_quot_levelField (R := Places.Rfin Fq F) hm hζ y.asIdeal

end Level

end

end Residue
end RamanujanPetersson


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

/-! ### The chart of `K` over `∞` in terms of `O_∞(𝔽_q)` -/

/-- An element of `K_U` lies in the chart over `∞` iff it is integral over `O_∞(𝔽_q)` in `K̄`. -/
theorem isIntegral_chartK_iff (x : maxUnram (Rfin Fq K) K) :
    IsIntegral (Rinf Fq K) x ↔ IsIntegral (Oinf Fq) (x : AlgebraicClosure K) := by
  have : Algebra.IsIntegral (Oinf Fq) (Rinf Fq K) := ⟨fun r => integralClosure.isIntegral r⟩
  rw [IntermediateField.coe_isIntegral_iff]
  exact ⟨fun h => isIntegral_trans x h, fun h => h.tower_top⟩

end ChartE

end

end Lefschetz
end RamanujanPetersson


end


