-- Prove2me | Definitions.hex_3b.hex_1e.Def_RPLib_FX_Lisse2D_046
-- name    : RPLib_FX_Lisse2D_046
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:17:04.837177+00:00
-- url     : https://prove2.me/theorems/3b1ebfce-c12e-5967-aade-c72e682deef7
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 046
-- statement:
--   File 046 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
--   * `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
--   * `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
--   * `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
--   * `S4.Def_RP_JacChunkB_Sep`: Group chunk B5, part 2 (unit S4-JacChunkB): `G` is separated
--   * `S4.Def_RP_JacDivisors_E`: S4-JacDivisors E (O6: localizations of regular local rings)
--   * `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
--   * `S4.Def_RP_IntersectB_Pen3`: S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function
--   * `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
--   * `S4.Def_RP_IsogDegB_Sep`: S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity
--   * `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
--   * `S4.Def_RP_IntersectC_NonDom`: S4-IntersectC, file NonDom: the projection formula (L35, O6)
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_EtCompact_RelSq3`: S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`
--   * `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_42.hex_73.Def_RPLib_FX_Lisse2D_039
import Definitions.hex_a0.hex_28.Def_RPLib_FX_Lisse2D_040
import Definitions.hex_17.hex_73.Def_RPLib_FX_Lisse2D_041
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042
import Definitions.hex_1c.hex_89.Def_RPLib_FX_Lisse2D_043
import Definitions.hex_46.hex_d5.Def_RPLib_FX_Lisse2D_044

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 046

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
* `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
* `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
* `S4.Def_RP_JacComplete_Sep2`: The Jacobian (unit S4-JacComplete), part `Sep2` (separating elements; Mathlib only)
* `S4.Def_RP_JacChunkB_Sep`: Group chunk B5, part 2 (unit S4-JacChunkB): `G` is separated
* `S4.Def_RP_JacDivisors_E`: S4-JacDivisors E (O6: localizations of regular local rings)
* `S4.Def_RP_IntersectB_Form2`: S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)
* `S4.Def_RP_IntersectB_Pen3`: S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function
* `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
* `S4.Def_RP_IsogDegB_Sep`: S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity
* `S4.Def_RP_IsogDegB_SepFF`: S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)
* `S4.Def_RP_IntersectC_NonDom`: S4-IntersectC, file NonDom: the projection formula (L35, O6)
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_EtCompact_RelSq3`: S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`
* `S4.Def_RP_Lefschetz_BlockCone2`: S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CP4a_Res =====
section

/-!
# S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants

For a nonzero prime `Q` of the pro-chart `B = proChart A K R0` with finite residue ring `R0 ⧸ (Q ∩ R0)` of order a
power of `q = p^e`, and assuming `K_U` contains primitive `(q^a - 1)`-th roots of unity for every `a ≥ 1`:

* `constSub`: the constants of `K_U` that lie in `B` form a subring;
* `const_eq_of_sub_mem`: two constants congruent mod a proper ideal are equal;
* `exists_const_sub_mem`: every element of `B` is congruent mod `Q` to a constant;
* `resEquiv`: so `constSub ≃+* B ⧸ Q`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section Field

end Field

section Res

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  (p e : ℕ) [hp : Fact p.Prime] [CharP K p]

variable {A K R0 p e}

/-- Every element of the residue field of a prime `Q` with finite residue ring below of order a power of `q`
satisfies `x̄ ^ (q ^ a) = x̄` for some `a ≥ 1`. -/
theorem exists_pow_sub_mem {Q : Ideal (proChart A K R0)} [Q.IsPrime]
    [Finite (R0 ⧸ Q.under R0)] (hcard : ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d) (x : proChart A K R0) :
    ∃ a, 0 < a ∧ x ^ (p ^ e) ^ a - x ∈ Q := by
  have hPmax : (Q.under R0).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (R0 ⧸ Q.under R0))
  have hQmax : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q hPmax
  letI := Ideal.Quotient.field (Q.under R0)
  letI := Ideal.Quotient.field Q
  obtain ⟨d, hd⟩ := hcard
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h1 : Nat.card (R0 ⧸ Q.under R0) = 1 := by rw [hd, pow_zero]
    exact (Finite.one_lt_card (α := R0 ⧸ Q.under R0)).ne' h1
  obtain ⟨a, ha, hpow⟩ := exists_pow_eq_self_of_integral (k := R0 ⧸ Q.under R0) hd hd0 (Ideal.Quotient.mk Q x)
  refine ⟨a, ha, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq] at hpow
  exact hpow

end Res

end

end RamanujanPetersson.CP4a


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

theorem hx_pair : algebraMap (Fc Fq F Ω n) (Fc Fq F Ω N) (RR.xF (Lc Fq Ω n) (Fc Fq F Ω n)) =
    RR.xF (Lc Fq Ω N) (Fc Fq F Ω N) := by
  rw [← hx_Fc Fq F Ω n, ← hx_Fc Fq F Ω N]
  exact Subtype.ext rfl

end PairFF

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_InfMain =====
section

/-!
# S4-Kummer K5c: parabolic Kummer classes (main theorem)

Generic chart `R0` (Dedekind, fraction field `K`), boundary data `D` whose `B` is "nonzero prime of the pro-chart".
* `forall_dvd_congr_range`: the divisibility condition `N ∣ v(a)` does not depend on the Dedekind model of the integral
  closure of `R0` in `M`.
* `fixed_of_dvd`: `N ∣ v(a)` at all primes over `R0` ⇒ boundary inertia fixing `M` fixes every `N`-th root of `a`.
* `dvd_of_mem_maxUnram`: an `N`-th root of `a` unramified over `R0` ⇒ `N ∣ v(a)` at all primes over `R0`.
* `fixed_of_mem_curveH1par`: a parabolic Kummer class is fixed by the inertia of EVERY boundary prime.
* **`kclass_mem_curveH1par_iff`**: `kclass α ∈ H¹_par ↔ α ∈ maxUnram R0 K ↔ ∀ v over R0, N ∣ v(α ^ N)`.
* Curve instance (`R0 = Rinf`): `isIntegral_iff_mem_Rinf`, `perfect_Rinf`, `Fc_mem_unramSet_inf`, `fixed_of_mem_Fc`,
  **`kclass_mem_curveH1par_iff_ord`** (orders at the infinite places of the constant level `F_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

section GenericInf

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] (R0 : Type) [CommRing R0] [IsDedekindDomain R0]
  [Algebra R0 K] [IsFractionRing R0 K]

/-- **(c)** An `N`-th root of `a ∈ M` unramified over `R0` ⇒ `N ∣ v(a)` at every prime over `R0`. -/
theorem dvd_of_mem_maxUnram {M : IntermediateField K (AlgebraicClosure K)} (hMR : M ∈ unramSet R0 K)
    (hperf : ∀ (p : Ideal R0) [p.IsMaximal], PerfectField p.ResidueField)
    {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra B M] [IsFractionRing B M]
    (hB : ∀ x : M, IsIntegral R0 x ↔ x ∈ (algebraMap B M).range)
    {N : ℕ} {α : AlgebraicClosure K} (hαU : α ∈ maxUnram R0 K) {a : M} (hα : α ^ N = (a : AlgebraicClosure K))
    (v : HeightOneSpectrum B) : (N : ℤ) ∣ WithZero.log (v.valuation M a) := by
  haveI : FiniteDimensional K M := hMR.1
  haveI : IsGalois K M := hMR.2.1
  haveI : IsFractionRing (integralClosure R0 M) M :=
    integralClosure.isFractionRing_of_finite_extension (A := R0) K M
  haveI : IsDedekindDomain (integralClosure R0 M) := integralClosure.isDedekindDomain (A := R0) (K := K) (L := M)
  exact (forall_dvd_congr_range R0 hB (N : ℤ) a).2 (dvd_log_valuation_of_mem_maxUnram R0 hMR hperf hαU hα) v

end GenericInf

/-! ## The curve instance: `R0 = Rinf` -/

section GenericC

open PicDescent Places

end GenericC

section InfC

open PicDescent Places

end InfC

end

end Kummer
end RamanujanPetersson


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

end Fp

section Pinsep

end Pinsep

section Main

variable {K : Type*} {F : Type u} [Field K] [Field F] [Algebra K F]

/-- **Separating elements.** `K` perfect, `F` finite separable over `K⟮x⟯`, `h` transcendental with
`v h = exp (-1)` for some valuation `v`: then `F` is separable over `K⟮h⟯`. -/
theorem isSeparable_adjoin_of_val [PerfectField K] {x h : F} [FiniteDimensional K⟮x⟯ F]
    [Algebra.IsSeparable K⟮x⟯ F] (hh : Transcendental K h) (v : Valuation F ℤᵐ⁰)
    (hv : v h = WithZero.exp (-1 : ℤ)) : Algebra.IsSeparable K⟮h⟯ F := by
  have := finiteDimensional_adjoin_of_transcendental (x := x) hh
  obtain _ | ⟨p, hp, hpK⟩ := CharP.exists' K
  · have : CharZero K⟮h⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮h⟯).injective
    have : Algebra.IsAlgebraic K⟮h⟯ F := Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  · have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
    exact isSeparable_of_sum_pow p K (exists_sum_pow K F p x v hv)

end Main

end RamanujanPetersson.JacComplete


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

variable {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞] (G : 𝒞) [GrpObj G]

/-- `(a, b) ↦ a b⁻¹` on a group object. -/
noncomputable def grpDiv : G ⊗ G ⟶ G := lift (fst G G) (snd G G ≫ GrpObj.inv) ≫ MonObj.mul

lemma lift_grpDiv {T : 𝒞} (a b : T ⟶ G) : lift a b ≫ grpDiv G = a * b⁻¹ := by
  rw [grpDiv, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]
  rfl

/-- The diagonal of a group object is the pullback of the unit along `grpDiv`. -/
lemma isPullback_diag_grp :
    IsPullback (lift (𝟙 G) (𝟙 G)) (toUnit G) (grpDiv G) MonObj.one := by
  have key : ∀ {T : 𝒞} (s : T ⟶ G ⊗ G) (t : T ⟶ 𝟙_ 𝒞), s ≫ grpDiv G = t ≫ MonObj.one →
      s ≫ fst G G = s ≫ snd G G := by
    intro T s t h
    have h1 : (s ≫ fst G G) * (s ≫ snd G G)⁻¹ = 1 := by
      rw [← lift_grpDiv, lift_comp_fst_snd, h, toUnit_unique t (toUnit T)]
      rfl
    exact mul_inv_eq_one.mp h1
  have w : lift (𝟙 G) (𝟙 G) ≫ grpDiv G = toUnit G ≫ MonObj.one := by
    rw [lift_grpDiv]
    exact mul_inv_cancel (𝟙 G)
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => s.fst ≫ fst G G) (fun s => ?_)
    (fun s => toUnit_unique _ _) (fun s m h₁ _ => ?_)⟩⟩
  · refine hom_ext _ _ (by simp) ?_
    simpa using key s.fst s.snd s.condition
  · rw [← h₁]
    simp

end General

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacDivisors_E =====
section

/-!
# S4-JacDivisors E (O6: localizations of regular local rings)
* `localizedModule_quotient_iso`: `(R ⧸ Q)_Q ≅ R_Q ⧸ m_{R_Q}` as `R_Q`-modules.
* `isRegularLocalRing_localization` (O6): `R` regular local, `Q` prime ⟹ `R_Q` regular local
  (Serre: `pd_R (R ⧸ Q) < ∞` localizes to `pd_{R_Q} k(Q) < ∞`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal

universe u

variable {R : Type u} [CommRing R]

/-- O6: the localization of a regular local ring at a prime is regular local. -/
theorem isRegularLocalRing_localization [IsRegularLocalRing R] (Q : Ideal R) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  obtain ⟨n, hn⟩ := exists_hasPDLT_of_isRegularLocalRing (ModuleCat.of R (R ⧸ Q))
  have : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ Q)) n :=
    hasProjectiveDimensionLT_of_ge _ n (n + 1) (by omega)
  have h1 := (ModuleCat.of R (R ⧸ Q)).localizedModule_hasProjectiveDimensionLE n Q.primeCompl
  have h2 := hasProjectiveDimensionLT_of_iso (localizedModule_quotient_iso Q) (n + 1)
  exact isRegularLocalRing_of_hasPDLT (n + 1) h2

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IntersectB_Form2 =====
section

/-!
# S4-IntersectB, file Form2: the intersection form on all divisors (O7, part 2; L33)

* `multi_expand`: a slot-wise expansion rule expands all `n` slots at once.
* `effI D = ∏ᶠ z, P_z ^ (D z)⁺`; `inumZ_update_effI`: expansion of an effective Weil divisor in
  any slot.
* `iform D = Σ_z (∏ D_i(z_i)) · (P_{z_1} ⋯ P_{z_n})`: additive in each slot (`iform_update_add`),
  symmetric (`iform_perm`), and equal to `inumZ (effI ∘ D)` on effective Weil divisors
  (`iform_eq_inumZ`).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.JacDivisors

section Comb

end Comb

section Eff

end Eff

section Iform

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- Expansion of an effective Weil divisor in slot `0`. -/
theorem inumZ_cons_effI (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ)) (D : AlgebraicCycle A.left ℤ)
    (hW : D ∈ weilDivisors A.left) (hD : ∀ z, 0 ≤ D z) (E : Fin n → A.left.IdealSheafData) :
    inumZ A (n + 1) hdim (Fin.cons (effI D) E : Fin (n + 1) → A.left.IdealSheafData) =
      ∑ᶠ z, D z *
        inumZ A (n + 1) hdim (Fin.cons (primeI z) E : Fin (n + 1) → A.left.IdealSheafData) := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have hfin := support_finite_of_compact D
  have hs : Function.support D ⊆ hfin.toFinset := fun z hz => hfin.mem_toFinset.mpr hz
  have h1 : ∀ z ∈ hfin.toFinset, Order.coheight z = 1 := fun z hz =>
    hW z (hfin.mem_toFinset.mp hz)
  have htop : (⊤ : A.left.IdealSheafData).support ≠ ⊤ := by
    intro h
    obtain ⟨x⟩ : Nonempty A.left := inferInstance
    have hx : x ∈ ((⊤ : A.left.IdealSheafData).support : Set A.left) := by
      rw [h]; exact Set.mem_univ _
    simp [Scheme.IdealSheafData.support_top] at hx
  rw [effI_eq_prod D _ hs, ← _root_.mul_one (∏ z ∈ hfin.toFinset, primeI z ^ (D z).toNat),
    Scheme.IdealSheafData.one_eq_top,
    inumZ_prod_mul A n hdim primeI (fun z => (D z).toNat) E _
      (fun z hz => support_primeI_ne_top (h1 z hz)) (fun z hz => isLocPrin_primeI hufd (h1 z hz))
      htop, inumZ_cons_top, add_zero,
    finsum_eq_sum_of_support_subset _ (fun z hz => hs (left_ne_zero_of_mul hz))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Int.toNat_of_nonneg (hD z)]

/-- Expansion of an effective Weil divisor in any slot. -/
theorem inumZ_update_effI
    (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ))
    (P : Fin (n + 1) → A.left.IdealSheafData) (i : Fin (n + 1)) (D : AlgebraicCycle A.left ℤ)
    (hW : D ∈ weilDivisors A.left) (hD : ∀ z, 0 ≤ D z) :
    inumZ A (n + 1) hdim (Function.update P i (effI D)) =
      ∑ᶠ z, D z * inumZ A (n + 1) hdim (Function.update P i (primeI z)) := by
  rw [← inumZ_perm A _ hdim _ (Equiv.swap 0 i), update_swap,
    inumZ_cons_effI A hufd n hdim D hW hD]
  refine finsum_congr fun z => ?_
  rw [← inumZ_perm A _ hdim (Function.update P i (primeI z)) (Equiv.swap 0 i), update_swap]

/-- On effective Weil divisors `iform` is the intersection number of the effective ideals. -/
theorem iform_eq_inumZ (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ n) (D : Fin n → AlgebraicCycle A.left ℤ)
    (hW : ∀ i, D i ∈ weilDivisors A.left) (hD : ∀ i z, 0 ≤ D i z) :
    iform A n hdim D = inumZ A n hdim (fun i => effI (D i)) := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  refine (multi_expand primeI n (inumZ A n hdim) (fun i => effI (D i)) (fun i z => D i z)
    (fun i => support_finite_of_compact (D i)) fun Q i => ?_).symm
  cases n with
  | zero => exact i.elim0
  | succ m => exact inumZ_update_effI A hufd m hdim Q i (D i) (hW i) (hD i)

end Iform

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen3 =====
section

/-!
# S4-IntersectB, O9 part 3: the Weil bridge for the pencil of a rational function

* `ideal_res_span`: a principal component of an ideal sheaf stays principal on a smaller affine.
* `ideal_prod_pow`: components of finite products of powers of ideal sheaves.
* `exists_chart_gens`: finitely many codimension-one prime ideal sheaves are principal on one
  affine chart around any point (factorial local rings).
* `ord_chart_gen`: such a generator has order one along its own prime divisor and order zero at
  the other codimension-one points of the chart.
* `effGen`: near every point, `effI D` is generated by one section whose order at every
  codimension-one point of the chart is the positive part of `D`.
* `exists_bridge`: near every point, the zero and pole ideal sheaves `effI (div f)` and
  `effI (-div f)` are generated by sections `u`, `v` of one affine chart with `u = f * v` in the
  function field.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology Order IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

variable {X : Scheme.{u}}

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **Weil bridge**: near every point the zero and pole ideal sheaves of `f` are generated by
sections `u`, `v` of one affine chart with `u = f * v` in the function field. -/
theorem exists_bridge (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {f : X.functionField} (hf : f ≠ 0) (hfin : (Function.support (div X f)).Finite) (x : X) :
    ∃ W : X.affineOpens, ∃ hxW : x ∈ (W : X.Opens), ∃ u v : Γ(X, W),
      (effI (div X f)).ideal W = Ideal.span {u} ∧ (effI (-div X f)).ideal W = Ideal.span {v} ∧
      algebraMap _ X.functionField (X.presheaf.germ W x hxW u) =
        f * algebraMap _ X.functionField (X.presheaf.germ W x hxW v) := by
  have hD := div_mem_weilDivisors f
  have hfin' : (Function.support (-div X f)).Finite := by
    convert hfin using 1; ext z; simp
  obtain ⟨W1, hx1, u1, hu1, hI1, ho1⟩ := effGen hufd hD hfin x
  obtain ⟨W2, hx2, v2, hv2, hI2, ho2⟩ := effGen hufd (neg_mem hD) hfin' x
  have hgu : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W1 x hx1 u1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (germ_ne_zero hx1 hu1)
  have hgv : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W2 x hx2 v2) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (germ_ne_zero hx2 hv2)
  have := hufd x
  obtain ⟨e0, he0, he0'⟩ := exists_isUnit_of_ord_eq_zero x
    (div_ne_zero (mul_ne_zero hf hgv) hgu) fun z hzx hz1 => by
      rw [div_eq_mul_inv, Scheme.ord_mul (mul_ne_zero hf hgv) (inv_ne_zero hgu),
        Scheme.ord_mul hf hgv, ord_inv' hgu, ho1 z (hzx.mem_open W1.1.isOpen hx1) hz1,
        ho2 z (hzx.mem_open W2.1.isOpen hx2) hz1]
      have hneg : (-div X f) z = -(div X f z) := by simp
      rw [hneg, show Scheme.ord f z = div X f z from rfl]
      generalize div X f z = n
      omega
  obtain ⟨U, hxU, e, he⟩ := X.presheaf.exists_germ_eq e0
  have hxe : x ∈ X.basicOpen e := (X.mem_basicOpen e x hxU).mpr (by rw [he]; exact he0)
  obtain ⟨r, hr2, hxr⟩ := W1.2.exists_basicOpen_le (V := W2) ⟨x, hx2⟩ hx1
  obtain ⟨r', hr', hxr'⟩ := (X.affineBasicOpen r).2.exists_basicOpen_le ⟨x, hxe⟩ hxr
  obtain ⟨W, hW⟩ : ∃ W : X.affineOpens, W = X.affineBasicOpen r' := ⟨_, rfl⟩
  have hxW : x ∈ (W : X.Opens) := by rw [hW]; exact hxr'
  have hW1 : (W : X.Opens) ≤ W1 := by rw [hW]; exact (X.basicOpen_le r').trans (X.basicOpen_le r)
  have hW2 : (W : X.Opens) ≤ W2 := by rw [hW]; exact (X.basicOpen_le r').trans hr2
  have hWe : (W : X.Opens) ≤ X.basicOpen e := by rw [hW]; exact hr'
  have he' : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le e)).op e) :=
    X.toRingedSpace.isUnit_res_basicOpen e
  have hu : IsUnit (X.presheaf.map (homOfLE hWe).op
      (X.presheaf.map (homOfLE (X.basicOpen_le e)).op e)) :=
    he'.map (ConcreteCategory.hom (X.presheaf.map (homOfLE hWe).op))
  refine ⟨W, hxW,
    X.presheaf.map (homOfLE hWe).op (X.presheaf.map (homOfLE (X.basicOpen_le e)).op e) *
      X.presheaf.map (homOfLE hW1).op u1, X.presheaf.map (homOfLE hW2).op v2, ?_, ?_, ?_⟩
  · rw [Ideal.span_singleton_mul_left_unit hu]
    exact ideal_res_span (U := W) _ hW1 hI1
  · exact ideal_res_span (U := W) _ hW2 hI2
  · simp only [map_mul, TopCat.Presheaf.germ_res_apply]
    rw [he, he0']
    exact div_mul_cancel₀ _ hgu

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen9 =====
section

/-!
# S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)

* `support_effI_ne_top`: `effI D` of a Weil divisor has a proper support.
* `inumZ_cons_effI'`: slot-`0` expansion of `effI D` for any Weil divisor (positive parts).
* `inumZ_pencil`: `inumZ (effI (div f), E) = inumZ (effI (-div f), E)`.
* `iform_cons`: slot-`0` expansion of `iform`.
* `iform_cons_div`, `iform_update_div`: `iform` vanishes with a principal divisor in any slot.
* `iform_linEquiv`, `iform_linEquiv_all`: `iform` is invariant under linear equivalence.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Top

end Top

section Iform

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left] [IsLocallyNoetherian A.left]

/-- Slot-`0` expansion of `effI D` for any Weil divisor `D` (only `D⁺` contributes). -/
theorem inumZ_cons_effI' (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ)) (D : AlgebraicCycle A.left ℤ)
    (hW : D ∈ weilDivisors A.left) (E : Fin n → A.left.IdealSheafData) :
    inumZ A (n + 1) hdim (Fin.cons (effI D) E : Fin (n + 1) → A.left.IdealSheafData) =
      ∑ᶠ z, ((D z).toNat : ℤ) *
        inumZ A (n + 1) hdim (Fin.cons (primeI z) E : Fin (n + 1) → A.left.IdealSheafData) := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have hfin := support_finite_of_compact D
  have hs : Function.support D ⊆ hfin.toFinset := fun z hz => hfin.mem_toFinset.mpr hz
  have h1 : ∀ z ∈ hfin.toFinset, Order.coheight z = 1 := fun z hz =>
    hW z (hfin.mem_toFinset.mp hz)
  have htop : (⊤ : A.left.IdealSheafData).support ≠ ⊤ := by
    intro h
    obtain ⟨x⟩ : Nonempty A.left := inferInstance
    have hx : x ∈ ((⊤ : A.left.IdealSheafData).support : Set A.left) := by
      rw [h]; exact Set.mem_univ _
    simp [Scheme.IdealSheafData.support_top] at hx
  rw [effI_eq_prod D _ hs, ← _root_.mul_one (∏ z ∈ hfin.toFinset, primeI z ^ (D z).toNat),
    Scheme.IdealSheafData.one_eq_top,
    inumZ_prod_mul A n hdim primeI (fun z => (D z).toNat) E _
      (fun z hz => support_primeI_ne_top (h1 z hz)) (fun z hz => isLocPrin_primeI hufd (h1 z hz))
      htop, inumZ_cons_top, add_zero,
    finsum_eq_sum_of_support_subset (fun z => ((D z).toNat : ℤ) *
        inumZ A (n + 1) hdim (Fin.cons (primeI z) E : Fin (n + 1) → A.left.IdealSheafData))
      (fun z hz => hs fun h => left_ne_zero_of_mul hz (by simp [h]))] <;> rfl

end Iform

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IsogDegB_Sep =====
section

/-!
# S4-IsogDegB, file Sep: an injective differential makes `φ` unramified at the identity

Sep-3: if `dφ` is injective on the tangent space at `e`, the cotangent map of the stalk map
`φ♯ : 𝒪_{A,φ e} → 𝒪_{A,e}` is surjective (`𝔪_e = φ♯ 𝔪 + 𝔪_e²`). Otherwise `DerT` gives a nonzero
tangent vector killed by `φ♯`, i.e. a nontrivial element of the kernel of `dφ`.
Sep-4 (first half): then `φ♯` is formally unramified (`Unram`), hence quasi-finite, so `φ` is
quasi-finite at `e` and locally quasi-finite (`IsogDegA.locallyQuasiFinite_of_quasiFiniteAt`).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Sep

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- **Sep-4a.** An injective differential makes `φ` quasi-finite at the identity. -/
theorem quasiFiniteAt_of_injective (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    (hinj : Function.Injective (dφ φ)) : φ.left.QuasiFiniteAt (pt A 1) := by
  let : Algebra (A.left.presheaf.stalk (φ.left (pt A 1))) (A.left.presheaf.stalk (pt A 1)) :=
    (φ.left.stalkMap (pt A 1)).hom.toAlgebra
  have : IsLocalHom (algebraMap (A.left.presheaf.stalk (φ.left (pt A 1)))
      (A.left.presheaf.stalk (pt A 1))) :=
    inferInstanceAs (IsLocalHom (φ.left.stalkMap (pt A 1)).hom)
  have : Algebra.EssFiniteType (A.left.presheaf.stalk (φ.left (pt A 1)))
      (A.left.presheaf.stalk (pt A 1)) := LocallyOfFiniteType.stalkMap φ.left (pt A 1)
  have : Algebra.FormallyUnramified (A.left.presheaf.stalk (φ.left (pt A 1)))
      (A.left.presheaf.stalk (pt A 1)) :=
    formallyUnramified_of_le (fun r ↦ exists_res_stalk φ r) (cotangent_le_of_injective φ hinj)
  exact (RingHom.quasiFinite_algebraMap (R := A.left.presheaf.stalk (φ.left (pt A 1)))
    (S := A.left.presheaf.stalk (pt A 1))).2 inferInstance

end Sep

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IsogDegB_SepFF =====
section

/-!
# S4-IsogDegB, file SepFF: an injective differential makes the isogeny separable (Sep-4b)

`φ♯ : 𝒪_{A,φ e} → 𝒪_{A,e}` is formally unramified (file Sep). Composing with the localization
`𝒪_{A,e} → K(A)` and restricting scalars to `φ^* K(A)` makes `K(A) / φ^* K(A)` formally unramified,
hence separable. So `deg φ = [K(A) : φ^* K(A)]_s = #Ker φ(k)` (IsogDegA, L24 + L26).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Abstract

end Abstract

section Variety

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- An injective differential makes `φ♯` formally unramified. -/
theorem formallyUnramified_of_injective (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    (hinj : Function.Injective (dφ φ)) :
    @Algebra.FormallyUnramified (A.left.presheaf.stalk (φ.left (pt A 1)))
      (A.left.presheaf.stalk (pt A 1)) _ _ (φ.left.stalkMap (pt A 1)).hom.toAlgebra := by
  let _ : Algebra (A.left.presheaf.stalk (φ.left (pt A 1))) (A.left.presheaf.stalk (pt A 1)) :=
    (φ.left.stalkMap (pt A 1)).hom.toAlgebra
  have : IsLocalHom (algebraMap (A.left.presheaf.stalk (φ.left (pt A 1)))
      (A.left.presheaf.stalk (pt A 1))) :=
    inferInstanceAs (IsLocalHom (φ.left.stalkMap (pt A 1)).hom)
  have : Algebra.EssFiniteType (A.left.presheaf.stalk (φ.left (pt A 1)))
      (A.left.presheaf.stalk (pt A 1)) := LocallyOfFiniteType.stalkMap φ.left (pt A 1)
  exact formallyUnramified_of_le (fun r ↦ exists_res_stalk φ r) (cotangent_le_of_injective φ hinj)

end Variety

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_IntersectC_NonDom =====
section

/-!
# S4-IntersectC, file NonDom: the projection formula (L35, O6)

* `inum_comap_nondom`: for non-dominant `φ`, `((φ^* D_1) ⋯ (φ^* D_g)) = 0`: a generic translated
  intersection of the pullbacks is stable under the (infinite) kernel, hence empty.
* `inum_comap`: **L35**, `((φ^* D_1) ⋯ (φ^* D_g)) = deg φ · (D_1 ⋯ D_g)`.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.IntersectB

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- **L35** (non-dominant case): the pullbacks along a non-dominant `φ` have intersection `0`. -/
theorem inum_comap_nondom (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (φ : A ⟶ A) [IsMonHom φ] (h : ¬ IsDominant φ.left)
    (hD' : ∀ i, ((D i).comap φ.left).support ≠ ⊤) :
    inum A g hdim (fun i => (D i).comap φ.left) hD' = 0 := by
  have hinf : Infinite (kerPts A φ) :=
    (IsogDegB.degree_eq_zero_iff φ).mp (isogDeg_L24_zero A φ h)
  obtain ⟨U, hU, hne, hUs⟩ := inum_spec A g hdim _ hD'
  have := isProper_Pw A g
  obtain ⟨c, hc⟩ := exists_pt_mem (Pw A g) U hU.isLocallyClosed hne
  obtain ⟨hfin, hlen⟩ := hUs c hc
  rw [← hlen]
  set J := Zid A (fun i => (D i).comap φ.left) (fun i => c ≫ proj A g i) with hJ
  have hS : ∀ x, x ∈ (J.support : Set A.left) ↔
      φ.left x ∈ ((Zid A D (fun i => (c ≫ proj A g i) ≫ φ)).support : Set A.left) := by
    intro x
    rw [hJ, Zid_comap, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage]
  have hempty : (J.support : Set A.left) = ∅ := by
    by_contra hne'
    obtain ⟨b, hb⟩ := exists_pt_mem A _ J.support.isClosed.isLocallyClosed
      (Set.nonempty_iff_ne_empty.2 hne')
    have hmaps : ∀ κ : kerPts A φ, pt A (b * κ.1) ∈ (J.support : Set A.left) := by
      intro κ
      rw [hS, ← pt_comp, mul_comp, κ.2, _root_.mul_one, pt_comp, ← hS]
      exact hb
    have hinj : Function.Injective
        (fun κ : kerPts A φ => (⟨pt A (b * κ.1), hmaps κ⟩ : (J.support : Set A.left))) := by
      intro κ κ' hk
      have h1 : pt A (b * κ.1) = pt A (b * κ'.1) := congrArg Subtype.val hk
      exact Subtype.ext (_root_.mul_left_cancel (pt_injective A h1))
    have : Infinite (J.support : Set A.left) := Infinite.of_injective _ hinj
    exact (Set.infinite_coe_iff.mp this) hfin
  have hJtop : J = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext1
    exact hempty
  rw [hJtop, len_top]

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_Lefschetz_UnrIn =====
section

/-!
# S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field

`UnrIn A K Ω L`: `L` is a finite Galois subextension of `Ω/K` whose inertia groups on the integral closure of `A`
vanish. For `Ω = K̄` (`AlgebraicClosure K`) this is `unramSet A K` (`unramSet_eq_unrIn`, by `rfl`). The predicate is
transported along any `K`-isomorphism `ι : Ω₁ ≃ₐ[K] Ω₂` (`unrIn_map_iff`), and membership in `K_U` is membership
in one unramified `L` (`mem_maxUnram_iff`), so `y ∈ K_U ↔ ∃ L, UnrIn A K Ω₂ L ∧ ι y ∈ L` (`mem_maxUnram_iff_of_equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism and a group isomorphism -/

section InertiaTransport2

end InertiaTransport2

/-! ### `UnrIn` and its transport -/

section UnrIn

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂] [Algebra A Ω₁]
  [Algebra A Ω₂] [IsScalarTower A K Ω₁] [IsScalarTower A K Ω₂]

/-- Unramified subextensions containing a point correspond under `ι`. -/
theorem exists_unrIn_iff (ι : Ω₁ ≃ₐ[K] Ω₂) (y : Ω₁) :
    (∃ L : IntermediateField K Ω₁, UnrIn A K Ω₁ L ∧ y ∈ L) ↔
      (∃ L : IntermediateField K Ω₂, UnrIn A K Ω₂ L ∧ ι y ∈ L) := by
  constructor
  · rintro ⟨L, hL, hy⟩
    exact ⟨L.map (ι : Ω₁ →ₐ[K] Ω₂), (unrIn_map_iff ι L).2 hL, ⟨y, hy, rfl⟩⟩
  · rintro ⟨L, hL, hy⟩
    refine ⟨L.map (ι.symm : Ω₂ →ₐ[K] Ω₁), ?_, ⟨ι y, hy, by simp⟩⟩
    exact (unrIn_map_iff ι.symm L).2 hL

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

end MemMax

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

/-- The boundary lift `w'_b := v • sp_b (unit_b ε_b)`. -/
def wb (b : Bd j) : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A) :=
  vS Λ j • (spHom' j b.1 (bd_closed j b) ((res j Λ).obj (pbSES s).X₂)).hom
    ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (pbSES s).X₂)).hom (eps j s b.1))

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelAdd =====
section

/-!
# S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`

Everything is read off the images in the injective hull `I` (`φ_s := (j^* fst)_η̄`, `ι : G_η̄ → (j^* I)_η̄`, the
Galois operators `Top τ` on `(j^* I)_η̄`), then `RelAlg.relPair_eq_of`:

* generic: `stalk_lift`, `stalk_g_injective` (stalks of a short exact sequence);
* `iota`, `iota_injective`, `phi`, `phi_i`, `phi_f`, `Top`, `phi_fib`, `gam` (`ψ⁻¹ 1`), `lift_g`, `pi_phi`,
  **`exists_lift_of`** (a lift of `1` with prescribed image in `(j^* I)_η̄`), `pib_injective`, `pi_fst_apply`,
  `phi_wb`;
* **`relD_add`**: `Φ₀ (s₁ + s₂) = Φ₀ s₁ + Φ₀ s₂`; **`relD_comp_pi`**: `Φ₀ (t ≫ π) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

/-- `φ_s (w'_b) = v • sp_b (unit_I (fst_b ε_b))`. -/
theorem phi_wb (b : Bd j) : phi j s (wb j s b) =
    vS Λ j • (spHom' j b.1 (bd_closed j b) ((res j Λ).obj (Injective.under (bdSC j G).X₁))).hom
      ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (Injective.under (bdSC j G).X₁))).hom
        ((((geomPtAt b.1).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s)).hom
          (eps j s b.1))) := by
  have nat := congrArg (fun φ => ModuleCat.Hom.hom φ
      ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (pbSES s).X₂)).hom (eps j s b.1)))
    (spHom'_natural j b.1 (bd_closed j b) ((res j Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s)))
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ (eps j s b.1))
    (((geomPtAt b.1).stalkF Λ).map_comp (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s)
      ((resAdj j Λ).unit.app (Injective.under (bdSC j G).X₁)))
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ (eps j s b.1))
    (((geomPtAt b.1).stalkF Λ).map_comp ((resAdj j Λ).unit.app (pbSES s).X₂)
      ((push j Λ).map ((res j Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s))))
  have h3 := congrArg (fun φ => ModuleCat.Hom.hom (((geomPtAt b.1).stalkF Λ).map φ) (eps j s b.1))
    ((resAdj j Λ).unit.naturality (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s))
  have un : (((geomPtAt b.1).stalkF Λ).map ((push j Λ).map ((res j Λ).map
      (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s)))).hom
      ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (pbSES s).X₂)).hom (eps j s b.1)) =
      (((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (Injective.under (bdSC j G).X₁))).hom
        ((((geomPtAt b.1).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s)).hom
          (eps j s b.1)) :=
    (h2.symm.trans h3.symm).trans h1
  show gs A ((res j Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s)) (vS Λ j • _) = _
  rw [LinearMap.map_smul]
  exact congrArg (vS Λ j • ·) (nat.symm.trans
    (congrArg (spHom' j b.1 (bd_closed j b) ((res j Λ).obj (Injective.under (bdSC j G).X₁))).hom un))

section Add

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelSq3 =====
section

/-!
# S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`

For `s : Λ_{P¹} ⟶ I/X₁`: `h1cToH1 (Φ₀ s) = h1ParEquiv (cmp [pbSES s])`, where `cmp = Hmap (bdSC j G).f` is
`H¹(P¹, j_! j^* j_* G) → H¹(P¹, j_* G)`.

* `resPush_cmp_cls`: `resPush (cmp [pbSES s]) = [SU s]` (`mapExactFunctor_comp/_mk₀/_extClass`, `extClass_endMod`);
* `h1Equiv_SU`: `h1Equiv [SU s] = H¹.mk (extCocycle (lift s))` (`kappa_eq`);
* **`h1cToH1_relD`**.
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
  (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] [IsDomain A] in
/-- **`resPush (cmp [pbSES s]) = [SU s]`.** -/
theorem resPush_cmp_cls :
    ParInj.resPush j G (Hmap Λ (bdSC j G).f 1 (pbSES_shortExact s).extClass) = (hSU j s).extClass := by
  have h0 : ParInj.resPush j G (Hmap Λ (bdSC j G).f 1 (pbSES_shortExact s).extClass) =
      ((Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).inv).comp
        (((pbSES_shortExact s).extClass.comp (Ext.mk₀ (bdSC j G).f) (add_zero 1)).mapExactFunctor (res j Λ))
        (zero_add 1)).comp (Ext.mk₀ (ParExt.cu j G)) (add_zero 1) := rfl
  have h1 : ((pbSES_shortExact s).extClass.comp (Ext.mk₀ (bdSC j G).f) (add_zero 1)).mapExactFunctor (res j Λ) =
      ((pbSES_shortExact s).map_of_exact (res j Λ)).extClass.comp (Ext.mk₀ ((res j Λ).map (bdSC j G).f))
        (add_zero 1) := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact congrArg (fun t => t.comp (Ext.mk₀ ((res j Λ).map (bdSC j G).f)) (add_zero 1))
      (Ext.mapExactFunctor_extClass (res j Λ) (pbSES_shortExact s))
  have h3 := ParNec.extClass_endMod ((pbSES_shortExact s).map_of_exact (res j Λ)) (aIso j G)
    (resUnitIsoOf (Λ := Λ) j)
  refine h0.trans (Eq.trans ?_ h3)
  rw [h1]
  refine (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).inv)
      (((pbSES_shortExact s).map_of_exact (res j Λ)).extClass.comp (Ext.mk₀ ((res j Λ).map (bdSC j G).f))
        (add_zero 1)) (Ext.mk₀ (ParExt.cu j G)) (zero_add 1)).trans ?_
  refine Eq.trans ?_ (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).inv)
    ((pbSES_shortExact s).map_of_exact (res j Λ)).extClass (Ext.mk₀ (aIso j G).hom) (zero_add 1)).symm
  refine congrArg (fun t : Ext ((res j Λ).obj (unitSh Λ (P1 k))) G 1 =>
    (Ext.mk₀ (resUnitIsoOf (Λ := Λ) j).inv).comp t (zero_add 1)) ?_
  refine (Ext.comp_assoc_of_third_deg_zero ((pbSES_shortExact s).map_of_exact (res j Λ)).extClass
    (Ext.mk₀ ((res j Λ).map (bdSC j G).f)) (Ext.mk₀ (ParExt.cu j G)) (add_zero 1)).trans ?_
  exact congrArg (fun t : Ext ((res j Λ).obj (bdSC j G).X₁) G 0 =>
    ((pbSES_shortExact s).map_of_exact (res j Λ)).extClass.comp t (add_zero 1)) (Ext.mk₀_comp_mk₀ _ _)

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_BlockCone2 =====
section

/-!
# S4-Lefschetz, L3e1b: a fixed block of the perfect complex is the cone of an open subgroup

For a block `ω = π(Γ) a` fixed by `ω ↦ π(ψ') ω γ`, the block `PB ω (PC)` is a retract of the cone `KN` of
the coinduced module `NB = coind_{H ∩ G'}^{G'} σH` over `G' ⊇ Γ`, through `QB` (built from `qB`) and `JB` (built
from `jB`), compatibly with Frobenius:
* `QB_JB : QB ∘ JB = id`, `PB_eq_JB_QB : PB ω = JB ∘ QB`, `QB_op : QB ∘ op = frobKN ∘ QB`;
* headline `trace_block_eq`: `Tr(PB ω ∘ op | PC^i) = Tr(frobKN | KN^i)`;
* `KN_projective`, `KN_finite`, `KN_free` (over a local ring): `KN^i` is a retract of `PC^i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section Homs

end Homs

section Tri2

end Tri2

section Cone

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Finite Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G) {H G' : Subgroup G}
  (σH : Representation Λ (H.subgroupOf G') Λ)

variable (hΓ : Γ ≤ G') (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H)
  (hσ : ∀ h, σH h = 1) (a : Gf)

variable [Γ.Normal]

include hHΓ hcov hσ in
/-- **Trace of a fixed block**: `Tr(PB ω ∘ op | PC^i) = Tr(Frob_{ψ'} | KN^i)` for `ω = π(Γ) a`,
`ψ' = c0 g`, `c0 ∈ Γ`, `g ∈ H`, `π(g) = a γ⁻¹ a⁻¹`. -/
theorem trace_block_eq [∀ i, Module.Free Λ (PC Λ π Γ I i)] [∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    [∀ i, Module.Free Λ (KN Γ I σH i)] [∀ i, Module.Finite Λ (KN Γ I σH i)]
    (ψ' : G') (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I (ψ' : G) t h)
    (hI' : BdryCompat (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') ψ' t (fun s => liftΓh hΓ (h s)))
    {γ : Gf} {c0 g : G} (hc0 : c0 ∈ Γ) (hg : g ∈ H) (hψ : (ψ' : G) = c0 * g) (hπg : π g = a * γ⁻¹ * a⁻¹)
    (i : ℕ) :
    LinearMap.trace Λ _ (PB Λ π Γ I (blk (Γ.map π) a) i * (ρPC Λ π Γ I i γ⁻¹ ∘ₗ frobPC Λ π Γ I (ψ' : G) t h hI i)) =
      LinearMap.trace Λ _ (frobKN Γ I σH ψ' t (fun s => liftΓh hΓ (h s)) hI' i) :=
  trace_block_transfer _ (QB π Γ I σH hHΓ hcov hσ a i) (JB π Γ I σH hΓ hHΓ hσ a i)
    (PB_eq_JB_QB π Γ I σH hΓ hHΓ hcov hσ a i) (QB_JB π Γ I σH hΓ hHΓ hcov hσ a i) _ _
    (QB_op π Γ I σH hΓ hHΓ hcov hσ a ψ' t h hI hI' hc0 hg hψ hπg i)

end Cone

section Free

end Free

end

end Lefschetz
end RamanujanPetersson


end


