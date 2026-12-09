-- Prove2me | Definitions.hex_04.hex_12.Def_RPLib_FX_Lisse2D_035
-- name    : RPLib_FX_Lisse2D_035
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:06:21.720547+00:00
-- url     : https://prove2.me/theorems/04128142-e806-5d2e-a2c6-b456f4d5c534
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 035
-- statement:
--   File 035 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S3.SB_ClosB`: S3-ZetaSB, E1 part B: a place of `GalE Fq F n` of degree `ℓ(0)`
--   * `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
--   * `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
--   * `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
--   * `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
--   * `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
--   * `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
--   * `S4.Def_RP_JacSymB_Poly`: S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`
--   * `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
--   * `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
--   * `S4.Def_RP_JacSymB_SymLoc`: S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)
--   * `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
--   * `S4.Def_RP_JacSymB_GenPoly`: S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)
--   * `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
--   * `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
--   * `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
--   * `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
--   * `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
--   * `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
--   * `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
--   * `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
--   * `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
--   * `S4.Def_RP_JacDivisors_N`: S4-JacDivisors N (O14, steps E6-E7: a prime divisor through `Δ x` meets any morphism in codimension one)
--   * `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
--   * `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
--   * `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
--   * `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
--   * `S4.Def_RP_IsogDegA_Count`: S4-IsogDegA, file Count: a closed fibre of the right size (G2, part 2)
--   * `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
--   * `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
--   * `S4.Def_RP_JacSymB_Height`: S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
--   * `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
--   * `S4.Def_RP_Lefschetz_PtData`: S4-Lefschetz, L6b: the point data of the trace formula
--   * `S4.Def_RP_GOS_C_C0`: S4-GOS-C, part C0: traces agree on two lifts of the same module
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_8b.hex_09.Def_RPLib_FX_Lisse2D_026
import Definitions.hex_4a.hex_1a.Def_RPLib_FX_Lisse2D_027
import Definitions.hex_7a.hex_66.Def_RPLib_FX_Lisse2D_028
import Definitions.hex_ee.hex_77.Def_RPLib_FX_Lisse2D_030

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 035

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S3.SB_ClosB`: S3-ZetaSB, E1 part B: a place of `GalE Fq F n` of degree `ℓ(0)`
* `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
* `S4.Def_RP_CoreA_Main`: S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius
* `S4.Def_RP_CoreA_ValZ`: S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`
* `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
* `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
* `S4.Def_RP_JacSymA_D`: S4-JacSymA, file D: `X^g` is integral
* `S4.Def_RP_JacSymB_Poly`: S4-JacSymB, file A (L10): `Sym^g A^1 = A^g`
* `S4.Def_RP_JacSymB_Map`: S4-JacSymB, file B: functoriality of `X^g` and `Sym^g`; surjections stay surjective on invariants
* `S4.Def_RP_JacSymB_Noeth`: S4-JacSymB, file C: finiteness of `X^g` and `Sym^g X`; points of `A^g`
* `S4.Def_RP_JacSymB_SymLoc`: S4-JacSymB, file F4: `Sym^g` commutes with localization at a norm (L12)
* `S4.Def_RP_JacLaw_Span`: S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)
* `S4.Def_RP_JacSymB_GenPoly`: S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)
* `S4.Def_RP_JacLaw_Crit`: S4-JacLaw, file O2: the morphism criterion for maps into `Sym^n`
* `S4.Def_RP_JacLaw_Gram`: S4-JacLaw O5: the trace matrix of a point of `Sym^d` and its kernel line
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacChunkA_RC`: Group chunk A6, part 1 (unit S4-JacChunkA): re-charting
* `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
* `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
* `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
* `S4.Def_RP_JacDivisors_K`: S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
* `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
* `S4.Def_RP_JacDivisors_O`: S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
* `S4.Def_RP_JacDivisors_N`: S4-JacDivisors N (O14, steps E6-E7: a prime divisor through `Δ x` meets any morphism in codimension one)
* `S4.Def_RP_JacDivisors_P`: S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
* `S4.Def_RP_JacDivisors_Q`: S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
* `S4.Def_RP_IsogDegA_AlgMax`: S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)
* `S4.Def_RP_IsogDegA_SpecFib`: S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)
* `S4.Def_RP_IsogDegA_Count`: S4-IsogDegA, file Count: a closed fibre of the right size (G2, part 2)
* `S4.Def_RP_ThetaSquare_Plus`: Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings
* `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
* `S4.Def_RP_JacSymB_Height`: S4-JacSymB, file E2: every maximal ideal of `Sym^g X` has height at least `g`
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_HattoriStallings_SES`: Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules
* `S4.Def_RP_HattoriStallings_CT`: Hattori–Stallings traces, part C: cohomologically trivial modules are projective
* `S4.Def_RP_Lefschetz_PtData`: S4-Lefschetz, L6b: the point data of the trace formula
* `S4.Def_RP_GOS_C_C0`: S4-GOS-C, part C0: traces agree on two lifts of the same module
-/

set_option autoImplicit false

-- ===== S3.Places_B =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 4. Function fields over `Fq`: the two rings of places -/

section FunctionFieldSetup

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

instance : Module.Free Fq[X] (Rfin Fq F) := IsIntegralClosure.module_free Fq[X] (RatFunc Fq) F _

instance : Module.Finite Fq[X] (Rfin Fq F) := IsIntegralClosure.finite Fq[X] (RatFunc Fq) F _

instance : Infinite (Rfin Fq F) :=
  Infinite.of_injective _ (FunctionField.ringOfIntegers.algebraMap_injective Fq F)

theorem algebraMap_Oinf_Rinf_injective : Function.Injective (algebraMap (Oinf Fq) (Rinf Fq F)) := by
  intro a b h
  have h2 : algebraMap (Oinf Fq) F a = algebraMap (Oinf Fq) F b := congrArg Subtype.val h
  rw [IsScalarTower.algebraMap_apply (Oinf Fq) (RatFunc Fq) F,
    IsScalarTower.algebraMap_apply (Oinf Fq) (RatFunc Fq) F b] at h2
  exact Subtype.ext ((algebraMap (RatFunc Fq) F).injective h2)

instance : Infinite (Rinf Fq F) := Infinite.of_injective _ (algebraMap_Oinf_Rinf_injective Fq F)

instance : FiniteQuot (Rfin Fq F) where
  finite a ha := by
    have hN : Algebra.norm Fq[X] a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
    apply Nat.finite_of_card_ne_zero
    rw [card_quot_eq_card_quot_norm (A := Fq[X]) a ha, card_polyQuot hN]
    exact pow_ne_zero _ Fintype.card_ne_zero

/-! ### Norm bridge -/

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

end ConstantField

/-! ## 7. Places of bounded degree; points with values in finite extensions of `Fq` -/

section FiniteFields

end FiniteFields

section PointCount

end PointCount

section FunctionFieldCount

end FunctionFieldCount

end RamanujanPetersson.Places

end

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

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

theorem finrank_dom (m : ℕ) :
    Module.finrank Fq (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F) → degreeLT Fq (m + 1)) =
      Fintype.card (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F)) * (m + 1) := by
  let e := (LinearEquiv.piCongrRight fun _ => degreeLTEquiv Fq (m + 1)).trans
    (LinearEquiv.curry Fq Fq (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F)) (Fin (m + 1))).symm
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S3.SB_GalA =====
section

/-!
# S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound

For a function field `E` over `Fq` that is Galois over `K = RatFunc Fq` with group `G`:
* `G` acts on `Rfin Fq E` (`galActRfin`), invariantly over `Fq[X]` (`isInvariant_poly`);
* an `L`-valued point `y` with `y ∘ g = Frob^m ∘ y` has a kernel `P` on which `g f ≡ f ^ (q ^ m)`
  (`valuation_twist_lt`), so twisted Stepanov bounds the number of such points
  (`card_twisted_le`): `N(g) ≤ ℓ0 (q ^ m + (2 g_E + 1) q ^ (m/2))`;
* if `ℓ0 ∣ m`, `N(g) = 0` unless `g` fixes the constant field (`fix_const_of_twist`).
-/

set_option autoImplicit false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

/-- If `g • b ≡ b ^ Q` modulo `P` for every integral `b` (with `Q` a power of the characteristic),
then `g f ≡ f ^ Q` at `P` for every `P`-integral `f`. -/
theorem valuation_twist_lt (g : E ≃ₐ[RatFunc Fq] E) (P : HeightOneSpectrum (Places.Rfin Fq E))
    (p k : ℕ) [hp : Fact p.Prime] [CharP E p]
    (h : ∀ b : Places.Rfin Fq E, g • b - b ^ (p ^ k) ∈ P.asIdeal) (f : E) (hf : P.valuation E f ≤ 1) :
    P.valuation E (g f - f ^ (p ^ k)) < 1 := by
  have hpk : 0 < p ^ k := pow_pos hp.out.pos k
  have hfixP : HeightOneSpectrum.equivOfRingEquiv (finEquiv g) P = P := by
    have := P.isMaximal
    apply HeightOneSpectrum.ext
    rw [equiv_asIdeal]
    have hle : P.asIdeal.map (finEquiv g) ≤ P.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap]
      have h1 := h b
      have h2 : b ^ (p ^ k) ∈ P.asIdeal := Ideal.pow_mem_of_mem _ hb _ hpk
      have h3 : finEquiv g b = (g • b - b ^ (p ^ k)) + b ^ (p ^ k) := by
        rw [sub_add_cancel]; rfl
      rw [h3]; exact Ideal.add_mem _ h1 h2
    exact (Ideal.map_isMaximal_of_equiv (finEquiv g) (p := P.asIdeal)).eq_of_le P.isMaximal.ne_top hle
  have hv : ∀ x : E, P.valuation E (g x) = P.valuation E x := by
    intro x
    have := valuation_equiv (finEquiv g) (g : E →+* E) (fun r => rfl) P x
    rwa [hfixP] at this
  obtain ⟨a, ha⟩ := P.exists_valuation_sub_lt_of_integer hf (1 : (ℤᵐ⁰)ˣ)
  obtain ⟨e, he, hfe⟩ : ∃ e : E, P.valuation E e < 1 ∧ f = algebraMap (Places.Rfin Fq E) E a + e :=
    ⟨f - algebraMap (Places.Rfin Fq E) E a, by rw [Valuation.map_sub_swap]; simpa using ha, by ring⟩
  subst hfe
  have hfrob : ∀ x y : E, (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := fun x y => add_pow_char_pow x y p k
  have h1 : P.valuation E (algebraMap (Places.Rfin Fq E) E (g • a - a ^ (p ^ k))) < 1 := by
    rw [HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact h a
  have h2 : P.valuation E (g e - e ^ (p ^ k)) < 1 := by
    refine Valuation.map_sub_lt _ (by rw [hv]; exact he) ?_
    rw [map_pow]; exact pow_lt_one₀ zero_le he hpk.ne'
  have hsplit : g (algebraMap (Places.Rfin Fq E) E a + e) - (algebraMap (Places.Rfin Fq E) E a + e) ^ (p ^ k) =
      algebraMap (Places.Rfin Fq E) E (g • a - a ^ (p ^ k)) + (g e - e ^ (p ^ k)) := by
    rw [hfrob, map_add, map_sub, map_pow]
    change g (a : E) + g e - ((a : E) ^ (p ^ k) + e ^ (p ^ k)) =
      ((g • a : Places.Rfin Fq E) : E) - (a : E) ^ (p ^ k) + (g e - e ^ (p ^ k))
    rw [coe_gal_smul]; ring
  rw [hsplit]; exact Valuation.map_add_lt _ h1 h2

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_ClosB =====
section

/-!
# S3-ZetaSB, E1 part B: a place of `GalE Fq F n` of degree `ℓ(0)`

Pick a finite place `P` of `E0 = GalE0 Fq F`, of degree `n + 1`, and a place `Q` of `E = GalE Fq F n` over it. A
Frobenius element `σ ∈ Gal(E/E0)` at `Q` (Mathlib `IsArithFrobAt.exists_of_isInvariant`) fixes the roots of
`X ^ (q ^ (n+1)) - X` (two roots differ by a constant, a unit), hence all of `E`, so `x ^ (q ^ (n+1)) = x` on the residue
field: `deg Q ∣ n + 1`. The `q ^ (n+1)` roots are constants, so `n + 1 ≤ ℓ0`, and `ℓ0 ∣ deg Q`: `deg Q = ℓ0 = ℓ(0)`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section ClosB

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

/-- Every function field has a finite place. -/
theorem exists_finPlace (E : Type*) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
    [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
    [Algebra.IsSeparable (RatFunc Fq) E] :
    Nonempty (HeightOneSpectrum (Places.Rfin Fq E)) := by
  classical
  have hX : (Ideal.span {(X : Fq[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have hinj := FunctionField.ringOfIntegers.algebraMap_injective Fq E
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := Places.Rfin Fq E)
    (Ideal.span {(X : Fq[X])}) ⊥ (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  refine ⟨⟨Q, hQ, fun h => ?_⟩⟩
  rw [h, Ideal.comap_bot_of_injective _ hinj] at hQc
  exact X_ne_zero (Ideal.span_singleton_eq_bot.mp hQc.symm)

end ClosB

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_Kummer_Lev =====
section

/-!
# S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`

`A = Rfin(F)`, `K = F`, `F_m = Fc Fq F K̄ m ⊆ K̄ = AlgebraicClosure F`.

* `valuation_comap`: valuations are transported along a ring isomorphism of Dedekind domains that commutes with the maps to
  a common fraction field.
* `isIntegral_iff_mem_Rfin` (constant field extension `F'/F`): `x ∈ F'` is integral over `Rfin(F)` iff `x ∈ Rfin(F')`.
* `Fc_eq_constLevel`: `F_m = constLevel F p (e m)` when `#Fq = p ^ e`; `Fc_mem_unramSet`.
* `perfect_Rfin`: residue fields of `Rfin(F)` at maximal ideals are perfect (finite).
* `forall_dvd_ord_iff`: for `a ∈ F_m^×` and `N` invertible: `N ∣ ord_v a` at every finite place `v` of `F_m` iff every
  `N`-th root of `a` lies in `K_U = maxUnram (Rfin F) F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain
open scoped Polynomial

namespace RamanujanPetersson
namespace Kummer

noncomputable section

section Transport

end Transport

section Generic

open PicDescent Places

end Generic

section GenericLev

end GenericLev

section Lev

open PicDescent Places

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- Residue fields of `Rfin(F)` at maximal ideals are finite, hence perfect. -/
theorem perfect_Rfin : ∀ (P : Ideal (Rfin Fq F)) [P.IsMaximal], PerfectField P.ResidueField := by
  intro P hP
  have hne : P ≠ ⊥ := by
    rintro rfl
    have hfield : IsField (Rfin Fq F) := Ring.isField_iff_maximal_bot.2 hP
    have hinj : Function.Injective (algebraMap Fq[X] (Rfin Fq F)) := by
      intro a b hab
      apply FaithfulSMul.algebraMap_injective Fq[X] F
      rw [IsScalarTower.algebraMap_apply Fq[X] (Rfin Fq F) F, hab,
        ← IsScalarTower.algebraMap_apply Fq[X] (Rfin Fq F) F]
    exact Polynomial.not_isField Fq (isField_of_isIntegral_of_isField hinj hfield)
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  haveI := Places.FiniteQuot.finite (S := Rfin Fq F) a ha0
  haveI : Finite (Rfin Fq F ⧸ P) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).mpr haP))
  haveI : Finite P.ResidueField :=
    Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField P).2
  infer_instance

end Lev

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CoreA_Main =====
section

/-!
# S4-CoreA part Main: the Tate module of an `l`-primary group with a Frobenius

Abstract form of Core A. `A` is `l`-primary torsion, `pi : A →+ A` has finite orbits, the fixed points of
`pi ^ m` number `l ^ nu m`, `nu m ≤ C + e v_l(m)`, and `nu (d l^j) = C' + e j` along `d0 ∣ d`. Then
`D = l^k0 A` is divisible with `A ⧸ D` finite (the part `Phi`), `T_l D` is free of rank `e` over `ℤ_[l]`
(coordinates `tateMap`, Frobenius matrix `M`), `v det (1 - M^n)` equals `nu n` up to the bounded `Phi`
contribution and exactly when `Phi = 0`, and `Phi = 0` iff `A` is `l`-divisible iff `#A[l] = l ^ e`.
-/

set_option autoImplicit false

open scoped Matrix

namespace RamanujanPetersson.CoreA

variable {A : Type*} [AddCommGroup A]

section Top

end Top

/-- **Core A (abstract form).** See the module docstring. -/
theorem tate_rank {l : ℕ} [hl : Fact l.Prime] (pi : A →+ A) (nu : ℕ → ℕ) (C e : ℕ)
    (htors : ∀ x : A, ∃ k, l ^ k • x = 0)
    (hper : ∀ x : A, ∃ m, 0 < m ∧ pi^[m] x = x)
    (hfix : ∀ m, 0 < m → Nat.card {x : A // pi^[m] x = x} = l ^ nu m)
    (hnu : ∀ m, 0 < m → nu m ≤ C + e * padicValNat l m)
    (hgrow : ∃ d0, 0 < d0 ∧ ∀ d, 0 < d → d0 ∣ d → ∃ C', ∀ j, nu (d * l ^ j) = C' + e * j) :
    ∃ (k0 : ℕ) (hdiv : ∀ y : (smulHom A (l ^ k0)).range, ∃ z, l • z = y)
      (b1 : Fin e → (smulHom A (l ^ k0)).range) (hb1 : ∀ i, l • b1 i = 0) (M : Matrix (Fin e) (Fin e) ℤ_[l]),
      (∀ d : Fin e → ℤ, ∑ i, d i • b1 i = 0 → ∀ i, (l : ℤ) ∣ d i) ∧
      (∀ x : (smulHom A (l ^ k0)).range, l • x = 0 → ∃ d : Fin e → ℤ, ∑ i, d i • b1 i = x) ∧
      IsTateMat hdiv b1 hb1 (endD pi (l ^ k0)) M ∧
      Finite (A ⧸ (smulHom A (l ^ k0)).range) ∧
      (∃ K0, ∀ n, 0 < n → (1 - M ^ n).det ≠ 0 ∧ (1 - M ^ n).det.valuation ≤ nu n ∧
        nu n ≤ (1 - M ^ n).det.valuation + K0) ∧
      ((smulHom A (l ^ k0)).range = ⊤ ↔ ∀ y : A, ∃ z, l • z = y) ∧
      (Nat.card {x : A // l • x = 0} = l ^ e ↔ (smulHom A (l ^ k0)).range = ⊤) ∧
      ((smulHom A (l ^ k0)).range = ⊤ → ∀ n, 0 < n → (1 - M ^ n).det.valuation = nu n) := by
  have hfin := finite_torsion_of_fix_card pi nu C e hper hfix hnu
  obtain ⟨k0, hk0⟩ := exists_stable_torsion hfin
  obtain ⟨-, s, hs⟩ := exists_card_ker_eq_pow hfin (l ^ k0)
  obtain ⟨b1, hb1, h1inj, h1span⟩ := exists_level_one_basis hs
  have hdiv := divD hk0 htors
  obtain ⟨M, hM⟩ := exists_isTateMat hdiv b1 hb1 h1inj h1span (endD pi (l ^ k0))
  have htorsD := torsD htors (l ^ k0)
  have : Finite {x : A // l ^ k0 • x = 0} := (finite_torsion_pow hfin k0).to_subtype
  obtain ⟨K0, hw⟩ : ∃ K0, ∀ n, 0 < n → (1 - M ^ n).det ≠ 0 ∧ (1 - M ^ n).det.valuation ≤ nu n ∧
      nu n ≤ (1 - M ^ n).det.valuation + K0 := by
    refine ⟨Nat.card {x : A // l ^ k0 • x = 0}, fun n hn => ?_⟩
    have hA := hfix n hn
    have : Finite {x : A // pi^[n] x = x} :=
      Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hl.out.ne_zero)
    obtain ⟨hDfin, hDle⟩ := card_fix_le pi (l ^ k0) n
    have hdet := (hM.one_sub_pow hdiv b1 hb1 n).det_ne_zero hdiv b1 hb1 h1inj hDfin
    have hcard := (hM.one_sub_pow hdiv b1 hb1 n).card_ker hdiv b1 hb1 h1inj h1span htorsD hdet
    have hup := card_fix_le_mul pi (l ^ k0) n
    rw [hcard, hA] at hup
    rw [hcard, hA] at hDle
    refine ⟨hdet, (Nat.pow_le_pow_iff_right hl.out.one_lt).mp hDle, ?_⟩
    refine (Nat.pow_le_pow_iff_right hl.out.one_lt).mp (hup.trans ?_)
    rw [pow_add]
    exact Nat.mul_le_mul le_rfl (Nat.lt_pow_self hl.out.one_lt).le
  obtain ⟨m0, hm0, hm0x⟩ := exists_period_torsion pi hper 2 (finite_torsion_pow hfin 2)
  have hmap := (hM.pow hdiv b1 hb1 m0).map_eq_one hdiv b1 hb1 h1inj 2 (fun x hx => Subtype.ext (by
    rw [endD_pow_apply]
    exact hm0x _ (by rw [← AddSubgroup.coe_nsmul, hx, AddSubgroup.coe_zero])))
  obtain ⟨F, hF⟩ := exists_eq_one_add_nsmul l (M ^ m0) 2 hmap
  have hse : s = e := rank_eq_of_growth M F m0 hm0 hF nu e K0 hw hgrow
  subst hse
  refine ⟨k0, hdiv, b1, hb1, M, h1inj, h1span, hM, finite_quotient hk0 htors hfin, ⟨K0, hw⟩,
    range_eq_top_iff_divisible hk0 htors, card_tors_iff hk0 htors hfin hs, fun htop n hn => ?_⟩
  have hcard := (hM.one_sub_pow hdiv b1 hb1 n).card_ker hdiv b1 hb1 h1inj h1span htorsD (hw n hn).1
  rw [card_fix_eq_of_top pi (l ^ k0) n htop, hfix n hn] at hcard
  exact (Nat.pow_right_injective hl.out.two_le hcard).symm

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_CoreA_ValZ =====
section

/-!
# S4-CoreA part V2: `l`-adic growth of `h_N = Π_i (1 - c_i ^ N)`

`K` an algebraically closed ultrametric normed field of characteristic `0` with `‖l‖ < 1` (e.g. `PadicAlgCl l`).
`c ⊆ ℂ` a multiset with `Π_i c_i = Q` (`l ∤ Q`) and `Π_i (1 - c_i X)` the image of an integer polynomial `L`.
Let `P := reflect (#c) L`, so `P ↦ Π_i (X - c_i)` in `ℂ[X]`; `P` is monic over `ℤ`. Its roots `β_i` in `K` satisfy
`‖β_i‖ = 1`, `‖β_i ^ M - 1‖ < 1` for some `M ≥ 1` (pigeonhole on `X ^ k %ₘ P` mod `l`), and
`Π_i (1 - β_i ^ N) = Res(P, 1 - X ^ N) = Π_i (1 - c_i ^ N)` (resultant transfer).
* **`valuation_growth`**: for `h : ℕ → ℕ` with `h N = Π_i (1 - c_i ^ N) ≠ 0` (`N ≥ 1`):
  `v_l(h N) ≤ C₀ + #c v_l(N)`, and `v_l(h (d l^j)) = C' + #c j` for all `d` divisible by some `d0 ≥ 1`.
* `valuation_growth_padic`: the same with `K = PadicAlgCl l` and `Q = q ^ g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CoreA

open Polynomial

section Ultra

end Ultra

section Res

end Res

section Main

end Main

/-- **V2** over `PadicAlgCl l`, with `Π_i c_i = q ^ g` and `l ∤ q`. -/
theorem valuation_growth_padic {l : ℕ} [hl : Fact l.Prime] {q : ℕ} (hq : ¬ l ∣ q) (g : ℕ)
    (c : Multiset ℂ) (hprod : c.prod = (q : ℂ) ^ g) (L : ℤ[X])
    (hL : L.map (Int.castRingHom ℂ) = (c.map fun r => 1 - C r * X).prod)
    (h : ℕ → ℕ) (hh : ∀ N, 0 < N → (h N : ℂ) = (c.map fun z => 1 - z ^ N).prod)
    (hh0 : ∀ N, 0 < N → h N ≠ 0) :
    (∃ C₀ : ℕ, ∀ N, 0 < N → padicValNat l (h N) ≤ C₀ + Multiset.card c * padicValNat l N) ∧
    (∃ d0, 0 < d0 ∧ ∀ d, 0 < d → d0 ∣ d →
      ∃ C', ∀ j, padicValNat l (h (d * l ^ j)) = C' + Multiset.card c * j) :=
  valuation_growth (K := PadicAlgCl l) hl.out (norm_prime_padicAlgCl_lt_one l) (Q := q ^ g)
    (fun hd => hq (hl.out.dvd_of_dvd_pow hd)) c (by rw [hprod, Nat.cast_pow]) L hL h hh hh0

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_JacRRFam_F =====
section

/-!
# Places over an arbitrary field, part F: divisors, the product formula, the constant field

Fintype-free copies of S3-Places for a function field `F / K(x)` over an arbitrary field `K`
(reusing the S3 definitions `Place`, `Divisor`, `Place.deg`, `Place.ord`, `Divisor.deg`, `constField`):
`div`, `deg_div` (product formula), `finrank_constField_dvd`, `finiteDimensional_constField`,
`mem_constField_of_ord_nonneg` (no poles ⇒ constant), `ord_eq_zero_of_mem_constField`, `div_eq_zero_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf valuation_le_one_of_neg_log_nonneg neg_log_nonneg_of_valuation_le_one neg_log_nonneg_algebraMap min_neg_log_le_neg_log_add)

section Divisors

end Divisors

section ConstantField

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem algebraMap_Oinf_Rinf_injective : Function.Injective (algebraMap (Oinf K) (Rinf K F)) := by
  intro a b h
  have h2 : algebraMap (Oinf K) F a = algebraMap (Oinf K) F b := congrArg Subtype.val h
  rw [IsScalarTower.algebraMap_apply (Oinf K) (RatFunc K) F,
    IsScalarTower.algebraMap_apply (Oinf K) (RatFunc K) F b] at h2
  exact Subtype.ext ((algebraMap (RatFunc K) F).injective h2)

end ConstantField

section NoPoles

end NoPoles

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_H =====
section

/-!
# Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (no finiteness, no perfectness),
`ffDataK K F` satisfies all axioms `AxiomsK` (`ffDataK_axioms`): the Riemann input uses the pole
divisor `B` of `x` and the pole divisor `C` of an integral basis (Fintype-free port of S3 `RR_C`).
Consequences: Riemann-Roch `riemannRochFK`, and for `constField K F = ⊥` (e.g. a geometrically
integral curve) `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1` (`ellFK_eq_of_deg`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section RiemannInputK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem finrank_domK (m : ℕ) :
    Module.finrank K (Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F) → degreeLT K (m + 1)) =
      Fintype.card (Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F)) * (m + 1) := by
  let e := (LinearEquiv.piCongrRight fun _ => degreeLTEquiv K (m + 1)).trans
    (LinearEquiv.curry K K (Module.Free.ChooseBasisIndex K[X] (Places.Rfin K F)) (Fin (m + 1))).symm
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]

end RiemannInputK

end RamanujanPetersson.RR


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

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}
  {S : Type*} [CommRing S] [Algebra k S]

theorem liftFam_inc (f : Fin n → (B →ₐ[k] S)) (i : Fin n) : (liftFam f).comp (inc i) = f i := by
  ext b
  simp only [inc, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, liftFam_tprod]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem liftFam_inc_apply (f : Fin n → (B →ₐ[k] S)) (i : Fin n) (b : B) : liftFam f (inc i b) = f i b := by
  rw [← AlgHom.comp_apply, liftFam_inc]

end liftFam

section cons

end cons

section domain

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

theorem toMv_inc (i : Fin g) (p : k[X]) : toMv k g (inc i p) = Polynomial.aeval (MvPolynomial.X i) p := by
  rw [toMv, liftFam_inc_apply]

theorem toMv_comp_ofMv : (toMv k g).comp (ofMv k g) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [ofMv, toMv_inc]

theorem ofMv_comp_toMv : (ofMv k g).comp (toMv k g) = AlgHom.id k _ := by
  apply PiTensorProduct.algHom_ext
  intro i
  apply Polynomial.algHom_ext
  change ofMv k g (toMv k g (inc i Polynomial.X)) = inc i Polynomial.X
  simp [ofMv, toMv_inc]

/-- `X^g = A^g` for `X = A^1`. -/
noncomputable def polyEquiv : XPow k k[X] g ≃ₐ[k] MvPolynomial (Fin g) k :=
  AlgEquiv.ofAlgHom (toMv k g) (ofMv k g) (toMv_comp_ofMv k g) (ofMv_comp_toMv k g)

theorem polyEquiv_apply (x : XPow k k[X] g) : polyEquiv k g x = toMv k g x := rfl

theorem toMv_injective : Function.Injective (toMv k g) := (polyEquiv k g).injective

variable {k g}

theorem permHom_comp_inc {B : Type*} [CommRing B] [Algebra k B] (σ : Equiv.Perm (Fin g)) (i : Fin g) :
    (permHom σ).comp (inc i) = (inc (σ i) : B →ₐ[k] XPow k B g) := by
  ext b
  simp only [inc, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, permHom_tprod]
  congr 1
  funext j
  simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_apply, Equiv.symm_apply_eq]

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

theorem xMap_inc (f : B →ₐ[k] B') (i : Fin g) : (xMap f).comp (inc i) = (inc i).comp f := liftFam_inc _ i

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

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {B'' : Type*} [CommRing B''] [Algebra k B''] {g : ℕ}

theorem xMap_comp (f : B →ₐ[k] B') (f' : B' →ₐ[k] B'') :
    xMap (g := g) (f'.comp f) = (xMap f').comp (xMap f) := by
  apply PiTensorProduct.algHom_ext
  intro i
  change (xMap (f'.comp f)).comp (inc i) = ((xMap f').comp (xMap f)).comp (inc i)
  rw [xMap_inc, AlgHom.comp_assoc, xMap_inc, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, xMap_inc]

end Comp

section Noeth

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

theorem xMap_id : xMap (g := g) (AlgHom.id k B) = AlgHom.id k (XPow k B g) := by
  apply PiTensorProduct.algHom_ext
  intro i
  change (xMap (AlgHom.id k B)).comp (inc i) = (AlgHom.id k _).comp (inc i)
  rw [xMap_inc]
  rfl

variable (k) in
/-- The norm `N w = ∏_l w_l`, an `S_g`-invariant. -/
noncomputable def normS (w : B) : SymRing k B g :=
  ⟨∏ l, inc l w, (mem_symRing _).mpr fun σ => by
    rw [perm_smul_def, map_prod]
    exact Fintype.prod_equiv σ _ _ fun l => AlgHom.congr_fun (permHom_comp_inc σ l) w⟩

theorem normS_coe (w : B) : (normS k (g := g) w : XPow k B g) = ∏ l, inc l w := rfl

theorem normS_mul (a b : B) : normS k (g := g) (a * b) = normS k a * normS k b := by
  apply Subtype.ext
  simp only [normS_coe, MulMemClass.coe_mul, map_mul, Finset.prod_mul_distrib]

theorem normS_one : normS k (g := g) (1 : B) = 1 := by
  apply Subtype.ext
  simp only [normS_coe, map_one, Finset.prod_const_one, OneMemClass.coe_one]

theorem xMap_prod_inc (f : B →ₐ[k] B') (w : B) : xMap (g := g) f (∏ l, inc l w) = ∏ l, inc l (f w) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun l _ => AlgHom.congr_fun (xMap_inc f l) w

end SymLoc

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_Span =====
section

/-!
# S4-JacLaw, file O1: `Sym^g(B)` is spanned by norms (polarization over an infinite field)

For an infinite field `k` and any commutative `k`-algebra `B`, the symmetric tensors
`SymRing k B g ⊆ ⨂^g B` are the `k`-span of the norms `N(w) = ∏_l w_l = w ⊗ ... ⊗ w`.
Proof: a functional `ℓ` killing every `w ⊗ ... ⊗ w` gives, for `w = Σ_j x_j b_j`, a polynomial identity in
the `x_j`; over an infinite field all its coefficients vanish, i.e. `ℓ` kills every orbit sum of basis
tensors; a symmetric tensor is a combination of orbit sums.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym

section Span

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

theorem normS_coe_eq_tprod (w : B) :
    (normS k (g := g) w : XPow k B g) = PiTensorProduct.tprod k (fun _ : Fin g => w) := by
  have h : (fun _ : Fin g => w) = ∏ i, Pi.mulSingle i w :=
    (Finset.univ_prod_mulSingle (fun _ : Fin g => w)).symm
  rw [normS_coe, h, PiTensorProduct.tprod_prod]
  rfl

/-- **O1**: over an infinite field, `Sym^g(B)` is the `k`-span of the norms `N(w)`. -/
theorem span_normS [Infinite k] : Submodule.span k (Set.range (normS k (B := B) (g := g))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx := mem_span_tprod_of_fixed (x : XPow k B g) (fun σ => (mem_symRing _).mp x.2 σ)
  have hrange : (Set.range fun w : B => PiTensorProduct.tprod k (fun _ : Fin g => w)) =
      (SymRing k B g).val.toLinearMap '' Set.range (normS k (B := B) (g := g)) := by
    rw [← Set.range_comp]
    ext y
    simp only [Set.mem_range, Function.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
      normS_coe_eq_tprod]
  rw [hrange, Submodule.span_image] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hyx' : y = x := Subtype.ext hyx
  rwa [← hyx']

end Span

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacSymB_GenPoly =====
section

/-!
# S4-JacSymB, file H2b: the generic polynomial `E(w) = ∏_l (1 - w_l X)` (L12, valuative criterion)

For `w ∈ B`, `E(w) = ∏_l (1 - inc_l(w) X) ∈ X^g(B)[X]` has symmetric coefficients, so it comes from
`genPoly w ∈ Sym^g(B)[X]`. Facts: naturality in `B`; `E(w)(t) = N(1 - t w)`; the Taylor identity
`N(1 - t a) · E(b) = E(a)(X + t)` when `(1 - t a) b = a`; and `reflect g E(w) = ∏_l (X - w_l)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section GenPoly

open Polynomial

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {g : ℕ}

theorem map_permHom_genE (σ : Equiv.Perm (Fin g)) (w : B) :
    (genE (k := k) (g := g) w).map (permHom σ).toRingHom = genE w := by
  have h : ∀ l : Fin g, (permHom σ) (inc (k := k) l w) = inc (σ l) w := fun l => by
    rw [← AlgHom.comp_apply, permHom_comp_inc]
  simp only [genE, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h]
  exact Fintype.prod_equiv σ _ _ (fun _ => rfl)

theorem genE_coeff_mem (w : B) (j : ℕ) : (genE (k := k) (g := g) w).coeff j ∈ SymRing k B g := by
  rw [mem_symRing]
  intro σ
  rw [perm_smul_def]
  have := congrArg (fun p => p.coeff j) (map_permHom_genE (k := k) σ w)
  simp only [coeff_map] at this
  exact this

theorem genE_mem_lifts (w : B) : genE (k := k) (g := g) w ∈ lifts (SymRing k B g).val.toRingHom := by
  rw [lifts_iff_coeff_lifts]
  intro j
  exact ⟨⟨_, genE_coeff_mem w j⟩, rfl⟩

/-- `E(w)` with coefficients in `Sym^g(B)`. -/
noncomputable def genPoly (w : B) : (SymRing k B g)[X] :=
  Classical.choose ((mem_lifts _).mp (genE_mem_lifts (k := k) (g := g) w))

theorem map_genPoly (w : B) : (genPoly (k := k) (g := g) w).map (SymRing k B g).val.toRingHom = genE w :=
  Classical.choose_spec ((mem_lifts _).mp (genE_mem_lifts (k := k) (g := g) w))

theorem coeff_genPoly (w : B) (j : ℕ) :
    ((genPoly (k := k) (g := g) w).coeff j : XPow k B g) = (genE w).coeff j := by
  rw [← map_genPoly w, coeff_map]
  rfl

theorem genPoly_eval (w : B) (t : k) :
    (genPoly (k := k) (g := g) w).eval (algebraMap k _ t) = normS k (1 - algebraMap k B t * w) := by
  apply Subtype.val_injective
  have h1 : ((genPoly (k := k) (g := g) w).eval (algebraMap k (SymRing k B g) t)).1 =
      (genE w).eval (algebraMap k (XPow k B g) t) := by
    rw [← map_genPoly w, eval_map]
    exact (eval₂_hom (SymRing k B g).val.toRingHom (algebraMap k (SymRing k B g) t)).symm
  rw [h1, normS_coe, genE, eval_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, map_sub, map_one, map_mul, AlgHom.commutes]
  ring

/-- The Taylor identity: if `(1 - t a) b = a` then `N(1 - t a) · E(b) = E(a)(X + t)`. -/
theorem genPoly_taylor (a b : B) (t : k) (h : (1 - algebraMap k B t * a) * b = a) :
    C (normS k (g := g) (1 - algebraMap k B t * a)) * genPoly b =
      taylor (algebraMap k (SymRing k B g) t) (genPoly a) := by
  apply map_val_injective
  rw [Polynomial.map_mul, map_C, map_genPoly, map_taylor, map_genPoly]
  change C (∏ l, inc l (1 - algebraMap k B t * a)) * genE b = taylor (algebraMap k (XPow k B g) t) (genE a)
  rw [genE, genE, taylor_apply, prod_comp, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hz : (1 - algebraMap k (XPow k B g) t * inc l a) * inc l b = inc l a := by
    have := congrArg (inc (k := k) (g := g) l) h
    simpa only [map_mul, map_sub, map_one, AlgHom.commutes] using this
  have hz' : (1 - C (algebraMap k (XPow k B g) t) * C (inc l a)) * C (inc l b) = C (inc l a) := by
    simpa only [map_mul, map_sub, map_one] using congrArg C hz
  simp only [map_sub, map_one, map_mul, AlgHom.commutes, sub_comp, one_comp, mul_comp, C_comp, X_comp]
  linear_combination (-X) * hz'

end GenPoly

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

theorem range_pullPts_le [IsAlgClosed k] (μ : (R →ₐ[k] k) → (SymRing k B n →ₐ[k] k))
    (hμ : ∀ w : B, ∃ r : R, ∀ x, x r = μ x (normS k w)) (s : SymRing k B n) :
    pullPts μ s ∈ (evPts (k := k) (R := R)).range := by
  let T : Submodule k (SymRing k B n) :=
    (Subalgebra.toSubmodule (evPts (k := k) (R := R)).range).comap (pullPts μ).toLinearMap
  have hT : Submodule.span k (Set.range (normS k (B := B) (g := n))) ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    obtain ⟨r, hr⟩ := hμ w
    exact ⟨r, funext hr⟩
  have hs : s ∈ T := hT (by rw [span_normS]; trivial)
  exact hs

/-- **O2, morphism criterion**: the `k`-algebra map `Sym^n(B) → R` inducing `μ` on `k`-points. -/
noncomputable def liftPts [IsAlgClosed k] [IsReduced R] [Algebra.FiniteType k R]
    (μ : (R →ₐ[k] k) → (SymRing k B n →ₐ[k] k)) (hμ : ∀ w : B, ∃ r : R, ∀ x, x r = μ x (normS k w)) :
    SymRing k B n →ₐ[k] R :=
  (AlgEquiv.ofInjective (evPts (k := k) (R := R)) evPts_injective).symm.toAlgHom.comp
    ((pullPts μ).codRestrict _ (range_pullPts_le μ hμ))

theorem evPts_liftPts [IsAlgClosed k] [IsReduced R] [Algebra.FiniteType k R]
    (μ : (R →ₐ[k] k) → (SymRing k B n →ₐ[k] k)) (hμ : ∀ w : B, ∃ r : R, ∀ x, x r = μ x (normS k w))
    (s : SymRing k B n) : evPts (k := k) (liftPts μ hμ s) = pullPts μ s := by
  rw [← AlgEquiv.ofInjective_apply (evPts (k := k) (R := R)) evPts_injective]
  simp only [liftPts, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rfl

theorem comp_liftPts [IsAlgClosed k] [IsReduced R] [Algebra.FiniteType k R]
    (μ : (R →ₐ[k] k) → (SymRing k B n →ₐ[k] k)) (hμ : ∀ w : B, ∃ r : R, ∀ x, x r = μ x (normS k w))
    (x : R →ₐ[k] k) : x.comp (liftPts μ hμ) = μ x := by
  ext s
  exact congr_fun (evPts_liftPts μ hμ s) x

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

variable (k) in
/-- The trace `tr w = Σ_l w_l`, an `S_d`-invariant. -/
noncomputable def traceS (w : B) : SymRing k B d :=
  ⟨∑ l, inc l w, (mem_symRing _).mpr fun σ => by
    rw [perm_smul_def, map_sum]
    exact Fintype.sum_equiv σ _ _ fun l => AlgHom.congr_fun (permHom_comp_inc σ l) w⟩

variable (k) in
/-- The trace matrix `M[m, l] = tr(χ_m h_l)`. -/
noncomputable def traceMat (χ : Fin d → B) (h : Fin (d + 1) → B) :
    Matrix (Fin d) (Fin (d + 1)) (SymRing k B d) :=
  Matrix.of fun m l => traceS k (χ m * h l)

variable (k) in
/-- The kernel vector `c(A)`, entries in `S_d`. -/
noncomputable def kerVec (χ : Fin d → B) (h : Fin (d + 1) → B) : Fin (d + 1) → SymRing k B d :=
  crossVec (traceMat k χ h)

/-- The section `s_A = Σ_l c_l(A) h_l` at the point `a`. -/
noncomputable def sPt (a : Fin d → (B →ₐ[k] k)) (χ : Fin d → B) (h : Fin (d + 1) → B) : B :=
  ∑ l, symPt a (kerVec k χ h l) • h l

variable (a : Fin d → (B →ₐ[k] k)) (χ : Fin d → B) (h : Fin (d + 1) → B)

variable {a χ h}

theorem sPt_ne_zero (hli : LinearIndependent k h) {l0 : Fin (d + 1)}
    (hl : symPt a (kerVec k χ h l0) ≠ 0) : sPt a χ h ≠ 0 :=
  fun h0 => hl (Fintype.linearIndependent_iff.1 hli _ h0 l0)

end Trace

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

instance finiteType_Rfin : Algebra.FiniteType K (Places.Rfin K F) :=
  Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance

namespace NuData

end NuData

end Good

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkA_RC =====
section

/-!
# Group chunk A6, part 1 (unit S4-JacChunkA): re-charting

`Takes σ x y` says that the maximal representative of `σ : Bir k X` is defined at `x` with value `y`.
For a strict chunk `C`, `σ ∈ C.H` and closed points `x y`:
* `RC_fwd`: `Takes σ x y → σ * λ_x = λ_y`;
* `RC_bwd`: `σ * λ_x = λ_y → Takes σ x y`;
* `RC_W`: `Takes σ x y → x ∈ W σ`, and `lamB_inj`: `λ_x = λ_y → x = y`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- Re-charting, forward: if `σ ∈ H` sends the closed point `x` to `y`, then `σ λ_x = λ_y`. -/
theorem RC_fwd (σ : Bir k X) (hσ : σ ∈ C.H) (x : X) (hx : IsClosed {x}) (y : X) (hy : IsClosed {y})
    (h : Takes σ x y) : σ * C.lamB x hx = C.lamB y hy := by
  haveI := pi_isDominant (C.lam x hx)
  haveI := pi_isOver _ (C.lam_isOver x hx)
  haveI := pi_isOver _ (C.lam_isOver y hy)
  haveI := comp_isOver (k := k) (C.lam x hx).toPartialMap (rep σ)
  refine Units.ext (Subtype.ext ?_)
  change (C.lam x hx).toPartialMap.toRationalMap.comp σ.1.1 = (C.lam y hy).toPartialMap.toRationalMap
  rw [← rep_toRationalMap σ, Scheme.RationalMap.toRationalMap_comp]
  refine toRationalMap_eq_of_apply (k := k) ?_
  intro z h1 h2 hz
  obtain ⟨hz1, hz2⟩ := (mem_comp_domain _ _).1 h1
  rw [comp_hom_apply _ _ ⟨z, h1⟩ hz1 hz2]
  have t1 : Takes (σ * C.rhoB z hz) x ((rep σ).hom ⟨_, hz2⟩) :=
    Takes.comp ((C.rhoB_takes z hz x (C.lam_mem_rho x hx z hz hz1)).val_eq (C.lam_eq_rho x hx z hz hz1))
      (takes_self σ _ hz2) rfl
  have t2 : Takes (C.rhoB z hz * σ) x ((C.lam y hy).toPartialMap.hom ⟨z, h2⟩) :=
    Takes.comp h ((C.rhoB_takes z hz y (C.lam_mem_rho y hy z hz h2)).val_eq (C.lam_eq_rho y hy z hz h2)) rfl
  exact Takes.unique t1 (t2.of_eq (C.H_comm_rhoB σ hσ z hz).symm)

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Act =====
section

/-!
# Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`

* `lamT_mul`: for a closed point `q` of `Ω`, `λ_{pr₁ q} λ_{pr₂ q} = λ_{m q}`;
* `act`: glued from the pieces `Ω ⟶ G ×_k X`, `(x, y) ↦ (ι σ x, y)` with value `ι σ (m(x, y))`;
  `PtT (act z) = PtT (pr₁ z) * lamT (pr₂ z)` at closed points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- `λ_a λ_b = λ_{ab}` for a closed point `(a, b)` of `Ω`. -/
lemma lamT_mul (q : C.Ω) (hq : IsClosed {q.1}) :
    C.lamT (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) q.1) * C.lamT (pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) q.1) = C.lamT (C.m q) := by
  have ha := isClosed_fst q.1 hq
  have hb := isClosed_snd q.1 hq
  have hm := C.isClosed_m q hq
  rw [C.lamT_eq _ ha, C.lamT_eq _ hb, C.lamT_eq _ hm]
  have hsec : secL (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) q.1) ha (pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) q.1) = q.1 :=
    closedPoint_pullback_ext (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) _ _
      (secL_isClosed _ ha _ hb) hq (secL_apply_fst _ ha _) (secL_apply_snd _ ha _)
  have hdom : pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) q.1 ∈ (C.lam _ ha).toPartialMap.domain :=
    (Scheme.Hom.mem_preimage _).2 (by rw [hsec]; exact q.2)
  have hval : (C.lam _ ha).toPartialMap.hom ⟨_, hdom⟩ = C.m q :=
    (C.lam_apply _ ha _ hdom).trans (congrArg C.m (Subtype.ext hsec))
  exact C.RC_fwd _ (C.lamB_mem_H _ ha) _ hb _ hm ((C.lamB_takes _ ha _ hdom).val_eq hval)

end StrictChunk

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_R =====
section

/-!
# Group chunk B2 (unit S4-JacChunkB): right translations of `G`

* `Rb b`: `g ↦ act (g, b)`, value `PtT g * λ_b`;
* `Rinv b`: glued from `ι σ ∘ ρ_b⁻¹` on the target of `ρ_b`, value `PtT g * λ_b⁻¹`;
* `exists_R`: for every `τ ∈ H` a `k`-endomorphism `R` of `G` with `PtT (R g) = PtT g * τ` at closed points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

section Rinv

variable (b : X) (hb : IsClosed {b})

/-- `ρ_b⁻¹ y` is a closed point with `λ_{ρ_b⁻¹ y} = λ_y λ_b⁻¹`. -/
lemma rhoInv_spec (y : (C.rho b hb).symm.toPartialMap.domain) (hyc : IsClosed {y.1}) :
    IsClosed {(C.rho b hb).symm.toPartialMap.hom y} ∧
    C.lamT ((C.rho b hb).symm.toPartialMap.hom y) = C.lamT y.1 * (C.lamB b hb)⁻¹ := by
  haveI := pi_isOver _ (C.rho_isOver b hb).symm
  have hw : IsClosed {(C.rho b hb).symm.toPartialMap.hom y} :=
    isClosed_hom_apply (k := k) (C.rho b hb).symm.toPartialMap y.1 y.2 hyc
  refine ⟨hw, ?_⟩
  have hdom : (C.rho b hb).symm.toPartialMap.hom y ∈ (C.rho b hb).toPartialMap.domain :=
    pi_mem_target (C.rho b hb).symm y.1 y.2
  have hback : (C.rho b hb).toPartialMap.hom ⟨_, hdom⟩ = y.1 :=
    pi_symm_apply (C.rho b hb).symm y.1 y.2 hdom
  have hq : IsClosed {secR b hb ((C.rho b hb).symm.toPartialMap.hom y)} := secR_isClosed (sX := X ↘ Spec (.of k)) b hb _ hw
  have hm := C.lamT_mul ⟨secR b hb ((C.rho b hb).symm.toPartialMap.hom y), hdom⟩ hq
  have e3 : C.m ⟨secR b hb ((C.rho b hb).symm.toPartialMap.hom y), hdom⟩ = y.1 :=
    (C.rho_apply b hb _ hdom).symm.trans hback
  dsimp only at hm
  rw [secR_apply_fst, secR_apply_snd, e3, C.lamT_eq b hb] at hm
  rw [← hm, mul_inv_cancel_right]

end Rinv

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_PicH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)

For a strict group chunk `C` with commutative group `H` and a function `ψ : X → A` to an additive group that is
additive for the chunk law at closed points (`ChunkAdd C ψ`):
* `lam_add`: `ψ (λ_a z) = ψ a + ψ z`; `add_eq_of_lamB`: `λ_a λ_b = λ_c λ_d → ψ a + ψ b = ψ c + ψ d`;
* `Phi ψ σ = ψ y - ψ x` for any closed `x`, `y` with `σ x = y` (`Phi_spec`); `Phi_mul`, `Phi_lamB`;
* `PhiHom : C.H →* Multiplicative A`; `PhiHom_injective` when `ψ` is rigid at the outputs of the law.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section PicH

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

variable {C : StrictChunk (X ↘ Spec (.of k))} {A : Type*} [AddCommGroup A] {ψ : X → A}

lemma takes_sub_eq (hψ : ChunkAdd C ψ) (hcomm : ∀ σ τ : C.H, σ * τ = τ * σ) (σ : Bir k X) (hσ : σ ∈ C.H)
    {x y x' y' : X} (hx : IsClosed {x}) (hy : IsClosed {y}) (hx' : IsClosed {x'}) (hy' : IsClosed {y'})
    (h : Takes σ x y) (h' : Takes σ x' y') : ψ y - ψ x = ψ y' - ψ x' := by
  have e := C.RC_fwd σ hσ x hx y hy h
  have e' := C.RC_fwd σ hσ x' hx' y' hy' h'
  have hc : C.lamB x hx * C.lamB x' hx' = C.lamB x' hx' * C.lamB x hx :=
    congrArg Subtype.val (hcomm ⟨_, C.lamB_mem_H x hx⟩ ⟨_, C.lamB_mem_H x' hx'⟩)
  have key : C.lamB y hy * C.lamB x' hx' = C.lamB y' hy' * C.lamB x hx := by
    rw [← e, ← e', mul_assoc, mul_assoc, hc]
  rw [sub_eq_sub_iff_add_eq_add]
  exact add_eq_of_lamB hψ y hy x' hx' y' hy' x hx key

end PicH

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Cover =====
section

/-!
# S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)

`toSpecK` is induced by the `k`-algebra structures of the charts. It is locally of finite type (the chart rings are
finitely generated). `Sym^g X` is quasi-compact: for any `g + 1` distinct `c_j ∈ k` the singleton charts `{c_j}` cover
it. Algebraic core: for a prime `p` of `Sym^g B_A` some `N w_{c_j} ∉ p`, because a prime of `B_A` contains at most one of
the elements `w_c = (x - c)/(x - c0) = 1 + (c0 - c)/(x - c0)` (lying over + pigeonhole on the `g` factors).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace RamanujanPetersson.JacSym

section CoverAlg

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F} {g : ℕ}

theorem exists_not_mem_normS (hx : Transcendental k x) {A : Finset k} {c0 : k} (hc0 : c0 ∈ A) (C : Finset k)
    (hC : g < C.card) (p : Ideal (SymRing k (chartRing x A) g)) [p.IsPrime] :
    ∃ c ∈ C, normS k (g := g) (⟨wt x c0 {c}, wt_mem_chartRing hx hc0 _⟩ : chartRing x A) ∉ p := by
  classical
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal (XPow k (chartRing x A) g))
    (Ideal.comap_bot_le_of_injective _ (fun a b h => Subtype.ext h))
  by_contra H
  push Not at H
  have H' : ∀ c : C, ∃ l : Fin g, inc l (⟨wt x c0 {c.1}, wt_mem_chartRing hx hc0 _⟩ : chartRing x A) ∈ Q := by
    intro c
    have h1 := H c.1 c.2
    rw [← hQp, Ideal.mem_comap] at h1
    have h2 : (∏ l, inc l (⟨wt x c0 {c.1}, wt_mem_chartRing hx hc0 _⟩ : chartRing x A)) ∈ Q := h1
    obtain ⟨l, -, hl⟩ := Ideal.IsPrime.prod_mem_iff.mp h2
    exact ⟨l, hl⟩
  choose f hf using H'
  obtain ⟨c, c', hne, hcc⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hC)
  let q : Ideal (chartRing x A) := Q.comap (inc (f c) : chartRing x A →ₐ[k] XPow k (chartRing x A) g)
  have hq : q.IsPrime := Ideal.comap_isPrime _ Q
  have h1 : (⟨wt x c0 {c.1}, wt_mem_chartRing hx hc0 _⟩ : chartRing x A) ∈ q := hf c
  have h2 : (⟨wt x c0 {c'.1}, wt_mem_chartRing hx hc0 _⟩ : chartRing x A) ∈ q := by
    change _ ∈ Q.comap _
    rw [Ideal.mem_comap, hcc]
    exact hf c'
  have hu : (⟨uc x c0, polyA_le_chartRing x A (uc_mem_polyA x hc0)⟩ : chartRing x A) ∈ q := by
    have hd := q.sub_mem h1 h2
    have e : (⟨wt x c0 {c.1}, wt_mem_chartRing hx hc0 _⟩ : chartRing x A) - ⟨wt x c0 {c'.1}, wt_mem_chartRing hx hc0 _⟩ =
        algebraMap k (chartRing x A) (c'.1 - c.1) * ⟨uc x c0, polyA_le_chartRing x A (uc_mem_polyA x hc0)⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      rw [wt_singleton_eq hx, wt_singleton_eq hx, map_sub, map_sub, map_sub]
      ring
    rw [e] at hd
    have hne' : c'.1 - c.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h.symm))
    have := q.mul_mem_left (algebraMap k (chartRing x A) (c'.1 - c.1)⁻¹) hd
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul] at this
  have h1' : (1 : chartRing x A) ∈ q := by
    have e : (1 : chartRing x A) = ⟨wt x c0 {c.1}, wt_mem_chartRing hx hc0 _⟩ -
        algebraMap k (chartRing x A) (c0 - c.1) * ⟨uc x c0, polyA_le_chartRing x A (uc_mem_polyA x hc0)⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, OneMemClass.coe_one]
      rw [wt_singleton_eq hx]
      ring
    rw [e]
    exact q.sub_mem h1 (q.mul_mem_left _ hu)
  exact hq.ne_top ((Ideal.eq_top_iff_one _).mpr h1')

end CoverAlg

section CoverScheme

universe u

end CoverScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_ExistAlg =====
section

/-!
# S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)

Given a ring map `φ : Sym^g B_{c} → K` (`K = Frac O`, `O` a valuation ring) compatible with `μ : k → O`, there is
`d = c + t` such that `φ` extends to `φ' : Sym^g B_{c,d} → K` and `φ' ∘ (Sym^g B_{d} → Sym^g B_{c,d})` lands in `O`.
Proof: `t` from `exists_taylor_integral` applied to `P = φ(E(u_c))`; the Taylor identity `N(1 - t u_c) E(u_d) =
E(u_c)(X + t)` puts the coefficients of `E(u_d)` into `O`; `Sym^g B_d` is integral over them (`exists_monic_genE`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section ExistAlg

open Polynomial

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {g : ℕ}

theorem genPoly_eval_zero {B : Type*} [CommRing B] [Algebra k B] (w : B) :
    (genPoly (k := k) (g := g) w).eval 0 = 1 := by
  have h := genPoly_eval (k := k) (g := g) w 0
  simp only [map_zero, zero_mul, sub_zero, normS_one] at h
  exact h

end ExistAlg

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacDivisors_K =====
section

/-!
# S4-JacDivisors K (O12a: Weil divisors are locally principal at factorial points)
* `ord_inv'`, `ord_zpow`, `ord_prod_zpow`: `ord` turns finite products of powers into sums.
* `exists_isOpen_eq_zero_of_specializes`: a cycle vanishing at every generalization of `x` vanishes near `x`.
* `exists_uniformizer`: for a codimension-one generalization `z` of `x = fromSpec y` with `O_x` a UFD there is
  a section `r` with `ord_w r = δ_{wz}` at every codimension-one generalization `w` of `x`.
* `exists_locally_principal`: a Weil divisor equals `div f` on a neighbourhood of a point with factorial stalk.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

variable {X : Scheme.{u}}

section
variable [IsIntegral X] [IsLocallyNoetherian X]

/-- Weil divisors are locally principal at points with factorial stalks. -/
theorem exists_locally_principal {D : AlgebraicCycle X ℤ} (hD : D ∈ weilDivisors X) (x : X)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    ∃ f : X.functionField, f ≠ 0 ∧ ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ w ∈ V, D w = div X f w := by
  classical
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  obtain ⟨y, rfl⟩ := exists_fromSpec_eq hU hxU
  obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' (hU.fromSpec y) (Set.mem_univ _)
  have hZ : {z : X | z ⤳ hU.fromSpec y ∧ D z ≠ 0}.Finite :=
    hfin.subset fun z hz => ⟨mem_of_mem_nhds ((specializes_iff_nhds.mp hz.1) ht), hz.2⟩
  have hr : ∀ z ∈ hZ.toFinset, ∃ r : Γ(X, U), r ≠ 0 ∧ ∀ w : X, w ⤳ hU.fromSpec y →
      coheight w = 1 → Scheme.ord (X.germToFunctionField U r) w = if w = z then 1 else 0 := by
    intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    exact exists_uniformizer hU y z hz.1 (hD z hz.2)
  choose! r hr0 hrord using hr
  have hne : ∀ z ∈ hZ.toFinset, X.germToFunctionField U (r z) ≠ 0 :=
    fun z hz => germToFunctionField_ne_zero (hr0 z hz)
  refine ⟨∏ z ∈ hZ.toFinset, X.germToFunctionField U (r z) ^ D z,
    Finset.prod_ne_zero_iff.mpr fun z hz => zpow_ne_zero _ (hne z hz), ?_⟩
  have hE : ∀ w, w ⤳ hU.fromSpec y →
      (D - div X (∏ z ∈ hZ.toFinset, X.germToFunctionField U (r z) ^ D z)) w = 0 := by
    intro w hw
    simp only [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, div_apply]
    rw [sub_eq_zero]
    by_cases hw1 : coheight w = 1
    · rw [ord_prod_zpow _ _ _ hne, Finset.sum_congr rfl fun z hz => by rw [hrord z hz w hw hw1]]
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hwZ
      · rfl
      · by_contra h
        exact hwZ ((Set.Finite.mem_toFinset hZ).mpr ⟨hw, h⟩)
    · rw [Scheme.ord_eq_zero_of_coheight_neq_one hw1]
      by_contra h
      exact hw1 (hD w h)
  obtain ⟨V, hV, hxV, hVE⟩ := exists_isOpen_eq_zero_of_specializes _ _ hE
  refine ⟨V, hV, hxV, fun w hw => ?_⟩
  have h := hVE w hw
  exact sub_eq_zero.mp h

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_L =====
section

/-!
# S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
For a dominant morphism `φ : X ⟶ Y` of integral locally Noetherian schemes with `Y` locally factorial,
a Weil divisor `D` on `Y` is locally `div f` (file K); `φ^* D` is locally `div (φ^* f)`.
* `ffMap_algebraMap`: `φ^*` on `K(Y)` restricts to the stalk maps.
* `exists_isUnit_of_ord_eq_zero`: `div g = 0` near a factorial point makes `g` a unit of the stalk.
* `pullback φ D`, `pullback_eq_div_of`, `pullback_div`, `pullback_add`, `pullback_neg`, `pullback_sub`,
  `pullback_mem_weilDivisors`, `pullback_linEquiv`, `pullback_id`, `pullback_comp` (translates are the case of
  automorphisms).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.IsogDegA

universe u

section

end

section

end

section

end

section
variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]

lemma isLocEq_locEq {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (y : Y)
    [UniqueFactorizationMonoid (Y.presheaf.stalk y)] : IsLocEq D y (locEq D y) := by
  have h : ∃ f, IsLocEq D y f := by
    obtain ⟨f, hf, V, hV⟩ := exists_locally_principal hD y
    exact ⟨f, hf, V, hV⟩
  rw [locEq, dif_pos h]
  exact h.choose_spec

end

section

end

section

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_O =====
section

/-!
# S4-JacDivisors O (O14, steps E1' and E4-E5: where a rational map is undefined, a codimension-one divisor is)
* `exists_specMap_of_range`: a morphism `Spec R ⟶ Y` with image in an affine open `W` factors through `Spec Γ(Y, W)`.
* `specMap_cancel`: `Spec K ⟶ Spec R` is an epimorphism onto affine targets when `R ⟶ K` is injective.
* `mem_domain_of_lift`: a lift `Spec 𝒪_x ⟶ Y` of the generic germ of a partial map puts `x` in the domain.
* `mem_domain_of_range` (E4): over an affine base, if the generic ring map `Γ(Y, W) ⟶ K(X)` of a partial map lands in
  `𝒪_x`, the rational map is defined at `x`.
* `exists_not_mem_of_not_mem_domain` (E5, Hartogs): at a factorial point `p` outside the domain there is a
  codimension-one generalization `ζ` of `p` that the map does not send into `W`.
* `mem_domain_of_coheight_le_one` (E1'): into a proper target, points of codimension at most one are in the domain.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

section

end

section
variable {X Y : Scheme.{u}} {A : CommRingCat.{u}} (sX : X ⟶ Spec A) (sY : Y ⟶ Spec A)

/-- E5 (Hartogs): if `f` sends some point into the affine open `W` but is undefined at a factorial point `p`,
then some codimension-one generalization `ζ` of `p` is not sent into `W`. -/
theorem exists_not_mem_of_not_mem_domain [IsIntegral X] [IsLocallyNoetherian X] [LocallyOfFiniteType sY]
    (f : X.PartialMap Y) (hf : f.hom ≫ sY = f.domain.ι ≫ sX) {W : Y.Opens} (hW : IsAffineOpen W)
    {z₀ : X} (hz₀ : z₀ ∈ f.domain) (hz₀W : f.hom ⟨z₀, hz₀⟩ ∈ W)
    {p : X} [UniqueFactorizationMonoid (X.presheaf.stalk p)] (hp : p ∉ f.toRationalMap.domain) :
    ∃ ζ : X, ζ ⤳ p ∧ coheight ζ = 1 ∧ ∀ hζ : ζ ∈ f.domain, f.hom ⟨ζ, hζ⟩ ∉ W := by
  have hgz₀ : genericPoint X ⤳ z₀ := (genericPoint_spec X).specializes trivial
  have hη : genericPoint X ∈ f.domain := hgz₀.mem_open f.domain.2 hz₀
  obtain ⟨θ₀, hθ₀⟩ := exists_specMap_fromSpecStalkOfMem f hW hz₀ hz₀W
  let θ : Γ(Y, W) ⟶ X.presheaf.stalk (genericPoint X) := θ₀ ≫ X.presheaf.stalkSpecializes hgz₀
  have hθ : f.fromSpecStalkOfMem hη = Spec.map θ ≫ hW.fromSpec := by
    rw [← fromSpecStalkOfMem_specializes f hgz₀ hη hz₀, hθ₀, Spec.map_comp, Category.assoc]
  have hnot : ¬ ∀ a, θ a ∈ Set.range (algebraMap (X.presheaf.stalk p) X.functionField) :=
    fun h => hp (mem_domain_of_range sX sY f hf hη hW θ hθ p h)
  push Not at hnot
  obtain ⟨a, ha⟩ := hnot
  have hneg : ¬ ∀ z : X, z ⤳ p → coheight z = 1 → 0 ≤ Scheme.ord (θ a) z :=
    fun h => ha (mem_range_algebraMap_stalk_of_ord_nonneg p (θ a) h)
  push Not at hneg
  obtain ⟨ζ, hζp, hζ1, hlt⟩ := hneg
  refine ⟨ζ, hζp, hζ1, fun hζ hζW => ?_⟩
  obtain ⟨b, hb⟩ := mem_range_of_mem f hη hW θ hθ hζ hζW a
  rw [← hb] at hlt
  exact absurd (ord_algebraMap_nonneg hζ1 b) (not_le.mpr hlt)

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_ThetaSquare_CPull =====
section

/-!
# S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)

For `f : C ⟶ Y` between integral locally Noetherian schemes, `Y` locally factorial, and a Weil divisor `D` on `Y`
whose support avoids `ξ = f (η_C)` (`Avoid f D`), the local equations of `D` are units at `ξ`, so they pull back to
`K(C)` through the stalk map at `η_C`; `cpull f D` is the cycle `x ↦ ord_x (f^* (locEq D (f x)))`.
* `fpull f`: rational functions regular at `ξ` pulled back to `K(C)`; `fpull_algebraMap_at`: on `O_{Y, f x}` it is
  the stalk map at `x`.
* `cpull`, `cpull_apply`, `cpull_eq_of` (any local equation), `cpull_add`, `cpull_div`, `cpull_eq_zero_of` (off the
  support), `cpull_nonneg` and `cpull_pos` (effective divisors), `cpull_comp` (`f ≫ φ` with `φ` dominant).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaSquare

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.JacDivisors
  RamanujanPetersson.IsogDegA

universe u

section

end

section

end

section
variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y] [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

/-- A local equation of a divisor that is effective near `y` is regular at `y`. -/
lemma exists_stalk_of_nonneg {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (y : Y)
    (h : ∀ z : Y, z ⤳ y → coheight z = 1 → 0 ≤ D z) :
    ∃ a : Y.presheaf.stalk y, algebraMap _ Y.functionField a = locEq D y := by
  obtain ⟨-, V, hV, hyV, hDV⟩ := isLocEq_locEq hD y
  obtain ⟨a, ha⟩ := mem_range_algebraMap_stalk_of_ord_nonneg y (locEq D y) fun z hz h1 => by
    have := h z hz h1
    rw [hDV z (hz.mem_open hV hyV)] at this
    exact this
  exact ⟨a, ha⟩

end

section

end

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_JacDivisors_N =====
section

/-!
# S4-JacDivisors N (O14, steps E6-E7: a prime divisor through `Δ x` meets any morphism in codimension one)
* `exists_uniformizer_specializes`: near a point `x` with factorial stalk, a uniformizer `r` of a codimension-one
  generalization `ζ` of `x` cuts out exactly the specializations of `ζ` among the generalizations of `x`.
* `exists_coheight_le_one_not_mem_basicOpen`: Krull's principal ideal theorem on a chart: if `x ∉ D(r)` there is a
  generalization `v` of `x` of codimension at most one with `v ∉ D(r)`.
* `exists_specializes_of_coheight_eq_one`: for any morphism `Δ : V ⟶ P` and a codimension-one generalization `ζ` of
  `Δ x` (factorial stalk at `Δ x`), some generalization `v` of `x` of codimension at most one has `ζ ⤳ Δ v`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing

universe u

section
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A uniformizer of a codimension-one generalization `ζ` of `x` cuts out the specializations of `ζ` near `x`. -/
lemma exists_uniformizer_specializes {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] (ζ : X) (hζ : ζ ⤳ x) (hζ1 : coheight ζ = 1) :
    ∃ r : Γ(X, U), r ≠ 0 ∧ ζ ∉ X.basicOpen r ∧
      ∀ w : X, w ⤳ x → w ∉ X.basicOpen r → ζ ⤳ w := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨y, rfl⟩ := exists_fromSpec_eq hU hx
  obtain ⟨r, hr0, hr⟩ := exists_uniformizer hU y ζ hζ hζ1
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hζU : ζ ∈ U := hζ.mem_open U.isOpen hx
  have hζr : ζ ∉ X.basicOpen r := by
    intro h
    have h1 := ord_germ_eq_zero r h
    rw [hr ζ hζ hζ1, if_pos rfl] at h1
    exact one_ne_zero h1
  refine ⟨r, hr0, hζr, fun w hw hwr => ?_⟩
  have hwU : w ∈ U := hw.mem_open U.isOpen hx
  obtain ⟨q, rfl⟩ := exists_fromSpec_eq hU hwU
  have hrq : r ∈ q.asIdeal := by
    by_contra h
    exact hwr ((fromSpec_mem_basicOpen_iff hU r q).mpr h)
  have : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {r}) (J := q.asIdeal)
    ((Ideal.span_singleton_le_iff_mem _).mpr hrq)
  have hpp : p.IsPrime := hp.1.1
  have hrp : r ∈ p := hp.1.2 (Ideal.mem_span_singleton_self r)
  have hp1 : p.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp) ?_
    have hne : p ≠ ⊥ := fun h => hr0 (by rw [h] at hrp; exact hrp)
    rw [Order.one_le_iff_pos, pos_iff_ne_zero]
    exact fun h => hne (Ideal.height_eq_zero_iff_eq_bot.mp h)
  let pp : Spec Γ(X, U) := ⟨p, hpp⟩
  have hpp1 : coheight (hU.fromSpec pp) = 1 := by rw [coheight_fromSpec]; exact hp1
  have hppq : hU.fromSpec pp ⤳ hU.fromSpec q := (fromSpec_specializes_iff hU pp q).mpr hpq
  have hppy : hU.fromSpec pp ⤳ hU.fromSpec y := hppq.trans hw
  have hpos := ord_germ_pos (fromSpec_mem hU pp) hpp1 hr0
    (by rw [fromSpec_mem_basicOpen_iff]; exact not_not.mpr hrp)
  rw [hr _ hppy hpp1] at hpos
  split_ifs at hpos with heq
  · rw [← heq]; exact hppq
  · exact absurd hpos (lt_irrefl 0)

end

/-- E6-E7: a prime divisor `ζ` through `Δ x` (factorial stalk at `Δ x`) contains `Δ v` for some generalization `v`
of `x` of codimension at most one. -/
theorem exists_specializes_of_coheight_eq_one {V P : Scheme.{u}} [IsIntegral P] [IsLocallyNoetherian P]
    [IsLocallyNoetherian V] (Δ : V ⟶ P) (x : V) [UniqueFactorizationMonoid (P.presheaf.stalk (Δ x))]
    {ζ : P} (hζ : ζ ⤳ Δ x) (hζ1 : coheight ζ = 1) :
    ∃ v : V, v ⤳ x ∧ coheight v ≤ 1 ∧ ζ ⤳ Δ v := by
  obtain ⟨_, ⟨UP, hUP, rfl⟩, hxUP, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (Δ x)) isOpen_univ
  replace hUP : IsAffineOpen UP := hUP
  obtain ⟨r, -, hζr, hr⟩ := exists_uniformizer_specializes hUP hxUP ζ hζ hζ1
  have hxr : Δ x ∉ P.basicOpen r := fun h => hζr (hζ.mem_open (P.basicOpen r).isOpen h)
  obtain ⟨_, ⟨UV, hUV, rfl⟩, hxUV, hUVle⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (Δ ⁻¹ᵁ UP : Set V) from hxUP)
      (Δ ⁻¹ᵁ UP).isOpen
  replace hUV : IsAffineOpen UV := hUV
  let r' : Γ(V, UV) := Δ.appLE UP UV hUVle r
  have hbo : ∀ v ∈ UV, v ∈ V.basicOpen r' ↔ Δ v ∈ P.basicOpen r := by
    intro v hv
    rw [← SetLike.mem_coe, Scheme.basicOpen_appLE Δ UV UP hUVle r]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  obtain ⟨v, hvx, hv1, hvU, hvr⟩ :=
    exists_coheight_le_one_not_mem_basicOpen hUV hxUV r' (by rw [hbo x hxUV]; exact hxr)
  refine ⟨v, hvx, hv1, hr _ (hvx.map Δ.base.hom.continuous) ?_⟩
  rw [← hbo v hvU]
  exact hvr

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_P =====
section

/-!
# S4-JacDivisors P (O14, steps E2 and E8: the difference map `Φ(v, w) = φ(v) φ(w)⁻¹` is defined on the diagonal)
For `V G : Over (Spec k)` with `G` a group object and a partial map `f : V ⇀ G` over `k` with domain `D`:
* `sqOpen D = pr₁⁻¹ D ∩ pr₂⁻¹ D ⊆ V ×_k V` and `quotHom f = (f ∘ pr₁) · (f ∘ pr₂)⁻¹ : sqOpen D ⟶ G` over `k`;
  `quotPM f` is the corresponding partial map `V ×_k V ⇀ G`.
* `quotHom_diag`: `Φ(Δ v) = e` (the unit point of `G`) for `v ∈ D`.
* `diag_mem_domain` (E8): if `D` contains every point of codimension at most one, `V ×_k V` is integral and locally
  Noetherian, and the stalk of `V ×_k V` at `Δ x` is factorial, then `Φ` is defined at `Δ x`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology MonoidalCategory MonObj CartesianMonoidalCategory

universe u

section
variable {k : Type u} [Field k] {V G : Over (Spec (.of k))}

variable [GrpObj G]

/-- E8: the difference map is defined at `Δ x` for every `x`, provided the domain of `f` contains all points of
codimension at most one and the stalk of `V ×_k V` at `Δ x` is factorial. -/
theorem diag_mem_domain [IsIntegral (V ⊗ V).left] [IsLocallyNoetherian (V ⊗ V).left]
    [IrreducibleSpace V.left] [IsLocallyNoetherian V.left] [LocallyOfFiniteType G.hom]
    (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom)
    (hcod : ∀ v : V.left, coheight v ≤ 1 → v ∈ f.domain) (x : V.left)
    [UniqueFactorizationMonoid ((V ⊗ V).left.presheaf.stalk ((diag V).left x))] :
    (diag V).left x ∈ (quotPM f hf).toRationalMap.domain := by
  by_contra hx
  obtain ⟨v₀, hv₀⟩ := f.dense_domain.nonempty
  obtain ⟨_, ⟨W, hW, rfl⟩, heW, -⟩ := G.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[G].left (default : Spec (.of k)))) isOpen_univ
  replace hW : IsAffineOpen W := hW
  have hΔW : ∀ (v : V.left) (hv : v ∈ f.domain),
      (quotPM f hf).hom ⟨(diag V).left v, diag_mem hv⟩ ∈ W := fun v hv => by
    change (quotHom f hf).left ⟨(diag V).left v, diag_mem hv⟩ ∈ W
    rw [quotHom_diag f hf hv]
    exact heW
  obtain ⟨ζ, hζx, hζ1, hζW⟩ := exists_not_mem_of_not_mem_domain (V ⊗ V).hom G.hom (quotPM f hf)
    (quotPM_comp f hf) hW (z₀ := (diag V).left v₀) (diag_mem hv₀) (hΔW v₀ hv₀) hx
  obtain ⟨v, -, hv1, hζv⟩ := exists_specializes_of_coheight_eq_one (diag V).left x hζx hζ1
  have hvD := hcod v hv1
  have hζN : ζ ∈ sqOpen f.domain := hζv.mem_open (sqOpen f.domain).isOpen (diag_mem hvD)
  apply hζW hζN
  have hsp : (⟨ζ, hζN⟩ : (quotPM f hf).domain) ⤳ ⟨(diag V).left v, diag_mem hvD⟩ :=
    (subtype_specializes_iff _ _).mpr hζv
  exact (hsp.map (quotPM f hf).hom.continuous).mem_open W.isOpen (hΔW v hvD)

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_Q =====
section

/-!
# S4-JacDivisors Q (O14, steps E9-E10: Weil's extension theorem, Milne I.3.1-3.2)
For `V G : Over (Spec k)` (`k` algebraically closed), `G` a group object and `f : V ⇀ G` a partial map over `k`:
* `mem_domain_of_slice`: if `a ∈ dom f` is a `k`-point and the difference map `Φ(v, w) = f(v) f(w)⁻¹` is defined at
  `(x, a)`, then `f` extends to `x` (`v ↦ Φ(v, a) · f(a)` near `x`).
* `mem_domain_of_isClosed`: if `Φ` is defined at `Δ x` and `x` is closed, then `f` extends to `x`.
* `domain_eq_top` (E10): if `V` and `V ×_k V` are integral, locally Noetherian with factorial stalks, `V` is of finite type
  and `G` is separated, locally of finite type and satisfies the existence part of the valuative criterion (e.g. proper),
  then every rational map `V ⤏ G` over `k` is defined everywhere.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Limits Order Topology MonoidalCategory MonObj CartesianMonoidalCategory

universe u

section
variable {k : Type u} [Field k] {V G : Over (Spec (.of k))}

variable [GrpObj G]

/-- E10, **Weil's extension theorem** (factorial-stalk form): a rational map over `k` from `V` (with `V` and `V ×_k V`
integral, locally Noetherian, with factorial local rings) to a separated group `G` satisfying the existence part of the
valuative criterion is defined everywhere. -/
theorem domain_eq_top [IsAlgClosed k] [LocallyOfFiniteType V.hom] [LocallyOfFiniteType G.hom] [IsSeparated G.hom]
    [IsIntegral V.left] [IsLocallyNoetherian V.left] [IsIntegral (V ⊗ V).left] [IsLocallyNoetherian (V ⊗ V).left]
    [∀ v : V.left, UniqueFactorizationMonoid (V.left.presheaf.stalk v)]
    [∀ p : (V ⊗ V).left, UniqueFactorizationMonoid ((V ⊗ V).left.presheaf.stalk p)]
    (hY : ValuativeCriterion.Existence G.hom)
    (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom) :
    f.toRationalMap.domain = ⊤ := by
  haveI : G.left.IsSeparated := ⟨by rw [← terminal.comp_from G.hom]; infer_instance⟩
  haveI : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace V.hom
  let f' := f.toRationalMap.toPartialMap
  have hf' : f'.hom ≫ G.hom = f'.domain.ι ≫ V.hom := toPartialMap_comp V.hom G.hom f hf
  have hcod : ∀ v : V.left, coheight v ≤ 1 → v ∈ f'.domain := fun v hv =>
    mem_domain_of_coheight_le_one V.hom G.hom hY f hf hv
  have hcl : ∀ x : V.left, IsClosed ({x} : Set V.left) → x ∈ f.toRationalMap.domain := by
    intro x hx
    have h := mem_domain_of_isClosed f' hf' hx (diag_mem_domain f' hf' hcod x)
    rwa [Scheme.RationalMap.toRationalMap_toPartialMap] at h
  refine top_unique fun x _ => ?_
  by_contra hx
  obtain ⟨y, hy, hycl⟩ := nonempty_inter_closedPoints (Z := ((f.toRationalMap.domain : Set V.left))ᶜ)
    ⟨x, hx⟩ f.toRationalMap.domain.isOpen.isClosed_compl.isLocallyClosed
  exact hy (hcl y hycl)

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IsogDegA_AlgMax =====
section

/-!
# S4-IsogDegA, file AlgMax: `k`-points of the fibre = primes over the maximal ideal (G1)

For `k` algebraically closed and `B` integral over `R`, the `k`-points of `Spec B` over
`χ : R →ₐ[k] k` correspond to the primes of `B` over `ker χ` (`ψ ↦ ker ψ`). With the
Nullstellensatz (every maximal ideal of a finite type `k`-algebra is some `ker χ`), the generic
fibre count of Fib4 becomes a count of primes over maximal ideals.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.IsogDegA

section AlgMax

end AlgMax

section Headline

variable {R B K L : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Algebra R B] [Module.Finite R B]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R B L]
  (k : Type*) [Field k] [IsAlgClosed k] [Algebra k R] [Algebra k B] [IsScalarTower k R B]

variable (K L) in
/-- **O1 in prime form.** For `a ≠ 0` suitable, over every maximal ideal `m ∌ a` of `R` there
are exactly `Field.finSepDegree K L` primes of `B`. -/
theorem exists_card_primesOver_eq_finSepDegree [Algebra.FiniteType k R] :
    ∃ a : R, a ≠ 0 ∧ ∀ m : Ideal R, m.IsMaximal → a ∉ m →
      Finite (primesOver' B m) ∧ Nat.card (primesOver' B m) = Field.finSepDegree K L := by
  obtain ⟨a, ha, h⟩ := exists_card_fiber_eq_finSepDegree (R := R) (B := B) (K := K) (L := L) (k := k)
  refine ⟨a, ha, fun m hm ham ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := exists_algHom_ker_eq (k := k) m hm
  obtain ⟨hfin, hcard⟩ := h χ fun h0 ↦ ham (RingHom.mem_ker.2 h0)
  exact ⟨Finite.of_equiv _ (fiberEquiv χ), (Nat.card_congr (fiberEquiv χ)).symm.trans hcard⟩

end Headline

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_SpecFib =====
section

/-!
# S4-IsogDegA, file SpecFib: scheme fibres as primes over a prime (G2, part 1)

For `f : X ⟶ Y`, an affine open `V ⊆ Y` with `f ⁻¹ᵁ V` affine and `y ∈ V`, the scheme fibre
`f ⁻¹' {y}` is in bijection with the primes of `Γ(X, f ⁻¹ᵁ V)` lying over the prime of `y`.
Also the O1 count restated for `K = L` (an endomorphism's function field), where the two algebra
structures `R → K` must be passed by hand.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace RamanujanPetersson.IsogDegA

section SpecFib

end SpecFib

section SelfField

variable {R B K : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [Algebra R B]
  [Module.Finite R B] [Field K] [iRK : Algebra R K] [IsFractionRing R K] [iBK : Algebra B K]
  [IsFractionRing B K]

/-- O1 (prime form) when both fraction fields are the same field `K`, with `K → K` given by
`hKK` (e.g. `φ^*` on `K(A)`); the compatibility is `hKK ∘ (R → K) = (B → K) ∘ (R → B)`. -/
theorem card_primesOver_self (hKK : Algebra K K)
    (h : ∀ r : R, @algebraMap K K _ _ hKK (algebraMap R K r) = algebraMap B K (algebraMap R B r))
    (k : Type*) [Field k] [IsAlgClosed k] [Algebra k R] [Algebra.FiniteType k R] :
    ∃ a : R, a ≠ 0 ∧ ∀ m : Ideal R, m.IsMaximal → a ∉ m →
      Finite (primesOver' B m) ∧ Nat.card (primesOver' B m) = @Field.finSepDegree K K _ _ hKK := by
  let kB : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  have tk : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
  let iRL : Algebra R K := ((algebraMap B K).comp (algebraMap R B)).toAlgebra
  have t1 : @IsScalarTower R K K iRK.toSMul hKK.toSMul iRL.toSMul :=
    @IsScalarTower.of_algebraMap_eq R K K _ _ _ iRK hKK iRL fun r ↦ (h r).symm
  have t2 : @IsScalarTower R B K _ iBK.toSMul iRL.toSMul :=
    @IsScalarTower.of_algebraMap_eq R B K _ _ _ _ iBK iRL fun _ ↦ rfl
  exact @exists_card_primesOver_eq_finSepDegree R B K K _ _ _ _ _ _ _ _ iRK _ iBK _ hKK iRL t1 t2
    k _ _ _ _ tk _

end SelfField

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegA_Count =====
section

/-!
# S4-IsogDegA, file Count: a closed fibre of the right size (G2, part 2)

For a dominant endomorphism `φ` of a proper integral group variety `A` over an algebraically
closed field, some closed point `y` has exactly `[K(A) : φ^* K(A)]_s` points in its fibre.
Proof: an affine open `V` (through the generic point) and `U = φ⁻¹ V` give a finite extension
`Γ(V) → Γ(U)` of domains with fraction field `K(A)` on both sides; O1 (prime form) gives `a ≠ 0`;
a closed point of the nonempty open `D(a)` (Jacobson) has the right number of primes over it,
and those are the fibre points (SpecFib).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology

namespace RamanujanPetersson.IsogDegA

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A] (φ : A ⟶ A) [IsMonHom φ]
  [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left]

/-- **G2.** Some closed fibre of a dominant endomorphism has `sepdeg` points. -/
theorem exists_closed_card_fiber [IsDominant φ.left] :
    ∃ y : A.left, IsClosed ({y} : Set A.left) ∧ Finite (φ.left ⁻¹' {y}) ∧
      Nat.card (φ.left ⁻¹' {y}) = @Field.finSepDegree _ _ _ _ (ffAlgebra φ.left) := by
  have hfin : IsFinite φ.left := isFinite_left A φ
  obtain ⟨V, hV, hηV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := genericPoint A.left) (U := ⊤) trivial
  have hηU : genericPoint A.left ∈ φ.left ⁻¹ᵁ V := by
    show φ.left (genericPoint A.left) ∈ V
    rw [map_genericPoint]
    exact hηV
  haveI : Nonempty V := ⟨⟨_, hηV⟩⟩
  haveI : Nonempty (φ.left ⁻¹ᵁ V) := ⟨⟨_, hηU⟩⟩
  have hU : IsAffineOpen (φ.left ⁻¹ᵁ V) := hV.preimage φ.left
  letI : Algebra Γ(A.left, V) Γ(A.left, φ.left ⁻¹ᵁ V) := (φ.left.app V).hom.toAlgebra
  haveI : Module.Finite Γ(A.left, V) Γ(A.left, φ.left ⁻¹ᵁ V) := φ.left.finite_app V hV
  haveI := functionField_isFractionRing_of_isAffineOpen A.left V hV
  haveI := functionField_isFractionRing_of_isAffineOpen A.left _ hU
  have e : V ≤ A.hom ⁻¹ᵁ ⊤ := by simp
  letI : Algebra k Γ(A.left, V) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appLE ⊤ V e).hom.toAlgebra
  haveI : Algebra.FiniteType k Γ(A.left, V) := by
    change RingHom.FiniteType ((A.hom.appLE ⊤ V e).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
    refine RingHom.FiniteType.comp ?_ (RingHom.FiniteType.of_surjective _
      fun x ↦ ⟨(Scheme.ΓSpecIso (.of k)).hom x, by simp⟩)
    exact HasRingHomProperty.appLE @LocallyOfFiniteType (f := A.hom) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ e
  obtain ⟨a, ha, hcount⟩ := card_primesOver_self (R := Γ(A.left, V))
    (B := Γ(A.left, φ.left ⁻¹ᵁ V)) (K := A.left.functionField) (ffAlgebra φ.left)
    (fun r ↦ congrArg (fun g ↦ g.hom r) (germ_ffMap_of_mem φ.left V hηV hηU)) k
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  have hne : ((A.left.basicOpen a : A.left.Opens) : Set A.left).Nonempty :=
    (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 fun h0 ↦ ha ((basicOpen_eq_bot_iff a).1 h0)
  obtain ⟨y, hyO, hy⟩ := nonempty_inter_closedPoints hne (A.left.basicOpen a).isOpen.isLocallyClosed
  have hyV : y ∈ V := A.left.basicOpen_le a hyO
  have hm := hV.primeIdealOf_isMaximal_of_isClosed ⟨y, hyV⟩ hy
  have ham : a ∉ (hV.primeIdealOf ⟨y, hyV⟩).asIdeal := by
    have h1 : hV.primeIdealOf ⟨y, hyV⟩ ∈ hV.fromSpec ⁻¹ᵁ A.left.basicOpen a := by
      show hV.fromSpec (hV.primeIdealOf ⟨y, hyV⟩) ∈ A.left.basicOpen a
      rw [hV.fromSpec_primeIdealOf]
      exact hyO
    rw [hV.fromSpec_preimage_basicOpen] at h1
    exact (PrimeSpectrum.mem_basicOpen _ _).1 h1
  obtain ⟨hF, hC⟩ := hcount _ hm ham
  let eq := fiberPrimesEquiv φ.left hV hU rfl y hyV
  exact ⟨y, hy, Finite.of_equiv _ eq.symm, (Nat.card_congr eq).trans hC⟩

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_ThetaSquare_Plus =====
section

/-!
# Unit S4-ThetaSquare, file Plus: the plus-curve on coordinate rings

For a `g`-tuple `a` of `k`-points of `B` and a slot `i0`, `plusMap a i0 : Sym^g B → R` sends a symmetric tensor to its
value at `(a_1, .., P, .., a_g)` with the generic point `P` of `B` in slot `i0`, where `ι : B →ₐ R` is any map
(the inclusion of the curve's coordinate ring in a larger chart ring). On `R`-points it is
`y ∘ plusMap = symPt (update a i0 (y ∘ ι))` (`comp_plusMap`), and on norms
`plusMap (Nm w) = ι w * ∏_{i ≠ i0} a_i(w)` (`plusMap_normS`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.JacSym

section PlusRing

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {R : Type*} [CommRing R] [Algebra k R]
  {R' : Type*} [CommRing R'] [Algebra k R'] {g : ℕ}

theorem plusMap_normS (ι : B →ₐ[k] R) (a : Fin g → (B →ₐ[k] k)) (i0 : Fin g) (w : B) :
    plusMap ι a i0 (normS k w) = ι w * ∏ i ∈ Finset.univ.erase i0, algebraMap k R (a i w) := by
  rw [plusMap_apply, normS_coe, map_prod]
  simp only [ptOfR_inc]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), plusTuple_apply, if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [plusTuple_apply, if_neg (Finset.ne_of_mem_erase hl)]

end PlusRing

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_PlusC =====
section

/-!
# Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`

The plus-curve is placed on `R1 c0 := B_{c0} ⊔ Rfin ⊆ F`, which is both the localization of the chart ring
`B_{c0}` at `x' = 1/(x - c0)` (`isLocalization_bc_R1`) and the localization of `Rfin` at `x - c0`
(`isLocalization_rfin_R1`); both inclusions are open immersions on spectra. Also `Sym¹ B ≃ B` (`sym1Equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete

universe u

section Sym1

end Sym1

section PlusC

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

@[simp] theorem coe_inclR (w : Rfin K F) : ((inclR c0 w : R1 F c0) : F) = w := rfl

@[simp] theorem algebraMap_bc_R1 (b : Bc F c0) : algebraMap (Bc F c0) (R1 F c0) b = inclB c0 b := rfl

@[simp] theorem algebraMap_rfin_R1 (w : Rfin K F) : algebraMap (Rfin K F) (R1 F c0) w = inclR c0 w := rfl

@[simp] theorem coe_uc0 : ((uc0 F c0 : Bc F c0) : F) = uc (algebraMap K[X] F X) c0 := rfl

end PlusC

end RamanujanPetersson.ThetaSquare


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

omit [IsAlgClosed k] [IsDomain B] [Algebra.FiniteType k B] in
theorem specHom_inc (a : Fin g → (B →ₐ[k] k)) (j : ℕ) (l : Fin g) :
    (specHom a j).comp (inc l) = if (l : ℕ) < j then (Algebra.ofId k (XPow k B g)).comp (a l) else inc l :=
  liftFam_inc _ l

omit [IsAlgClosed k] [IsDomain B] [Algebra.FiniteType k B] in
theorem specHom_succ (a : Fin g → (B →ₐ[k] k)) (j : ℕ) :
    specHom a (j + 1) = (liftFam (fun l : Fin g =>
      if (l : ℕ) = j then (Algebra.ofId k (XPow k B g)).comp (a l) else inc l)).comp (specHom a j) := by
  apply PiTensorProduct.algHom_ext
  intro l
  change (specHom a (j + 1)).comp (inc l) = ((liftFam _).comp (specHom a j)).comp (inc l)
  rw [AlgHom.comp_assoc, specHom_inc, specHom_inc]
  by_cases h1 : (l : ℕ) < j
  · rw [if_pos (by omega : (l : ℕ) < j + 1), if_pos h1]
    ext b
    simp only [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes]
  · rw [if_neg h1, liftFam_inc]
    by_cases h2 : (l : ℕ) = j
    · rw [if_pos (by omega : (l : ℕ) < j + 1), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]

omit [IsAlgClosed k] [IsDomain B] [Algebra.FiniteType k B] in
theorem ker_specHom_le_succ (a : Fin g → (B →ₐ[k] k)) (j : ℕ) :
    RingHom.ker (specHom a j) ≤ RingHom.ker (specHom a (j + 1)) := by
  intro t ht
  rw [RingHom.mem_ker] at ht ⊢
  rw [specHom_succ, AlgHom.comp_apply, ht, map_zero]

theorem exists_mem_ker_specHom_succ (hB : ¬ IsField B) (a : Fin g → (B →ₐ[k] k)) (j : ℕ) (hj : j < g) :
    ∃ t, t ∈ RingHom.ker (specHom a (j + 1)) ∧ t ∉ RingHom.ker (specHom a j) := by
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ring.ne_bot_of_isMaximal_of_not_isField (ker_isMaximal (a ⟨j, hj⟩)) hB)
  refine ⟨inc ⟨j, hj⟩ π, ?_, ?_⟩
  · rw [RingHom.mem_ker, ← AlgHom.comp_apply, specHom_inc, if_pos (by simp), AlgHom.comp_apply,
      (RingHom.mem_ker).1 hπ, map_zero]
  · rw [RingHom.mem_ker, ← AlgHom.comp_apply, specHom_inc, if_neg (by simp)]
    intro h0
    apply hπ0
    apply eq_zero_of_forall_pt (k := k)
    intro x0
    have h1 := congrArg (ptOf (fun _ : Fin g => x0)) h0
    rw [← AlgHom.comp_apply, ptOf_inc, map_zero] at h1
    exact h1

omit [IsAlgClosed k] [IsDomain B] [Algebra.FiniteType k B] in
theorem specHom_top (a : Fin g → (B →ₐ[k] k)) :
    specHom a g = (Algebra.ofId k (XPow k B g)).comp (ptOf a) := by
  apply PiTensorProduct.algHom_ext
  intro l
  change (specHom a g).comp (inc l) = ((Algebra.ofId k (XPow k B g)).comp (ptOf a)).comp (inc l)
  rw [specHom_inc, if_pos l.2, AlgHom.comp_assoc, ptOf_inc]

end Height

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_ThetaCube_Good =====
section

/-!
# S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `IsSat n i B`: `B` contains the `i`-th line through each of its `K`-points; `isSat_iUnion`, `isSat_empty`;
* `ConstAlong n i φ`: `φ` is constant along the `i`-th lines; `isSat_preimage`, closure under `≫`, `*`, `⁻¹`,
  constants, `psiE`, `epsS := psiE · x0`;
* `ne_univ_of_compl`: finitely many closed sets with nonempty complements do not cover an irreducible space;
* `exists_ne_place`: every place has a different one;
* **`bad P0 n β i x0 cK c2 A`** `= ⋃ badC`: `e_S(p) ∉ Ogood` (all `S`), `p_k = A l` (`k ≠ i`), `p_k = p_k'`
  (`k ≠ k'`, both `≠ i`), in Abel-Jacobi coordinates; **`isClosed_bad`**, **`isSat_bad`**, **`bad_ne_univ`** (when
  `x0 ∈ Ogood`), **`of_not_mem_bad`** (the three conditions at a good `K`-point).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Good

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- Every function field over `K` has a finite place. -/
theorem nonempty_finPlaceK : Nonempty (IsDedekindDomain.HeightOneSpectrum (Places.Rfin K F)) := by
  classical
  have hX : (Ideal.span {(X : K[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have hinj := FunctionField.ringOfIntegers.algebraMap_injective K F
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := Places.Rfin K F)
    (Ideal.span {(X : K[X])}) ⊥ (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  refine ⟨⟨Q, hQ, fun h => ?_⟩⟩
  rw [h, Ideal.comap_bot_of_injective _ hinj] at hQc
  exact X_ne_zero (Ideal.span_singleton_eq_bot.mp hQc.symm)

end Good

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_Val2 =====
section

/-!
# S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`

Generic:
* `ptOf_comp_xMap`, `symPt_comp_symMap`, `ptSet_comp_symMap`: the support of `y ∘ symMap f` is `(supp y) ∘ f`;
* `thetaK`, `psiJ_kpt`: `psiJ (kpt y) = [Z(y|S_g)] - [Θ]`; `cls_of_kpt`, `cls_mor`, `cls_mor_hom`: classes of `a` and `a ≫ mor φ hφ`.

For `J = J_{F-bar}` over `k-bar`:
* `PhiR_eq_pow`: `Φ b = (σ⁻¹ b)^q` on `Rfin`; `ptP_comp_PhiR`: the place of `χ ∘ Φ` is `σ_*` of the place of `χ`;
* `comp_PhiR_injective`, `Zdiv_image_PhiR`, `Zdiv_ptSet_PhiS`: `Z(y ∘ Φ_S) = σ_* Z(y)`;
* `cTheta = σ_*[Θ] - [Θ] ∈ Pic⁰`; **`jacPicEquiv_piJ0`**: `[a ≫ π_J⁰] = σ_*[a] + cTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory IsDedekindDomain
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR
open RamanujanPetersson.PicDescent

universe u

section SymPt

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

theorem ptOf_comp_xMap (a : Fin g → (B' →ₐ[k] k)) (f : B →ₐ[k] B') :
    (ptOf a).comp (xMap f) = ptOf (fun i => (a i).comp f) :=
  algHom_ext_inc fun i => by
    rw [AlgHom.comp_assoc, xMap_inc, ← AlgHom.comp_assoc, ptOf_inc, ptOf_inc]

end SymPt

section Gen

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_HattoriStallings_SES =====
section

/-!
# Hattori–Stallings traces, part A2: averaging, lifts, splittings, additivity, permutation modules

* `avg ρ σ f = ∑_g σ g ∘ f ∘ ρ g⁻¹` is always equivariant; `IsHigman ρ E ↔ avg ρ ρ E = id`.
* `exists_equivariant_lift`: a projective (Higman) representation lifts equivariantly along
  equivariant surjections.
* `exists_equivariant_splitting`: a short exact sequence with projective quotient splits equivariantly.
* `hs_ses`: additivity of the HS trace on short exact sequences (and the sub is projective).
* `isHigman_of_basis`, `isProj_permRep`: permutation modules of free `G`-sets are projective.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap

section Avg

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {T : Type*} [AddCommGroup T] [Module R T]
variable {ρ : Representation R G P} {σ : Representation R G Q} {τ : Representation R G T}

/-- Equivariant lifting property of a Higman representation along equivariant surjections. -/
theorem exists_equivariant_lift [Module.Projective R P] {E : P →ₗ[R] P} (hE : IsHigman ρ E)
    {π : Q →ₗ[R] T} (hπ : IsEquivariant σ τ π) (hsurj : Function.Surjective π)
    {u : P →ₗ[R] T} (hu : IsEquivariant ρ τ u) :
    ∃ h : P →ₗ[R] Q, IsEquivariant ρ σ h ∧ π ∘ₗ h = u := by
  obtain ⟨w, hw⟩ := Module.projective_lifting_property π u hsurj
  refine ⟨avg ρ σ (w ∘ₗ E), isEquivariant_avg _, ?_⟩
  have hE' : avg ρ ρ E = LinearMap.id := hE
  rw [hπ.comp_avg, ← LinearMap.comp_assoc, hw, hu.avg_comp, hE', LinearMap.comp_id]

end Avg

section SES

end SES

section Perm

end Perm

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_HattoriStallings_CT =====
section

/-!
# Hattori–Stallings traces, part C: cohomologically trivial modules are projective

The classical statement "a finitely generated cohomologically trivial `ℤ/ℓⁿ[G]`-module is
projective" is false as literally stated (for `G = 1`, `ℤ/ℓ` over `ℤ/ℓ²` is cohomologically trivial
but not projective); the correct form needs the module to be free over `ℤ/ℓⁿ`, and the cohomological
input is only `Ĥ⁰(S, P/𝔪P) = 0` for a Sylow subgroup `S`. We prove it over any local ring `R`
with finite residue field `k` of characteristic `p` (e.g. `R = ZMod (p^n)`):

* `eq_bot_of_no_invariants`: the fixed-point lemma for `p`-groups.
* `isProj_of_isPGroup` (field case): a finite-dimensional representation `M` of a `p`-group `S`
  over a finite field of characteristic `p` with `M^S = N_S M` (i.e. `Ĥ⁰(S, M) = 0`) is projective.
* `IsHigman.of_subgroup`: relative Higman criterion (`[G : S]` invertible).
* `isProj_of_residue`: a free finite `R[G]`-module whose reduction to `k` is projective is projective.
* `isProj_of_sylow`: **main theorem**: `P` free finite over `R`, `S ≤ G` a `p`-subgroup of index
  prime to `p`, and `Ĥ⁰(S, k ⊗ P) = 0`, then `P` is projective over `R[G]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section FixedPoint

end FixedPoint

section FieldCase

end FieldCase

section Relative

end Relative

section Lift

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}

variable [IsLocalRing R] [Module.Free R P] [Module.Finite R P]

/-- **Lifting projectivity from the residue field.** Over a local ring, a free finite `R[G]`-module
whose reduction `k ⊗ P` is projective over `k[G]` is projective. -/
theorem isProj_of_residue {F : IsLocalRing.ResidueField R ⊗[R] P →ₗ[IsLocalRing.ResidueField R]
    IsLocalRing.ResidueField R ⊗[R] P}
    (hF : IsHigman (repBaseChange (IsLocalRing.ResidueField R) ρ) F) : IsProj ρ := by
  obtain ⟨E0, hE0⟩ := exists_baseChange_eq F
  have hDk : (avg ρ ρ E0).baseChange (IsLocalRing.ResidueField R) = LinearMap.id := by
    rw [avg_baseChange, hE0]
    exact hF
  have hdet : IsUnit (LinearMap.det (avg ρ ρ E0)) := by
    have h : LinearMap.det ((avg ρ ρ E0).baseChange (IsLocalRing.ResidueField R)) =
        algebraMap R (IsLocalRing.ResidueField R) (LinearMap.det (avg ρ ρ E0)) := by
      rw [LinearMap.det_baseChange]
    rw [hDk, LinearMap.det_id, IsLocalRing.ResidueField.algebraMap_eq] at h
    refine (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_
    rw [← h]
    exact one_ne_zero
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det (avg ρ ρ E0)).2 hdet
  have hD : IsEquivariant ρ ρ (avg ρ ρ E0) := isEquivariant_avg E0
  have hinv : IsEquivariant ρ ρ (↑u⁻¹ : P →ₗ[R] P) := fun g => by
    have hc : Commute (↑u : Module.End R P) (ρ g) := by
      rw [hu]
      exact hD g
    exact hc.units_inv_left
  refine ⟨E0 ∘ₗ ↑u⁻¹, ?_⟩
  show avg ρ ρ (E0 ∘ₗ ↑u⁻¹) = LinearMap.id
  rw [hinv.avg_comp_right, ← hu]
  exact u.mul_inv

end Lift

section Main

end Main

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_Lefschetz_PtData =====
section

/-!
# S4-Lefschetz, L6b: the point data of the trace formula

* `finite_homs_of_adjoin`: ring maps `R → Ω` out of a finitely generated `k`-algebra, with fixed restriction to `k`
  and values in a finite set, form a finite set.
* `finite_ptSet`: the `F_{q^m}`-points of `U` (ring maps `u : R → Ω` with prescribed restriction to `F_q` and
  `Fr ∘ u = u`, `Fr = (·)^(q^m)`) form a finite set.
* **`exists_ptData`**: a finite set `S` of these points together with normalized Frobenius elements `F_u`: exactly the
  hypotheses `hS`, `hFu` of `lefschetz_twist`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh

section PtDataGen

end PtDataGen

section PtData

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- `R_fin = O_K` is a finitely generated `F_q`-algebra. -/
theorem finiteType_RfinFq : Algebra.FiniteType Fq (Rfin Fq K) :=
  Algebra.FiniteType.trans (S := Fq[X]) inferInstance inferInstance

/-- **The `F_{q^m}`-points of `U` form a finite set.** -/
theorem finite_ptSet {Ω : Type} [Field Ω] {m : ℕ} (hm : 0 < m) (Fr : Ω →+* Ω)
    (hFr : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m)) (c : Fq →+* Ω) :
    {u : Rfin Fq K →+* Ω | u.comp (algebraMap Fq (Rfin Fq K)) = c ∧ Fr.comp u = u}.Finite := by
  have := finiteType_RfinFq Fq K
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra Fq (Rfin Fq K)).FG)
  have hQ : 1 < Fintype.card Fq ^ m := Nat.one_lt_pow hm.ne' Fintype.one_lt_card
  refine (finite_homs_of_adjoin s hs c _ (finite_setOf_pow_eq (F := Ω) hQ)).subset ?_
  rintro u ⟨hc, hfix⟩
  refine ⟨hc, fun a => ?_⟩
  show u a ^ (Fintype.card Fq ^ m) = u a
  rw [← hFr]
  exact RingHom.congr_fun hfix a

end PtData

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_C_C0 =====
section

/-!
# S4-GOS-C, part C0: traces agree on two lifts of the same module

A *lift* of a `Λ`-module `Y` with `G`-action `σ` is a `G`-equivariant surjection `f : X → Y` with `ker f ⊆ t • X`
(`t` nilpotent). **`trace_eq_of_lifts`**: if `X₁`, `X₂` are free finite lifts and `X₁` is projective (Higman), then
`Tr(ρ₁ g) = Tr(ρ₂ g)` for every `g`: an equivariant lift `X₁ → X₂` of the identity of `Y` is bijective, since it is
invertible up to endomorphisms with range in `t • X` (nilpotent).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.GOS

open HattoriStallings

section Nil

end Nil

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] [Fintype G]

/-- **Two free lifts of the same module, one projective, have the same character.** -/
theorem trace_eq_of_lifts {X₁ X₂ Y : Type*} [AddCommGroup X₁] [Module Λ X₁] [Module.Free Λ X₁]
    [Module.Finite Λ X₁] [AddCommGroup X₂] [Module Λ X₂] [Module.Free Λ X₂] [Module.Finite Λ X₂]
    [AddCommGroup Y] [Module Λ Y] {ρ₁ : Representation Λ G X₁} {ρ₂ : Representation Λ G X₂}
    {σ : Representation Λ G Y} (hρ₁ : IsProj ρ₁) {t : Λ} {N : ℕ} (ht : t ^ N = 0)
    {f₁ : X₁ →ₗ[Λ] Y} {f₂ : X₂ →ₗ[Λ] Y} (hf₁ : IsEquivariant ρ₁ σ f₁) (hf₂ : IsEquivariant ρ₂ σ f₂)
    (hs₁ : Function.Surjective f₁) (hs₂ : Function.Surjective f₂)
    (hk₁ : ∀ x, f₁ x = 0 → ∃ y, x = t • y) (hk₂ : ∀ x, f₂ x = 0 → ∃ y, x = t • y) (g : G) :
    LinearMap.trace Λ X₁ (ρ₁ g) = LinearMap.trace Λ X₂ (ρ₂ g) := by
  obtain ⟨E, hE⟩ := hρ₁
  obtain ⟨φ, hφe, hφ⟩ := exists_equivariant_lift hE hf₂ hs₂ hf₁
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property f₁ f₂ hs₁
  have hb := bijective_of_lifts ht hk₁ hk₂ hφ hψ
  set e := LinearEquiv.ofBijective φ hb with he
  rw [← LinearMap.trace_conj' (ρ₁ g) e]
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (hφe g) x

end RamanujanPetersson.GOS

end

end


