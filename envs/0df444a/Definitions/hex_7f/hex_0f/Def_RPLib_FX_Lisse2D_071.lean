-- Prove2me | Definitions.hex_7f.hex_0f.Def_RPLib_FX_Lisse2D_071
-- name    : RPLib_FX_Lisse2D_071
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:36:41.188282+00:00
-- url     : https://prove2.me/theorems/7f0fa91c-ed63-5045-a2bb-1c5bfe1706d8
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 071
-- statement:
--   File 071 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
--   * `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacLaw_RRkH`: S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)
--   * `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
--   * `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacChunkB_Smooth`: Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`
--   * `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
--   * `S4.Def_RP_JacComplete_AJSurj`: The Jacobian (unit S4-JacComplete), part `AJSurj` (L19 route AJ: K-point surjectivity of `Σ [Q_i] - g [P0]`)
--   * `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
--   * `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
--   * `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
--   * `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_ThetaCube_Surj3`: S4-ThetaCube, file Surj3 (D-C1, part 10): `Φ3 : X1^n ⟶ J^3` is surjective and dominant
--   * `S4.Def_RP_Cone_H3`: S4-PD (4), E4H3: the cone's `H³` vanishes
--   * `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
--   * `S4.Def_RP_GOS_B_GPt`: S4-GOS-B, part GPt: Lefschetz count on the concrete cover `M ⊇ M^H` (O6c, per point)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fa.hex_1b.Def_RPLib_FX_Lisse2D_068
import Definitions.hex_ed.hex_e1.Def_RPLib_FX_Lisse2D_069
import Definitions.hex_2f.hex_f0.Def_RPLib_FX_Lisse2D_070

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 071

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.Places_C`: 8. Functions without poles are constants
* `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
* `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacLaw_RRkH`: S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)
* `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
* `S4.Def_RP_JacChunkB_R`: Group chunk B2 (unit S4-JacChunkB): right translations of `G`
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacChunkB_Smooth`: Group chunk B5, part 1 (unit S4-JacChunkB): smoothness, transitivity, the dense open `X`
* `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
* `S4.Def_RP_JacComplete_AJSurj`: The Jacobian (unit S4-JacComplete), part `AJSurj` (L19 route AJ: K-point surjectivity of `Σ [Q_i] - g [P0]`)
* `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
* `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
* `S4.Def_RP_IntersectC_Pos`: S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)
* `S4.Def_RP_IsogDegB_Frob`: S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_ThetaCube_Surj3`: S4-ThetaCube, file Surj3 (D-C1, part 10): `Φ3 : X1^n ⟶ J^3` is surjective and dominant
* `S4.Def_RP_Cone_H3`: S4-PD (4), E4H3: the cone's `H³` vanishes
* `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
* `S4.Def_RP_GOS_B_GPt`: S4-GOS-B, part GPt: Lefschetz count on the concrete cover `M ⊇ M^H` (O6c, per point)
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

theorem bddAbove_defect (hd : d.Axioms) :
    BddAbove (Set.range fun D : ι →₀ ℤ => d.degD D - d.ell D) := by
  obtain ⟨c, hc⟩ := defect_le hd
  exact ⟨c, by rintro _ ⟨D, rfl⟩; exact hc D⟩

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S3.Places_C =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 8. Functions without poles are constants -/

section Valuation

end Valuation

section NoPoles

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- **A function without poles is a constant** (Riemann-Roch's `L(0) = k`). -/
theorem mem_constField_of_ord_nonneg {f : F} (h : ∀ P : Place Fq F, 0 ≤ P.ord f) :
    f ∈ constField Fq F :=
  mem_algebraicClosure_iff.mpr (isIntegral_of_isIntegral_poly_Oinf Fq F
    (isIntegral_poly_of_ord_nonneg Fq F fun P => h (Sum.inl P))
    (isIntegral_Oinf_of_ord_nonneg Fq F fun P => h (Sum.inr P))).isAlgebraic

theorem Place.ord_add (P : Place Fq F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (P.ord f) (P.ord g) ≤ P.ord (f + g) := by
  rcases P with P | P
  exacts [min_neg_log_le_neg_log_add P hf hg hfg, min_neg_log_le_neg_log_add P hf hg hfg]

end NoPoles

/-! ## 9. Degree-one places of a constant field extension -/

section ConstantFieldExtension

end ConstantFieldExtension

end RamanujanPetersson.Places

end

end

-- ===== S3.Zeta_A =====
section

/-!
# S3-ZetaSB, O5 part A: effective divisors and the Newton identity

`A_n` = number of effective divisors of degree `n` (finite: they are supported on the places of degree `≤ n`).
Newton identity (the coefficientwise form of `t Z'(t) = Z(t) · Σ_m N_m t^m`):
`n A_n = Σ_{m=1}^n N_m A_{n-m}`, proved by the bijection `D ↦ D - k P` (no infinite products).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.ZetaSB

open Places

section Eff

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

theorem deg_eq_sum_of_subset (D : Divisor Fq F) {s : Finset (Place Fq F)} (hs : D.support ⊆ s) :
    Divisor.deg D = ∑ P ∈ s, D P * (P.deg : ℤ) :=
  Finsupp.sum_of_support_subset D hs (fun P n => n * (P.deg : ℤ)) (fun _ _ => zero_mul _)

theorem nonneg_apply {D : Divisor Fq F} (hD : 0 ≤ D) (P : Place Fq F) : 0 ≤ D P := by
  simpa using Finsupp.le_def.mp hD P

end Eff

end RamanujanPetersson.ZetaSB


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

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The degree as an additive homomorphism. -/
noncomputable def degHom : Divisor Fq F →+ ℤ := AddMonoidHom.mk' Divisor.deg Divisor.deg_add

theorem deg_zsmul (k : ℤ) (D : Divisor Fq F) : Divisor.deg (k • D) = k * Divisor.deg D := by
  have h := map_zsmul (degHom Fq F) k D
  simpa only [degHom, AddMonoidHom.mk'_apply, smul_eq_mul] using h

theorem exists_pos_deg : ∃ n : ℕ, 0 < n ∧ ∃ D : Divisor Fq F, Divisor.deg D = n := by
  obtain ⟨P⟩ := nonempty_infPlace Fq F
  refine ⟨Place.deg (Fq := Fq) (F := F) (Sum.inr P), Place.deg_pos _, Finsupp.single (Sum.inr P) 1, ?_⟩
  rw [Divisor.deg_single, one_mul]

/-- `δ`: the least positive degree of a divisor. -/
noncomputable def delta : ℕ := sInf {n : ℕ | 0 < n ∧ ∃ D : Divisor Fq F, Divisor.deg D = n}

theorem delta_le {n : ℕ} (hn : 0 < n) {D : Divisor Fq F} (hD : Divisor.deg D = n) : delta Fq F ≤ n :=
  Nat.sInf_le ⟨hn, D, hD⟩

end Delta

section Classes

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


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

/-- `τ ↦ galA' τ` as a group hom into `RingAut A'`. -/
noncomputable def galA'Hom : (L ≃ₐ[Fq] L) →* RingAut A' where
  toFun := galA' hli hsp hA hA' hc
  map_one' := RingEquiv.ext fun y => hA' (by
    rw [algebraMap_galA', show gal hli hsp 1 = 1 from (galHom hli hsp).map_one]
    rfl)
  map_mul' τ1 τ2 := RingEquiv.ext fun y => hA' (by
    rw [algebraMap_galA', show gal hli hsp (τ1 * τ2) = gal hli hsp τ1 * gal hli hsp τ2 from
      (galHom hli hsp).map_mul τ1 τ2]
    show _ = algebraMap A' F' (galA' hli hsp hA hA' hc τ1 (galA' hli hsp hA hA' hc τ2 y))
    rw [algebraMap_galA', algebraMap_galA']
    rfl)

end Rings

end Galois

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_StkEq =====
section

/-!
# S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`

`k = k̄`, `A` a normal noetherian domain of finite type over `k`, `t` a closed point of `Spec A`, `j : U ⟶ Spec A` a
nonempty open, `G` lisse on `U`, `M = (j_* G)_η̄` the generic stalk with its `Gal(η)`-action, `II A t` the inertia
group at `t` (SpInv).

* `invII A t F`: the `II A t`-invariants of the generic stalk of `F`.
* `spInv`: the specialization map `F_t̄ → F_η̄` into the invariants (C2: `galRep_spEta`).
* **`stalkEquiv`** (b2): for `F = j_* G` it is a linear equivalence (C3 `spEta_injective`, C4 `fixed_mem_range`).
* `stalkEquiv_germ` (C5): on germs of sections it is the generic germ (`spEta_germ`); for a section over `Spec A`
  (i.e. `y ∈ H⁰(U, G)`) this is the inclusion `M^{π₁} ⊆ M^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenPt

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

variable [IsIntegrallyClosed A] [IsNoetherianRing A] {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A))
  [IsOpenImmersion j] [Nonempty U]

theorem spInv_bijective (G : EtSh Λ U) (hG : IsLisse Λ G) :
    Function.Bijective (spInv k A t ht ((push j Λ).obj G)) := by
  refine ⟨fun x y hxy => spEta_injective k A t ht j hG.isLocConst (congrArg Subtype.val hxy), fun m => ?_⟩
  obtain ⟨v, hv⟩ := fixed_mem_range A k t ht j G hG m.1 ((mem_invII A t _ m.1).1 m.2)
  exact ⟨v, Subtype.ext hv⟩

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_CP4a_Bdry =====
section

/-!
# S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)

* `trueTau D ψ`, `trueH D ψ`, `trueTau_spec` (`ψ⁻¹ • P s = h_s • P (τ s)`), `trueCompat`: the boundary permutation of
  `ψ` WITH its defining property (`BdryData.frobTau` is a bare choice without it).
* `sres D s := bres (P s)`: injective (`sres_injective`); `sres (τ s) = (sres s)^q` for `ψ = φ⁻¹` (`sres_trueTau`).
* `iterate_trueTau_eq_iff`: `τ^m s = s ↔ sres s` has values in `𝔽_{q^m}`.
* `levelField k0 M m` (`x^{q^m} = x`), `card_levelField`, `finrank_levelField` (`= m`).
* `card_fix_eq`: `#{s | τ^m s = s} = #Hom_{k0}(R0, 𝔽_{q^m})`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section True

end True

section Level

end Level

section Sres

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
  {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e)
  (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
  (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
    Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)
  {q : ℕ} {S : Type} (D : BdryData A K q R0 S) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q)

theorem sres_iterate (hq : q = p ^ e) {φ : Pi1 A K} (hφ : IsFrobLift A K q φ) (m : ℕ) (s : S) (r : R0) :
    sres he hζ hgood D hDB ((trueTau D φ⁻¹)^[m] s) r = sres he hζ hgood D hDB s r ^ (q ^ m) := by
  induction m with
  | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply', sres_trueTau he hζ hgood D hDB hq hφ, ih, ← pow_mul, pow_succ]

end Sres

end

end RamanujanPetersson.CP4a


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

theorem frobF_pow : frobF h ^ Module.finrank Fq L = 1 := by
  unfold frobF
  rw [← gal_pow h, frobL_pow_finrank]
  exact map_one (galHom h.linearIndependent h.span)

theorem orderOf_frobF : orderOf (frobF h) = Module.finrank Fq L := by
  rw [← orderOf_frob Fq L]
  exact orderOf_injective (galHom h.linearIndependent h.span) (galHom_injective _ _) (frobL Fq L)

/-- A Frobenius-fixed element of `F'` is fixed by all of `Gal(L/Fq)`. -/
theorem gal_fixed_of_frob {x : F'} (hx : frobF h x = x) (τ : L ≃ₐ[Fq] L) :
    gal h.linearIndependent h.span τ x = x := by
  obtain ⟨n, rfl⟩ := exists_frobL_pow τ
  rw [gal_pow h]
  exact pow_apply_of_fixed _ hx n

theorem pnorm_frobF_algebraMap (l : L) (n : ℕ) :
    pnorm (frobF h) (algebraMap L F' l) n = algebraMap L F' (pnorm (frobL Fq L) l n) := by
  induction n with
  | zero => rw [pnorm_zero, pnorm_zero, map_one]
  | succ n ih => rw [pnorm_succ, pnorm_succ, ih, map_mul, frobF_algebraMap_L]

/-! ### `Pic` -/

end Descent

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacRRFam_E =====
section

/-!
# Places over an arbitrary field, part E: function fields over `K` and the product formula

For a function field `F / K(x)` over an arbitrary field `K`: the rings `Rfin`, `Rinf` of S3-Places have
finite-dimensional quotients (`FDQ`), `dim_K Rfin/(a) = deg_x N(a)`, `dim_K Rinf/(c) = -deg_x N(c)`
(Smith normal form over the PIDs `K[X]` and `Oinf K`), hence the product formula
`degS_fin_add_degS_inf` with no finiteness assumption on `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf)

section Smith

end Smith

section FunctionFieldSetup

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem norm_bridge_fin (a : Rfin K F) :
    algebraMap K[X] (RatFunc K) (Algebra.norm K[X] a) =
      Algebra.norm (RatFunc K) (algebraMap (Rfin K F) F a) := by
  have := IsIntegralClosure.isLocalization K[X] (RatFunc K) F (Rfin K F)
  exact (Algebra.norm_localization K[X] (nonZeroDivisors K[X]) (Rₘ := RatFunc K) (Sₘ := F) a).symm

theorem norm_bridge_inf (c : Rinf K F) :
    ((Algebra.norm (Oinf K) c : Oinf K) : RatFunc K) =
      Algebra.norm (RatFunc K) (algebraMap (Rinf K F) F c) := by
  have := IsIntegralClosure.isLocalization (Oinf K) (RatFunc K) F (Rinf K F)
  exact (Algebra.norm_localization (Oinf K) (nonZeroDivisors (Oinf K)) (Rₘ := RatFunc K) (Sₘ := F) c).symm

end FunctionFieldSetup

end RamanujanPetersson.PlacesK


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

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf Place Divisor constField valuation_le_one_of_neg_log_nonneg neg_log_nonneg_of_valuation_le_one neg_log_nonneg_algebraMap min_neg_log_le_neg_log_add)

section Divisors

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {K F}

theorem Place.deg_pos (P : Place K F) : 0 < P.deg := by
  rcases P with P | P
  exacts [_root_.RamanujanPetersson.PlacesK.deg_pos (K := K) P, _root_.RamanujanPetersson.PlacesK.deg_pos (K := K) P]

theorem Place.ord_mul (P : Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord (f * g) = P.ord f + P.ord g := by
  rcases P with P | P
  exacts [_root_.RamanujanPetersson.PlacesK.ord_mul P hf hg, _root_.RamanujanPetersson.PlacesK.ord_mul P hf hg]

theorem Place.ord_div (P : Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord (f / g) = P.ord f - P.ord g := by
  rcases P with P | P
  exacts [_root_.RamanujanPetersson.PlacesK.ord_div P hf hg, _root_.RamanujanPetersson.PlacesK.ord_div P hf hg]

theorem Divisor.deg_neg (D : Divisor K F) : Places.Divisor.deg (-D) = -D.deg := by
  unfold Places.Divisor.deg
  rw [Finsupp.sum_neg_index (fun _ => by ring), Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Divisor.deg_single (P : Place K F) (n : ℤ) : Places.Divisor.deg (Finsupp.single P n : Divisor K F) = n * P.deg := by
  unfold Places.Divisor.deg
  rw [Finsupp.sum_single_index (by ring)]

theorem Divisor.deg_sumElim (D : HeightOneSpectrum (Rfin K F) →₀ ℤ)
    (E : HeightOneSpectrum (Rinf K F) →₀ ℤ) :
    Places.Divisor.deg (D.sumElim E : Divisor K F) = degS K D + degS K E := by
  unfold Places.Divisor.deg
  rw [Finsupp.sum_sumElim]
  rfl

end Divisors

section ConstantField

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem isIntegral_of_mem_constField (c : constField K F) : IsIntegral K (c : F) :=
  (mem_algebraicClosure_iff.mp c.2).isIntegral

end ConstantField

section NoPoles

end NoPoles

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacLaw_RRk =====
section

/-!
# S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`

* `IsInf H`: `H` vanishes at the finite places. `Linf H := L(H) ∩ B` as a `K`-subspace of `B`;
  `finrank_Linf` (`= ℓ(H)`, since `L(H) ⊆ B`), `finrank_Linf_eq` (`= deg H + 1 - g` for `deg H ≥ 2g - 1`).
* `mul_mem_Linf`, `poleDiv f = (-div f) ⊔ 0`, `mem_Linf_poleDiv`.
* `ExactPole s Pinf N`: `ord_P s = -N` at `Pinf` and `0` at the other infinite places. Then
  `s ∈ Linf (N • ptInf Pinf)`, `L(H) ∩ s B = s L(H - N Pinf)` (`mem_Linf_sub_of_mul`) and `dim_K B/(s) = N`
  (`finrank_quot_of_exactPole`, when `deg Pinf = 1`).
* `deg_eq_one`: over an algebraically closed `K` every place has degree one; `constField_eq_bot'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section RRk

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem deg_nonneg_of_nonneg {D : Places.Divisor K F} (hD : 0 ≤ D) : 0 ≤ D.deg := by
  unfold Places.Divisor.deg
  exact Finsupp.sum_nonneg fun P _ => mul_nonneg (hD P) (Nat.cast_nonneg _)

end RRk

section AlgClosed

end AlgClosed

end RamanujanPetersson.JacLaw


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

/-- `s` has pole divisor exactly `Hn` at infinity (and no zeros there). -/
def ExactPoleH (s : Places.Rfin K F) (Hn : Places.Divisor K F) : Prop :=
  ∀ P : HeightOneSpectrum (Places.Rinf K F), Places.ord P (incB K F s) = -Hn (Sum.inr P)

end RRkH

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

theorem cnt_eq_ord (φ : Rfin K F →ₐ[K] K) {b : Rfin K F} (hb : b ≠ 0) :
    (Places.cnt (ptP φ) b : ℤ) = Places.Place.ord (Sum.inl (ptP φ) : Place K F) (incB K F b) := by
  show (Places.cnt (ptP φ) b : ℤ) = Places.ord (ptP φ) (incB K F b)
  rw [incB_apply, PlacesK.ord_algebraMap _ hb]

end SecA

end RamanujanPetersson.JacComplete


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

end Rinv

variable [GeometricallyReduced (X ↘ Spec (.of k))]

/-- Right translation by `λ_b`: `g ↦ act (g, b)`. -/
noncomputable def Rb (b : X) (hb : IsClosed {b}) : G C.H ⟶ G C.H := C.liftb b hb ≫ C.act

lemma Rb_over (b : X) (hb : IsClosed {b}) : C.Rb b hb ≫ sG C.H = sG C.H := by
  rw [Rb, Category.assoc, act_over']; exact C.liftb_sGX b hb

lemma PtT_Rb (b : X) (hb : IsClosed {b}) (g : G C.H) (hg : IsClosed {g}) :
    C.PtT (C.Rb b hb g) = C.PtT g * C.lamB b hb := by
  have hl : IsClosed {C.liftb b hb g} :=
    isClosed_singleton_apply (sG C.H) C.sGX (C.liftb b hb) (C.liftb_sGX b hb) g hg
  have e1 : pullback.fst (sG C.H) (X ↘ Spec (.of k)) (C.liftb b hb g) = g := by
    have := congrArg (fun φ => φ g) (C.liftb_fst b hb)
    exact this
  have e2 : pullback.snd (sG C.H) (X ↘ Spec (.of k)) (C.liftb b hb g) = b := by
    have h1 : (C.liftb b hb ≫ pullback.snd (sG C.H) (X ↘ Spec (.of k))) g =
        (sG C.H ≫ pointOfClosedPoint (X ↘ Spec (.of k)) b hb) g := by rw [C.liftb_snd b hb]
    have h2 : (sG C.H ≫ pointOfClosedPoint (X ↘ Spec (.of k)) b hb) g = b :=
      pointOfClosedPoint_apply (X ↘ Spec (.of k)) b hb _
    exact h1.trans h2
  show C.PtT (C.act (C.liftb b hb g)) = _
  rw [C.PtT_act _ hl, e1, e2, C.lamT_eq b hb]

/-- Right translations by all elements of `H`. -/
theorem exists_R (τ : Bir k X) (hτ : τ ∈ C.H) :
    ∃ R : G C.H ⟶ G C.H, R ≫ sG C.H = sG C.H ∧ ∀ g, IsClosed {g} → C.PtT (R g) = C.PtT g * τ := by
  unfold H at hτ
  induction hτ using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨⟨a, ha⟩, rfl⟩ := hx
    exact ⟨C.Rb a ha, C.Rb_over a ha, C.PtT_Rb a ha⟩
  | inv_mem x hx =>
    obtain ⟨⟨a, ha⟩, rfl⟩ := hx
    exact ⟨C.Rinv a ha, C.Rinv_over a ha, C.PtT_Rinv a ha⟩
  | one => exact ⟨𝟙 _, Category.id_comp _, fun g _ => (mul_one _).symm⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨R1, h1, v1⟩ := ihx
    obtain ⟨R2, h2, v2⟩ := ihy
    refine ⟨R1 ≫ R2, by rw [Category.assoc, h2, h1], fun g hg => ?_⟩
    have hc := isClosed_singleton_apply (sG C.H) (sG C.H) R1 h1 g hg
    show C.PtT (R2 (R1 g)) = _
    rw [v2 _ hc, v1 g hg, mul_assoc]

end StrictChunk

end RamanujanPetersson.JacChunk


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

/-- Maps out of a reduced `B` locally of finite type over `k` are determined on `k`-points. -/
lemma hom_ext_kpt {B : Over (Spec (.of k))} (hB : IsReduced B.left) (hB' : LocallyOfFiniteType B.hom)
    (f g : B ⟶ C.GO) (h : ∀ p : 𝟙_ (Over (Spec (.of k))) ⟶ B, C.kval (p ≫ f) = C.kval (p ≫ g)) : f = g := by
  refine Over.OverMorphism.ext (C.G_ext_Pt B.hom f.left g.left (Over.w f) (Over.w g) fun t ht => ?_)
  have e := h (Over.homMk (U := 𝟙_ (Over (Spec (.of k)))) (V := B) (pointOfClosedPoint B.hom t ht)
    (pointOfClosedPoint_comp B.hom t ht))
  have e2 : ∀ φ : B ⟶ C.GO, C.kval (Over.homMk (U := 𝟙_ (Over (Spec (.of k)))) (V := B)
      (pointOfClosedPoint B.hom t ht) (pointOfClosedPoint_comp B.hom t ht) ≫ φ) = C.PtT (φ.left t) := by
    intro φ
    exact congrArg (fun x => C.PtT (φ.left x)) (pointOfClosedPoint_apply B.hom t ht _)
  rwa [e2 f, e2 g] at e

end StrictChunk

end RamanujanPetersson.JacChunk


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

lemma kval_kptH (h : C.H) : C.kval (C.kptH h) = h :=
  (congrArg C.PtT (pointOfClosedPoint_apply (sG C.H) (C.ptH h) (C.isClosed_ptH h) _)).trans (C.PtT_ptH h)

end StrictChunk

end RamanujanPetersson.JacChunk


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

theorem placeDeg_one (v : Places.Place K F) : v.deg = 1 := by
  rcases v with P | P
  · exact deg_eq_one (K := K) P
  · exact deg_eq_one (K := K) P

/-- An effective divisor of degree `0` is `0`. -/
theorem eq_zero_of_nonneg_of_deg {E : Places.Divisor K F} (hE : 0 ≤ E) (hd : E.deg = 0) : E = 0 := by
  have h1 : E.deg = ∑ v ∈ E.support, E v := by
    rw [Places.Divisor.deg, Finsupp.sum]
    exact Finset.sum_congr rfl fun v _ => by rw [placeDeg_one]; simp
  rw [h1] at hd
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => by simpa using Finsupp.le_def.1 hE v)).1 hd
  ext v
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hv
  exact hv (h2 v (Finsupp.mem_support_iff.2 hv))

end PicMv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJSurj =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJSurj` (L19 route AJ: K-point surjectivity of `Σ [Q_i] - g [P0]`)

Over an algebraically closed `K`, with `g` the genus:
* `exists_sum_single_of_nonneg`: an effective divisor of degree `n` is a sum of `n` places;
* **`exists_eff_rep P0 hc`**: every class `c ∈ Pic⁰` is `Σ_{i < g} [t_i] - g • [P0]` (Riemann's inequality).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacLaw RamanujanPetersson.RR

section AJSurj

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem deg_zero' : Places.Divisor.deg (0 : Places.Divisor K F) = 0 := Finsupp.sum_zero_index

end AJSurj

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacDivisors_S =====
section

/-!
# S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
* `isRegularLocalRing_stalk_of_smooth`: the local rings of a smooth `k`-scheme are regular
  (standard smooth charts are étale over a polynomial ring, file R).
* `uniqueFactorizationMonoid_stalk_of_smooth`: they are factorial (file G, Auslander-Buchsbaum).
* `domain_eq_top_of_smooth`, `domain_eq_top_of_smooth_of_isProper` (Milne I.3.2): for `k`
  algebraically closed, `V` smooth over `k` with `V` and `V ×_k V` integral, every rational map
  from `V` to a separated group `G` over `k` (locally of finite type, valuative existence, e.g.
  proper) is defined everywhere.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory

universe u

section
variable {k : Type u} [Field k] {V G : Over (Spec (.of k))}

variable [GrpObj G]

/-- **Weil's extension theorem** (Milne I.3.2), smooth form: a rational map from a smooth
`k`-variety `V` (with `V ×_k V` integral) to a separated group `G` satisfying valuative
existence is defined everywhere. -/
theorem domain_eq_top_of_smooth [IsAlgClosed k] [Smooth V.hom] [LocallyOfFiniteType G.hom]
    [IsSeparated G.hom] [IsIntegral V.left] [IsIntegral (V ⊗ V).left]
    (hY : ValuativeCriterion.Existence G.hom)
    (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom) :
    f.toRationalMap.domain = ⊤ := by
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  have : IsLocallyNoetherian (V ⊗ V).left := LocallyOfFiniteType.isLocallyNoetherian (V ⊗ V).hom
  have : ∀ v : V.left, UniqueFactorizationMonoid (V.left.presheaf.stalk v) :=
    uniqueFactorizationMonoid_stalk_of_smooth V.hom
  have : ∀ p : (V ⊗ V).left, UniqueFactorizationMonoid ((V ⊗ V).left.presheaf.stalk p) :=
    uniqueFactorizationMonoid_stalk_of_smooth (V ⊗ V).hom
  exact domain_eq_top hY f hf

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IntersectB_Pen8 =====
section

/-!
# S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)

* `mem_support_prod`, `mem_support_effI`: points of the support of a product and of `effI D`.
* `height_add_one_le_of_lt`, `height_effI_inf`: the common points of the zeros and the poles of
  `f` have height `< n` when every point has height `≤ n + 1`.
* `len_pencil_comap`: `len_pencil` transported along an automorphism over `k`.
* `inum_pencil`: `inum (effI (div f), E) = inum (effI (-div f), E)`.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Height

end Height

section Pencil

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left] [IsLocallyNoetherian A.left]

/-- `len_pencil` transported along an automorphism `s` of `A` over `k`. -/
lemma len_pencil_comap (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    {f : A.left.functionField} (hf : f ≠ 0) (hf1 : f ≠ 1)
    (hfin : (Function.support (div A.left f)).Finite) (C : A.left.IdealSheafData)
    (s : A.left ⟶ A.left) [IsIso s] (hs : s ≫ A.hom = A.hom)
    (hemp : (((effI (div A.left f) ⊔ effI (-div A.left f)).comap s ⊔ C).support : Set A.left)
      = ∅)
    (hAss : ∀ ξ ∈ assSet C, s ξ ∉ ((effI (div A.left f)).support : Set A.left) ∧
      s ξ ∉ ((effI (-div A.left f)).support : Set A.left))
    (hfin0 : (((effI (div A.left f)).comap s ⊔ C).support : Set A.left).Finite)
    (hfin1 : (((effI (-div A.left f)).comap s ⊔ C).support : Set A.left).Finite) :
    len A ((effI (div A.left f)).comap s ⊔ C) = len A ((effI (-div A.left f)).comap s ⊔ C) := by
  have hse : ∀ y, s (inv s y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id] <;> rfl
  have hid (Y : A.left.IdealSheafData) : Y.comap s ⊔ C = (Y ⊔ C.comap (inv s)).comap s := by
    rw [Scheme.IdealSheafData.comap_sup, ← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id,
      Scheme.IdealSheafData.comap_id]
  have hsurj : Function.Surjective s := fun y => ⟨inv s y, hse y⟩
  rw [hid, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage] at hemp hfin0 hfin1
  rw [hid, hid, len_comap_iso' A _ (hfin0.of_preimage hsurj) s hs,
    len_comap_iso' A _ (hfin1.of_preimage hsurj) s hs]
  refine len_pencil A hufd hf hf1 hfin _ (fun y hyC hyP hyN => ?_) (fun ξ hξ => ?_)
    (hfin0.of_preimage hsurj) (hfin1.of_preimage hsurj)
  · refine Set.eq_empty_iff_forall_notMem.mp hemp (inv s y) ?_
    rw [Set.mem_preimage, hse]
    simp only [Scheme.IdealSheafData.support_sup, Closeds.coe_inf, Set.mem_inter_iff]
    exact ⟨⟨hyP, hyN⟩, hyC⟩
  · have h := hAss (inv s ξ) (assSet_comap_iso C (inv s) ξ hξ)
    rwa [hse] at h

end Pencil

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectC_Pos =====
section

/-!
# S4-IntersectC, file Pos: positivity of the self-intersection (L36, O9)

* `le_coheight_closed`: closed points have codimension `≥ g` (homogeneity).
* `len_pos`: a closed subscheme with finite nonempty support has positive length.
* `zid_nonempty`: `i ≤ g` translates of `supp D` always meet, when translates separate points.
* **L36** `inum_pos`: `0 < (D^g)` for an effective Weil divisor whose translates separate points.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- **L36**: `0 < (D^g)` for an effective Weil divisor `D` whose translates separate points. -/
theorem inum_pos (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    {g : ℕ} (hdim : ∀ x : A.left, Order.height x ≤ g)
    (hg : ∃ x : A.left, (g : ℕ∞) ≤ Order.height x) {D : AlgebraicCycle A.left ℤ}
    (hW : D ∈ weilDivisors A.left) (hE : (effI D).support ≠ ⊤)
    (hsep : ∀ b b' : 𝟙_ (Over (Spec (.of k))) ⟶ A, b ≠ b' → ∃ a,
      pt A (b * a) ∈ ((effI D).support : Set A.left) ∧
        pt A (b' * a) ∉ ((effI D).support : Set A.left)) :
    0 < inum A g hdim (fun _ => effI D) (fun _ => hE) := by
  have := isProper_Pw A g
  obtain ⟨U, hU, hUne, hspec⟩ := inum_spec A g hdim (fun _ => effI D) (fun _ => hE)
  obtain ⟨c, hc⟩ := exists_pt_mem (Pw A g) U hU.isLocallyClosed hUne
  obtain ⟨hfin, hlen⟩ := hspec c hc
  rw [← hlen]
  exact len_pos A _ hfin (zid_nonempty A hufd hg hW hsep g le_rfl _)

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_IsogDegB_Frob =====
section

/-!
# S4-IsogDegB, Frobenius-type endomorphisms (lemma L28 of S4_COREB_ROUTE.md §3)

* If `π♯ : 𝒪_{A,e} → 𝒪_{A,e}` lands in the subring generated by `k` and the `p`-th powers
  (`CharP k p`), then `dπ = 1` (`dφ_eq_one_of_frob`): tangent vectors are pointed derivations, and
  these kill constants and `p`-th powers.
* For a commutative `A`, `polyEnd π F = F(π) = ∏ (π^∘n)^{F_n}` in the Hom-group; it is a
  homomorphism, `F ↦ F(π)` is additive, and `t ≫ π = 1` gives `t ≫ F(π) = t ^ F(0)`.
* Hence `dπ = 1` gives `d F(π) = F(0)`, and for `p ∤ F(0)` the map `F(π)` is a dominant separable
  isogeny with `deg F(π) = #Ker F(π)(k)` (`polyEnd_separable`).
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory IsLocalRing

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA Polynomial

universe u

section Kill

end Kill

section Poly

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]

theorem degree_polyEnd (π : A ⟶ A) [IsMonHom π] (hπ : dφ π = 1) (p : ℕ) [CharP k p]
    [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left] (F : ℤ[X])
    (hp : ¬ (p : ℤ) ∣ F.coeff 0) :
    degree (polyEnd π F).left = Nat.card (kerPts A (polyEnd π F)) := by
  obtain ⟨_, _, h⟩ := polyEnd_separable π hπ p F hp
  exact h

end Poly

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_ThetaCube_Surj3 =====
section

/-!
# S4-ThetaCube, file Surj3 (D-C1, part 10): `Φ3 : X1^n ⟶ J^3` is surjective and dominant
* `exists_coords`: coordinates on a block with a prescribed sum of places;
* `exists_pt_Phi3`: Jacobi inversion on each block (`#blk {b} = g`): every `K`-point of `J^3` is `p ≫ Φ3`;
* **`surjective_Phi3`**, **`isDominant_Phi3`** (closed image, contains every closed point, `J^3` Jacobson).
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

section Surj3

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical in
/-- Coordinates on a block `s` with `Σ_{k ∈ s} [a k] = Σ_i [t i]` (`#s = N`). -/
theorem exists_coords {I : Type*} (s : Finset I) {N : ℕ} (hc : s.card = N) (t : Fin N → Place K F)
    (q : Place K F) :
    ∃ a : I → Place K F, ∑ k ∈ s, Finsupp.single (a k) (1 : ℤ) = ∑ i, Finsupp.single (t i) (1 : ℤ) := by
  let e : {x // x ∈ s} ≃ Fin N := s.equivFin.trans (finCongr hc)
  refine ⟨fun k => if hk : k ∈ s then t (e ⟨k, hk⟩) else q, ?_⟩
  rw [← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv e _ _ fun x => by simp only [dif_pos x.2]

end Surj3

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_Cone_H3 =====
section

/-!
# S4-PD (4), E4H3: the cone's `H³` vanishes

The cone's `H³` is `Π_s H²(Γ ⊓ I_s, M)`. For `Γ = π₁^geo` and closed `I_s` every factor vanishes by `cd_l ≤ 1` for
closed subgroups of `π₁^geo` (`CdOne.h2_closed_eq_zero`, with `Pic(V̄)/l = 0` as the explicit hypothesis). Stated in the
`H2All` form consumed by `PerfectCx` (`hall`, `hallI` of `ResHyp.h2Equiv`):
* `h2All_closed`, `h2All_geo` (`hall`), `h2All_geo_inf_inertia` (`hallI`, any ideal `Q` of a pro-chart).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx

section H3

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] {e : ℕ} (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
  [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [Algebra.IsAlgebraic (RatFunc Fq) K]

include he hq in
/-- `hall`: `H²(π₁^geo, -) = 0`. -/
theorem h2All_geo (hperf : ∀ (P : Ideal A) [P.IsMaximal], PerfectField P.ResidueField)
    (l : ℕ) [Fact l.Prime] (hN : IsUnit (l : A)) (hPic : PicDivU A K p l) (Λ : Type) [CommRing Λ] (n : ℕ) :
    H2All Λ (Pi1 A K) (pi1geo A K (Fintype.card Fq)) l n :=
  h2All_closed A Fq he hq hperf l hN hPic _ (pi1geo_isClosed A K _) le_rfl Λ n

variable {R0 : Type} [CommRing R0] [Algebra R0 K]

include he hq in
/-- `hallI` (**cone `H³ = 0`**): `H²(π₁^geo ∩ I(Q), -) = 0` for an ideal `Q` of the pro-chart. -/
theorem h2All_geo_inf_inertia (hperf : ∀ (P : Ideal A) [P.IsMaximal], PerfectField P.ResidueField)
    (l : ℕ) [Fact l.Prime] (hN : IsUnit (l : A)) (hPic : PicDivU A K p l) (Q : Ideal (proChart A K R0))
    (Λ : Type) [CommRing Λ] (n : ℕ) :
    H2All Λ (Pi1 A K) (pi1geo A K (Fintype.card Fq) ⊓ Q.inertia (Pi1 A K)) l n := by
  refine h2All_closed A Fq he hq hperf l hN hPic _ ?_ inf_le_left Λ n
  rw [inf_comm]
  exact inertia_inf_isClosed A K R0 _ Q

end H3

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_GOS_B_Cov =====
section

/-!
# S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)

`M` finite Galois over `K = RatFunc 𝔽_q`, `G = Gal(M/K)`:
* `rfinEquiv`: `R_fin(M) ≃ O_M` (the integral closure of `R_fin(K)` in `M` used by S4-Lefschetz), `G`-equivariant
  (`rfinEquiv_smul`);
* `hun_rfin`: every prime of `R_fin(M)` has trivial inertia if `M` is unramified over `R_fin(K)`;
  **`hfin_of_unram`** (O4u): the `hfin` hypothesis of `chiPC_eq_Phi_of`;
* `iotaG`: `Gal(M/K) →* Gf` with `iotaG (resPt σ) = π σ` (O8b), injective; surjective if `π` is.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz

section Cov

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))) [FiniteDimensional (RatFunc Fq) M]
  [IsGalois (RatFunc Fq) M]

theorem rfinEquiv_smul (g : M ≃ₐ[RatFunc Fq] M) (x : Rfin Fq M) :
    letI := actRfin Fq (RatFunc Fq) M (M ≃ₐ[RatFunc Fq] M)
    rfinEquiv Fq M (g • x) = g • rfinEquiv Fq M x := by
  letI := actRfin Fq (RatFunc Fq) M (M ≃ₐ[RatFunc Fq] M)
  apply Subtype.ext
  rw [rfinEquiv_val]
  show g • (x : M) = g • ((rfinEquiv Fq M x : integralClosure (Rfin Fq (RatFunc Fq)) M) : M)
  rw [rfinEquiv_val]

/-- Every prime of `R_fin(M)` has trivial inertia when `M` is unramified over `R_fin(K)`. -/
theorem hun_rfin (hun : IsUnramifiedSub (Rfin Fq (RatFunc Fq)) (RatFunc Fq) M) :
    letI := actRfin Fq (RatFunc Fq) M (M ≃ₐ[RatFunc Fq] M)
    ∀ Q : Ideal (Rfin Fq M), Q.IsPrime → Q.inertia (M ≃ₐ[RatFunc Fq] M) = ⊥ := by
  letI := actRfin Fq (RatFunc Fq) M (M ≃ₐ[RatFunc Fq] M)
  intro Q hQ
  let e := (rfinEquiv Fq M).toRingEquiv
  have hQ' : (Q.map (e : Rfin Fq M →+* integralClosure (Rfin Fq (RatFunc Fq)) M)).IsPrime :=
    Ideal.map_isPrime_of_equiv e
  have h := hun _ hQ'
  rw [eq_bot_iff] at h ⊢
  intro σ hσ
  apply h
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  have h1 : σ • e x - e x = e (σ • x - x) := by
    rw [map_sub]
    congr 1
    exact (rfinEquiv_smul Fq M σ x).symm
  have h2 : e (σ • x - x) ∈ Ideal.map (e : Rfin Fq M →+* integralClosure (Rfin Fq (RatFunc Fq)) M) Q :=
    Ideal.mem_map_of_mem _ (hσ x)
  rw [← h1] at h2
  exact h2

end Cov

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_GPt =====
section

/-!
# S4-GOS-B, part GPt: Lefschetz count on the concrete cover `M ⊇ M^H` (O6c, per point)

`K = RatFunc 𝔽_q`, `M ⊆ K_U` finite Galois and unramified over `R_fin(K)`, `G = Gal(M/K)`, `H ≤ G`,
`E' = M^H` (`fixF`). For a point `u : R_fin(K) → K̄` with finite image and a lift `w` of `u` to the pro-chart on
which `F ∈ π_1` acts as `Fr`:
**`card_conj_mem_eq`**: `#{x ∈ G | x⁻¹ F|_M x ∈ H} = #{v : R_fin(E') → K̄ over u | Fr ∘ v = v} · |H|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz CupDuality

section GPt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M]
  [IsGalois (RatFunc Fq) M]

variable (hun : IsUnramifiedSub (Rfin Fq (RatFunc Fq)) (RatFunc Fq) M)
  (hMU : M ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

include hun in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **The Lefschetz count on `M / M^H`** at one point `u` with Frobenius `F`. -/
theorem card_conj_mem_eq (H : Subgroup (M ≃ₐ[RatFunc Fq] M))
    (Fr : AlgebraicClosure (RatFunc Fq) →+* AlgebraicClosure (RatFunc Fq))
    (u : Rfin Fq (RatFunc Fq) →+* AlgebraicClosure (RatFunc Fq)) (hfinu : (Set.range u).Finite)
    (w : proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rfin Fq (RatFunc Fq)) →+* AlgebraicClosure (RatFunc Fq))
    (hwu : w.comp (algebraMap (Rfin Fq (RatFunc Fq)) _) = u) (F : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hwF : ∀ b, w (F • b) = Fr (w b)) :
    Nat.card {x : M ≃ₐ[RatFunc Fq] M // x⁻¹ * resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU F * x ∈ H} =
      Nat.card {v : Rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) →+* AlgebraicClosure (RatFunc Fq) //
        v.comp (algebraMap (Rfin Fq (RatFunc Fq)) _) = u ∧ Fr.comp v = v} * Nat.card H := by
  letI := actRfin Fq (RatFunc Fq) M (M ≃ₐ[RatFunc Fq] M)
  haveI := isGaloisGroup_rfin Fq (RatFunc Fq) M (M ≃ₐ[RatFunc Fq] M)
  haveI hSC : SMulCommClass H (Rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H)) (Rfin Fq M) :=
    (isGaloisGroup_rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) M H).commutes
  haveI hInv : Algebra.IsInvariant (Rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H)) (Rfin Fq M) H :=
    (isGaloisGroup_rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H) M H).isInvariant
  haveI := isScalarTower_rfin_fixF Fq H
  haveI := faithfulSMul_rfin_fixF Fq H
  let w0 : Rfin Fq M →+* AlgebraicClosure (RatFunc Fq) :=
    w.comp ((jPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU).comp (rfinEquiv Fq M).toRingEquiv.toRingHom)
  have hw0 : w0.comp (algebraMap (Rfin Fq (RatFunc Fq)) (Rfin Fq M)) = u := by
    rw [← hwu]
    refine RingHom.ext fun a => ?_
    have h1 := jPt_algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU a
    show w (jPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU (rfinEquiv Fq M (algebraMap _ (Rfin Fq M) a))) =
      w (algebraMap _ _ a)
    rw [AlgEquiv.commutes]
    exact congrArg w h1
  have hF : ∀ b, Fr (w0 b) = w0 (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU F • b) := by
    intro b
    show Fr (w (jPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU (rfinEquiv Fq M b))) =
      w (jPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU (rfinEquiv Fq M (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU F • b)))
    have h3 := jPt_smul (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU F (rfinEquiv Fq M b)
    rw [rfinEquiv_smul]
    refine (hwF _).symm.trans ?_
    exact congrArg w h3.symm
  exact card_fixed_ptRes H (C := Rfin Fq (fixF Fq M (M ≃ₐ[RatFunc Fq] M) H)) (hun_rfin Fq M hun) Fr u
    (hfin_gen u hfinu) w0 hw0 _ hF

end GPt

end

end RamanujanPetersson.GOS


end


