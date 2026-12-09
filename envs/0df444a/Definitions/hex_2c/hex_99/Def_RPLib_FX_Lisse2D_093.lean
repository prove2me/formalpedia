-- Prove2me | Definitions.hex_2c.hex_99.Def_RPLib_FX_Lisse2D_093
-- name    : RPLib_FX_Lisse2D_093
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:09:27.983069+00:00
-- url     : https://prove2.me/theorems/2c999fb8-05e0-5d54-88ad-094872a04d01
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 093
-- statement:
--   File 093 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
--   * `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_ThetaSquare_Ne`: Unit S4-ThetaSquare, file Ne: `W_{g-1} ≠ J`, so `Θ` has codimension `≥ 1`
--   * `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
--   * `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
--   * `S4.Def_RP_ThetaSquare_Curve2`: Unit S4-ThetaSquare, file Curve2: the support of `D_e` on `K`-points (T4c, part 2; Riemann-Roch only)
--   * `S4.Def_RP_ThetaCube_SmPP`: S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial
--   * `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
--   * `S4.Def_RP_EtCompact_RelSq2`: S4-EtCompact, O9c assembly A6c (Sq2): `Φ ∘ bdδ = -v • bdryToH1c ∘ α₁`
--   * `S4.Def_RP_EtCompact_RelA0b`: S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
--   * `S4.Def_RP_EtPD2_A_H0c`: S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004
import Definitions.hex_b3.hex_78.Def_RPLib_FX_Lisse2D_089
import Definitions.hex_87.hex_6f.Def_RPLib_FX_Lisse2D_090
import Definitions.hex_e1.hex_43.Def_RPLib_FX_Lisse2D_091

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 093

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
* `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_ThetaSquare_Ne`: Unit S4-ThetaSquare, file Ne: `W_{g-1} ≠ J`, so `Θ` has codimension `≥ 1`
* `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
* `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
* `S4.Def_RP_ThetaSquare_Curve2`: Unit S4-ThetaSquare, file Curve2: the support of `D_e` on `K`-points (T4c, part 2; Riemann-Roch only)
* `S4.Def_RP_ThetaCube_SmPP`: S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial
* `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
* `S4.Def_RP_EtCompact_RelSq2`: S4-EtCompact, O9c assembly A6c (Sq2): `Φ ∘ bdδ = -v • bdryToH1c ∘ α₁`
* `S4.Def_RP_EtCompact_RelA0b`: S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
* `S4.Def_RP_EtPD2_A_H0c`: S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`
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

theorem finite_quot_adeles (hd : d.Axioms) (D : ι →₀ ℤ) :
    Module.Finite Fq (d.adeles ⧸ (d.AD D ⊔ d.Fs).comap d.adeles.subtype) := by
  have hc := card_quot_adeles hd D
  have : Finite (d.adeles ⧸ (d.AD D ⊔ d.Fs).comap d.adeles.subtype) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ Fintype.card_ne_zero)
  exact Module.Finite.of_finite

/-- `dim_Fq Ω(D) = iota D = ℓ D - deg D + γ`. -/
theorem finrank_Omega (hd : d.Axioms) (D : ι →₀ ℤ) : Module.finrank Fq (d.Omega D) = d.iota D := by
  have := finite_quot_adeles hd D
  have hc := card_quot_adeles hd D
  have h2 : Module.finrank Fq (d.adeles ⧸ (d.AD D ⊔ d.Fs).comap d.adeles.subtype) = d.iota D := by
    rw [Module.natCard_eq_pow_finrank (K := Fq), Nat.card_eq_fintype_card] at hc
    exact Nat.pow_right_injective (by have := one_lt_q (Fq := Fq); omega) hc
  rw [← h2, ← Subspace.dual_finrank_eq]
  exact (LinearEquiv.finrank_eq
    (Submodule.dualQuotEquivDualAnnihilator ((d.AD D ⊔ d.Fs).comap d.adeles.subtype))).symm

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-- A nonzero Weil differential `ω` has a divisor `W`: `ω ∈ Ω(D) ↔ D ≤ W`. -/
theorem exists_divisor (hd : d.Axioms) {ω : Module.Dual Fq d.adeles} (hω : ω ≠ 0) {A : ι →₀ ℤ}
    (hA : ω ∈ d.Omega A) : ∃ W : ι →₀ ℤ, ∀ D, ω ∈ d.Omega D ↔ D ≤ W := by
  obtain ⟨D0, h0⟩ := exists_gamma hd
  have hb : ∀ D, ω ∈ d.Omega D → d.degD D ≤ d.degD D0 + d.gamma := fun D hD => by
    by_contra hlt
    push Not at hlt
    rw [Omega_eq_bot_of_degD hd h0 hlt] at hD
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

-- ===== S3.RR_D =====
section

/-!
# Riemann-Roch, part D: the pole-divisor family and constant field extensions

For the separating element `x` with pole divisor `B`, `L(n B) = Rfin ∩ x ^ n Rinf`
(`mem_LF_poleB`). For a constant field extension `F' / L` of `F / Fq` (given in coordinates by an
`Fq`-basis `c` of `L`: the images of `c` form an `F`-basis of `F'`, both rings of integers are spanned
coordinatewise, and `x` is kept), `ℓ'(n B') = ℓ(n B)` for every `n`; hence `ℓ'(0) = ℓ(0)`,
`deg B' = deg B`, the genus is invariant (`IsConstExt.genusF_eq`) and a full constant field stays full.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

section PoleFamily

end PoleFamily

section ConstantFieldExtension

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (L : Type*) [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable (F' : Type*) [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

variable {Fq L}
variable {ι : Type*} [Fintype ι]

variable {F F'}
variable {c : Module.Basis ι Fq L}

/-- A full constant field stays full under constant field extension. -/
theorem IsConstExt.constField_eq_bot (h : IsConstExt Fq F L F' c)
    (hk : Places.constField Fq F = ⊥) : Places.constField L F' = ⊥ := by
  have h1 : ellF L F' 0 = 1 := by rw [h.ellF_zero]; exact ellF_zero_of_bot hk
  rw [RamanujanPetersson.RR.ellF_zero] at h1
  exact IntermediateField.finrank_eq_one_iff.1 h1

end ConstantFieldExtension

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

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The Newton identity compressed to multiples of `δ`:
`δ k A_{δk} = Σ_{j=1}^k N_{δj} A_{δ(k-j)}`. -/
theorem newton_delta (k : ℕ) :
    delta Fq F * k * numEff Fq F (delta Fq F * k) =
      ∑ j ∈ Finset.Icc 1 k, numPoints Fq F (delta Fq F * j) * numEff Fq F (delta Fq F * (k - j)) := by
  have hδ := delta_pos Fq F
  rw [newton]
  symm
  have himg : ∑ j ∈ Finset.Icc 1 k, numPoints Fq F (delta Fq F * j) * numEff Fq F (delta Fq F * (k - j)) =
      ∑ m ∈ (Finset.Icc 1 k).image (delta Fq F * ·), numPoints Fq F m * numEff Fq F (delta Fq F * k - m) := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hδ h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.mul_sub]
  rw [himg]
  apply Finset.sum_subset
  · intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨le_trans hj.1 (Nat.le_mul_of_pos_left j hδ), Nat.mul_le_mul_left _ hj.2⟩
  · intro m hm hnot
    rw [Finset.mem_Icc] at hm
    have hnd : ¬ delta Fq F ∣ (delta Fq F * k - m) := by
      rintro ⟨c, hc⟩
      by_cases hmd : delta Fq F ∣ m
      · obtain ⟨j, rfl⟩ := hmd
        apply hnot
        refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos j with h | h
          · subst h; omega
          · exact h
        · exact Nat.le_of_mul_le_mul_left hm.2 hδ
      · apply hmd
        refine ⟨k - c, ?_⟩
        rw [Nat.mul_sub]
        omega
    simp only [numEff_eq_zero_of_not_dvd Fq F hnd, mul_zero]

end Delta

section Classes

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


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

/-- `q(x)` has exact pole divisor `poleDiv q(x)` at infinity. -/
theorem exactPoleH_poly {q : K[X]} (hq : q ≠ 0) :
    ExactPoleH (algebraMap K[X] (Places.Rfin K F) q)
      (poleDiv (K := K) (incB K F (algebraMap K[X] (Places.Rfin K F) q))) := by
  intro P
  have := ord_inf_poly_nonpos (F := F) hq P
  simp only [poleDiv, Finsupp.sup_apply, Finsupp.neg_apply, PlacesK.div_apply, Places.Place.ord_inr,
    Finsupp.coe_zero, Pi.zero_apply]
  omega

section AlgClosed

end AlgClosed

end Fib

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

/-- The basis `h` spans `L(Hn) ∩ B` (Riemann-Roch, `deg Hn = d + g ≥ 2g - 1`). -/
theorem span_h (D : NuData K F d) (hd : genusFK K F ≤ d + 1) :
    Submodule.span K (Set.range D.h) = Linf K F D.Hn := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.2 (Set.range_subset_iff.2 D.h_mem)
  · rw [finrank_span_eq_card D.h_li, Fintype.card_fin]
    have := finrank_Linf_eq (constField_eq_bot' (K := K) (F := F)) D.Hn_inf
      (by rw [D.Hn_deg]; push_cast; omega)
    rw [D.Hn_deg] at this
    push_cast at this
    omega

end NuData

end Uniq

end RamanujanPetersson.JacLaw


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

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

end NuData

section Maps

end Maps

section Comp

end Comp

variable (K F) in
/-- Data of the birational law: padding tuples `c0, c1` and six choice data (roles m, r, l; levels 3 and 2). -/
structure LawData where
  r3 : ℕ
  r2 : ℕ
  c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)
  c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K)
  Dm3 : NuData K F (genusFK K F + genusFK K F + r3)
  Dr3 : NuData K F (genusFK K F + genusFK K F + r3)
  Dl3 : NuData K F (genusFK K F + genusFK K F + r3)
  Dm2 : NuData K F (genusFK K F + r2)
  Dr2 : NuData K F (genusFK K F + r2)
  Dl2 : NuData K F (genusFK K F + r2)
  hr3 : Dr3.Hn = Dm3.Hn
  hl3 : Dl3.Hn = Dm3.Hn
  hr2 : Dr2.Hn = Dm2.Hn
  hl2 : Dl2.Hn = Dm2.Hn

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

theorem ellFK_union_ge {C T : Finset (Places.Rfin K F →ₐ[K] K)} (hCT : Disjoint C T)
    (h1 : ellFK K F (Zdiv C) = 1) (h2 : ∀ P ∈ T, 2 ≤ ellFK K F (Zdiv (insert P C))) :
    ∀ S ⊆ T, 1 + S.card ≤ ellFK K F (Zdiv (C ∪ S)) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rw [Finset.union_empty, Finset.card_empty, h1]
  | insert P S hP ih =>
    intro hS
    have hPT : P ∈ T := hS (Finset.mem_insert_self P S)
    have hST : S ⊆ T := (Finset.subset_insert P S).trans hS
    have hPC : P ∉ C := Finset.disjoint_right.1 hCT hPT
    have hPCS : P ∉ C ∪ S := by
      rw [Finset.mem_union]; exact fun h => h.elim hPC hP
    have hle : Zdiv C ≤ Zdiv (C ∪ S) := by
      rw [Zdiv_union (Finset.disjoint_of_subset_right hST hCT)]
      exact le_add_of_nonneg_right (Zdiv_nonneg S)
    have hval : Zdiv (C ∪ S) (Sum.inl (ptP P)) = Zdiv C (Sum.inl (ptP P)) := by
      rw [Zdiv_inl_ptP, Zdiv_inl_ptP, if_neg hPCS, if_neg hPC]
    have key := ellFK_step (Sum.inl (ptP P)) hle hval
    rw [← Zdiv_insert hPC, ← Zdiv_insert hPCS, h1] at key
    rw [Finset.union_insert, Finset.card_insert_of_notMem hP]
    have := ih hST
    have := h2 P hPT
    omega

/-- **Greedy step**: a nonspecial `C` with `#C < g` and a disjoint pool `T` with `#C + #T ≥ 2g - 1`
has a point `P ∈ T` with `C + P` nonspecial. -/
theorem exists_add_nonspecial {C T : Finset (Places.Rfin K F →ₐ[K] K)} (hCT : Disjoint C T)
    (h1 : ellFK K F (Zdiv C) = 1) (hC : C.card < genusFK K F) (hT : 2 * genusFK K F ≤ C.card + T.card + 1) :
    ∃ P ∈ T, ellFK K F (Zdiv (insert P C)) = 1 := by
  by_contra hne0
  have hne : ∀ P ∈ T, ellFK K F (Zdiv (insert P C)) ≠ 1 := fun P hP h => hne0 ⟨P, hP, h⟩
  have h2 : ∀ P ∈ T, 2 ≤ ellFK K F (Zdiv (insert P C)) := by
    intro P hP
    have := hne P hP
    have hPC : P ∉ C := Finset.disjoint_right.1 hCT hP
    have hm : ellFK K F (Zdiv C) ≤ ellFK K F (Zdiv (insert P C)) := ellFK_mono (by
      rw [Zdiv_insert hPC]; exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one))
    omega
  have hge := ellFK_union_ge hCT h1 h2 T (Finset.Subset.refl T)
  have hdeg : (Zdiv (C ∪ T)).deg = ((C.card + T.card : ℕ) : ℤ) := by
    rw [deg_Zdiv, Finset.card_union_of_disjoint hCT]
  have hrr := ellFK_eq_of_deg (constField_eq_bot' (K := K) (F := F)) (D := Zdiv (C ∪ T))
    (by rw [hdeg]; push_cast; omega)
  rw [hdeg] at hrr
  push_cast at hrr
  omega

end GenNS

end RamanujanPetersson.JacLaw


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

include hx in
/-- **Independence of the exponent.** -/
theorem tp_eq (w : Rfin K F) (n : ℕ) (b : Rfin K (SynF K F c0))
    (hb : (b : SynF K F c0) = synEquiv K F c0 (uc (algebraMap K[X] F X) c0 ^ n * (w : F))) :
    tpFun c0 e' w = e' b / e' (xS K F c0) ^ n := by
  have key : convW c0 w * xS K F c0 ^ n = b * xS K F c0 ^ convN c0 w := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_xS, coe_convW, hb]
    simp only [← map_pow, ← map_mul]
    congr 1
    ring
  have h := congrArg e' key
  rw [map_mul, map_mul, map_pow, map_pow] at h
  rw [tpFun, div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx)]
  exact h

include hx in
theorem tpFun_one : tpFun c0 e' 1 = 1 := by
  rw [tp_eq c0 e' hx 1 0 1 (by simp), map_one, pow_zero, div_one]

include hx in
theorem tpFun_zero : tpFun c0 e' 0 = 0 := by
  rw [tp_eq c0 e' hx 0 0 0 (by simp), map_zero, zero_div]

include hx in
theorem tpFun_mul (w1 w2 : Rfin K F) : tpFun c0 e' (w1 * w2) = tpFun c0 e' w1 * tpFun c0 e' w2 := by
  rw [tp_eq c0 e' hx (w1 * w2) (convN c0 w1 + convN c0 w2) (convW c0 w1 * convW c0 w2)
    (by simp only [MulMemClass.coe_mul, coe_convW, ← map_mul]; congr 1; ring), map_mul, pow_add,
    mul_div_mul_comm]
  rfl

include hx in
theorem tpFun_add (w1 w2 : Rfin K F) : tpFun c0 e' (w1 + w2) = tpFun c0 e' w1 + tpFun c0 e' w2 := by
  rw [tp_eq c0 e' hx (w1 + w2) (convN c0 w1 + convN c0 w2)
    (convW c0 w1 * xS K F c0 ^ convN c0 w2 + convW c0 w2 * xS K F c0 ^ convN c0 w1)
    (by simp only [AddMemClass.coe_add, MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_xS, coe_convW]
        simp only [← map_pow, ← map_mul, ← map_add]; congr 1; ring)]
  simp only [tpFun]
  rw [map_add, map_mul, map_mul, map_pow, map_pow, div_add_div _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hx), pow_add]
  ring

include hx in
theorem tpFun_algebraMap (r : K) : tpFun c0 e' (algebraMap K (Rfin K F) r) = algebraMap K K r := by
  rw [tp_eq c0 e' hx _ 0 (algebraMap K (Rfin K (SynF K F c0)) r) (by rw [pow_zero, one_mul]; rfl),
    AlgHom.commutes, pow_zero, div_one]

/-- **The transported `K`-point** of `Rfin K F`. -/
noncomputable def tpH : Rfin K F →ₐ[K] K where
  toFun := tpFun c0 e'
  map_one' := tpFun_one c0 e' hx
  map_mul' := tpFun_mul c0 e' hx
  map_zero' := tpFun_zero c0 e' hx
  map_add' := tpFun_add c0 e' hx
  commutes' := tpFun_algebraMap c0 e' hx

theorem tpH_apply (w : Rfin K F) : tpH c0 e' hx w = tpFun c0 e' w := rfl

theorem tpH_sub : tpH c0 e' hx (algebraMap K[X] (Rfin K F) (X - C c0)) = (e' (xS K F c0))⁻¹ := by
  rw [tpH_apply, tp_eq c0 e' hx _ 1 1 ?_, map_one, pow_one, one_div]
  rw [pow_one, OneMemClass.coe_one]
  show (1 : F) = uc (algebraMap K[X] F X) c0 * algebraMap K[X] F (X - C c0)
  rw [map_sub, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, uc_mul_sub]

variable [IsAlgClosed K]

open Classical in
/-- **Transport of reduced divisors** under a matching of points with equal places. -/
theorem divMap_Zdiv (S : Finset (Rfin K F →ₐ[K] K)) (S' : Finset (Rfin K (SynF K F c0) →ₐ[K] K))
    (h1 : ∀ φ ∈ S, ∃ e' ∈ S', synPlace c0 (Sum.inl (ptP φ)) = Sum.inl (ptP e'))
    (h2 : ∀ e' ∈ S', ∃ φ ∈ S, synPlace c0 (Sum.inl (ptP φ)) = Sum.inl (ptP e')) :
    divMap (synEquiv K F c0) (Zdiv S) = Zdiv S' := by
  ext P'
  rw [divMap_apply, Zdiv_apply_eq, Zdiv_apply_eq]
  have hs : placeEquiv (synEquiv K F c0) = synPlace c0 := rfl
  rw [hs]
  refine if_congr ⟨fun ⟨φ, hφ, hR⟩ => ?_, fun ⟨e', he', hP⟩ => ?_⟩ rfl rfl
  · obtain ⟨e', he', he⟩ := h1 φ hφ
    refine ⟨e', he', ?_⟩
    rw [← he, ← hR, Equiv.apply_symm_apply]
  · obtain ⟨φ, hφ, he⟩ := h2 e' he'
    exact ⟨φ, hφ, by rw [hP, ← he, Equiv.symm_apply_apply]⟩

section ConvSym

end ConvSym

end AJConv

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

theorem map_sigD_PrincK :
    (PrincK (kbar Fq Ω) (Fbar Fq F Ω)).map
        (sigD Fq F Ω hk : Places.Divisor (kbar Fq Ω) (Fbar Fq F Ω) →+ Places.Divisor (kbar Fq Ω) (Fbar Fq F Ω)) =
      PrincK (kbar Fq Ω) (Fbar Fq F Ω) := by
  ext D
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨f, hf, rfl⟩ := (mem_PrincK _ _).mp hE
    exact ⟨sig Fq F Ω hk f, (_root_.map_ne_zero _).mpr hf, div_sig Fq F Ω hk f⟩
  · intro hD
    obtain ⟨f, hf, rfl⟩ := (mem_PrincK _ _).mp hD
    refine ⟨PlacesK.div ((sig Fq F Ω hk).symm f),
      div_mem_PrincK _ _ ((_root_.map_ne_zero _).mpr hf), ?_⟩
    show sigD Fq F Ω hk (PlacesK.div ((sig Fq F Ω hk).symm f)) = PlacesK.div f
    rw [← div_sig, AlgEquiv.apply_symm_apply]

/-- **`σ_*` on the divisor class group** of `F-bar / k-bar`. -/
noncomputable def sigPic : PicK (kbar Fq Ω) (Fbar Fq F Ω) ≃+ PicK (kbar Fq Ω) (Fbar Fq F Ω) :=
  QuotientAddGroup.congr _ _ (sigD Fq F Ω hk) (map_sigD_PrincK Fq F Ω hk)

theorem sigPic_mk (D : Places.Divisor (kbar Fq Ω) (Fbar Fq F Ω)) :
    sigPic Fq F Ω hk (clsK _ _ D) = clsK _ _ (sigD Fq F Ω hk D) := rfl

end SigPl

end RamanujanPetersson.JacFrob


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

/-- **A non-effective class of degree `g - 1`**: `Zdiv C - [R]` for a nonspecial `C` and `R ∉ C`. -/
theorem not_clsK_eq_eff {C : Finset (Rfin K F →ₐ[K] K)} (hC : IsNS K F C) {R : Rfin K F →ₐ[K] K}
    (hR : R ∉ C) {E : Places.Divisor K F} (hE : 0 ≤ E)
    (h : clsK K F (Zdiv C - Finsupp.single (Sum.inl (ptP R)) 1) = clsK K F E) : False := by
  obtain ⟨f, hf, hfd⟩ := (mem_PrincK K F).1 ((clsK_eq_iff K F).1 h)
  have hE' : PlacesK.div f + (Zdiv C - Finsupp.single (Sum.inl (ptP R)) 1) = E := by rw [hfd]; abel
  have hDC : Zdiv C - Finsupp.single (Sum.inl (ptP R)) 1 ≤ Zdiv C :=
    sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  have hfL : f ∈ LFK K F (Zdiv C) := by
    rw [mem_LFK hf]
    calc (0 : Places.Divisor K F) ≤ E := hE
      _ = PlacesK.div f + (Zdiv C - Finsupp.single (Sum.inl (ptP R)) 1) := hE'.symm
      _ ≤ PlacesK.div f + Zdiv C := add_le_add (le_refl _) hDC
  obtain ⟨c, rfl⟩ := hC f hfL
  have h0 : (PlacesK.div (algebraMap K F c) : Places.Divisor K F) = 0 :=
    (PlacesK.div_eq_zero_iff (K := K) (F := F) hf).2 (IntermediateField.algebraMap_mem _ c)
  rw [h0, zero_add] at hE'
  have hv := congrArg (fun G : Places.Divisor K F => G (Sum.inl (ptP R))) hE'
  have hv0 : (0 : ℤ) ≤ E (Sum.inl (ptP R)) := Finsupp.le_def.1 hE _
  simp only [Finsupp.coe_sub, Pi.sub_apply, Zdiv_inl_ptP, if_neg hR, Finsupp.single_eq_same] at hv
  omega

end Ne

end RamanujanPetersson.ThetaSquare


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

/-- If `ℓ(D) = 1`, the class of `D` contains exactly one effective divisor, `div f0 + D`. -/
theorem exists_eq_of_ell_one {D : Places.Divisor K F} (h1 : ellFK K F D = 1) :
    ∃ f0 : F, f0 ≠ 0 ∧ 0 ≤ PlacesK.div f0 + D ∧ ∀ E : Places.Divisor K F, 0 ≤ E →
      clsK K F E = clsK K F D → E = PlacesK.div f0 + D := by
  rw [ellFK_def] at h1
  obtain ⟨v, hv, hall⟩ := finrank_eq_one_iff'.1 h1
  have hv0 : (v : F) ≠ 0 := fun h => hv (Subtype.ext h)
  refine ⟨v, hv0, (mem_LFK hv0).1 v.2, fun E hE hc => ?_⟩
  obtain ⟨h, hh, hdiv⟩ := (mem_PrincK K F).1 ((clsK_eq_iff K F).1 hc.symm)
  have hL : h ∈ LFK K F D := by
    rw [mem_LFK hh, hdiv, show -D + E + D = E by abel]
    exact hE
  obtain ⟨a, ha⟩ := hall ⟨h, hL⟩
  have ha' : algebraMap K F a * v = h := by
    rw [← Algebra.smul_def]
    exact congrArg Subtype.val ha
  have ha0 : algebraMap K F a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha'
    exact hh ha'.symm
  have hdc : (PlacesK.div (algebraMap K F a) : Places.Divisor K F) = 0 :=
    (PlacesK.div_eq_zero_iff (K := K) (F := F) ha0).2 (IntermediateField.algebraMap_mem _ a)
  rw [← ha', PlacesK.div_mul ha0 hv0, hdc, zero_add] at hdiv
  rw [hdiv]
  abel

end Stab

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_PlusX =====
section

/-!
# Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map

`plusX c0 a i0 : Spec R2 ⟶ X1` (through the chart `{c0}`) and the constant `cE a i0 P0` (class `[E] + [P0] - [Θ]`)
satisfy **`plus_eq`**: `(const cE) * (plusX ≫ AJ_{P0}) = jMap lawMapPlus` (`Spec R2 → X0 → J`).
Also `exists_eq_kptO` (every `K`-point of `Spec R` is `kptO x`) and `finiteType_R1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

universe u

section KptO

end KptO

section PlusX

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

instance finiteType_R1 : Algebra.FiniteType K (R1 F c0) := by
  have : IsScalarTower K (Rfin K F) (R1 F c0) :=
    IsScalarTower.of_algebraMap_eq fun k => ((inclR c0).commutes k).symm
  exact Algebra.FiniteType.trans (S := Rfin K F) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (xcR F c0)) (R1 F c0))

end PlusX

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve2 =====
section

/-!
# Unit S4-ThetaSquare, file Curve2: the support of `D_e` on `K`-points (T4c, part 2; Riemann-Roch only)

Let `G ≥ 0` have degree `g` and `ℓ(G) = 1`, let `W0` be canonical, and let the class of `e ∈ J(K)` be
`[W0 - G] - (g - 2)[P0]`. Then (Milne III.6.7, support part):

* `one_le_ell_iff`: `ℓ(D) ≥ 1` iff the class of `D` contains an effective divisor;
* **`eff_iff_mem_supp`**: `W0 - G + [v]` is equivalent to an effective divisor iff `v ∈ supp G`
  (Riemann-Roch in degree `g - 1` and uniqueness of the effective divisor in the class of `G`);
* `ell_eq_one_of_mem`: for `v ∈ supp G` that effective divisor `E_v` is unique;
* `exists_sum_ajCls_iff`: the Riemann condition of `mem_W_fe` in divisor form;
* **`mem_W_fe_iff`**: `f_e(q) ∈ W` iff `q ∈ supp G`, for every `K`-point `q` of `X1`.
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

section Curve2

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- `ℓ(D) ≥ 1` iff the class of `D` contains an effective divisor. -/
theorem one_le_ell_iff (D : Places.Divisor K F) :
    1 ≤ ellFK K F D ↔ ∃ E : Places.Divisor K F, 0 ≤ E ∧ clsK K F E = clsK K F D := by
  constructor
  · intro h
    have hne : LFK K F D ≠ ⊥ := by
      intro hb
      rw [ellFK_def, hb, finrank_bot] at h
      omega
    obtain ⟨f, hfL, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨PlacesK.div f + D, (mem_LFK hf).1 hfL, ?_⟩
    rw [clsK_add (K := K) (F := F), show clsK K F (PlacesK.div f) = 0 from
      (QuotientAddGroup.eq_zero_iff _).2 (div_mem_PrincK K F hf), zero_add]
  · rintro ⟨E, hE, hc⟩
    obtain ⟨f, hf, hfd⟩ := (mem_PrincK K F).1 ((clsK_eq_iff K F).1 hc.symm)
    have hfL : f ∈ LFK K F D := by
      rw [mem_LFK hf, hfd, show -D + E + D = E by abel]
      exact hE
    haveI := finiteDimensional_LFK (K := K) (F := F) D
    have hpos : 0 < finrank K (LFK K F D) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨f, hfL⟩, fun h => hf (congrArg Subtype.val h)⟩
    rw [ellFK_def]
    omega

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Geom

end Curve2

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

/-- **`X1^n` is smooth over `K`.** -/
instance smooth_PP (n : ℕ) : Smooth (PP K F n).hom := by
  induction n with
  | zero =>
    show Smooth (𝟙 (Spec (.of K)))
    infer_instance
  | succ n ih =>
    haveI : Smooth (toSpecK K (algebraMap K[X] F X) 1) := smooth_X1O (K := K) (F := F)
    show Smooth (pullback.fst (PP K F n).hom (toSpecK K (algebraMap K[X] F X) 1) ≫ (PP K F n).hom)
    infer_instance

/-- **D-B0.** The stalks of `X1^n` are factorial. -/
instance ufd_PP (n : ℕ) (y : (PP K F n).left) :
    UniqueFactorizationMonoid ((PP K F n).left.presheaf.stalk y) :=
  uniqueFactorizationMonoid_stalk_of_smooth (PP K F n).hom y

end SmPP

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_EtCompact_RelCls =====
section

/-!
# S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation

With `X₁ := (bdSC j G).X₁` (`= j_! j^* j_* G`) and the injective presentation `0 → X₁ → I → I/X₁ → 0`:

* `cls s := [pbSES s] ∈ H¹(X₁)` for `s : Λ_{P¹} ⟶ I/X₁`; `cls_eq` (`= (mk₀ s) ∘ [injPres]`), `cls_add`;
* `exists_of_cls_eq`: equal classes differ by `t ≫ π`; `relD_congr`: then `Φ₀` agrees;
(`Phi` itself is in `Def_RP_EtCompact_RelPhi`.)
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

/-- **`Φ₀` only depends on the class.** -/
theorem relD_congr (s s₀ : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁)) (h : cls j s = cls j s₀) :
    relD j s K hG = relD j s₀ K hG := by
  obtain ⟨t, rfl⟩ := exists_of_cls_eq j s s₀ h
  rw [relD_add, relD_comp_pi, add_zero]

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

theorem alpha1_apply (z : H Λ (bdQ j G) 0) (b : Bd j) :
    (alpha1 j K hG z : Bd j → stalk Λ G (genPt A)) b =
      (spHom' j b.1 (bd_closed j b) G).hom ((bdStkIso j G b.1 b.2).hom.hom (h0Eval Λ (bdQ j G) b.1 z)) := rfl

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelA0b =====
section

/-!
# S4-EtCompact, O9c assembly A7e (RelA0b): (Sq1)

* `alpha0_mk₀`, **`sq1`**: `α₁ ∘ toQ = h0ToBdry ∘ α₀`.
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

/-- **(Sq1)** `α₁ ∘ toQ = h0ToBdry ∘ α₀`. -/
theorem sq1 (y : H Λ ((push j Λ).obj G) 0) :
    alpha1 j K hG (toQ j G 0 y) =
      CurveCoh.h0ToBdry (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) (alpha0 j K hG y) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : (res j Λ).obj (unitSh Λ (P1 k)) ⟶ G, Ext.mk₀ (((resAdj j Λ).homEquiv _ _) ψ) = y :=
    ⟨((resAdj j Λ).homEquiv _ _).symm (Ext.addEquiv₀ y), by rw [Equiv.apply_symm_apply, Ext.mk₀_addEquiv₀_apply]⟩
  refine Subtype.ext (funext fun b => ?_)
  rw [alpha1_apply, h0Eval_Hmap_mk₀, bdStk_g_apply, sp_glob]
  exact (alpha0_mk₀ j K hG ψ).symm

end RamanujanPetersson.EtCompact.RelDat

end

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

theorem kcInc_val (hEU : E ≤ maxUnram (Rfin Fq K) K) (c : Kc Fq E) :
    ((kcInc Fq hEU c : maxUnram (Rfin Fq K) K) : AlgebraicClosure K) = ((c : E) : AlgebraicClosure K) := rfl

theorem toStar_val (hEU : E ≤ maxUnram (Rfin Fq K) K) {m n : ℕ}
    (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) (hmn : m ∣ n) (c : Kc Fq E) :
    ((toStar Fq hq hEU hcard hmn c : kStar (Rfin Fq K) K hq n) : maxUnram (Rfin Fq K) K) = kcInc Fq hEU c := rfl

variable (hEL : E ≤ L) [FiniteDimensional K L] [IsGalois K L]

theorem jPt_kappaE (hLU : L ≤ maxUnram (Rfin Fq K) K) {m n : ℕ}
    (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) (hmn : m ∣ n) (hQ : 1 < p ^ (e * n)) (c : Kc Fq E) :
    jPt (Rfin Fq K) K hLU (algebraMap (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) (kappaE Fq hEL c)) =
      incStar (Rfin Fq K) K hq n hQ (toStar Fq hq (hEL.trans hLU) hcard hmn c) :=
  Subtype.ext (Subtype.ext rfl)

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtAsm =====
section

/-!
# S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`

* `pow_pow_fix`, `coe_algebraMap_kc`, `toStar_algebraMap_ptA`, `algebraMap_rfixE_fq`: compatibilities;
* `rfixHomEquiv`, `card_fixed_rfin_eq`: `k_E`-points of `R_E` = normalized `Fr`-fixed points of `rfixE`;
* `card_rfin_eq_sum`: `#R_E(k_E) = Σ_{u ∈ S} #{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}` for the `F_{q^m}`-points `S` of `U`
  (normalized by `ιS` on `𝔽_q`) and normalized Frobenius elements `F_u`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtAsm

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {K : Type} [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e)
variable {E L : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem toStar_algebraMap_ptA (hEU : E ≤ maxUnram (Rfin Fq K) K) {m n : ℕ}
    (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) (hmn : m ∣ n) (c : Fq) :
    toStar Fq hq hEU hcard hmn (algebraMap Fq (Kc Fq E) c) = algebraMap Fq (kStar (Rfin Fq K) K hq n) c := by
  apply Subtype.ext
  apply Subtype.ext
  show (((algebraMap Fq (Kc Fq E) c : Kc Fq E) : E) : AlgebraicClosure K) =
    algebraMap K (AlgebraicClosure K) (algebraMap Fq K c)
  exact coe_algebraMap_kc Fq E c

end PtAsm

section Main

end Main

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPD2_A_H0c =====
section

/-!
# S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`

For `j : Spec A ⟶ P¹_k` an open immersion with nonempty boundary and `G` lisse on `Spec A`:
`H^0_c(U, G) ↪ H^0(P¹, j_* G)` (`cmp_injective_zero`), its image is `ker toQ` (`cmp_exact`), and
`α₁ ∘ toQ = h0ToBdry ∘ α₀` (`sq1`) with `α₀` injective and `h0ToBdry` injective (nonempty boundary).

* `alpha0_injective`, `P1.hc_zero_eq_zero_lisse`, `P1.subsingleton_hc_zero_lisse`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtCompact.CurveHn

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

section

end

/-- **P13-D1, degree 0**: `H^0_c(U, G) = 0` for lisse `G` on `U = Spec A ⊂ P¹` with nonempty boundary. -/
theorem P1.hc_zero_eq_zero_lisse (hG : IsLisse Λ G) [Nonempty (Bd j)] (x : (P1.cptOf j).Hc Λ Set.univ G 0) :
    x = 0 := by
  let K := FractionRing A
  set x' := P1.hcLshEquiv j G 0 x with hx'
  have hq : toQ j G 0 (cmp j G 0 x') = toQ j G 0 0 := by rw [toQ_cmp, map_zero]
  have hb := congrArg (alpha1 j K hG) hq
  rw [sq1, sq1] at hb
  have h0 := alpha0_injective j K hG (CurveCoh.h0ToBdry_injective _ _ _ hb)
  have h1 : x' = 0 := cmp_injective_zero j G (h0.trans (map_zero _).symm)
  rw [hx'] at h1
  exact (P1.hcLshEquiv j G 0).injective (h1.trans (map_zero _).symm)

end RamanujanPetersson.EtPD2A

end

end


