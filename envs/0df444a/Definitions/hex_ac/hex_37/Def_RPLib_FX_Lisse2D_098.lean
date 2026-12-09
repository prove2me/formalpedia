-- Prove2me | Definitions.hex_ac.hex_37.Def_RPLib_FX_Lisse2D_098
-- name    : RPLib_FX_Lisse2D_098
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:14:11.609938+00:00
-- url     : https://prove2.me/theorems/ac37b555-c0d5-5c95-88b4-b8a746c01265
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 098
-- statement:
--   File 098 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
--   * `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
--   * `S4.Def_RP_JacComplete_FibG`: The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_JacComplete_PicLw`: The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)
--   * `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--   * `S4.Def_RP_JacComplete_AJSurj`: The Jacobian (unit S4-JacComplete), part `AJSurj` (L19 route AJ: K-point surjectivity of `Σ [Q_i] - g [P0]`)
--   * `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
--   * `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
--   * `S4.Def_RP_EtCompact_ParExt`: S4-EtCompact, (c) T8: `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`
--   * `S4.Def_RP_EtCompact_RelSq3`: S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--   * `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
--   * `S4.Def_RP_Lefschetz_BlockE2`: S4-Lefschetz, L3d3b part 2: the constant field and the Frobenius of the block cover `E`
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_CoverLef`: S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`
--   * `S4.Def_RP_Cone_ResAsm2`: S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart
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
# Lisse criteria for étale sheaves on affine space and curves, library file 098

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
* `S4.Def_RP_JacLaw_GenFib`: S4-JacLaw, file O9c (G3 Fib): sections `q(x)` with reduced zero sets
* `S4.Def_RP_JacComplete_FibG`: The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_JacComplete_PicLw`: The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)
* `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
* `S4.Def_RP_JacComplete_AJSurj`: The Jacobian (unit S4-JacComplete), part `AJSurj` (L19 route AJ: K-point surjectivity of `Σ [Q_i] - g [P0]`)
* `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
* `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
* `S4.Def_RP_EtCompact_ParExt`: S4-EtCompact, (c) T8: `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`
* `S4.Def_RP_EtCompact_RelSq3`: S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
* `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
* `S4.Def_RP_Lefschetz_BlockE2`: S4-Lefschetz, L3d3b part 2: the constant field and the Frobenius of the block cover `E`
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_CoverLef`: S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`
* `S4.Def_RP_Cone_ResAsm2`: S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart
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

theorem finite_Omega (hd : d.Axioms) (D : ι →₀ ℤ) : Module.Finite Fq (d.Omega D) := by
  have := finite_quot_adeles hd D
  exact Module.Finite.equiv
    (Submodule.dualQuotEquivDualAnnihilator ((d.AD D ⊔ d.Fs).comap d.adeles.subtype))

/-! ### One-dimensionality over `F` -/

/-- Any two Weil differentials, the first nonzero, satisfy `ω₂ = x • ω₁` (Stichtenoth 1.5.9). -/
theorem exists_eq_wsmul (hd : d.Axioms) {ω1 ω2 : Module.Dual Fq d.adeles} {A1 A2 : ι →₀ ℤ}
    (h1 : ω1 ∈ d.Omega A1) (h2 : ω2 ∈ d.Omega A2) (hω1 : ω1 ≠ 0) : ∃ x : F, ω2 = d.wsmul x ω1 := by
  by_cases hω2 : ω2 = 0
  · exact ⟨0, by rw [hω2, zero_wsmul]⟩
  obtain ⟨P⟩ := hd.nonempty
  have hP := hd.deg_pos P
  set n : ℕ := (3 * d.gamma - d.degD A1 - d.degD A2).toNat + 1 with hn
  set B : ι →₀ ℤ := n • Finsupp.single P 1 with hB
  have hdegB : d.degD B = n * d.deg P := by rw [hB, degD_nsmul, degD_single, one_mul]
  have hnP : (n : ℤ) ≤ n * d.deg P := by
    have : (1 : ℤ) ≤ d.deg P := by exact_mod_cast hP
    nlinarith
  have hn1 : (n : ℤ) ≥ 3 * d.gamma - d.degD A1 - d.degD A2 + 1 := by omega
  -- dimension of Ω(-B)
  have hneg : d.degD (-B) < 0 := by rw [degD_neg, hdegB]; omega
  have hiota : (Module.finrank Fq (d.Omega (-B)) : ℤ) = n * d.deg P + d.gamma := by
    rw [finrank_Omega hd, iota_eq hd, ell_eq_zero_of_degD_neg hd hneg, degD_neg, hdegB]; ring
  have := finite_Omega hd (-B)
  -- the two subspaces
  have hU : ∀ {ω : Module.Dual Fq d.adeles} {A : ι →₀ ℤ}, ω ∈ d.Omega A →
      (d.LD (A + B)).map (d.wsmulL ω) ≤ d.Omega (-B) := by
    rintro ω A hω _ ⟨x, hx, rfl⟩
    refine d.wsmul_mem_Omega (D' := A) ?_ hω
    rwa [sub_neg_eq_add]
  have hdim : ∀ {ω : Module.Dual Fq d.adeles} {A : ι →₀ ℤ}, ω ≠ 0 →
      Module.finrank Fq ((d.LD (A + B)).map (d.wsmulL ω)) = d.ell (A + B) := fun hω =>
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (d.wsmulL_injective hω) _)).symm
  have hl : ∀ A : ι →₀ ℤ, d.degD A + n * d.deg P - d.gamma ≤ d.ell (A + B) := fun A => by
    have := defect_le_gamma hd (A + B); rw [degD_add, hdegB] at this; linarith
  set U1 := (d.LD (A1 + B)).map (d.wsmulL ω1)
  set U2 := (d.LD (A2 + B)).map (d.wsmulL ω2)
  have hU1 : U1 ≤ d.Omega (-B) := hU h1
  have hU2 : U2 ≤ d.Omega (-B) := hU h2
  have : FiniteDimensional Fq U1 := Submodule.finiteDimensional_of_le hU1
  have : FiniteDimensional Fq U2 := Submodule.finiteDimensional_of_le hU2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U1 U2
  have hsup : Module.finrank Fq ↥(U1 ⊔ U2) ≤ Module.finrank Fq (d.Omega (-B)) :=
    Submodule.finrank_mono (sup_le hU1 hU2)
  rw [hdim hω1, hdim hω2] at hsum
  have hinf : U1 ⊓ U2 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, add_zero] at hsum
    have := hl A1
    have := hl A2
    have : (Module.finrank Fq ↥(U1 ⊔ U2) : ℤ) ≤ Module.finrank Fq (d.Omega (-B)) := by exact_mod_cast hsup
    have hs : (Module.finrank Fq ↥(U1 ⊔ U2) : ℤ) = d.ell (A1 + B) + d.ell (A2 + B) := by exact_mod_cast hsum
    nlinarith
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨x1, -, hx1⟩, ⟨x2, -, hx2⟩⟩ := hη
  simp only [wsmulL_apply] at hx1 hx2
  have hx20 : x2 ≠ 0 := by
    rintro rfl; rw [zero_wsmul] at hx2; exact hη0 hx2.symm
  refine ⟨x1 * x2⁻¹, ?_⟩
  rw [← wsmul_wsmul, hx1, ← hx2, inv_wsmul_wsmul _ hx20]

/-- There is a nonzero Weil differential. -/
theorem exists_weilDiff_ne_zero (hd : d.Axioms) :
    ∃ (ω : Module.Dual Fq d.adeles) (A : ι →₀ ℤ), ω ∈ d.Omega A ∧ ω ≠ 0 := by
  obtain ⟨P⟩ := hd.nonempty
  have hP := hd.deg_pos P
  set n : ℕ := (-d.gamma).toNat + 1 with hn
  set B : ι →₀ ℤ := n • Finsupp.single P 1 with hB
  have hdegB : d.degD B = n * d.deg P := by rw [hB, degD_nsmul, degD_single, one_mul]
  have hnP : (n : ℤ) ≤ n * d.deg P := by
    have : (1 : ℤ) ≤ d.deg P := by exact_mod_cast hP
    nlinarith
  have hneg : d.degD (-B) < 0 := by rw [degD_neg, hdegB]; omega
  have hiota : (Module.finrank Fq (d.Omega (-B)) : ℤ) = n * d.deg P + d.gamma := by
    rw [finrank_Omega hd, iota_eq hd, ell_eq_zero_of_degD_neg hd hneg, degD_neg, hdegB]; ring
  have hne : d.Omega (-B) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hiota
    omega
  obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨ω, -B, hω, hω0⟩

/-! ### The divisor of a Weil differential -/

theorem exists_isCanonical (hd : d.Axioms) : ∃ W : ι →₀ ℤ, d.IsCanonical W := by
  obtain ⟨ω, A, hA, hω⟩ := exists_weilDiff_ne_zero hd
  obtain ⟨W, hW⟩ := exists_divisor hd hω hA
  exact ⟨W, ω, hω, hW⟩

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_I =====
section

/-!
# Riemann-Roch over an arbitrary field, part I: the classical statements for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (e.g. `K = k(V)`, non-perfect and infinite):
`L(D)`, `ℓ(D) = dim_K L(D)`, the genus, canonical divisors; Riemann-Roch
`ℓ(D) - ℓ(W - D) = deg D + ℓ(0) - g`; and when the full constant field is `K` (`constField K F = ⊥`,
e.g. a geometrically integral curve over `K`): `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section ConcreteK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-! #### Full constant field `K` (`ℓ(0) = 1`), e.g. a geometrically integral curve over `K` -/

section FullConstantFieldK

variable (hk : Places.constField K F = ⊥)
include hk

/-- Riemann's inequality `ℓ(D) ≥ deg D + 1 - g`. -/
theorem riemann_inequalityFK' (D : Places.Divisor K F) :
    D.deg + 1 - genusFK K F ≤ ellFK K F D := by
  have := riemann_inequalityFK (K := K) (F := F) D
  rw [ellFK_zero_of_bot hk] at this
  exact_mod_cast this

end FullConstantFieldK

end ConcreteK

/-! ### The pole-divisor family and constant field extensions (port of S3 `RR_D` to any `K`) -/

section PoleFamilyK

end PoleFamilyK

section ConstantFieldExtensionK

end ConstantFieldExtensionK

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

theorem deg_poleDiv_poly {q : K[X]} (hq : q ≠ 0) :
    (poleDiv (K := K) (incB K F (algebraMap K[X] (Places.Rfin K F) q))).deg =
      ((q.natDegree * finrank K[X] (Places.Rfin K F) : ℕ) : ℤ) := by
  have hf : algebraMap K[X] (Places.Rfin K F) q ≠ 0 :=
    (map_ne_zero_iff _ algebraMap_poly_injective).2 hq
  rw [← finrank_quot_poly hq]
  exact (finrank_quot_of_exactPoleH hf (isInf_poleDiv _) (exactPoleH_poly hq)).symm

section AlgClosed

variable [IsAlgClosed K]

/-- **Sections `∏ (x - c)` over good values.** -/
theorem exists_fib_data : ∃ a : K[X], a ≠ 0 ∧ ∀ Λ : Finset K, (∀ c ∈ Λ, a.eval c ≠ 0) →
    ∃ s : Places.Rfin K F, ∃ Z : Finset (Places.Rfin K F →ₐ[K] K),
      s ≠ 0 ∧ ExactPoleH s (poleDiv (K := K) (incB K F s)) ∧
      (poleDiv (K := K) (incB K F s)).deg = ((Λ.card * finrank K[X] (Places.Rfin K F) : ℕ) : ℤ) ∧
      (∀ φ, φ ∈ Z ↔ φ s = 0) ∧ (∀ φ, φ ∈ Z ↔ φ (xB K F) ∈ Λ) ∧
      Z.card = Λ.card * finrank K[X] (Places.Rfin K F) := by
  obtain ⟨a, ha, h⟩ := exists_fib_card (K := K) (F := F)
  refine ⟨a, ha, fun Λ hΛ => ?_⟩
  set q : K[X] := ∏ c ∈ Λ, (X - C c) with hq
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => X_sub_C_ne_zero c
  have hqdeg : q.natDegree = Λ.card := by
    rw [hq, natDegree_prod _ _ fun c _ => X_sub_C_ne_zero c]
    simp
  have hs0 : algebraMap K[X] (Places.Rfin K F) q ≠ 0 :=
    (map_ne_zero_iff _ algebraMap_poly_injective).2 hq0
  have hzero : ∀ φ : Places.Rfin K F →ₐ[K] K,
      φ (algebraMap K[X] (Places.Rfin K F) q) = 0 ↔ φ (xB K F) ∈ Λ := by
    intro φ
    rw [apply_poly, hq, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hfinΛ : {φ : Places.Rfin K F →ₐ[K] K | φ (xB K F) ∈ Λ}.Finite := by
    have : {φ : Places.Rfin K F →ₐ[K] K | φ (xB K F) ∈ Λ} =
        ⋃ c ∈ Λ, {φ : Places.Rfin K F →ₐ[K] K | φ (xB K F) = c} := by
      ext φ; simp
    rw [this]
    exact Set.Finite.biUnion Λ.finite_toSet fun c hc => (h c (hΛ c hc)).1
  set Z := hfinΛ.toFinset with hZ
  have hmem : ∀ φ, φ ∈ Z ↔ φ (xB K F) ∈ Λ := fun φ => by rw [hZ, Set.Finite.mem_toFinset]; rfl
  refine ⟨algebraMap K[X] (Places.Rfin K F) q, Z, hs0, exactPoleH_poly hq0, ?_, fun φ => by rw [hmem, hzero],
    hmem, ?_⟩
  · rw [deg_poleDiv_poly hq0, hqdeg]
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun φ : Places.Rfin K F →ₐ[K] K => φ (xB K F)) (t := Λ)
      (fun φ hφ => (hmem φ).1 hφ)]
    refine Finset.sum_const_nat fun c hc => ?_
    have hc' := h c (hΛ c hc)
    have e2 : Nat.card {φ : Places.Rfin K F →ₐ[K] K // φ (xB K F) = c} = hc'.1.toFinset.card :=
      Nat.card_eq_card_finite_toFinset hc'.1
    rw [← hc'.2, e2]
    congr 1
    ext φ
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hmem]
    constructor
    · rintro ⟨-, e⟩; exact e
    · intro e; exact ⟨e ▸ hc, e⟩

end AlgClosed

end Fib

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

variable (h : F) [Fact (Transcendental K h)] [FiniteDimensional K⟮h⟯ F] [Algebra.IsSeparable K⟮h⟯ F]

/-- **Generic fibres of the coordinate of `GenF K F h` are reduced.** -/
theorem exists_fib_le_one_gen : ∃ B : Finset K, ∀ μ ∉ B, ∀ R : Place K F,
    R.ord (h - algebraMap K F μ) ≤ 1 := by
  obtain ⟨a, ha, hfib⟩ := exists_fib_card (K := K) (F := GenF K F h)
  refine ⟨a.roots.toFinset, fun μ hμ R => ?_⟩
  have haμ : a.eval μ ≠ 0 := fun e => hμ (Multiset.mem_toFinset.2 ((mem_roots ha).2 e))
  obtain ⟨hfin, hcard⟩ := hfib μ haμ
  have hq0 : (X - C μ : K[X]) ≠ 0 := X_sub_C_ne_zero μ
  have hs0 : algebraMap K[X] (Rfin K (GenF K F h)) (X - C μ) ≠ 0 :=
    (map_ne_zero_iff _ algebraMap_poly_injective).2 hq0
  have hZs : ∀ φ, φ ∈ hfin.toFinset ↔ φ (algebraMap K[X] (Rfin K (GenF K F h)) (X - C μ)) = 0 := by
    intro φ
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, apply_poly φ (X - C μ), eval_sub, eval_X, eval_C, sub_eq_zero]
  have e2 : Nat.card {φ : Rfin K (GenF K F h) →ₐ[K] K // φ (xB K (GenF K F h)) = μ} = hfin.toFinset.card :=
    Nat.card_eq_card_finite_toFinset hfin
  have hcardZ : (hfin.toFinset.card : ℤ) =
      (poleDiv (K := K) (incB K (GenF K F h) (algebraMap K[X] (Rfin K (GenF K F h)) (X - C μ)))).deg := by
    rw [deg_poleDiv_poly hq0, natDegree_X_sub_C, one_mul, ← hcard, e2]
  have hdiv := div_of_card hs0 (isInf_poleDiv _) (exactPoleH_poly hq0) hZs hcardZ
  have key : (genPlace h R).ord (incB K (GenF K F h) (algebraMap K[X] (Rfin K (GenF K F h)) (X - C μ))) ≤ 1 := by
    have e := congrArg (fun D : Places.Divisor K (GenF K F h) => D (genPlace h R)) hdiv
    simp only [PlacesK.div_apply, Finsupp.coe_sub, Pi.sub_apply] at e
    rw [e]
    have h1 := Zdiv_le_one hfin.toFinset (genPlace h R)
    have h2 : 0 ≤ poleDiv (K := K) (incB K (GenF K F h)
        (algebraMap K[X] (Rfin K (GenF K F h)) (X - C μ))) (genPlace h R) := by
      simp only [poleDiv, Finsupp.sup_apply]
      exact le_sup_right
    omega
  rwa [incB_genF, ord_genPlace] at key

end Gen

end FibG

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_SecB =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)

* `card_of_cnt_le_one`: converse of `div_of_card`: if all zeros of `s` are simple, `#Z = deg Hn`.
* `exactPoleH_of_nonpos`: no zeros at infinity gives `ExactPoleH s (poleDiv s)`.
* `ord_inr_prod`: `q(x) = ∏_{c ∈ Λ} (x - c)` has a pole of order `≥ #Λ` at every infinite place.
* `secOf g Λ := g · q_Λ(x)`; **`exists_secOf`**: for `g ≠ 0` with simple zeros, for all large generic `Λ`,
  `secOf g Λ` has exact poles, only simple zeros, and zero set `Z(g) ∪ {x ∈ Λ}`.
* **`exists_secP`**: through every closed point there is such a family of sections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecB

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Sections through the zeros of `g` with exact poles and simple zeros.** -/
theorem exists_secOf {g : Rfin K F} (hg0 : g ≠ 0) (hg1 : ∀ φ, Places.cnt (ptP φ) g ≤ 1) :
    ∃ a : K[X], a ≠ 0 ∧ ∃ N : ℕ, ∀ Λ : Finset K, (∀ c ∈ Λ, a.eval c ≠ 0) → N ≤ Λ.card →
      ExactPoleH (secOf g Λ) (poleDiv (K := K) (incB K F (secOf g Λ))) ∧
        ∀ φ, Places.cnt (ptP φ) (secOf g Λ) ≤ 1 := by
  obtain ⟨a0, ha0, hfib⟩ := exists_fib_data (K := K) (F := F)
  set Zg := (finite_zero hg0).toFinset with hZg
  refine ⟨a0 * ∏ φ ∈ Zg, (X - C (φ (xB K F))), mul_ne_zero ha0 (Finset.prod_ne_zero_iff.2 fun φ _ =>
    X_sub_C_ne_zero _), ∑ Q ∈ (Set.finite_univ (α := HeightOneSpectrum (Rinf K F))).toFinset,
    (Places.ord Q (incB K F g)).toNat, fun Λ hΛ hN => ?_⟩
  have hΛ0 : ∀ c ∈ Λ, a0.eval c ≠ 0 := fun c hc => by
    have h := hΛ c hc
    rw [eval_mul] at h
    exact left_ne_zero_of_mul h
  have hΛg : ∀ c ∈ Λ, ∀ φ : Rfin K F →ₐ[K] K, φ g = 0 → φ (xB K F) ≠ c := fun c hc φ hφ e => by
    have h := hΛ c hc
    rw [eval_mul, eval_prod] at h
    exact h (mul_eq_zero.2 (Or.inr (Finset.prod_eq_zero ((finite_zero hg0).mem_toFinset.2 hφ)
      (by rw [eval_sub, eval_X, eval_C, e, sub_self]))))
  set q : K[X] := ∏ c ∈ Λ, (X - C c) with hq
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => X_sub_C_ne_zero c
  have hsq0 : algebraMap K[X] (Rfin K F) q ≠ 0 := (map_ne_zero_iff _ algebraMap_poly_injective).2 hq0
  obtain ⟨s', Zq, -, -, -, -, hZx, hZc⟩ := hfib Λ hΛ0
  have hZq : ∀ φ, φ ∈ Zq ↔ φ (algebraMap K[X] (Rfin K F) q) = 0 := fun φ => by
    rw [hZx, apply_poly φ q, hq, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hqdeg : q.natDegree = Λ.card := by
    rw [hq, natDegree_prod _ _ fun c _ => X_sub_C_ne_zero c]
    simp
  have hdiv := div_of_card hsq0 (isInf_poleDiv _) (exactPoleH_poly hq0) hZq
    (by rw [deg_poleDiv_poly hq0, hqdeg, hZc])
  have hq1 : ∀ φ, Places.cnt (ptP φ) (algebraMap K[X] (Rfin K F) q) ≤ 1 := fun φ => by
    have e := congrArg (fun D : Places.Divisor K F => D (Sum.inl (ptP φ))) hdiv
    simp only [PlacesK.div_apply, Finsupp.coe_sub, Pi.sub_apply] at e
    have h1 := Zdiv_le_one Zq (Sum.inl (ptP φ) : Place K F)
    have h2 := isInf_poleDiv (K := K) (F := F) (algebraMap K[X] (Rfin K F) q) (ptP φ)
    have h3 := cnt_eq_ord φ hsq0
    rw [h2] at e
    omega
  have hmul : ∀ φ, (Places.cnt (ptP φ) (secOf g Λ) : ℤ) =
      Places.cnt (ptP φ) g + Places.cnt (ptP φ) (algebraMap K[X] (Rfin K F) q) := fun φ => by
    rw [cnt_eq_ord φ (secOf_ne_zero hg0 Λ), cnt_eq_ord φ hg0, cnt_eq_ord φ hsq0, secOf, map_mul]
    exact PlacesK.Place.ord_mul _ (incB_ne_zero hg0) (incB_ne_zero hsq0)
  refine ⟨exactPoleH_of_nonpos fun Q => ?_, fun φ => ?_⟩
  · have h1 := ord_inr_prod (F := F) Q Λ
    have h2 : (Places.ord Q (incB K F g)).toNat ≤ ∑ Q ∈ (Set.finite_univ (α := HeightOneSpectrum (Rinf K F))).toFinset,
        (Places.ord Q (incB K F g)).toNat :=
      Finset.single_le_sum (f := fun Q => (Places.ord Q (incB K F g)).toNat) (fun _ _ => Nat.zero_le _)
        ((Set.Finite.mem_toFinset _).2 (Set.mem_univ Q))
    have h3 := Int.self_le_toNat (Places.ord Q (incB K F g))
    have h4 := PlacesK.ord_mul Q (incB_ne_zero hg0) (incB_ne_zero hsq0)
    rw [secOf, map_mul, h4]
    rw [← hq] at h1
    have h5 : ((Places.ord Q (incB K F g)).toNat : ℤ) ≤ (Λ.card : ℤ) := by exact_mod_cast h2.trans hN
    omega
  · have h := hmul φ
    by_cases hφ : φ g = 0
    · have hq' : Places.cnt (ptP φ) (algebraMap K[X] (Rfin K F) q) = 0 := by
        by_contra hne
        have h0 := (hZq φ).2 (mem_ptP.1 ((cnt_ne_zero_iff _ hsq0).1 hne))
        exact hΛg _ ((hZx φ).1 h0) φ hφ rfl
      have := hg1 φ
      omega
    · have hg' : Places.cnt (ptP φ) g = 0 := by
        by_contra hne
        exact hφ (mem_ptP.1 ((cnt_ne_zero_iff _ hg0).1 hne))
      have := hq1 φ
      omega

end SecB

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicLw =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)

* `cls_mOut`: `[m(a,b)] = [a] + [b] - [Θ]` (`Θ = ThetaD = Hn3 - Hn2 - c0 + c1`), from `div_sec3`, `div_sec2`;
  `card_mBase_L`: inputs of the law are reduced of degree `g`.
* `psiL L y = [supp y] - [Θ]`: additive for the law (`lawData_add`) and (`lawData_rigid` is in `PicLr`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Pt

open Classical

end Pt

section Law

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (L : LawData K F)

/-- `ψ(y) = [supp y] - [Θ]` on `K`-points of `S_g`. -/
noncomputable def psiL (y : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] K) : PicK K F :=
  clsK K F (Zdiv (ptSet y)) - clsK K F (ThetaD L.Dm3 L.Dm2 L.c0 L.c1)

end Law

end RamanujanPetersson.JacComplete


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

theorem isCenter_plc (ψ : chartRing (algebraMap K[X] F X) {c} →ₐ[K] K) : IsCenter (plc c ψ) ψ := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [placeVal_plc]
    exact HeightOneSpectrum.valuation_le_one (K := SynF K F c) _ _
  · rw [placeVal_plc, HeightOneSpectrum.valuation_lt_one_iff_mem (K := SynF K F c), mem_ptP, ptSyn_rfinG]

variable {c}

/-- The center of a `K`-point of `B_A` is the chart-`{c}` center for any `c ∈ A`. -/
theorem isCenter_plc_of_mem [DecidableEq K] {A : Finset K} (hc : c ∈ A)
    (ψ : chartRing (algebraMap K[X] F X) A →ₐ[K] K) :
    IsCenter (plc c (ψ.comp (Subalgebra.inclusion (chartRing_mono _ (Finset.singleton_subset_iff.2 hc))))) ψ :=
  isCenter_extend (Finset.singleton_subset_iff.2 hc) (Finset.mem_singleton_self c) ψ (isCenter_plc c _)

end Center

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

/-- **Place dictionary**: `tpH e'` has the place of `e'`. -/
theorem synPlace_tpH : synPlace c0 (Sum.inl (ptP (tpH c0 e' hx))) = Sum.inl (ptP e') := by
  have hφ : tpH c0 e' hx (algebraMap K[X] (Rfin K F) (X - C c0)) ≠ 0 := by
    rw [tpH_sub]; exact inv_ne_zero hx
  have hv1 := placeVal_uc_eq_one c0 _ hφ
  have hv2 : placeVal (Sum.inl (ptP (tpH c0 e' hx)) : Place K F) (algebraMap K[X] F X - algebraMap K F c0) = 1 := by
    rw [sub_eq_algebraMap, placeVal_ptP_eq_one _ hφ]
  rcases hRc : synPlace c0 (Sum.inl (ptP (tpH c0 e' hx))) with P | Q
  · obtain ⟨φ, rfl⟩ := exists_ptP P
    suffices hφe : φ = e' by rw [hφe]
    have h1 : ∀ b, e' b = 0 → φ b = 0 := fun b hb0 => by
      set y : chartRing (algebraMap K[X] F X) {c0} := (rfinG c0).symm b with hy
      have eb : (b : SynF K F c0) = synEquiv K F c0 (y : F) := by
        rw [hy, ← rfinG_coe, AlgEquiv.apply_symm_apply]
      obtain ⟨n, w, hw⟩ := exists_sub_pow_mul_rfin c0 y.2
      have htw : tpH c0 e' hx w = 0 := by
        rw [tpH_apply, tp_eq c0 e' hx w n b ?_, hb0, zero_div]
        rw [eb, hw, ← mul_assoc, ← mul_pow, uc_mul_sub, one_pow, one_mul]
      have hlt : placeVal (Sum.inl (ptP (tpH c0 e' hx)) : Place K F) (algebraMap (Rfin K F) F w) < 1 := by
        rw [placeVal_inl]
        exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) _ _).2 (mem_ptP.2 htw)
      have heq : placeVal (Sum.inl (ptP (tpH c0 e' hx)) : Place K F) (algebraMap (Rfin K F) F w) =
          placeVal (Sum.inl (ptP (tpH c0 e' hx)) : Place K F) (y : F) := by
        show placeVal _ (w : F) = _
        rw [hw, map_mul, map_pow, hv2, one_pow, one_mul]
      have h2 := placeVal_synPlace c0 (Sum.inl (ptP (tpH c0 e' hx)) : Place K F) (y : F)
      rw [hRc, ← heq, ← eb, placeVal_inl] at h2
      exact mem_ptP.1 ((HeightOneSpectrum.valuation_lt_one_iff_mem (K := SynF K F c0) (ptP φ) b).1 (h2 ▸ hlt))
    refine AlgHom.ext fun b => ?_
    have ht := h1 (b - algebraMap K _ (e' b))
      (by rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at ht
    exact ht
  · exact absurd hRc (not_inr_of_uc c0 _ hv1 Q)

omit hx in
theorem eq_of_tpH_eq {e1 e2 : Rfin K (SynF K F c0) →ₐ[K] K} {h1 : e1 (xS K F c0) ≠ 0} {h2 : e2 (xS K F c0) ≠ 0}
    (h : tpH c0 e1 h1 = tpH c0 e2 h2) : e1 = e2 := by
  have h3 := synPlace_tpH c0 e1 h1
  rw [h, synPlace_tpH] at h3
  exact ptP_injective (Sum.inl_injective h3).symm

section ConvSym

end ConvSym

end AJConv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJCo =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`

`X1 K F = SymX K x 1` (`x = algebraMap K[X] F X`): the charts `Spec Sym¹ B_A` glued (JacSymB).
* `diag1 : B →ₐ Sym¹ B` (the single tensor factor) and its naturality `symMap_diag1`;
* `isReduced_X1`; `plA A θ`, the center of a `K`-point `θ` of `B_A` (`isCenter_plA`, `plA_restrict`);
* `chartAJ P0 A : chart A ⟶ J` (`Rfin (SynF c) ≅ B_{c} ⊆ B_A → Sym¹ B_A`, then `ajChart P0 c`), value `chartAJ_kpt`;
* **`ajX1 P0 : X1 K F ⟶ J`** glued (`JacChunk.glueY`); `ajX1_over`, **`ajX1_apply`**: the value at the closed
  point `colimit.ι A (kpt ψ)` is `ajPt P0 (plA A (ψ.comp diag1))` (class `[Q] - [P0]`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
-- the instance diamonds on the nested localizations need nested synthPending (diagnostics, session 20)
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Diag

end Diag

section AJ1

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem isCenter_plA (A : ChartIdx K) (θ : chartRing (algebraMap K[X] F X) A.1 →ₐ[K] K) :
    IsCenter (plA A θ) θ :=
  isCenter_plc_of_mem A.2.choose_spec θ

end AJ1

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

/-- **Every class in `Pic⁰` is `Σ_{i < g} [t_i] - g • [P0]`** (Riemann's inequality `ℓ(D + g P0) ≥ 1`). -/
theorem exists_eff_rep (P0 : Places.Place K F) {c : PicK K F} (hc : c ∈ Pic0K K F) :
    ∃ t : Fin (genusFK K F) → Places.Place K F,
      c = ∑ i, clsK K F (Finsupp.single (t i) 1) -
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) := by
  obtain ⟨D0, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hD0 : D0.deg = 0 := by rw [← degPicK_clsK]; exact (mem_Pic0K K F).1 hc
  set E : Places.Divisor K F := D0 + Finsupp.single P0 (genusFK K F : ℤ) with hEdef
  have hdE : E.deg = genusFK K F := by
    rw [hEdef, PlacesK.Divisor.deg_add, hD0, deg_single', zero_add]
  have hk := constField_eq_bot' (K := K) (F := F)
  have hell := riemann_inequalityFK' hk E
  have hpos : LFK K F E ≠ ⊥ := by
    intro hb
    have e := ellFK_def (K := K) (F := F) E
    rw [hb, finrank_bot] at e
    rw [hdE, e] at hell
    push_cast at hell
    omega
  obtain ⟨f, hfE, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
  have hD := (mem_LFK hf0).1 hfE
  obtain ⟨t, ht⟩ := exists_sum_single_of_nonneg (genusFK K F) hD
    (by rw [PlacesK.Divisor.deg_add, PlacesK.deg_div hf0, hdE, zero_add])
  refine ⟨t, ?_⟩
  have hadd : ∀ A B : Places.Divisor K F, clsK K F (A + B) = clsK K F A + clsK K F B :=
    fun A B => QuotientAddGroup.mk_add _ A B
  have h1 : clsK K F (PlacesK.div f) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (div_mem_PrincK K F hf0)
  have h2 : clsK K F (∑ i, Finsupp.single (t i) (1 : ℤ)) = ∑ i, clsK K F (Finsupp.single (t i) 1) :=
    map_sum (QuotientAddGroup.mk' (PrincK K F)) _ _
  have h3 : clsK K F (Finsupp.single P0 (genusFK K F : ℤ)) =
      (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) := by
    rw [← Finsupp.smul_single_one]
    exact map_zsmul (QuotientAddGroup.mk' (PrincK K F)) _ _
  have h4 : clsK K F (PlacesK.div f + E) =
      clsK K F D0 + (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) := by
    rw [hadd, h1, zero_add, hEdef, hadd, h3]
  rw [ht, h2] at h4
  rw [h4]
  abel

end AJSurj

end RamanujanPetersson.JacComplete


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

/-- Every place is the center `plc c ψ` of a `K`-point of a one-point chart. -/
theorem exists_plc (Q : Place K F) :
    ∃ c : K, ∃ ψ : chartRing (algebraMap K[X] F X) {c} →ₐ[K] K, plc c ψ = Q := by
  obtain ⟨c, P, hP⟩ := exists_inl Q
  obtain ⟨φ, hφ⟩ := exists_ptP P
  refine ⟨c, φ.comp (rfinG c).toAlgHom, ?_⟩
  have e : ptSyn c (φ.comp (rfinG c).toAlgHom) = φ := by
    ext y
    simp [ptSyn]
  rw [plc, e, hφ, ← hP, Equiv.symm_apply_apply]

end Proper

end RamanujanPetersson.JacComplete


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

variable [IsAlgClosed K]

variable (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

theorem deg_plusE : (plusE a i0).deg = (genusFK K F : ℤ) - 1 := by
  have h : ∀ s : Finset (Fin (genusFK K F)),
      Places.Divisor.deg (∑ i ∈ s, Finsupp.single (Sum.inl (ptP (a i)) : Place K F) (1 : ℤ)) = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Places.Divisor.deg]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, PlacesK.Divisor.deg_add, ih, deg_single_one, Finset.card_insert_of_notMem hj]
      push_cast; ring
  rw [plusE, h, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (i0.pos : 1 ≤ genusFK K F), Nat.cast_one]

end PlusX

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_EtCompact_ParExt =====
section

/-!
# S4-EtCompact, (c) T8: `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`

* **`h1ParEquiv j K hG : H Λ (j_* G) 1 ≃+ H1par (fibRep G) ⊤ (s ↦ inertP1 K j s)`** (T8), with `h1ParEquiv_apply`
  (`= h1Equiv ∘ resPush`).

Chain (split 2026-11-20 for the per-file kernel budget): `ParPush` (`unitPush`, `push_shortExact`,
`resPush_unitPush`) -> `ParT5` (`exists_resPush_eq`) -> `ParHom` (`h1ParHom`, `h1ParHom_bijective`) -> `ParExt`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

theorem h1ParEquiv_apply (e : H Λ ((push j Λ).obj G) 1) :
    (h1ParEquiv j K hG e : CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤) = h1Equiv A K hG (ParInj.resPush j G e) :=
  rfl

end RamanujanPetersson.EtCompact.ParExt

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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (hG : IsLisse Λ G)

/-- **(Sq3) `h1cToH1 (Φ₀ s) = h1ParEquiv (cmp [pbSES s])`.** -/
theorem sq3_relD :
    CurveCoh.h1cToH1 (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) (relD j s K hG) =
      (ParExt.h1ParEquiv j K hG (Hmap Λ (bdSC j G).f 1 (pbSES_shortExact s).extClass) :
        CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤) := by
  rw [ParExt.h1ParEquiv_apply, resPush_cmp_cls, h1Equiv_SU, h1cToH1_relD]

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

/-- `thetaE` matches the geometric subgroups (levels `#𝔽_q` on `K`, `#k'` on `E`). -/
theorem thetaE_mem_pi1geo_iff (σ : Pi1 (Rfin (Kc Fq E) E) E) :
    thetaE Fq K E hE σ ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq) ↔
      σ ∈ pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) :=
  (pi1Congr_mem_pi1geo_iff (maxUnram_rfin Fq K).symm (Fintype.card Fq) (theta Fq[X] K E hE (pi1Kc Fq E σ))).trans
    ((theta_mem_pi1geo_iff Fq[X] K E hE (Fintype.card Fq) (pi1Kc Fq E σ)).trans (pi1Kc_mem_pi1geo_iff Fq E σ))

end ShapE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockE =====
section

/-!
# S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart

For an open `H ≤ π₁(U)` (`U = Spec Rfin`): `exists_E_of_open` gives a finite separable `E ⊆ K_U` with
`range thetaE = H`, every `τ ∈ H` fixing `E` and every point of `K_U` fixed by `H` lying in `E` (Galois
correspondence through `pi1Congr`). `thetaE_isFrobLift_iff` transports Frobenius lifts along `thetaE` at any level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section Val

end Val

section BlockE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- `thetaE` matches Frobenius lifts (any level). -/
theorem thetaE_isFrobLift_iff (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Algebra.IsSeparable K E] (hE : E ≤ maxUnram Fq[X] K) (q : ℕ) (σ : Pi1 (Rfin (Kc Fq E) E) E) :
    IsFrobLift (Rfin Fq K) K q (thetaE Fq K E hE σ) ↔ IsFrobLift (Rfin (Kc Fq E) E) E q σ :=
  (pi1Congr_isFrobLift_iff (maxUnram_rfin Fq K).symm q (theta Fq[X] K E hE (pi1Kc Fq E σ))).trans
    ((theta_isFrobLift_iff Fq[X] K E hE q (pi1Kc Fq E σ)).trans (pi1Kc_isFrobLift_iff Fq E q σ))

end BlockE

section FixGen

end FixGen

section CongrGen

end CongrGen

section EOpen

end EOpen

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockE2 =====
section

/-!
# S4-Lefschetz, L3d3b part 2: the constant field and the Frobenius of the block cover `E`

For an open `H ≤ π₁(U)` with cover `E` (`exists_E_of_open`) containing `g` with `g⁻¹ x = x^(q^m)` on constants,
fixing every `y` with `y^(q^m) = y`, and a primitive `(q^m - 1)`-th root of unity in `K_U`:
`card_Kc_block`: the full constant field of `E` has `q^m` elements; `exists_frobE`: `g⁻¹ = thetaE σ` for a
Frobenius lift `σ` of `E` over its constant field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section BlockE2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

/-- **The Frobenius of the block cover**: `g⁻¹ = thetaE σ` with `σ` a Frobenius lift of `E` over `k'_E`. -/
theorem exists_frobE (H : Subgroup (Pi1 (Rfin Fq K) K))
    (hrange : ∀ τ, τ ∈ (thetaE Fq K E hE).range ↔ τ ∈ H)
    {g : Pi1 (Rfin Fq K) K} (hgH : g ∈ H) {m : ℕ} (hm : 0 < m)
    (hg : ∀ x : maxUnram (Rfin Fq K) K, IsConst (Fintype.card Fq) x → g⁻¹ x = x ^ (Fintype.card Fq ^ m))
    (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) :
    ∃ σ : Pi1 (Rfin (Kc Fq E) E) E, thetaE Fq K E hE σ = g⁻¹ ∧
      IsFrobLift (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) σ := by
  obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.1 ((hrange g⁻¹).2 (H.inv_mem hgH))
  refine ⟨σ, hσ, ?_⟩
  rw [← thetaE_isFrobLift_iff Fq K E hE, hσ, hcard]
  exact fun x hx => hg x ((isConst_pow_iff (Fintype.card Fq) hm x).1 hx)

end BlockE2

end

end Lefschetz
end RamanujanPetersson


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

variable (hEL : E ≤ L) [FiniteDimensional K L] [IsGalois K L]

variable (hE : E ≤ maxUnram Fq[X] K) (hLU : L ≤ maxUnram (Rfin Fq K) K)
variable {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
variable {m : ℕ} (hm : 0 < m) [NeZero ((Fintype.card Fq ^ m) ^ Fintype.card Gf - 1)]

include hm in
/-- `hRpΓ`: geometric `y` satisfy the normalization `Rp`. -/
theorem hRpG_ptE {n : ℕ} (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) (hmn : m ∣ n)
    (hQ : 1 < p ^ (e * n)) {Ω : Type} [Field Ω] (ιS : kStar (Rfin Fq K) K hq n →+* Ω)
    (w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω) (hwι : ∀ x, w (incStar (Rfin Fq K) K hq n hQ x) = ιS x)
    (y : Pi1 (Rfin Fq K) K) (hy : y ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq)) (c : Kc Fq E) :
    ptResE Fq hEL Ω (w.comp (jPt (Rfin Fq K) K hLU)) (resPt (Rfin Fq K) K hLU y) (kappaE Fq hEL c) =
      ιS (toStar Fq hq (hEL.trans hLU) hcard hmn c) := by
  show w (jPt (Rfin Fq K) K hLU (resPt (Rfin Fq K) K hLU y •
      algebraMap (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) (kappaE Fq hEL c))) = _
  have hv : resPt (Rfin Fq K) K hLU y •
      algebraMap (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) (kappaE Fq hEL c) =
        algebraMap (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) (kappaE Fq hEL c) := by
    apply Subtype.ext
    apply Subtype.ext
    show ((resPt (Rfin Fq K) K hLU y (((kappaE Fq hEL c : integralClosure (Rfin Fq K) L) : L)) : L) :
      AlgebraicClosure K) = ((c : E) : AlgebraicClosure K)
    have h1 : IntermediateField.inclusion hLU (((kappaE Fq hEL c : integralClosure (Rfin Fq K) L) : L)) =
        kcInc Fq (hEL.trans hLU) c := Subtype.ext rfl
    rw [resPt_apply, h1, (mem_pi1geo _ _ _ y).1 hy _ (isConst_kcInc Fq (hEL.trans hLU) hm hcard c), kcInc_val]
  rw [hv, jPt_kappaE Fq hq hEL hLU hcard hmn hQ c, hwι]

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CoverLef =====
section

/-!
# S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`

For a finite separable `E/K` inside `K_U` with full constant field `k' = Kc Fq E`, an ambient `G' = H·Γ`
(`H = range thetaE`) and a Frobenius lift `φ` of `E` over `k'`:
`Tr(F^m | H²_c(Γ ∩ G'; Ind_H^{G'} Λ)) - Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ)) = #(Spec R_E)(𝔽_{q'^m})`,
with `F` the Frobenius at `thetaE φ⁻¹` (true boundary data of `U`) and `χ = #k'` on `H²_c`.

* `hlq_Kc`: `l ∤ q ⇒ l ∤ #k'`; `exists_cosetReps_E`; `trH2Sub` (the `H²_c` trace on the `G'` side);
* **`lefschetz_cover`** (CP4 on `E` + `trace_cover_sub` + `trace_frobH2c_ind`), stated with `trH2Sub` /
  `trH1Sub` (the olean export step folds over every public theorem type: keep them small).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section CoverLef

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

set_option synthInstance.maxHeartbeats 400000 in
/-- `Tr(F^m | H²_c(Γ ∩ G'; Ind_H^{G'} Λ))` (`H = range thetaE`), Frobenius at `thetaE ψ`, twist `χ`. -/
def trH2Sub (N : ℕ) {G' : Subgroup (Pi1 (Rfin Fq K) K)} (hH : (thetaE Fq K E hE).range ≤ G')
    (ψ : Pi1 (Rfin (Kc Fq E) E) E) (χ : ZMod N) (m : ℕ) : ZMod N :=
  LinearMap.trace (ZMod N) _ (frobH2c (pushRep ((thetaE Fq K E hE).range.subgroupOf G')
      ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
        (downH (thetaE Fq K E hE).range G')))
      (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) G')
      ((upH hH (rangeElt (thetaE Fq K E hE) ψ) : (thetaE Fq K E hE).range.subgroupOf G') : G') χ ^ m)

end CoverLef

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResAsm2 =====
section

/-!
# S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart

Continues `Def_RP_Cone_ResAsm` (split for build time). With `τ t` the normalised generators of
`exists_norm_tau_fin` at the cover points `cosQA t`:

* `locGen_base`, `normAll_base`: the base-point data `σ s := τ (cosB s)`.
* `yconj_chi`: `χ (x_t σ x_t⁻¹) = χ (τ t)`; `yconj_exist`: existence at the conjugates.
* **`exists_resDat`**: under `PicDivX`, a `ResDat π π₁^geo I N (CosT π π₁^geo I)` (the input of `ResDat.toResHyp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

section Tau

variable {Gf : Type} [Group Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf) {S : Type}
  (P : S → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
  (hP : ∀ s, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (P s))
  (I : S → Subgroup (Pi1 (Places.Rfin Fq F) F)) (hI : ∀ s, I s = Inert (P s))
  (τ : ∀ t : CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I,
    Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t))

include hq he hP hI in
set_option maxHeartbeats 800000 in
/-- The conjugate `y t = x_t σ x_t⁻¹` and `τ t` have the same `χ`-value. -/
theorem yconj_chi {N : ℕ} [NeZero N] {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    (hζNg : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), σ ζN = ζN)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup) {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hn : ∀ t, NormAll p e hζN M (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)
      (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)) (τ t) k₀)
    (χ : ↥(pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ π.ker) → ZMod N) (hχc : IsLocallyConstant χ)
    (hχ : ∀ a b, χ (a * b) = χ a + χ b) (t : CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I) :
    χ ⟨_, yconj_mem π _ I P τ hI (ile_S3 hq he P hP I hI) t⟩ =
      χ ⟨τ t, jt_le π _ I P (fun _ hQ => inertia_le_geo_S3 hq he hQ) hP t (τ t).2⟩ := by
  have h1 := normAll_conj hq he hζN hM hMU (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I t.1))
    (ile_S3 hq he P hP I hI t.1 (tau_base_I π _ I P τ hI t.1)) ((hπM _).1 (tau_base_ker π _ I P τ t.1))
    (hζNg _ (cosX_mem t)) (yconj_memJ π _ I P τ hI t) (normAll_base π P I τ hζN hn t.1)
  exact chi_eq_of_norm hq he hζN hM hMU _ (fun σ hσ => hζNg σ (Subgroup.mem_inf.1 hσ).1) (memΓH_S3 hMU hπM)
    (cosQA_bdry π _ I P hP t) (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t))
    (jt_le π _ I P (fun _ hQ => inertia_le_geo_S3 hq he hQ) hP t) ⟨_, yconj_memJ π _ I P τ hI t⟩ (τ t)
    hk₀ hk₀ h1 (hn t) χ hχc hχ

end Tau

end S3

end

end Residue
end RamanujanPetersson


end


