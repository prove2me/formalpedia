-- Prove2me | Definitions.hex_22.hex_00.Def_RPLib_FX_Lisse2D_075
-- name    : RPLib_FX_Lisse2D_075
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:42:32.597343+00:00
-- url     : https://prove2.me/theorems/220090bc-eeac-5940-8893-4fb7f24ef272
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 075
-- statement:
--   File 075 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
--   * `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
--   * `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
--   * `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
--   * `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
--   * `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
--   * `S4.Def_RP_CP4a_Main`: S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)
--   * `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
--   * `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_JacLaw_Assoc`: S4-JacLaw, file O8e: associativity of the law
--   * `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
--   * `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
--   * `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
--   * `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
--   * `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
--   * `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
--   * `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
--   * `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
--   * `S4.Def_RP_JacSymB_Reg`: S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)
--   * `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Cone_H2`: S4-PD (4): the cone's `H²` is `H²_c = M_Γ`, with Frobenius
--   * `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
--   * `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
--   * `S4.Def_RP_Cone_TwS3`: S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data
--   * `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
--   * `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
--   * `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
--   * `S4.Def_RP_GOS_C_SWB`: S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor
--   * `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
--   * `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
--   * `S4.Def_RP_GOS_C_GOSI`: S4-GOS-C, part GOSI: the integer Grothendieck-Ogg-Shafarevich identity on the concrete cover
--   * `S4.Def_RP_GOS_C_SWS`: S4-GOS-C, part SWS: the Swan conductors at conjugate places agree
--   * `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_7f.hex_0f.Def_RPLib_FX_Lisse2D_071
import Definitions.hex_3c.hex_cb.Def_RPLib_FX_Lisse2D_072
import Definitions.hex_b4.hex_88.Def_RPLib_FX_Lisse2D_073
import Definitions.hex_8e.hex_63.Def_RPLib_FX_Lisse2D_074

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 075

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
* `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
* `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_EtCompact_StkEq`: S4-EtCompact (b2) assembly: `(j_* G)_t̄ ≃ M^{II}`
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
* `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
* `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
* `S4.Def_RP_Kummer_PicA`: S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`
* `S4.Def_RP_CP4a_Main`: S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)
* `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
* `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacRRFam_H`: Riemann-Roch over an arbitrary field, part H: the Riemann input and Riemann-Roch for function fields
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_JacLaw_Assoc`: S4-JacLaw, file O8e: associativity of the law
* `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
* `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
* `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
* `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
* `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
* `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
* `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
* `S4.Def_RP_IntersectB_Pen8`: S4-IntersectB, file Pen8: the pencil for generic translates (L34, B4)
* `S4.Def_RP_JacSymB_Reg`: S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)
* `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Cone_H2`: S4-PD (4): the cone's `H²` is `H²_c = M_Γ`, with Frobenius
* `S4.Def_RP_Lefschetz_H2Tot`: S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius
* `S4.Def_RP_Lefschetz_AGTrace`: S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`
* `S4.Def_RP_Cone_TwS3`: S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data
* `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
* `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
* `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
* `S4.Def_RP_GOS_C_SWB`: S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor
* `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
* `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
* `S4.Def_RP_GOS_C_GOSI`: S4-GOS-C, part GOSI: the integer Grothendieck-Ogg-Shafarevich identity on the concrete cover
* `S4.Def_RP_GOS_C_SWS`: S4-GOS-C, part SWS: the Swan conductors at conjugate places agree
* `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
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

theorem defect_le_gamma (hd : d.Axioms) (D : ι →₀ ℤ) : d.degD D - d.ell D ≤ d.gamma :=
  le_csSup (bddAbove_defect hd) ⟨D, rfl⟩

theorem exists_gamma (hd : d.Axioms) : ∃ D0 : ι →₀ ℤ, d.degD D0 - d.ell D0 = d.gamma :=
  Int.csSup_mem (Set.range_nonempty _) (bddAbove_defect hd)

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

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

/-! ### Norm bridge -/

/-- The product formula, split into the finite and the infinite places. -/
theorem degS_fin_add_degS_inf {f : F} (hf : f ≠ 0) :
    degS Fq (divS (Rfin Fq F) f) + degS Fq (divS (Rinf Fq F) f) = 0 := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (Rfin Fq F) f
  obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective (Rinf Fq F) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hf hab.symm
  have hc0 : c ≠ 0 := by rintro rfl; simp at hcd; exact hf hcd.symm
  have inj1 := IsFractionRing.injective (Rfin Fq F) F
  have inj2 := IsFractionRing.injective (Rinf Fq F) F
  have ha' : algebraMap (Rfin Fq F) F a ≠ 0 := (map_ne_zero_iff _ inj1).mpr ha0
  have hb' : algebraMap (Rfin Fq F) F b ≠ 0 := (map_ne_zero_iff _ inj1).mpr hb0
  have hc' : algebraMap (Rinf Fq F) F c ≠ 0 := (map_ne_zero_iff _ inj2).mpr hc0
  have hd' : algebraMap (Rinf Fq F) F d ≠ 0 := (map_ne_zero_iff _ inj2).mpr hd0
  have e1 : Algebra.norm (RatFunc Fq) f * Algebra.norm (RatFunc Fq) (algebraMap (Rfin Fq F) F b) =
      Algebra.norm (RatFunc Fq) (algebraMap (Rfin Fq F) F a) := by
    rw [← map_mul, ← hab, div_mul_cancel₀ _ hb']
  have e2 : Algebra.norm (RatFunc Fq) f * Algebra.norm (RatFunc Fq) (algebraMap (Rinf Fq F) F d) =
      Algebra.norm (RatFunc Fq) (algebraMap (Rinf Fq F) F c) := by
    rw [← map_mul, ← hcd, div_mul_cancel₀ _ hd']
  have nf : Algebra.norm (RatFunc Fq) f ≠ 0 := Algebra.norm_ne_zero_iff.mpr hf
  have nb : Algebra.norm (RatFunc Fq) (algebraMap (Rfin Fq F) F b) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb'
  have nd : Algebra.norm (RatFunc Fq) (algebraMap (Rinf Fq F) F d) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hd'
  have i1 := congrArg RatFunc.intDegree e1
  have i2 := congrArg RatFunc.intDegree e2
  rw [RatFunc.intDegree_mul nf nb] at i1
  rw [RatFunc.intDegree_mul nf nd] at i2
  have p1 : degS Fq (divS (Rfin Fq F) f) =
      (Algebra.norm (RatFunc Fq) (algebraMap (Rfin Fq F) F a)).intDegree -
        (Algebra.norm (RatFunc Fq) (algebraMap (Rfin Fq F) F b)).intDegree := by
    rw [← hab, divS_div ha' hb', degS_sub, degS_fin Fq F ha0, degS_fin Fq F hb0]
  have p2 : degS Fq (divS (Rinf Fq F) f) =
      -(Algebra.norm (RatFunc Fq) (algebraMap (Rinf Fq F) F c)).intDegree +
        (Algebra.norm (RatFunc Fq) (algebraMap (Rinf Fq F) F d)).intDegree := by
    rw [← hcd, divS_div hc' hd', degS_sub, degS_inf Fq F hc0, degS_inf Fq F hd0]; ring
  rw [p1, p2]
  omega

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

end ConstantField

/-! ## 7. Places of bounded degree; points with values in finite extensions of `Fq` -/

section FiniteFields

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- An `Fq`-embedding of fields divides the degrees. -/
theorem finrank_dvd_of_algHom_field {K L : Type*} [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
    [Module.Finite Fq L] (φ : K →ₐ[Fq] L) : finrank Fq K ∣ finrank Fq L := by
  letI : Algebra K L := φ.toRingHom.toAlgebra
  have : IsScalarTower Fq K L := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite Fq K L
  have : Module.Finite Fq K :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom Fq K L).toLinearMap (algebraMap K L).injective
  exact Dvd.intro _ (Module.finrank_mul_finrank Fq K L)

theorem card_algHom_eq_zero {K L : Type*} [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
    [Module.Finite Fq L] (h : ¬ finrank Fq K ∣ finrank Fq L) : Nat.card (K →ₐ[Fq] L) = 0 := by
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun φ => h (finrank_dvd_of_algHom_field Fq φ)⟩

theorem finite_algHom {A B : Type*} [Ring A] [Ring B] [Algebra Fq A] [Algebra Fq B] [Finite A] [Finite B] :
    Finite (A →ₐ[Fq] B) :=
  Finite.of_injective _ DFunLike.coe_injective

end FiniteFields

section PointCount

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra Fq S] [FiniteQuot S]

/-- Places of a fixed degree are finite in number, as soon as some `t ∈ S` is not a root of any
`T ^ N - T` (`N ≥ 2`): a place of degree `d` contains `t ^ (q ^ d) - t`. -/
theorem finite_deg_eq_of {t : S} (ht : ∀ N : ℕ, 2 ≤ N → t ^ N ≠ t) (d : ℕ) :
    {P : HeightOneSpectrum S | deg Fq P = d}.Finite := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · convert Set.finite_empty
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => (deg_pos Fq P).ne' (h.trans hd)
  set N := Fintype.card Fq ^ d with hNdef
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hN : 2 ≤ N := hq.trans (Nat.le_self_pow hd.ne' _)
  have h0 : t ^ N - t ≠ 0 := sub_ne_zero.mpr (ht N hN)
  have hI : Ideal.span {t ^ N - t} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hI).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
    sub_eq_zero]
  have := P.isMaximal
  letI : Field (S ⧸ P.asIdeal) := Ideal.Quotient.field _
  letI : Fintype (S ⧸ P.asIdeal) := Fintype.ofFinite _
  have hc : Fintype.card (S ⧸ P.asIdeal) = N := by
    rw [← Nat.card_eq_fintype_card, card_residue_eq Fq P, hP]
  rw [← hc]
  exact FiniteField.pow_card _

theorem finite_deg_dvd_of {t : S} (ht : ∀ N : ℕ, 2 ≤ N → t ^ N ≠ t) {m : ℕ} (hm : m ≠ 0) :
    {P : HeightOneSpectrum S | deg Fq P ∣ m}.Finite :=
  (m.divisors.finite_toSet.biUnion fun d _ => finite_deg_eq_of Fq ht d).subset fun P hP =>
    Set.mem_biUnion (Nat.mem_divisors.mpr ⟨hP, hm⟩) rfl

variable [Infinite S] (L : Type*) [Field L] [Algebra Fq L] [Finite L]

theorem ker_ne_bot (φ : S →ₐ[Fq] L) : RingHom.ker φ ≠ ⊥ := by
  intro h
  have hinj : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot φ).mpr h
  have := Finite.of_injective φ hinj
  exact _root_.not_finite S

/-- The place cut out by an `L`-valued point. -/
def kerPlace (φ : S →ₐ[Fq] L) : HeightOneSpectrum S :=
  ⟨RingHom.ker φ, RingHom.ker_isPrime φ, ker_ne_bot Fq L φ⟩

/-- The `L`-valued points with kernel `P` are the `Fq`-embeddings of the residue field at `P`. -/
def fiberEquiv (P : HeightOneSpectrum S) :
    {φ : S →ₐ[Fq] L // kerPlace Fq L φ = P} ≃ (S ⧸ P.asIdeal →ₐ[Fq] L) where
  toFun φ := Ideal.Quotient.liftₐ P.asIdeal φ.1 (fun a ha => by
    rw [← φ.2] at ha
    exact RingHom.mem_ker.mp ha)
  invFun ψ := ⟨ψ.comp (Ideal.Quotient.mkₐ Fq P.asIdeal), by
    have := P.isMaximal
    letI : Field (S ⧸ P.asIdeal) := Ideal.Quotient.field _
    have hinj : Function.Injective ψ := ψ.toRingHom.injective
    apply HeightOneSpectrum.ext
    ext a
    change a ∈ RingHom.ker (ψ.comp (Ideal.Quotient.mkₐ Fq P.asIdeal)) ↔ a ∈ P.asIdeal
    rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_eq_zero_iff ψ hinj,
      Ideal.Quotient.eq_zero_iff_mem]⟩
  left_inv φ := Subtype.ext (AlgHom.ext fun _ => rfl)
  right_inv ψ := Ideal.Quotient.algHom_ext Fq (AlgHom.ext fun _ => rfl)

end PointCount

section FunctionFieldCount

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem X_pow_ne_self {N : ℕ} (hN : 2 ≤ N) :
    (algebraMap Fq[X] (Rfin Fq F) X) ^ N ≠ algebraMap Fq[X] (Rfin Fq F) X := by
  rw [← map_pow, Ne, (FunctionField.ringOfIntegers.algebraMap_injective Fq F).eq_iff]
  intro h
  have := congrArg natDegree h
  rw [natDegree_X_pow, natDegree_X] at this
  omega

theorem piInf_pow_ne_self {N : ℕ} (hN : 2 ≤ N) :
    (algebraMap (Oinf Fq) (Rinf Fq F) (piInf Fq)) ^ N ≠ algebraMap (Oinf Fq) (Rinf Fq F) (piInf Fq) := by
  rw [← map_pow, Ne, (algebraMap_Oinf_Rinf_injective Fq F).eq_iff]
  intro h
  have h2 := congrArg (fun z : Oinf Fq => RatFunc.intDegree (z : RatFunc Fq)) h
  simp only [SubmonoidClass.coe_pow, coe_piInf, one_div, inv_pow] at h2
  rw [RatFunc.intDegree_inv, RatFunc.intDegree_inv, ← RatFunc.algebraMap_X, ← map_pow,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_X_pow, natDegree_X] at h2
  omega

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

/-- An `Fq[X]`-basis of the ring of integers `Rfin` (an integral basis). -/
noncomputable def bas : Module.Basis (Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F)) Fq[X]
    (Places.Rfin Fq F) :=
  Module.Free.chooseBasis Fq[X] (Places.Rfin Fq F)

variable {Fq F}

theorem ffv_xF_inl (P : HeightOneSpectrum (Places.Rfin Fq F)) :
    ffv Fq F (Sum.inl P) (xF Fq F) ≤ 1 := by
  show P.valuation F (algebraMap Fq[X] F X) ≤ 1
  rw [IsScalarTower.algebraMap_apply Fq[X] (Places.Rfin Fq F) F]
  exact P.valuation_le_one _

theorem one_le_ffv_xF_inr (P : HeightOneSpectrum (Places.Rinf Fq F)) :
    1 ≤ ffv Fq F (Sum.inr P) (xF Fq F) := by
  have h : P.valuation F (xF Fq F)⁻¹ ≤ 1 := by rw [xF_inv_eq]; exact P.valuation_le_one _
  have hv : P.valuation F (xF Fq F) ≠ 0 := (Valuation.ne_zero_iff _).2 xF_ne_zero
  rw [map_inv₀] at h
  show 1 ≤ P.valuation F (xF Fq F)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, P.valuation F (xF Fq F) = exp k := ⟨_, (exp_log hv).symm⟩
  rw [hk, ← exp_neg, show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp] at h
  rw [hk, show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp]; omega

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S3.SB_Transport =====
section

/-!
# Transport of places along automorphisms of a function field (obligation O1)

`σ : F ≃ₐ[RatFunc Fq] F` restricts to ring automorphisms of `Rfin` and `Rinf`, hence permutes the
places (`placeMap σ`), preserving degrees and valuations: `v_{σ P} (σ f) = v_P f`. These are the
hypotheses `hτ`, `hπ` of `twisted_stepanov` (SB_Core) for `τ = σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem ffv_placeMap (σ : F ≃ₐ[RatFunc Fq] F) (P : Places.Place Fq F) (f : F) :
    ffv Fq F (placeMap σ P) (σ f) = ffv Fq F P f := by
  rcases P with P | P
  · exact valuation_equiv (finEquiv σ) (σ : F →+* F) (fun r => rfl) P f
  · exact valuation_equiv (S := Places.Rinf Fq F) (infEquiv σ) (σ : F →+* F) (fun r => rfl) P f

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_GalC =====
section

/-!
# S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`, group `G`, `Hs = Gal(E/F)` as the fixing subgroup of `ι F`):
* `constRes : G →* Aut(k'/Fq)` (restriction to the constant field `k'` of `E`) has range of size `ℓ0 = [k' : Fq]`
  (`card_gal_eq : |G| = ℓ0 |ker|`), and `|Hs| ≤ ℓ0 |Hs ⊓ ker|`;
* the `F`-side count `Σ_{h ∈ Hs} N(h) ≤ |Hs| · N_m(F)` and the `K`-side count `|G| q ^ m ≤ Σ_{g ∈ G} N(g)`;
* `lower_bound_core`: `q ^ m ≤ N_m(F) + |G| (2 g_E + 1) q ^ (m/2)` when `q ^ m = Q0 ^ 2` is large and `E` has a
  place of degree `ℓ0`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (Fq) in
/-- `ι : F → E` on the rings of finite integers. -/
noncomputable def finMap (ι : F →ₐ[RatFunc Fq] E) : Places.Rfin Fq F →ₐ[Fq[X]] Places.Rfin Fq E :=
  (ι.restrictScalars Fq[X]).mapIntegralClosure

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- `F`-side count: `Σ_{h ∈ Gal(E/F)} N(h) ≤ |Gal(E/F)| · #{w : Rfin F → L, Frob-fixed}`. -/
theorem sum_twisted_H_le [IsGalois (RatFunc Fq) E] (ι : F →ₐ[RatFunc Fq] E)
    [Fintype (Places.Rfin Fq E →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq E →ₐ[Fq] L)]
    [Fintype (Places.Rfin Fq F →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq F →ₐ[Fq] L)]
    [Fintype (E ≃ₐ[RatFunc Fq] E)] [DecidablePred (· ∈ ι.fieldRange.fixingSubgroup)] (φ : L →ₐ[Fq] L) :
    ∑ g ∈ Finset.univ.filter (· ∈ ι.fieldRange.fixingSubgroup),
      (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card ≤
    (Finset.univ.filter (· ∈ ι.fieldRange.fixingSubgroup)).card *
      (Finset.univ.filter fun w : Places.Rfin Fq F →ₐ[Fq] L => φ.comp w = w).card := by
  classical
  letI : Algebra (Places.Rfin Fq F) (Places.Rfin Fq E) := (finMap Fq ι).toRingHom.toAlgebra
  haveI : IsScalarTower Fq (Places.Rfin Fq F) (Places.Rfin Fq E) :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
      change algebraMap Fq E c = ι (algebraMap Fq F c)
      exact ((ι.restrictScalars Fq).commutes c).symm)
  haveI : SMulCommClass ι.fieldRange.fixingSubgroup (Places.Rfin Fq F) (Places.Rfin Fq E) := ⟨fun h a b => Subtype.ext (by
    change (h : E ≃ₐ[RatFunc Fq] E) (ι a * b) = ι a * (h : E ≃ₐ[RatFunc Fq] E) b
    rw [map_mul, (IntermediateField.mem_fixingSubgroup_iff _ _).mp h.2 _ (ι.mem_fieldRange.mpr ⟨a, rfl⟩)])⟩
  haveI : Algebra.IsInvariant (Places.Rfin Fq F) (Places.Rfin Fq E) ι.fieldRange.fixingSubgroup := ⟨fun b hb => by
    have hfix : ∀ h ∈ ι.fieldRange.fixingSubgroup, h (b : E) = b := fun h hh => congrArg Subtype.val (hb ⟨h, hh⟩)
    have hmem : (b : E) ∈ ι.fieldRange := by
      rw [← IsGalois.fixedField_fixingSubgroup ι.fieldRange]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr hfix
    obtain ⟨a, ha⟩ := ι.mem_fieldRange.mp hmem
    have hint : IsIntegral Fq[X] a := by
      have hb2 : IsIntegral Fq[X] (b : E) := b.2
      rw [← ha] at hb2
      exact (isIntegral_algHom_iff (ι.restrictScalars Fq[X])
        (RingHom.injective (ι.restrictScalars Fq[X]).toRingHom)).mp hb2
    exact ⟨⟨a, hint⟩, Subtype.ext ha⟩⟩
  have hsum := sum_card_twisted_eq (G := ι.fieldRange.fixingSubgroup) (A := Places.Rfin Fq F) (B := Places.Rfin Fq E) φ
  have hconv : ∑ g ∈ Finset.univ.filter (· ∈ ι.fieldRange.fixingSubgroup),
      (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card =
      ∑ h : ι.fieldRange.fixingSubgroup, (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y h = φ.comp y).card :=
    Finset.sum_subtype _ (fun g => by simp) _
  rw [hconv, hsum]
  calc _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Places.Rfin Fq F →ₐ[Fq] L => φ.comp z = z), Fintype.card ι.fieldRange.fixingSubgroup :=
        Finset.sum_le_sum fun z _ => by split_ifs <;> simp
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm, Fintype.card_subtype]

theorem frob_pow_apply (m : ℕ) (x : L) :
    (FiniteField.frobeniusAlgHom Fq L ^ m) x = x ^ (Fintype.card Fq ^ m) := by
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- `K`-side count: every Frobenius-fixed point of `Fq[X]` lifts to `Rfin E`, so `|G| q ^ m ≤ Σ_g N(g)`. -/
theorem card_gal_mul_le_sum [IsGalois (RatFunc Fq) E]
    [Fintype (Places.Rfin Fq E →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq E →ₐ[Fq] L)]
    [Fintype (E ≃ₐ[RatFunc Fq] E)] (p : ℕ) [Fact p.Prime] [CharP Fq p] (m : ℕ) (hm : m ≠ 0)
    (hL : m * (finrank Fq[X] (Places.Rfin Fq E)).factorial ∣ finrank Fq L)
    (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m)) :
    Fintype.card (E ≃ₐ[RatFunc Fq] E) * Fintype.card Fq ^ m ≤
      ∑ g : E ≃ₐ[RatFunc Fq] E,
        (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card := by
  classical
  haveI := isInvariant_poly (Fq := Fq) (E := E)
  haveI : Finite (Fq[X] →ₐ[Fq] L) :=
    Finite.of_injective (fun z : Fq[X] →ₐ[Fq] L => z X) fun z z' h => Polynomial.algHom_ext h
  letI : Fintype (Fq[X] →ₐ[Fq] L) := Fintype.ofFinite _
  rw [sum_card_twisted_eq (A := Fq[X]) φ]
  have hdvd : m ∣ finrank Fq L := (Dvd.intro _ rfl).trans hL
  calc Fintype.card (E ≃ₐ[RatFunc Fq] E) * Fintype.card Fq ^ m
      ≤ Fintype.card (E ≃ₐ[RatFunc Fq] E) * (Finset.univ.filter fun z : Fq[X] →ₐ[Fq] L => φ.comp z = z).card :=
        Nat.mul_le_mul_left _ (card_fixed_poly_ge p m hm hdvd φ hφ)
    _ = ∑ z ∈ Finset.univ.filter (fun z : Fq[X] →ₐ[Fq] L => φ.comp z = z), Fintype.card (E ≃ₐ[RatFunc Fq] E) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = _ := Finset.sum_congr rfl fun z hz => by
        rw [if_pos]
        rw [Finset.mem_filter] at hz
        have hz' : ∀ r, z r ^ (Fintype.card Fq ^ m) = z r := fun r => by
          rw [← hφ]
          exact congrArg (fun u : Fq[X] →ₐ[Fq] L => u r) hz.2
        obtain ⟨y, hy⟩ := exists_lift (R := Fq[X]) (S := Places.Rfin Fq E)
          (FunctionField.ringOfIntegers.algebraMap_injective Fq E) m z hz' hL
        exact ⟨y, hy⟩

end FF

end RamanujanPetersson.ZetaSB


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

theorem term_le_deg {D : Divisor Fq F} (hD : 0 ≤ D) (P : Place Fq F) :
    D P * (P.deg : ℤ) ≤ Divisor.deg D := by
  classical
  rw [deg_eq_sum_of_subset D (Finset.subset_insert P D.support)]
  exact Finset.single_le_sum (f := fun Q => D Q * (Q.deg : ℤ))
    (fun Q _ => mul_nonneg (nonneg_apply hD Q) (Nat.cast_nonneg _)) (Finset.mem_insert_self P _)

theorem apply_le_deg {D : Divisor Fq F} (hD : 0 ≤ D) (P : Place Fq F) : D P ≤ Divisor.deg D := by
  have h1 := term_le_deg hD P
  have h2 : (1 : ℤ) ≤ P.deg := by exact_mod_cast P.deg_pos
  nlinarith [nonneg_apply hD P]

theorem deg_le_of_apply_ne {D : Divisor Fq F} (hD : 0 ≤ D) {P : Place Fq F} (hP : D P ≠ 0) :
    (P.deg : ℤ) ≤ Divisor.deg D := by
  have h1 := term_le_deg hD P
  have h2 : 1 ≤ D P := by have := nonneg_apply hD P; omega
  nlinarith [Nat.cast_nonneg (α := ℤ) P.deg]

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

theorem delta_mem : 0 < delta Fq F ∧ ∃ D : Divisor Fq F, Divisor.deg D = delta Fq F :=
  Nat.sInf_mem (exists_pos_deg Fq F)

theorem delta_pos : 0 < delta Fq F := (delta_mem Fq F).1

theorem delta_dvd_deg (D : Divisor Fq F) : (delta Fq F : ℤ) ∣ Divisor.deg D := by
  obtain ⟨hδ, D0, hD0⟩ := delta_mem Fq F
  have hδ' : (0 : ℤ) < delta Fq F := by exact_mod_cast hδ
  apply Int.dvd_of_emod_eq_zero
  have h0 := Int.emod_nonneg (Divisor.deg D) hδ'.ne'
  have h1 := Int.emod_lt_of_pos (Divisor.deg D) hδ'
  have h2 := Int.emod_add_ediv_mul (Divisor.deg D) (delta Fq F)
  have hE : Divisor.deg (D - (Divisor.deg D / delta Fq F) • D0) = Divisor.deg D % delta Fq F := by
    rw [Divisor.deg_sub, deg_zsmul, hD0]
    linarith
  generalize Divisor.deg D % (delta Fq F : ℤ) = r at h0 h1 hE ⊢
  by_contra hne
  have := delta_le Fq F (n := r.toNat) (by omega) (D := D - (Divisor.deg D / delta Fq F) • D0)
    (by rw [hE]; omega)
  omega

end Delta

section Classes

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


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

/-- **(b2)**: `(j_* G)_t̄ ≃ M^{II}` for `G` lisse on a nonempty open `U ⊆ Spec A`. -/
def stalkEquiv (G : EtSh Λ U) (hG : IsLisse Λ G) :
    stalk Λ ((push j Λ).obj G) t ≃ₗ[Λ] invII A t ((push j Λ).obj G) :=
  LinearEquiv.ofBijective (spInv k A t ht ((push j Λ).obj G)) (spInv_bijective k A t ht j G hG)

end RamanujanPetersson.EtCompact.RelFull

end

end

-- ===== S4.Def_RP_EtCompact_GenFld =====
section

/-!
# S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`

* `chainSep j' i η : Ω_{j' η} ≃ Ω_{i η}` with `chainGal_apply` (`chainGal σ = chainSep ∘ σ ∘ chainSep⁻¹`, rfl);
  `trSep`, `trGal_apply` (the same at arbitrary points);
* on `P¹` (`j : Spec A ⟶ P¹` open, `s : P¹`): `sepP1 j s`, `thetaP1_apply`; `phiP1 j s : Ω_genS(A¹) ≃ Ω_{η, A}`
  (`SpInv.sepE` then `sepP1`) with **`thetaP1_conj`** (`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`);
* `phiP1_mem_bot`: `Φ(k[X]) ⊆ κ(η_A)` (fixed by `Gal(Ω/κ(η))`, infinite Galois theory), hence the **base map**
  `iotaP1 j s : k[X] →+* κ(η_A)` with **`iotaP1_spec`**: `algebraMap κ Ω (ι a) = Φ (algebraMap k[X] Ω_genS a)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFld

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenTr

universe u

section Chain

end Chain

section Tr

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- `Φ(k[X]) ⊆ κ(η)`: its elements are fixed by `Gal(Ω/κ(η))` (infinite Galois theory). -/
theorem phiP1_mem_bot (a : Polynomial k) :
    phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) ∈
      (⊥ : IntermediateField (GenBr.genField A) (SeparableClosure (GenBr.genField A))) := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup
    (⊥ : IntermediateField (GenBr.genField A) (SeparableClosure (GenBr.genField A))),
    IntermediateField.mem_fixedField_iff]
  intro τ _
  exact phiP1_fixed j s τ a

end P1

end RamanujanPetersson.EtCompact.GenFld

end

end

-- ===== S4.Def_RP_PicDescent_D3 =====
section

/-!
# S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`

Setting of D1 section `Rings` plus an algebra `A → A'` compatible with `F → F'`.
* `algebraMap_A_A'`: `algebraMap A A' = toA'`; `eAB : A ⊗[Fq] L ≃ₐ[A] A'`.
* `moduleFree`, `moduleFinite`, `finrank_A_A'` (`= [L : Fq]`), `formallyUnramified`, `isTorsionFree`.
* `galAct`: `Gal(L/Fq)` acts on `A'` by `galA'`; `smulCommClass`, `isInvariant` (fixed ring `A`),
  `exists_pullH_of_under_eq`: `Gal(L/Fq)` is transitive on the places of `A'` over a place of `A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Pointwise
open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section Pair

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)
  [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']

/-- `Gal(L/Fq)` acting on `A'` through `galA'`. -/
noncomputable def galAct : MulSemiringAction (L ≃ₐ[Fq] L) A' :=
  MulSemiringAction.compHom A' (galA'Hom hli hsp hA hA' hc)

theorem isInvariant [Finite L] :
    letI := galAct hli hsp hA hA' hc; Algebra.IsInvariant A A' (L ≃ₐ[Fq] L) := by
  letI := galAct hli hsp hA hA' hc
  refine ⟨fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := exists_toA'_eq hli hsp hA hA' hc y hy
  exact ⟨a, (algebraMap_A_A' hli hsp hA hA' hc a).trans ha⟩

end Pair

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D4a =====
section

/-!
# S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic

Setting of D3 (Dedekind `A`, `A'`, finite `L`).
* `cont w = w ∩ A` (contraction); `ord_cont`: `ord_{cont w} f = ord_w f'`; fibres finite (`finite_cont`)
  and nonempty (`exists_cont_eq`); `deg_cont_mul`: `deg (cont w) · f(w) = [L : Fq] · deg_L w`;
  `sum_deg_cont`: `Σ_{cont w = v} deg_L w = deg v`.
* Galois: `cont_pullH`, `ord_pullH` (`ord_{τ⁻¹ w} f = ord_w (gal τ f)`), `pullH_pullH`, `pullH_one`,
  `plEquiv`, `exists_pullH_of_cont_eq` (transitivity on fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section PairPlaces

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)
  [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']
  [IsDedekindDomain A] [IsDedekindDomain A'] [Finite L]

/-- The contraction `w ↦ w ∩ A`. -/
noncomputable def cont (w : HeightOneSpectrum A') : HeightOneSpectrum A :=
  haveI := isIntegral_AA' hli hsp hA hA' hc
  w.under A

/-- **Orders agree**: `ord_{w ∩ A} f = ord_w f'`. -/
theorem ord_cont [IsFractionRing A F] [IsFractionRing A' F'] [Algebra.IsSeparable Fq L]
    (w : HeightOneSpectrum A') (f : F) :
    Places.ord (cont hli hsp hA hA' hc w) f = Places.ord w (algebraMap F F' f) := by
  haveI := isIntegral_AA' hli hsp hA hA' hc
  haveI := isTorsionFree hA hA'
  haveI := formallyUnramified hli hsp hA hA' hc
  haveI := moduleFinite hli hsp hA hA' hc
  unfold Places.ord
  rw [show (cont hli hsp hA hA' hc w).valuation F f = w.valuation F' (algebraMap F F' f) from
    valuation_under w f]

theorem finite_cont (v : HeightOneSpectrum A) :
    {w : HeightOneSpectrum A' | cont hli hsp hA hA' hc w = v}.Finite := by
  haveI := isIntegral_AA' hli hsp hA hA' hc
  haveI := isTorsionFree hA hA'
  exact finite_under v

theorem exists_cont_eq (v : HeightOneSpectrum A) : ∃ w : HeightOneSpectrum A', cont hli hsp hA hA' hc w = v := by
  haveI := isIntegral_AA' hli hsp hA hA' hc
  haveI := isTorsionFree hA hA'
  exact exists_under_eq v

theorem deg_cont_mul [Fintype Fq] [Fintype L] [Places.FiniteQuot A] [Places.FiniteQuot A']
    (w : HeightOneSpectrum A') :
    Places.deg Fq (cont hli hsp hA hA' hc w) * w.asIdeal.inertiaDeg A =
      Module.finrank Fq L * Places.deg L w := by
  haveI := isIntegral_AA' hli hsp hA hA' hc
  haveI := isTorsionFree hA hA'
  haveI := moduleFinite hli hsp hA hA' hc
  have h1 := card_quot_pow (A := A) w
  rw [Places.card_residue_eq Fq (w.under A), Places.card_residue_eq L w, Module.card_eq_pow_finrank (K := Fq) (V := L),
    ← pow_mul, ← pow_mul] at h1
  exact Nat.pow_right_injective (Fintype.one_lt_card (α := Fq)) h1

/-- **`Σ_{w | v} deg_L w = deg v`**. -/
theorem sum_deg_cont [Fintype Fq] [Fintype L] [Places.FiniteQuot A] [Places.FiniteQuot A']
    [Algebra.IsSeparable Fq L] (v : HeightOneSpectrum A) :
    ∑ w ∈ (finite_cont hli hsp hA hA' hc v).toFinset, Places.deg L w = Places.deg Fq v := by
  haveI := isIntegral_AA' hli hsp hA hA' hc
  haveI := isTorsionFree hA hA'
  haveI := moduleFinite hli hsp hA hA' hc
  haveI := moduleFree hli hsp hA hA' hc
  haveI := formallyUnramified hli hsp hA hA' hc
  have hk : 0 < Module.finrank Fq L := Module.finrank_pos
  have hs : ∑ w ∈ (finite_cont hli hsp hA hA' hc v).toFinset, w.asIdeal.inertiaDeg A =
      Module.finrank Fq L := by
    rw [← finrank_A_A' hli hsp hA hA' hc]
    exact sum_inertiaDeg v
  apply Nat.eq_of_mul_eq_mul_left hk
  rw [Finset.mul_sum]
  calc ∑ w ∈ (finite_cont hli hsp hA hA' hc v).toFinset, Module.finrank Fq L * Places.deg L w
      = ∑ w ∈ (finite_cont hli hsp hA hA' hc v).toFinset, Places.deg Fq v * w.asIdeal.inertiaDeg A := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw' : cont hli hsp hA hA' hc w = v := by
          have h2 := (Set.Finite.mem_toFinset _).1 hw
          exact h2
        rw [← deg_cont_mul hli hsp hA hA' hc w, hw']
    _ = Module.finrank Fq L * Places.deg Fq v := by rw [← Finset.mul_sum, hs, mul_comm]

theorem pullH_pullH (τ1 τ2 : L ≃ₐ[Fq] L) (w : HeightOneSpectrum A') :
    pullH (galA' hli hsp hA hA' hc τ1) (pullH (galA' hli hsp hA hA' hc τ2) w) =
      pullH (galA' hli hsp hA hA' hc (τ2 * τ1)) w := by
  apply HeightOneSpectrum.ext
  ext y
  have e : galA' hli hsp hA hA' hc (τ2 * τ1) y =
      galA' hli hsp hA hA' hc τ2 (galA' hli hsp hA hA' hc τ1 y) :=
    DFunLike.congr_fun ((galA'Hom hli hsp hA hA' hc).map_mul τ2 τ1) y
  show galA' hli hsp hA hA' hc τ2 (galA' hli hsp hA hA' hc τ1 y) ∈ w.asIdeal ↔
    galA' hli hsp hA hA' hc (τ2 * τ1) y ∈ w.asIdeal
  rw [e]

theorem pullH_one (w : HeightOneSpectrum A') : pullH (galA' hli hsp hA hA' hc 1) w = w := by
  apply HeightOneSpectrum.ext
  ext y
  have e : galA' hli hsp hA hA' hc 1 y = y := DFunLike.congr_fun (galA'Hom hli hsp hA hA' hc).map_one y
  show galA' hli hsp hA hA' hc 1 y ∈ w.asIdeal ↔ y ∈ w.asIdeal
  rw [e]

end PairPlaces

end RamanujanPetersson.PicDescent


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

variable {Fq F} {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- **Kummer criterion at a constant level**: for `a ∈ F_m^×` and `N` invertible, `N` divides `ord_v a` at every finite
place `v` of `F_m` iff every `N`-th root of `a` lies in `K_U`. -/
theorem forall_dvd_ord_iff (hk : constField Fq F = ⊥) (hq : Fintype.card Fq = p ^ e) (he : 0 < e) (m : ℕ) [NeZero m]
    {N : ℕ} [NeZero N] (hN : IsUnit (N : Rfin Fq F)) {a : Fc Fq F (AlgebraicClosure F) m} (ha : a ≠ 0) :
    (∀ v : HeightOneSpectrum (Rfin (Lc Fq (AlgebraicClosure F) m) (Fc Fq F (AlgebraicClosure F) m)),
      (N : ℤ) ∣ Places.ord v a) ↔
    ∀ γ : AlgebraicClosure F, γ ^ N = (a : AlgebraicClosure F) → γ ∈ maxUnram (Rfin Fq F) F := by
  have hB : ∀ x : Fc Fq F (AlgebraicClosure F) m, IsIntegral (Rfin Fq F) x ↔
      x ∈ (algebraMap (Rfin (Lc Fq (AlgebraicClosure F) m) (Fc Fq F (AlgebraicClosure F) m))
        (Fc Fq F (AlgebraicClosure F) m)).range := by
    intro x
    refine (isIntegral_iff_mem_Rfin (isConstExt_Fc Fq F (AlgebraicClosure F) hk m) x).trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact y.2
  refine (forall_congr' fun v => ?_).trans
    (forall_dvd_iff_of_range (Rfin Fq F) (Fc_mem_unramSet hq he m) (perfect_Rfin Fq F) hN ha hB Subtype.val_injective)
  rw [Places.ord]
  exact dvd_neg

end Lev

end

end Kummer
end RamanujanPetersson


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

/-- `τ^m s = s` iff the residue map at `s` has values in `𝔽_{q^m}`. -/
theorem iterate_trueTau_eq_iff (hq : q = p ^ e) {φ : Pi1 A K} (hφ : IsFrobLift A K q φ) (m : ℕ) (s : S) :
    (trueTau D φ⁻¹)^[m] s = s ↔
      ∀ r, sres he hζ hgood D hDB s r ^ (q ^ m) = sres he hζ hgood D hDB s r := by
  constructor
  · intro h r
    rw [← sres_iterate he hζ hgood D hDB hq hφ m s r, h]
  · intro h
    apply sres_injective he hζ hgood D hDB hq
    ext r
    rw [sres_iterate he hζ hgood D hDB hq hφ m s r, h r]

end Sres

end

end RamanujanPetersson.CP4a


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

end GenericInf

/-! ## The curve instance: `R0 = Rinf` -/

section GenericC

open PicDescent Places

end GenericC

section InfC

open PicDescent Places

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F} {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- **K5c MAIN (curves, boundary at infinity)**: for `α ∈ K_U^×` with `α ^ N = a ∈ F_m^×` (`α` in `rad π₁^geo`), the
Kummer class of `α` is parabolic iff `α` is unramified over `Rinf` iff `N ∣ ord_v a` at every infinite place `v` of
`F_m`. -/
theorem kclass_mem_curveH1par_iff_ord (hk : constField Fq F = ⊥) (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
    (m : ℕ) [NeZero m] {N : ℕ} [NeZero N] (hN : IsUnit (N : Rinf Fq F))
    {ζ : maxUnram (Rfin Fq F) F} (hζ : IsPrimitiveRoot ζ N)
    (hζΓ : ∀ σ ∈ pi1geo (Rfin Fq F) F (Fintype.card Fq), σ ζ = ζ) {S : Type}
    (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S)
    (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q) (hlift : BdryLift (Rfin Fq F) F (Rinf Fq F))
    {a : Fc Fq F (AlgebraicClosure F) m} (ha : a ≠ 0)
    {α : (maxUnram (Rfin Fq F) F)ˣ} (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N)
    (haα : ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N = a) :
    (kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D ↔
        ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ∈ maxUnram (Rinf Fq F) F) ∧
      (kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D ↔
        ∀ v : HeightOneSpectrum (Rinf (Lc Fq (AlgebraicClosure F) m) (Fc Fq F (AlgebraicClosure F) m)),
          (N : ℤ) ∣ Places.ord v a) := by
  have hB : ∀ x : Fc Fq F (AlgebraicClosure F) m, IsIntegral (Rinf Fq F) x ↔
      x ∈ (algebraMap (Rinf (Lc Fq (AlgebraicClosure F) m) (Fc Fq F (AlgebraicClosure F) m))
        (Fc Fq F (AlgebraicClosure F) m)).range := by
    intro x
    refine (isIntegral_iff_mem_Rinf (isConstExt_Fc Fq F (AlgebraicClosure F) hk m) x).trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact y.2
  have hmain := kclass_mem_curveH1par_iff (Rinf Fq F) hζ hζΓ D he hq hlift hDB
    (Fc_mem_unramSet hq he m) (Fc_mem_unramSet_inf hq he m) (perfect_Rinf Fq F) hN
    (fixed_of_mem_Fc hq he m) ha hB hα haα
  refine ⟨hmain.1, hmain.2.trans (forall_congr' fun v => ?_)⟩
  rw [Places.ord]
  exact dvd_neg.symm

end InfC

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_PicA =====
section

/-!
# S4-Kummer K5d (part A): `div(a) / N` and its class in `Pic(X̄)`

Generic function field `F / Fq` (PicDescent setting), any `Ω` with `F ⊆ Ω`.
* `divN Fq N f`: the divisor `div(f) / N` (integer division of every order); `zsmul_divN` (`N • div(f)/N = div f` when
  `N` divides every order), `divN_pow` (`div(f^N)/N = div f`), `divN_mul`, `div_pow_eq`.
* `conormNN_divN`, `toBar_conNN` (level independence), `psiAt Ω hk N m a = [div(a)/N] ∈ Pic(X̄)`, `psiAt_algebraMap`,
  `psiAt_congr` (only the element of `Ω` matters), `psiAt_mul`, `nsmul_psiAt` (`N`-torsion), `psiAt_mem_PicBar0`.
* `PicBar0N Ω hk N = Pic⁰(X̄)[N]`; `ofBar_eq_toBar`, `exists_lev_toBar`; `exists_psiAt_eq` (every `N`-torsion class of
  `Pic(F_m)` is `[div(a)/N]`), `exists_of_psiAt_eq_zero` (`[div(a)/N] = 0` ⇒ `a / b ^ N` is a constant).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open PicDescent Places ZetaSB
open scoped Polynomial

noncomputable section

section DivN

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem divN_pow {N : ℕ} [NeZero N] {f : F} (hf : f ≠ 0) : divN Fq N (f ^ N) = Places.div f := by
  ext P
  rw [divN_apply, ord_pow_place P hf, Places.div_apply,
    Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.2 (NeZero.ne N))]

end DivN

section Lev

end Lev

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_Main =====
section

/-!
# S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)

For a function field `F/𝔽_q` with full constant field (`hk`), its affine chart `U = Spec Rfin` (the complement of
the places over `∞` of `𝔽_q(x)`) and every prime `l ∤ q`, `n > 0`, ASSUMING the Core B statement `CoreBHyp hk l`:
* `lefschetz_point_count`: for EVERY lift `φ` of the arithmetic Frobenius to `π₁(U)` and every `m ≥ 1`,
  `Tr(F^m | H²_c(Ū, ℤ/l^n)) - Tr(F^m | H¹_c(Ū, ℤ/l^n)) = #U(𝔽_{q^m})` in `ℤ/l^n`, where
  `#U(𝔽_{q^m}) := #Hom_{𝔽_q}(Rfin, L)` for any finite `L/𝔽_q` of degree `m`, the cohomology is the S4-CurveCoh
  cohomology with the canonical boundary data over `∞` and `F` is geometric Frobenius (`φ⁻¹`).
* `cp4a_lefschetz`: the same with a Frobenius lift that exists (`exists_frobLift`), so the statement is not vacuous;
  `finite_bdryS` / `nonempty_bdryS`: the canonical boundary is a nonempty finite set.
No hypothesis other than Core B is left: the Frobenius lift, the roots of unity, the units `N` in the charts,
the boundary data and the inertia lifting are all constructed (parts f1-f4).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section Main

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- The geometric boundary of `U` is nonempty. -/
theorem nonempty_bdryS : Nonempty (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F)) :=
  nonempty_bdry (bdryInf Fq F) (bdryData_B _ _ _ _)

end Main

end

end RamanujanPetersson.CP4a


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

variable {K F}

/-- Finite part: `deg (div a)|_fin = deg_x N(a)`. -/
theorem degS_fin {a : Rfin K F} (ha : a ≠ 0) :
    degS K (divS (Rfin K F) (algebraMap (Rfin K F) F a)) =
      (Algebra.norm (RatFunc K) (algebraMap (Rfin K F) F a)).intDegree := by
  have h1 := finrank_quot_span (K := K) (S := Rfin K F) ha
  have h2 := finrank_quotient_span_eq_natDegree_norm (F := K)
    (Module.Free.chooseBasis K[X] (Rfin K F)) ha
  rw [degS_divS_algebraMap ha, ← h1, h2, ← norm_bridge_fin, RatFunc.intDegree_polynomial]

/-- Infinite part: `deg (div c)|_inf = -deg_x N(c)`. -/
theorem degS_inf {c : Rinf K F} (hc : c ≠ 0) :
    degS K (divS (Rinf K F) (algebraMap (Rinf K F) F c)) =
      -(Algebra.norm (RatFunc K) (algebraMap (Rinf K F) F c)).intDegree := by
  have hN : Algebra.norm (Oinf K) c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc
  have hN' : ((Algebra.norm (Oinf K) c : Oinf K) : RatFunc K) ≠ 0 := fun h => hN (Subtype.ext h)
  have h1 := finrank_quot_span (K := K) (S := Rinf K F) hc
  have h2 := (dq_span_eq_dq_norm K (R := Oinf K) (fun _ hd => (finrank_quot_Oinf hd).1) hc).2
  rw [dq_eq_finrank (FDQ.finite c hc), dq_span_Oinf hN] at h2
  have h3 : finrank K (Rinf K F ⧸ Ideal.span {c}) =
      (-((Algebra.norm (Oinf K) c : Oinf K) : RatFunc K).intDegree).toNat := by exact_mod_cast h2
  have hle := (mem_Oinf_iff' K hN').mp (Algebra.norm (Oinf K) c).2
  rw [degS_divS_algebraMap hc, ← h1, h3, ← norm_bridge_inf]
  omega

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

theorem Divisor.deg_sub (D E : Divisor K F) : Places.Divisor.deg (D - E) = D.deg - E.deg := by
  rw [sub_eq_add_neg, Divisor.deg_add, Divisor.deg_neg, sub_eq_add_neg]

theorem div_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : (div (f * g) : Divisor K F) = div f + div g := by
  ext P
  simp only [div_apply, Finsupp.coe_add, Pi.add_apply, Place.ord_mul P hf hg]

theorem div_div {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : (div (f / g) : Divisor K F) = div f - div g := by
  ext P
  simp only [div_apply, Finsupp.coe_sub, Pi.sub_apply, Place.ord_div P hf hg]

end Divisors

section ConstantField

end ConstantField

section NoPoles

end NoPoles

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacComplete_PlaceF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)

* `placeVal P : Valuation F ℤᵐ⁰` (the valuation of a place), `ord_eq_neg_log`;
* `placeVal_algebraMap` (trivial on `K^×`), `exists_placeVal_unif` (normalized);
* `placeVal_inl_x_le` / `one_lt_placeVal_inr_x`: finite places see `x` as integral, infinite ones as a pole;
* **`placeVal_injective`** and **`exists_placeVal_eq`**: the places of `F` are exactly the normalized discrete
  valuations of `F` trivial on `K^×` (independent of the coordinate `x`);
* **`placeEquiv σ`** for `σ : F ≃ₐ[K] F'` (two function-field structures): a bijection of places with
  `ord_placeEquiv : (placeEquiv σ P).ord (σ f) = P.ord f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Oinf piInf Rfin Rinf Place span_piInf_isMaximal mem_Oinf_iff')

section PlaceF

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem algebraMap_eq_aeval (p : K[X]) : algebraMap K[X] F p = aeval (algebraMap K[X] F X) p := by
  have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K K[X] F) (X : K[X]) p
  rw [Polynomial.aeval_X_left_apply] at h
  simpa using h.symm

section Range

end Range

section Equiv

end Equiv

end PlaceF

end RamanujanPetersson.JacComplete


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

theorem ffv_xF_inlK (P : HeightOneSpectrum (Places.Rfin K F)) :
    ffv K F (Sum.inl P) (xF K F) ≤ 1 := by
  show P.valuation F (algebraMap K[X] F X) ≤ 1
  rw [IsScalarTower.algebraMap_apply K[X] (Places.Rfin K F) F]
  exact P.valuation_le_one _

theorem one_le_ffv_xF_inrK (P : HeightOneSpectrum (Places.Rinf K F)) :
    1 ≤ ffv K F (Sum.inr P) (xF K F) := by
  have h : P.valuation F (xF K F)⁻¹ ≤ 1 := by rw [xF_inv_eqK]; exact P.valuation_le_one _
  have hv : P.valuation F (xF K F) ≠ 0 := (Valuation.ne_zero_iff _).2 xF_ne_zeroK
  rw [map_inv₀] at h
  show 1 ≤ P.valuation F (xF K F)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, P.valuation F (xF K F) = exp k := ⟨_, (exp_log hv).symm⟩
  rw [hk, ← exp_neg, show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp] at h
  rw [hk, show (1 : ℤᵐ⁰) = exp 0 from rfl, exp_le_exp]; omega

end RiemannInputK

end RamanujanPetersson.RR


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

theorem ord_inr_prodF (Q : HeightOneSpectrum (Rinf K F)) (Λ : Finset K) :
    Places.ord Q (∏ c ∈ Λ, (algebraMap K[X] F X - algebraMap K F c)) ≤ -(Λ.card : ℤ) := by
  have hne : ∀ b : K, algebraMap K[X] F X - algebraMap K F b ≠ 0 := fun b h0 => by
    have := ord_inr_x_sub (F := F) Q b
    rw [h0] at this
    simp [Places.ord] at this
  induction Λ using Finset.induction_on with
  | empty => simp [Places.ord]
  | insert a Λ ha ih =>
    have h1 := ord_inr_x_sub (F := F) Q a
    have hP : ∏ c ∈ Λ, (algebraMap K[X] F X - algebraMap K F c) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun b _ => hne b
    rw [Finset.prod_insert ha, PlacesK.ord_mul Q (hne a) hP, Finset.card_insert_of_notMem ha]
    push_cast
    omega

end SecB

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacLaw_Assoc =====
section

/-!
# S4-JacLaw, file O8e: associativity of the law

* `const_of_mem` (`ℓ(ν(y)) = 1`): at a good `y`, every `f ∈ L(Zdiv (nuF y))` is constant
  (`f · sec y ∈ L(Hn) ∩ B` vanishes on the points of `y`, so it is a multiple of `sec y`).
* `eq_nuF_of_div`: `div u = Zdiv S - Zdiv (nuF y)` with `u ≠ 0` forces `S = nuF y`.
* `div_sec3`, `div_sec2`: the divisor of a good section split along a decomposition of the support.
* **`assoc_sets`**: four `m`-instances with the same data, `m(m(a,b),c)` and `m(a,m(b,c))` have the same support
  (`u = t3 t1 s4 s2 / (s3 s1 t4 t2)` has `div u = Zdiv f - Zdiv f'`).
* **`assoc_mOut`**: associativity at points of the targets of `mOut`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Assoc

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem div_mul4 {a b c e : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    (PlacesK.div (a * b * c * e) : Places.Divisor K F) =
      PlacesK.div a + PlacesK.div b + PlacesK.div c + PlacesK.div e := by
  rw [PlacesK.div_mul (mul_ne_zero (mul_ne_zero ha hb) hc) he, PlacesK.div_mul (mul_ne_zero ha hb) hc,
    PlacesK.div_mul ha hb]

namespace NuData

end NuData

section Pt

end Pt

end Assoc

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

theorem deg_Zdiv (S : Finset (Places.Rfin K F →ₐ[K] K)) : (Zdiv S).deg = (S.card : ℤ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Zdiv_empty, Finset.card_empty]
    simp [Places.Divisor.deg]
  | insert a S ha ih =>
    have hd : Places.Place.deg (Sum.inl (ptP a) : Places.Place K F) = 1 := deg_eq_one (K := K) (ptP a)
    rw [Zdiv_insert ha, PlacesK.Divisor.deg_add, ih, PlacesK.Divisor.deg_single, hd,
      Finset.card_insert_of_notMem ha]
    push_cast; ring

end GenNS

end RamanujanPetersson.JacLaw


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

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- A chosen right translation by `τ ∈ H`. -/
noncomputable def Rt (τ : C.H) : G C.H ⟶ G C.H := Classical.choose (C.exists_R τ τ.2)

lemma Rt_over (τ : C.H) : C.Rt τ ≫ sG C.H = sG C.H := (Classical.choose_spec (C.exists_R τ τ.2)).1

lemma PtT_Rt (τ : C.H) (g : G C.H) (hg : IsClosed {g}) : C.PtT (C.Rt τ g) = C.PtT g * τ :=
  (Classical.choose_spec (C.exists_R τ τ.2)).2 g hg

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

theorem deg_single_one (v : Places.Place K F) :
    Places.Divisor.deg (Finsupp.single v (1 : ℤ) : Places.Divisor K F) = 1 := by
  rw [PlacesK.Divisor.deg_single, placeDeg_one]; norm_num

theorem deg_single' (v : Places.Place K F) (n : ℤ) :
    Places.Divisor.deg (Finsupp.single v n : Places.Divisor K F) = n := by
  rw [PlacesK.Divisor.deg_single, placeDeg_one]; norm_num

end PicMv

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

/-- `B_{c}` as the ring of `x'`-integers `Rfin K (SynF K F c)`. -/
noncomputable def rfinG : chartRing (algebraMap K[X] F X) {c} ≃ₐ[K] Rfin K (SynF K F c) :=
  (rfinSynEquiv c).trans
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

variable [IsAlgClosed K]

/-- The `K`-point of `Rfin K (SynF K F c)` attached to a `K`-point of `B_{c}`. -/
noncomputable def ptSyn (ψ : chartRing (algebraMap K[X] F X) {c} →ₐ[K] K) : Rfin K (SynF K F c) →ₐ[K] K :=
  ψ.comp (rfinG c).symm.toAlgHom

end Center

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Glue =====
section

/-!
# S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)

The charts `Spec Sym^g B_A` (`A` a nonempty finite subset of `k`) form a diagram of open immersions
(`Sym^g B_A' = (Sym^g B_A)[1/N w]`, file SymLoc), and the diagram is locally directed: a prime of `Sym^g B_K` that
avoids `N w_{K,I}` and `N w_{K,J}` avoids `N w_{K,I ∪ J}`, because `w_{K,I} w_{K,J} = w_{K,I ∪ J} w_{K,(I∖K) ∩ (J∖K)}`.
`Sym^g X` is the colimit (Mathlib's locally directed gluing).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace RamanujanPetersson.JacSym

section GlueAlg

end GlueAlg

section GlueScheme

universe u

variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]

variable (k) in
/-- The chart diagram `A ↦ Spec Sym^g B_A`. -/
noncomputable def symDiagram (x : F) (g : ℕ) : (ChartIdx k)ᵒᵖ ⥤ Scheme.{u} :=
  (chartRingFunctor k x g).op ⋙ Scheme.Spec

end GlueScheme

end RamanujanPetersson.JacSym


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

end CoverAlg

section CoverScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

/-- The cocone `Spec Sym^g B_A → Spec k`. -/
noncomputable def toSpecKCocone : Cocone (symDiagram k x g) where
  pt := Spec (CommRingCat.of k)
  ι :=
    { app := fun A => Spec.map (CommRingCat.ofHom (algebraMap k (SymRing k (chartRing x A.unop.1) g)))
      naturality := fun A A' f => by
        dsimp [symDiagram, chartRingFunctor]
        rw [Category.comp_id, ← Spec.map_comp]
        congr 1
        ext r
        simp }

end CoverScheme

end RamanujanPetersson.JacSym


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

/-- **Weil's extension theorem** (Milne I.3.2) for a proper group `G` and smooth `V`. -/
theorem domain_eq_top_of_smooth_of_isProper [IsAlgClosed k] [Smooth V.hom] [IsProper G.hom]
    [IsIntegral V.left] [IsIntegral (V ⊗ V).left]
    (f : V.left.PartialMap G.left) (hf : f.hom ≫ G.hom = f.domain.ι ≫ V.hom) :
    f.toRationalMap.domain = ⊤ := by
  have h : UniversallyClosed G.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  exact domain_eq_top_of_smooth h.1 f hf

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

/-- **B4** for `inum`: the zeros and the poles of `f` have the same intersection number. -/
theorem inum_pencil (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ))
    (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    {f : A.left.functionField} (hf : f ≠ 0) (hf1 : f ≠ 1) (E : Fin n → A.left.IdealSheafData)
    (h1 : ∀ i, ((Fin.cons (effI (div A.left f)) E : Fin (n + 1) → A.left.IdealSheafData) i).support
      ≠ ⊤)
    (h2 : ∀ i, ((Fin.cons (effI (-div A.left f)) E : Fin (n + 1) → A.left.IdealSheafData) i).support
      ≠ ⊤) :
    inum A (n + 1) hdim (Fin.cons (effI (div A.left f)) E) h1 =
      inum A (n + 1) hdim (Fin.cons (effI (-div A.left f)) E) h2 := by
  have := isIntegral_Pw A (n + 1)
  have := isProper_Pw A (n + 1)
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have hfin := support_finite_of_compact (div A.left f)
  have hE : ∀ j, (E j).support ≠ ⊤ := fun j => by simpa only [Fin.cons_succ] using h1 j.succ
  obtain ⟨U1, hU1o, hU1n, hU1⟩ := inum_spec A (n + 1) hdim _ h1
  obtain ⟨U2, hU2o, hU2n, hU2⟩ := inum_spec A (n + 1) hdim _ h2
  obtain ⟨U3, hU3o, hU3n, hU3⟩ := exists_open_empty A n
    (effI (div A.left f) ⊔ effI (-div A.left f)) E hE (height_effI_inf n hdim f hfin)
  have hUo : IsOpen (U1 ∩ U2 ∩ U3) := (hU1o.inter hU2o).inter hU3o
  obtain ⟨cs, hcs⟩ := exists_pt_mem (Pw A (n + 1)) (U1 ∩ U2 ∩ U3) hUo.isLocallyClosed
    (nonempty_preirreducible_inter (hU1o.inter hU2o) hU3o
      (nonempty_preirreducible_inter hU1o hU2o hU1n hU2n) hU3n)
  obtain ⟨C, hC⟩ : ∃ C : A.left.IdealSheafData,
      C = ⨆ j, (E j).comap (transl A (cs ≫ proj A (n + 1) j.succ)).left := ⟨_, rfl⟩
  have hEf := assSet_finite C
  have hPN : ((effI (div A.left f) * effI (-div A.left f)).support : Set A.left) ≠ Set.univ :=
    fun h => support_mul_ne_top (by simpa only [Fin.cons_zero] using h1 0)
      (by simpa only [Fin.cons_zero] using h2 0)
      (SetLike.coe_injective (h.trans Closeds.coe_top.symm))
  choose G hGo hGn hG using fun ξ => exists_open_good A ξ _
    (effI (div A.left f) * effI (-div A.left f)).support.isClosed hPN
  have hO : IsOpen ((slice A cs).left ⁻¹' (U1 ∩ U2 ∩ U3)) :=
    hUo.preimage (slice A cs).left.continuous
  have hOn : pt A (cs ≫ proj A (n + 1) 0) ∈ (slice A cs).left ⁻¹' (U1 ∩ U2 ∩ U3) := by
    show (slice A cs).left (pt A _) ∈ U1 ∩ U2 ∩ U3
    rw [← pt_comp, slice_self]; exact hcs
  obtain ⟨c0, hc0O, hc0G⟩ := exists_pt_mem A _
    (hO.inter (isOpen_biInter_finset fun ξ _ => hGo ξ)).isLocallyClosed
    (nonempty_preirreducible_inter hO (isOpen_biInter_finset fun ξ _ => hGo ξ) ⟨_, hOn⟩
      (nonempty_biInter_finset hEf.toFinset G (fun ξ _ => hGo ξ) fun ξ _ => hGn ξ))
  have hc : pt (Pw A (n + 1)) (c0 ≫ slice A cs) ∈ U1 ∩ U2 ∩ U3 := by rw [pt_comp]; exact hc0O
  have hZ (Y : A.left.IdealSheafData) :
      Zid A (Fin.cons Y E : Fin (n + 1) → A.left.IdealSheafData)
        (fun i => (c0 ≫ slice A cs) ≫ proj A (n + 1) i) = Y.comap (transl A c0).left ⊔ C := by
    rw [Zid_cons, hC, pt_slice_zero]
    simp only [pt_slice_succ]
  have := isIso_translL A c0
  obtain ⟨hfin1, hl1⟩ := hU1 _ hc.1.1
  obtain ⟨hfin2, hl2⟩ := hU2 _ hc.1.2
  have hemp := hU3 _ hc.2
  rw [hZ] at hfin1 hl1 hfin2 hl2 hemp
  rw [← hl1, ← hl2]
  refine len_pencil_comap A hufd hf hf1 hfin C _ (Over.w (transl A c0)) hemp (fun ξ hξ => ?_)
    hfin1 hfin2
  have h := hG ξ c0 (Set.mem_iInter₂.1 hc0G ξ (hEf.mem_toFinset.2 hξ))
  rw [Scheme.IdealSheafData.support_mul, Closeds.coe_sup, Set.mem_union] at h
  exact not_or.mp h

end Pencil

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_JacSymB_Reg =====
section

/-!
# S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)

For a Dedekind domain `B` of finite type over an algebraically closed field `k` (not a field), the local ring of
`Sym^g B` at every maximal ideal is a regular local ring of dimension `g`. The maximal ideal is generated modulo `M^2`
by the `g` elementary symmetric functions of the étale coordinate (files Coord, Ker2, Poly), Nakayama gives `g`
generators, and the height chain (file Height) gives dimension `≥ g`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Reg

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

/-- The maximal ideal of a closed point of `Sym^g` is generated by `g` elements modulo `M^2`. -/
theorem le_span_sup_sq (hB : ¬ IsField B) (M : Ideal (SymRing k B g)) [M.IsMaximal] :
    ∃ y : Fin g → SymRing k B g, (∀ j, y j ∈ M) ∧ M ≤ Ideal.span (Set.range y) ⊔ M ^ 2 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_algHom_ker_eq (k := k) M
  have ha : symPt (liftTuple φ) = φ := symPt_liftTuple φ
  obtain ⟨n, hn⟩ := exists_ker_symMap_le_sq (liftTuple φ)
  obtain ⟨x, hx⟩ := exists_surj_coord hB (liftTuple φ) n
  rw [ha, hφ] at hn
  have hsurj := symMap_surjective (g := g) _ hx
  rw [symMap_comp] at hsurj
  let e := symPolyEquiv k g
  let ψ0 : SymRing k k[X] g →ₐ[k] k := φ.comp (symMap (g := g) (aeval x : k[X] →ₐ[k] B))
  let z : Fin g → SymRing k k[X] g := fun j =>
    e.symm (MvPolynomial.X j) - algebraMap k _ (ψ0 (e.symm (MvPolynomial.X j)))
  have hz : RingHom.ker ψ0 = Ideal.span (Set.range z) := ker_eq_span_of_equiv e ψ0
  refine ⟨fun j => symMap (aeval x : k[X] →ₐ[k] B) (z j), fun j => ?_, fun m hm => ?_⟩
  · have hzj : z j ∈ RingHom.ker ψ0 := hz ▸ Ideal.subset_span ⟨j, rfl⟩
    rw [← hφ, RingHom.mem_ker]
    exact hzj
  · obtain ⟨p, hp⟩ := hsurj (symMap (Ideal.Quotient.mkₐ k _) m)
    have h1 : symMap (Ideal.Quotient.mkₐ k _) (symMap (aeval x : k[X] →ₐ[k] B) p) =
        symMap (Ideal.Quotient.mkₐ k _) m := hp
    have hd : m - symMap (aeval x : k[X] →ₐ[k] B) p ∈ M ^ 2 :=
      hn (by rw [RingHom.mem_ker, map_sub, h1, sub_self])
    have hM2 : M ^ 2 ≤ M := Ideal.pow_le_self two_ne_zero
    have h2 : symMap (aeval x : k[X] →ₐ[k] B) p ∈ M := by
      have h3 := M.sub_mem hm (hM2 hd)
      rwa [sub_sub_cancel] at h3
    have hp0 : p ∈ RingHom.ker ψ0 := by
      rw [← hφ, RingHom.mem_ker] at h2
      exact h2
    have hmap : symMap (aeval x : k[X] →ₐ[k] B) p ∈
        Ideal.span (Set.range fun j => symMap (aeval x : k[X] →ₐ[k] B) (z j)) := by
      have h4 := Ideal.mem_map_of_mem (symMap (g := g) (aeval x : k[X] →ₐ[k] B)) hp0
      rw [hz, Ideal.map_span, ← Set.range_comp] at h4
      exact h4
    rw [← add_sub_cancel (symMap (aeval x : k[X] →ₐ[k] B) p) m]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hmap) (Ideal.mem_sup_right hd)

end Reg

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_ThetaCube_Eff =====
section

/-!
# S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
* `ptC`, `Zsl` (the points of the constant rows and their divisor), `ptRow_of_ne`;
* `ord_nonneg_of_mem_LFK`, `deg_finsetSum_single`, `deg_Zsl`;
* **`slice_mem_LFK_sub`**: the slice lies in `L(H - Zsl)`;
* **`slice_eff`**: `G := div f + H - Zsl` is effective of degree `deg H - (N + r - 1)`;
* **`eq_of_ell_one`**: effective, linearly equivalent, `ℓ(G) = 1` ⇒ equal.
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

section Eff

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem deg_finsetSum_single {ι : Type*} (s : Finset ι) (t : ι → Place K F) :
    (∑ a ∈ s, Finsupp.single (t a) (1 : ℤ) : Places.Divisor K F).deg = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Places.Divisor.deg]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PlacesK.Divisor.deg_add, ih, PlacesK.Divisor.deg_single, placeDeg_one,
      Finset.card_insert_of_notMem ha]
    push_cast
    ring

end Eff

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

end Pow

/-! ### `theta` -/

section Theta

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K) [FiniteDimensional K E]

/-- `K_U ≃+* K_U(E)`, the identification underlying `theta`. -/
def kE : maxUnram A K ≃+* maxUnram A E :=
  (eExt hE).toRingEquiv.trans (jE A K E hE).symm.toRingEquiv

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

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

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K) [FiniteDimensional K E]

theorem jE_val (y : maxUnram A E) :
    ((jE A K E hE y : IntermediateField.extendScalars hE) : AlgebraicClosure K) =
      ιE K E (y : AlgebraicClosure E) := rfl

theorem jE_symm_val (z : IntermediateField.extendScalars hE) :
    (((jE A K E hE).symm z : maxUnram A E) : AlgebraicClosure E) = (ιE K E).symm (z : AlgebraicClosure K) := by
  rw [AlgEquiv.eq_symm_apply, ← jE_val A K E hE, AlgEquiv.apply_symm_apply]

end ValGen

section EqVal

end EqVal

section CongrVal

end CongrVal

section ChartGen

end ChartGen

section ChartE2

/-! ### The chart of `E` over `∞` -/

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_H2 =====
section

/-!
# S4-PD (4): the cone's `H²` is `H²_c = M_Γ`, with Frobenius

From a `ResHyp` (E4S): `h2Equiv : H²(K(M)) ≃ M_Γ` (`topEquiv`, then `coinvRes` = `(cokResEquiv ⊗ 1)_{Gf}`, then
`coinvG`), and `h2Equiv_frob`: it carries the cone Frobenius `frobH2K` to `frobH2c ψ c` (`c • ρ(ψ)` on `M_Γ`) under
the twist hypothesis `hTW` of `cokResEquiv_frob`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation TensorProduct

section H2

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

variable [Finite Λ] [Finite M] {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
  (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)

include hall in
/-- **The cone's `H²` is `H²_c = M_Γ`** (S4-PD item (4)). -/
def h2Equiv : H2K (τ.comp π) Γ I (isOpen_comp_ker π τ hπ) ≃ₗ[Λ] H2c (τ.comp π) Γ :=
  topEquiv π Γ I hπ τ hΛ hall hallI ≪≫ₗ H.coinvRes hπ τ ≪≫ₗ coinvG π Γ τ

include hall in
theorem h2Equiv_mk (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) (m : M) :
    H.h2Equiv hπ τ hΛ hall hallI
        (Submodule.Quotient.mk (iso2 π Γ I hπ τ hΛ hallI (Coinvariants.mk _ (e ⊗ₜ m)))) =
      coinvG π Γ τ (Coinvariants.mk _ (H.cokResEquiv hπ (Submodule.Quotient.mk e) ⊗ₜ m)) := by
  simp only [h2Equiv, LinearEquiv.trans_apply, topEquiv_mk]
  rfl

end ResHyp

end H2

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_H2Tot =====
section

/-!
# S4-Lefschetz, L3e2c2: `H²K` of the total cone is `A_Γ`, with block projections and twisted Frobenius

Given a `ResHyp` `H` (E4S), `H.cokResEquiv : H²K(PC) = coker d¹ ≃ A_Γ = Λ[Gf]_Γ` carries
* the block projection `h2PB ω` to `eBΓ ω` (`eB ω` on `A_Γ`): `cok_h2PB` (via `h2PB_Psi`, checked on `resQ`);
* the twisted Frobenius `h2Op γ ψ^m` to `rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m`: `cokE_h2R`, `h2Op_eq`, `frobH2K_pow`,
  `cokE_frob_pow` (under the hypotheses of `cokResEquiv_frob`; `cokE` = `cokResEquiv` on `H2K`);
* headline `trace_h2_tot`: `Tr(h2PB ω ∘ h2Op γ ψ^m | H²K(PC)) = Tr(eBΓ ω ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section Tot

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) (H : ResHyp Λ π Γ I)

section Op

variable (γ : Gf) (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) (c : Λ)
  (hD : ∀ s d, d ∈ (Γ ⊓ I (t s)).map π ↔ π (ψ * h s) * d * (π (ψ * h s))⁻¹ ∈ (Γ ⊓ I s).map π)
  (ht : Function.Bijective t)
  (hTW : ∀ s (e : Z1 (regRep Λ π) (Γ ⊓ I (t s))),
    (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) (H.sg s)) =
      c • (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (H.sg (t s)))

include hD ht hTW in
theorem cokE_frob_pow (m : ℕ) (y : H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :
    cokE hπ H ((frobH2K (regRep Λ π) Γ I ψ t h (isOpen_regRep_ker π hπ) hI ^ m) y) =
      ((c • lftΓ π Γ ψ) ^ m) (cokE hπ H y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, cokE_frob hπ H ψ t h hI c hD ht hTW, ih]

include hD ht hTW in
/-- **Trace on the total `H²`**: `Tr(h2PB ω ∘ h2Op γ ψ^m | H²K(PC)) = Tr(eBΓ ω ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ)`. -/
theorem trace_h2_tot (ω : Blk (Γ.map π)) (m : ℕ) :
    LinearMap.trace Λ _
        (h2PB Λ π Γ I hπ ω * h2Op Λ π Γ I hπ γ (ψ ^ m) t^[m] (hpow Γ ψ t h m) (bdryCompat_pow Γ I hI m)) =
      LinearMap.trace Λ (AΓ (Λ := Λ) π Γ) (eBΓ Λ π Γ ω * (rRepΓ π Γ γ⁻¹ * (c • lftΓ π Γ ψ) ^ m)) :=
  trace_eq_of_intertwine (cokE hπ H) _ _ fun y => by
    show _ = eBΓ Λ π Γ ω (rRepΓ π Γ γ⁻¹ (((c • lftΓ π Γ ψ) ^ m) (cokE hπ H y)))
    rw [Module.End.mul_apply, h2Op_eq, LinearMap.comp_apply, ← frobH2K_pow hπ ψ t h hI m, cokE_h2PB, cokE_h2R,
      cokE_frob_pow hπ H ψ t h hI c hD ht hTW m]

end Op

end Tot

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_AGTrace =====
section

/-!
# S4-Lefschetz, L3e2c3: the block trace on `A_Γ = Λ[Gf]_Γ`

* `qΓ ω : A_Γ → Λ`, `[F] ↦ Σ_{x ∈ ω} F_x` and `jΓ a : Λ → A_Γ`, `r ↦ r [a]`: `qΓ ω ∘ jΓ a = id` and
  `eBΓ ω = jΓ a ∘ qΓ ω` for `a ∈ ω` (`[x] = [a]` in `A_Γ` for `x, a` in one block: `mk_single_eq`).
* `aΓEquiv : A_Γ ≃ (Blk (π Γ) → Λ)`, so `A_Γ` is free and finite; `H²K` of the total cone is free and finite
  (`cokE`), and so is the retract `H²K` of the `G'`-cone (`h2Q ∘ h2J = id`, free over a local ring).
* `trace_aΓ_blk`: for `π(ψ^m) a γ a⁻¹ ∈ π(Γ)`, `Tr(eBΓ [a] ∘ rRepΓ γ⁻¹ ∘ (c • lftΓ ψ)^m | A_Γ) = c^m`;
  with `trace_h2_tot`: `trace_h2_tot_blk`, `Tr(h2PB [a] ∘ h2Op γ ψ^m | H²K) = c^m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section TotC

end TotC

section Blocks

end Blocks

section Trace

end Trace

section TotH2

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) (H : ResHyp Λ π Γ I)

include H in
theorem h2K_free : Module.Free Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :=
  Module.Free.of_equiv (cokE hπ H).symm

include H in
theorem h2K_finite : Module.Finite Λ (H2K (regRep Λ π) Γ I (isOpen_regRep_ker π hπ)) :=
  Module.Finite.equiv (cokE hπ H).symm

end TotH2

section KN

end KN

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwS3 =====
section

/-!
# S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data

* `twist_jt` (chart-generic): the local twist `χ (φ σ φ⁻¹) = q • χ σ` on `J = I(Q) ∩ ker π` for `φ • Q = Q`.
* `twist_loc_S3`: the same in the S3 chart for a Frobenius lift `φ` (`q = |𝔽_q|`), level data discharged.
* `tw_core`: for the normalised generators `τ` of `exists_norm_tau_fin`, `g⁻¹` a Frobenius lift with
  `P u = g⁻¹ • P s`: `χ (g⁻¹ τ_s g) = q • χ τ_u` (local twist if `u = s`, global normalisation otherwise).
* **`exists_resDat_tw`**: `exists_resDat` together with this twist clause.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Gen

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

section Tau

variable {Gf : Type} [Group Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf) {S : Type} (P : S → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))) (hP : ∀ s, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (P s)) (I : S → Subgroup (Pi1 (Places.Rfin Fq F) F)) (τ : ∀ t : CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I, Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t))

include hq he hP in
set_option maxHeartbeats 800000 in
/-- Case `u = s` of `tw_core`: `g⁻¹` stabilises `P u` (local twist). -/
theorem tw_same [Finite Gf] {N : ℕ} [NeZero N] (hNF : (N : F) ≠ 0) {u : S} (g : Pi1 (Places.Rfin Fq F) F)
    (hgF : IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq) g⁻¹) (hu : P u = g⁻¹ • P u)
    {Mo : Type*} [AddCommGroup Mo] (hMo : ∀ m : Mo, N • m = 0)
    (χ : Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u)) → Mo)
    (hχc : IsLocallyConstant χ) (hχ : ∀ a b, χ (a * b) = χ a + χ b)
    (hc : g⁻¹ * (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u) : Pi1 (Places.Rfin Fq F) F) * g ∈
      Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
        (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u))) :
    χ ⟨_, hc⟩ = Fintype.card Fq • χ (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u)) := by
  have hφQ : g⁻¹ • cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u) =
      cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
        (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u) := by
    have key : ∀ X, X = P u → g⁻¹ • X = X := by
      rintro X rfl
      exact hu.symm
    exact key _ (cosQA_base π _ I P u)
  have hc' : g⁻¹ * (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u) : Pi1 (Places.Rfin Fq F) F) *
      g⁻¹⁻¹ ∈ Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
        (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u)) := by
    rw [inv_inv]
    exact hc
  have h := twist_loc_S3 hq he hNF π (cosQA_bdry π _ I P hP _) g⁻¹ hgF hφQ hMo χ hχc hχ _ (τ _).2 hc'
  have e1 : (⟨_, hc'⟩ : Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u))) = ⟨_, hc⟩ := by
    apply Subtype.ext
    show g⁻¹ * (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u) : Pi1 (Places.Rfin Fq F) F) *
      g⁻¹⁻¹ = g⁻¹ * (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u) : Pi1 (Places.Rfin Fq F) F) * g
    rw [inv_inv]
  exact (congrArg χ e1).symm.trans h

end Tau

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx =====
section

/-!
# S4-PD umbrella: the perfect complex and the cone in the S3 chart

Items (1)-(3) are `Def_RP_Tsen`, `Def_RP_TameInertia`, `Def_RP_CdOne`; item (5) (the perfect `Λ[Γ]`-complex, mod `l^m`)
is `Def_RP_PerfectCx_RedPC` and its imports. This file closes item (4) in the S3 chart (`U = Spec Rfin`, boundary over `∞`):
* `h2Equiv_S3`: for `ρ = τ ∘ π` (`π` cut out by a finite unramified `M`), the cone's `H²` is `H²_c = V_Γ`, and the
  cone Frobenius of `φ⁻¹` (`φ` a Frobenius lift, true boundary permutation) is `q • ρ(φ⁻¹)` (`= V_Γ(-1)`).
* **`h2Equiv_lisse`**: the same for every lisse `ρ` (finite `V`, open kernel).
* `cone_h3_eq_zero`: the cone's `H³ = Π_s H²(Γ ⊓ I_s, -)` vanishes.
Explicit hypotheses: `PicDivU` (`cd_l ≤ 1`) and `PicDivX` (residue surjectivity), as in `CdOne` / `Cone_Exist`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh Kummer CP4a Residue
open scoped Pointwise Polynomial

attribute [local instance] GalCover.grp GalCover.fG

section Gen

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
/-- **Cone `H³ = 0`** in the S3 chart: `H²(π₁^geo ⊓ I_s, -) = 0` at every boundary point. -/
theorem cone_h3_eq_zero {l : ℕ} [Fact l.Prime] (hl : (l : F) ≠ 0) (hPicU : CdOne.PicDivU (Places.Rfin Fq F) F p l)
    {S : Type} (D : BdryData (Places.Rfin Fq F) F (Fintype.card Fq) (Places.Rinf Fq F) S) (s : S)
    (Λ : Type) [CommRing Λ] (n : ℕ) :
    H2All Λ (Pi1 (Places.Rfin Fq F) F) (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ D.inertia s) l n :=
  CdOne.h2All_geo_inf_inertia (Places.Rfin Fq F) Fq he hq (Kummer.perfect_Rfin Fq F) l
    (CP4a.isUnit_cast_Rfin hl) hPicU (D.P s) Λ n

end S3

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Tow =====
section

/-!
# S4-GOS-B, part Tow: the global character `Φ` and the tower identity

For `IsGaloisGroup G K L` (function fields over `Fq`, all finite places of `L` unramified over `K`):
`χ_c(F) = 2 ℓ_F(0) - 2 g_F - Σ_{R | ∞} deg R` (`chiC`), the global character
`Φ(1) = χ_c(L)`, `Φ(σ) = Σ_{Q | ∞, σ ∈ I_Q} deg Q (i_Q(σ) - 1)` (`Phi`), and the identity
**`Σ_{σ ∈ G} Φ(σ) = |G| χ_c(K)`** (`sum_Phi_eq`), from Riemann-Hurwitz and Hilbert's different formula.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)
open RamanujanPetersson.RR

section Chi

end Chi

section Tow

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]

/-- `Σ_{Q | ∞} |I_Q| deg Q = |G| Σ_{R | ∞} deg R`. -/
theorem sum_card_inertia_deg_all :
    letI := actRinf Fq K L G
    ∑ Q : HeightOneSpectrum (Rinf Fq L), (Nat.card (Q.asIdeal.inertia G) : ℤ) * (Places.deg Fq Q : ℤ) =
      (Nat.card G : ℤ) * ∑ R : HeightOneSpectrum (Rinf Fq K), (Places.deg Fq R : ℤ) := by
  letI := actRinf Fq K L G
  rw [← Finset.sum_fiberwise Finset.univ (fun Q : HeightOneSpectrum (Rinf Fq L) => Q.under (Rinf Fq K)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [← sum_card_inertia_deg Fq K L G R]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Q
  simp

end Tow

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_PHI =====
section

/-!
# S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups

For `IsGaloisGroup G K L` and a place `Q | ∞` of `L`: the lower ramification groups `G_{Q,u} ≤ I_Q ≤ G`
(`lowerQ`, from `Swan.inertiaLocData`), their finsets `W_Q(j) = G_{Q,j+1}` (`WQ`), and for `σ ≠ 1`
**`Φ(σ) = Σ_Q Σ_{j < J} [σ ∈ W_Q(j)] deg Q`** (`Phi_eq_sum_WQ`); in characteristic `p` the groups `W_Q(j)`
have order prime to every `l ≠ p` (`not_dvd_card_lowerQ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)

section PhiW

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]

theorem mem_lowerQ_iff (Q : HeightOneSpectrum (Rinf Fq L)) {σ : G} (hσ1 : σ ≠ 1) (u : ℕ) :
    letI := actRinf Fq K L G
    σ ∈ lowerQ Fq K L G Q u ↔ σ ∈ Q.asIdeal.inertia G ∧ u + 1 ≤ iQ L σ Q := by
  letI := actRinf Fq K L G
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx1 : x ≠ 1 := fun h => hσ1 (by rw [h]; rfl)
    obtain ⟨n, -, hn⟩ := (locQ Fq K L G Q).ramFn.exists_i_eq hx1
    refine ⟨x.2, ?_⟩
    have h1 := (Swan.RamFn.mem_lower _).mp hx
    rw [hn, Nat.cast_le] at h1
    show u + 1 ≤ iQ L (x : G) Q
    rw [← toNat_ramFn_i Fq K L G Q x, hn, ENat.toNat_natCast]
    exact h1
  · rintro ⟨hI, hu⟩
    have hx1 : (⟨σ, hI⟩ : Q.asIdeal.inertia G) ≠ 1 := fun h => hσ1 (congrArg Subtype.val h)
    obtain ⟨n, -, hn⟩ := (locQ Fq K L G Q).ramFn.exists_i_eq hx1
    refine ⟨⟨σ, hI⟩, ?_, rfl⟩
    rw [← toNat_ramFn_i Fq K L G Q ⟨σ, hI⟩, hn, ENat.toNat_natCast] at hu
    exact (Swan.RamFn.mem_lower _).mpr (by rw [hn]; exact_mod_cast hu)

theorem card_WQ (Q : HeightOneSpectrum (Rinf Fq L)) (j : ℕ) :
    (WQ Fq K L G Q j).card = Nat.card (lowerQ Fq K L G Q (j + 1)) := by
  rw [WQ, Nat.card_eq_fintype_card, Fintype.card_subtype]

end PhiW

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_SWB =====
section

/-!
# S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor

For `ι : G →* Gf` injective and a representation `τ` of `Gf` on a finite-dimensional `M` over a field in which the
orders of the wild groups `ι(G_{Q,j+1})` are invertible: **`card_mul_swanQ`**:
`|I_Q| Sw_Q(τ ∘ ι) = Σ_{j < J} |W_Q(j)| (dim M - dim M_{ι W_Q(j)})`, with `Sw_Q` S4-Swan's `RamFn.swan` of `locQ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical Module

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)

section SWB

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]
variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {Gf : Type*} [Group Gf] [Fintype Gf]

theorem top_le_Jbd (Q : HeightOneSpectrum (Rinf Fq L)) :
    letI := actRinf Fq K L G
    (locQ Fq K L G Q).ramFn.top ≤ Jbd Fq L G := by
  letI := actRinf Fq K L G
  refine Finset.sup_le fun σ _ => ?_
  show ((locQ Fq K L G Q).ramFn.i σ).toNat - 1 ≤ _
  rw [toNat_ramFn_i]
  exact (Nat.sub_le _ _).trans (iQ_le_Jbd Fq L G _ Q)

end SWB

end RamanujanPetersson.GOS

end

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

/-- **O4u**: the finite places of an unramified cover have trivial inertia. -/
theorem hfin_of_unram (hun : IsUnramifiedSub (Rfin Fq (RatFunc Fq)) (RatFunc Fq) M) :
    letI := actRfin Fq (RatFunc Fq) M (M ≃ₐ[RatFunc Fq] M)
    ∀ Q : HeightOneSpectrum (Rfin Fq M), Q.asIdeal.inertia (M ≃ₐ[RatFunc Fq] M) = ⊥ :=
  fun Q => hun_rfin Fq M hun Q.asIdeal Q.isPrime

variable {M} (hMU : M ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

variable {Gf : Type} [Group Gf] (π : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) →* Gf)
  (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)

theorem iotaG_injective : Function.Injective (iotaG Fq hMU π hπM) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨σ, rfl⟩ := resPt_surjective (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU g
  rw [iotaG_resPt] at hg
  exact (resPt_eq_one_iff Fq hMU σ).2 ((hπM σ).1 hg)

theorem iotaG_surjective (hπs : Function.Surjective π) : Function.Surjective (iotaG Fq hMU π hπM) := by
  intro x
  obtain ⟨σ, rfl⟩ := hπs x
  exact ⟨_, iotaG_resPt Fq hMU π hπM σ⟩

end Cov

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtOrth_GosSw =====
section

/-!
# S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count

For the Artin-Schreier field `M_f` of `f ∈ 𝔽_q[T]` (`π = asPi`): **`val_asPi`** (the AS value of the cover is `asVal`),
**`iotaG_asPi`** (`iotaG = id`), **`swanQ_as`** (Swan conductor at `∞` of any representation: `N · cod`),
`invCardAs` (`|Gal(M_f/K)|` invertible in `𝔽_l`) and the arithmetic step `count_alg`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- `iotaG` of `asPi` is the identity. -/
theorem iotaG_asPi : iotaG Fq (asMf_le Fq f) (asPi Fq f) (asPi_eq_one_iff Fq f) = MonoidHom.id _ := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨σ, rfl⟩ := asPi_surjective Fq f g
  exact iotaG_resPt Fq (asMf_le Fq f) (asPi Fq f) (asPi_eq_one_iff Fq f) σ

/-- The Swan conductor at `∞` of any representation of the AS group: `N · cod`. -/
theorem swanQ_as {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N)
    {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]
    (τ : Representation k (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) M) (Q0 : HeightOneSpectrum (Rinf Fq (asMf Fq f))) :
    swanQ Fq (RatFunc Fq) (asMf Fq f) (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f)
      (iotaG Fq (asMf_le Fq f) (asPi Fq f) (asPi_eq_one_iff Fq f)) τ Q0 =
      N * (Module.finrank k M - Module.finrank k (invariants τ) : ℕ) := by
  rw [swanQ_eq_swanInf Fq (asMf_mem Fq f), iotaG_asPi, MonoidHom.comp_id]
  rw [swanInf_as (covM Fq (asMf_mem Fq f)) Fq (asMf Fq f) τ Q0 h.eq h.ne_zero h.deg h.one_le h.coprime h.gen]
  show (N : ℚ) * ((Module.finrank k M - Module.finrank k (Swan.fixd τ ⊤) : ℕ) : ℚ) = _
  rw [fixd_top_eq]

end AS

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_GOS_C_GOSI =====
section

/-!
# S4-GOS-C, part GOSI: the integer Grothendieck-Ogg-Shafarevich identity on the concrete cover

`K = RatFunc 𝔽_q`, `G = Gal(M_f/K) ≅ Gf` (via `iotaG`), `τ` a representation of `Gf` on a finite `ℤ/l`-module `M`
(`l ∤ q`). With `χ(τ) = Σ_i (-1)^i dim (PC i ⊗ M)_{Gf}`, `W_Q(j) = G_{Q,j+1}` and `d_{Q,j} = dim M_{ι W_Q(j)}`:
**`gos_int`**: `|Gf| χ(τ) = |G| χ_c(K) dim M - Σ_{Q | ∞} Σ_{j < J} deg Q |W_Q(j)| (dim M - d_{Q,j})` in `ℤ`,
from Brauer's formula at every level `ℤ/l^n` (`brauer_lev`), `chiPC_eq_Phi`, `Φ = Σ_Q Σ_j [· ∈ W_Q(j)] deg Q`,
`Σ Φ = |G| χ_c(K)` and the wild groups being `p`-groups.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Transfer

end Transfer

section GOSI

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p]
variable [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))] [DecidableEq (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))] {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf] [IsGalois (RatFunc Fq) Mf] {Gf : Type} [Group Gf] [Fintype Gf]

theorem mem_WQ_iff {K L : Type*} [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
    [Algebra.IsSeparable (RatFunc Fq) K] [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
    [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
    [Algebra.IsSeparable (RatFunc Fq) L] [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L]
    [IsScalarTower (RatFunc Fq) K L] {G : Type*} [Group G] [Fintype G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] (Q : HeightOneSpectrum (Rinf Fq L)) (j : ℕ) (g : G) :
    g ∈ WQ Fq K L G Q j ↔ g ∈ lowerQ Fq K L G Q (j + 1) := by
  simp [WQ]

end GOSI

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_C_SWS =====
section

/-!
# S4-GOS-C, part SWS: the Swan conductors at conjugate places agree

`swanQ_conj`: `Sw_{σ Q} = Sw_Q` (S4-Swan's `swan_inertia_conj`); `exists_smul_eq_rinf`: places of `L` over the same
place of `K` are conjugate; **`sum_swanQ_of_conj`**: if all places over `∞` are conjugate to `Q₀`, then
`Σ_Q deg Q |I_Q| Sw_Q = Sw_{Q₀} Σ_Q deg Q |I_Q|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical Module
open scoped Pointwise

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)

section SWS

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]
variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {Gf : Type*} [Group Gf] [Fintype Gf]
  (ι : G →* Gf) (τ : Representation k Gf M)

theorem swanQ_conj [FiniteDimensional k M] (σ : G) {Q Q' : HeightOneSpectrum (Rinf Fq L)}
    (h : letI := actRinf Fq K L G; σ • Q.asIdeal = Q'.asIdeal) :
    swanQ Fq K L G ι τ Q' = swanQ Fq K L G ι τ Q := by
  letI := actRinf Fq K L G
  haveI := isGaloisGroup_rinf Fq K L G
  exact Swan.swan_inertia_conj (R := Rinf Fq K) (fun _ _ => rfl) σ h (τ.comp ι)

theorem sum_swanQ_of_conj [FiniteDimensional k M] (Q0 : HeightOneSpectrum (Rinf Fq L))
    (hconj : letI := actRinf Fq K L G; ∀ Q : HeightOneSpectrum (Rinf Fq L), ∃ σ : G, σ • Q0.asIdeal = Q.asIdeal) :
    letI := actRinf Fq K L G
    ∑ Q : HeightOneSpectrum (Rinf Fq L), (Places.deg Fq Q : ℚ) * Nat.card (Q.asIdeal.inertia G) *
        swanQ Fq K L G ι τ Q =
      swanQ Fq K L G ι τ Q0 * ∑ Q : HeightOneSpectrum (Rinf Fq L),
        (Places.deg Fq Q : ℚ) * Nat.card (Q.asIdeal.inertia G) := by
  letI := actRinf Fq K L G
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  obtain ⟨σ, hσ⟩ := hconj Q
  rw [swanQ_conj Fq K L G ι τ σ hσ]
  ring

end SWS

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_RAT =====
section

/-!
# S4-GOS-C, part RAT: the projective line `𝔽_q(x)`

For `F = 𝔽_q(x)`: `Σ_{P | ∞} ord_P(1/x) deg P = 1` (`degS_rat`), so there is exactly one place over `∞`
(`Subsingleton`), of degree one (`deg_PinfR`); `ℓ(0) = 1` (`ellF_zero_rat`); polynomials of degree `≤ k` lie in
`L(k P_∞)` (`le_ellF_DkR`), so Riemann-Roch gives **`genus_rat : g = 0`** and **`chiC_rat : χ_c(𝔸¹) = 1`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places ZetaSB RR CP4a.Hyp2

section RAT

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

instance subsingleton_infPlace_rat : Subsingleton (HeightOneSpectrum (Rinf Fq (RatFunc Fq))) :=
  ⟨infPlace_eq_rat Fq⟩

theorem ord_X_rat (P : HeightOneSpectrum (Rinf Fq (RatFunc Fq))) :
    Places.ord P (algebraMap Fq[X] (RatFunc Fq) X) = -1 := by
  have hX : (RatFunc.X : RatFunc Fq) ≠ 0 := RatFunc.X_ne_zero
  have h1 : algebraMap Fq[X] (RatFunc Fq) X * (1 / RatFunc.X) = 1 := by
    rw [RatFunc.algebraMap_X, mul_one_div_cancel hX]
  have h2 := Places.ord_mul P (f := algebraMap Fq[X] (RatFunc Fq) X) (g := (1 / RatFunc.X : RatFunc Fq))
    (by rw [RatFunc.algebraMap_X]; exact hX) (one_div_ne_zero hX)
  rw [h1, ord_one', (ord_deg_rat Fq P).1] at h2
  omega

end RAT

end

end RamanujanPetersson.GOS


end


