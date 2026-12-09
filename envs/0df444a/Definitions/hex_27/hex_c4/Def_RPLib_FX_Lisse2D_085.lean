-- Prove2me | Definitions.hex_27.hex_c4.Def_RPLib_FX_Lisse2D_085
-- name    : RPLib_FX_Lisse2D_085
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:01:17.041909+00:00
-- url     : https://prove2.me/theorems/27c499a2-c706-5001-8f09-ee14459f1ccb
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 085
-- statement:
--   File 085 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_PicDescent_D4c`: S4-PicDescent, part D4c: conorm of divisors and the Galois action
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
--   * `S4.Def_RP_JacComplete_FibG`: The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
--   * `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrO`: S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified
--   * `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
--   * `S4.Def_RP_ThetaCube_Reach`: S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`
--   * `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
--   * `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
--   * `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
--   * `S4.Def_RP_EtCompact_ParT5`: S4-EtCompact, (c) T5: sufficiency
--   * `S4.Def_RP_EtCompact_RelA1e`: S4-EtCompact, O9c assembly A7c (RelA1e): the boundary vertical `bdE`, `α₁` is surjective
--   * `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
--   * `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
--   * `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
--   * `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
--   * `S4.Def_RP_GOS_B_PlKc`: S4-GOS-B, part PlKc: a function field over `𝔽_q` and over its full constant field `k_E` (O6d glue)
--   * `S4.Def_RP_GOS_B_WeilE`: S4-GOS-B, part WeilE: the affine point counts of any function field satisfy an integer recurrence (O6d)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_d5.hex_7b.Def_RPLib_FX_Lisse2D_082
import Definitions.hex_00.hex_d2.Def_RPLib_FX_Lisse2D_083
import Definitions.hex_19.hex_d7.Def_RPLib_FX_Lisse2D_084

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 085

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
* `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_PicDescent_D4c`: S4-PicDescent, part D4c: conorm of divisors and the Galois action
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
* `S4.Def_RP_JacComplete_FibG`: The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
* `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrO`: S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified
* `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
* `S4.Def_RP_ThetaCube_Reach`: S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`
* `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
* `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_Bas`: S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
* `S4.Def_RP_EtCompact_ParT5`: S4-EtCompact, (c) T5: sufficiency
* `S4.Def_RP_EtCompact_RelA1e`: S4-EtCompact, O9c assembly A7c (RelA1e): the boundary vertical `bdE`, `α₁` is surjective
* `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
* `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
* `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
* `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
* `S4.Def_RP_GOS_B_PlKc`: S4-GOS-B, part PlKc: a function field over `𝔽_q` and over its full constant field `k_E` (O6d glue)
* `S4.Def_RP_GOS_B_WeilE`: S4-GOS-B, part WeilE: the affine point counts of any function field satisfy an integer recurrence (O6d)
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

/-- The index formula `[A : A(D) + F] = q ^ (ℓ D - deg D + γ)`. -/
theorem rI_adeles (hd : d.Axioms) (D : ι →₀ ℤ) :
    rI (d.AD D ⊔ d.Fs) d.adeles = Fintype.card Fq ^ d.iota D := by
  obtain ⟨D0, h0⟩ := exists_gamma hd
  have hD : D ≤ D ⊔ D0 := le_sup_left
  rw [adeles_eq hd h0 (le_sup_right : D0 ≤ D ⊔ D0), (ell_sub_le hd.1 hD).2]
  congr 1
  have e2 := defect_eq_gamma hd h0 (le_sup_right : D0 ≤ D ⊔ D0)
  have hle := (ell_le_of_le hd.1 hD).1
  have h1 := (ell_sub_le hd.1 hD).1
  have := iota_eq hd D
  omega

/-- `A = A(D) + F` once `deg D > deg D0 + γ`. -/
theorem adeles_le_of_degD (hd : d.Axioms) {D0 D : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (hD : d.degD D0 + d.gamma < d.degD D) : d.adeles ≤ d.AD D ⊔ d.Fs := by
  have hpos : 0 < d.ell (D - D0) := by
    have := defect_le_gamma hd (D - D0); rw [degD_sub] at this; omega
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_of_ell_pos hpos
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
    (adeles_eq hd h0 hzD).le (d.mul_mem_adeles z⁻¹ hα)
  have := d.mul_mem_AD_sup_Fs hz0 hβ
  rw [add_sub_cancel_right] at this
  convert this using 1
  funext i; simp [hz0]

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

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

theorem riemann_inequalityF (D : Places.Divisor Fq F) :
    D.deg + ellF Fq F 0 - genusF Fq F ≤ ellF Fq F D :=
  Data.riemann_inequality ffData_axioms D

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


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

theorem numPoints_eq_sum_low {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    numPoints Fq F m = ∑ P ∈ (lowPlaces Fq F n).filter (fun P => P.deg ∣ m), P.deg := by
  classical
  have hm : m ≠ 0 := by omega
  rw [numPoints, dif_neg hm]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext P
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, mem_lowPlaces]
  exact ⟨fun h => ⟨(Nat.le_of_dvd (by omega) h).trans hmn, h⟩, fun h => h.2⟩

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

end Delta

section Classes

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

theorem cls_div_add {f : F} (hf : f ≠ 0) (D : Divisor Fq F) :
    cls Fq F (Places.div f + D) = cls Fq F D := by
  apply QuotientAddGroup.eq.mpr
  refine (mem_princ Fq F).mpr ⟨f⁻¹, inv_ne_zero hf, ?_⟩
  rw [div_inv' Fq hf]
  abel

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_PicDescent_D4c =====
section

/-!
# S4-PicDescent, part D4c: conorm of divisors and the Galois action

For `h : RR.IsConstExt Fq F L F' c`:
* `conorm h : Divisor Fq F →+ Divisor L F'`, `conorm h D P' = D (P' ∩ F)`; `conorm_div` (`ι (div f) = div f'`),
  `deg_conorm` (`deg ι D = deg D`), `conorm_injective`.
* `actD h τ : Divisor L F' ≃+ Divisor L F'`, `(actD τ D) P' = D (τ⁻¹ P')`; `div_gal` (`div (gal τ f) = actD τ (div f)`),
  `actD_conorm` (conorms are invariant), `exists_conorm_eq` (invariant divisors are conorms).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Conorm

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

theorem actD_conorm (τ : L ≃ₐ[Fq] L) (D : Divisor Fq F) : actD h τ (conorm h D) = conorm h D := by
  ext P'
  rw [actD_apply, conorm_apply, conorm_apply, contract_plE]

/-- **Invariant divisors are conorms.** -/
theorem exists_conorm_eq (D' : Divisor L F') (hD : ∀ τ, actD h τ D' = D') : ∃ D, conorm h D = D' := by
  classical
  choose lift hlift using exists_contract_eq h
  refine ⟨Finsupp.onFinset (D'.support.image (contract h)) (fun P => D' (lift P)) (fun P hP =>
    Finset.mem_image.2 ⟨lift P, Finsupp.mem_support_iff.2 hP, hlift P⟩), ?_⟩
  ext P'
  rw [conorm_apply, Finsupp.onFinset_apply]
  obtain ⟨τ, hτ⟩ := exists_plE_of_contract_eq h (lift (contract h P')) P' (hlift _)
  calc D' (lift (contract h P')) = actD h τ D' (lift (contract h P')) := by rw [hD]
    _ = D' P' := by rw [actD_apply, ← hτ]

end Conorm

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

theorem actD_pow_of_fixed (τ : L ≃ₐ[Fq] L) {D : Divisor L F'} (hD : actD h τ D = D) (n : ℕ) :
    actD h (τ ^ n) D = D := by
  induction n with
  | zero => rw [pow_zero, actD_one]
  | succ n ih => rw [pow_succ', actD_mul, ih, hD]

/-- A Frobenius-fixed divisor is fixed by all of `Gal(L/Fq)`. -/
theorem actD_forall_of_frob {D : Divisor L F'} (hD : actD h (frobL Fq L) D = D) (τ : L ≃ₐ[Fq] L) :
    actD h τ D = D := by
  obtain ⟨n, rfl⟩ := exists_frobL_pow τ
  exact actD_pow_of_fixed h _ hD n

/-! ### The Frobenius on `F'` -/

/-! ### `Pic` -/

end Descent

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_E3 =====
section

/-!
# S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers

`X̄ = F̄ ⊗ K` is modelled inside `Ω` (algebraically closed) as the union of the constant field extensions
`F_n = Fc Fq F Ω n`; the levels `lev j = (j+1)!` are cofinal for divisibility.
* `PicBar Ω hk`: the direct limit of `Pic(F_{lev j})` along the conorm maps `tr` (= `conNN`), i.e. `Pic(X̄)`;
* `piBar`: the arithmetic Frobenius `π` (`x ↦ x ^ q` on the constants) acting on `Pic(X̄)`;
* `degBar`, `PicBar0 = ker degBar` (`Pic⁰(X̄)`);
* `toBar m : Pic(F_m) →+ Pic(X̄)`, injective, with image `fixedBar m = Pic(X̄)^(π^m)`:
  **`picBarEquiv m : Pic(F_m) ≃+ Pic(X̄)^(π^m)`**, **`pic0BarEquiv m : Pic⁰(F_m) ≃+ Pic⁰(X̄)^(π^m)`**;
* the base level: `picBaseEquiv : Pic(F) ≃+ Pic(X̄)^π`, `pic0BaseEquiv : Pic⁰(F) ≃+ Pic⁰(X̄)^π`;
* `classNumber_bar`: `#Pic⁰(X̄)^(π^m) = h_m = L_m(1) = Π (1 - ω_i ^ m)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Bar

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

variable (Fq F Ω) in
/-- `Pic(F_{(j+1)!})`. -/
abbrev PicL (j : ℕ) : Type _ := Pic (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))

/-! ### The arithmetic Frobenius on `Pic(X̄)` -/

/-! ### Degree and `Pic⁰(X̄)` -/

/-! ### `Pic(F_m) → Pic(X̄)` and descent -/

section Descent

/-! ### The base level `m = 1` and class numbers -/

end Descent

end Bar

end RamanujanPetersson.PicDescent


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

section Range

end Range

section Equiv

variable {F' : Type*} [Field F'] [Algebra K F'] [Algebra K[X] F'] [Algebra (RatFunc K) F']
  [IsScalarTower K[X] (RatFunc K) F'] [IsScalarTower K K[X] F'] [FunctionField K F']
  [Algebra.IsSeparable (RatFunc K) F']

theorem ord_placeMap (σ : F ≃ₐ[K] F') (P : Place K F) (f : F) : (placeMap σ P).ord (σ f) = P.ord f := by
  rw [ord_eq_neg_log, ord_eq_neg_log, placeVal_placeMap, Valuation.comap_apply]
  have e : (σ.symm : F' →+* F) (σ f) = f := σ.symm_apply_apply f
  rw [e]

end Equiv

end PlaceF

end RamanujanPetersson.JacComplete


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

theorem mem_LFK {D : Places.Divisor K F} {f : F} (hf : f ≠ 0) :
    f ∈ LFK K F D ↔ 0 ≤ PlacesK.div f + D := by
  rw [(ffDataK K F).mem_LD_iff_div hf, ffDataK_div]

theorem ellFK_zero_of_bot (h : Places.constField K F = ⊥) : ellFK K F 0 = 1 := by
  rw [ellFK_zero, h, IntermediateField.finrank_bot]

/-! #### Full constant field `K` (`ℓ(0) = 1`), e.g. a geometrically integral curve over `K` -/

section FullConstantFieldK

end FullConstantFieldK

end ConcreteK

/-! ### The pole-divisor family and constant field extensions (port of S3 `RR_D` to any `K`) -/

section PoleFamilyK

end PoleFamilyK

section ConstantFieldExtensionK

end ConstantFieldExtensionK

end RamanujanPetersson.RR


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

theorem incB_genF (μ : K) :
    incB K (GenF K F h) (algebraMap K[X] (Rfin K (GenF K F h)) (X - C μ)) =
      genEquiv K F h (h - algebraMap K F μ) := by
  rw [incB_apply, ← IsScalarTower.algebraMap_apply, genAlg_apply, map_sub, aeval_X, aeval_C]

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

/-- **Converse of `div_of_card`.** -/
theorem card_of_cnt_le_one {s : Rfin K F} {Hn : Places.Divisor K F} (hs0 : s ≠ 0) (hHn : IsInf Hn)
    (hs : ExactPoleH s Hn) (h1 : ∀ φ, Places.cnt (ptP φ) s ≤ 1) {Z : Finset (Rfin K F →ₐ[K] K)}
    (hZ : ∀ φ, φ ∈ Z ↔ φ s = 0) : (Z.card : ℤ) = Hn.deg := by
  have hT : (PlacesK.finite_cnt hs0).toFinset = Z.image ptP := by
    ext P
    obtain ⟨φ, rfl⟩ := exists_ptP P
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
    constructor
    · intro h
      exact ⟨φ, (hZ φ).2 (mem_ptP.1 ((cnt_ne_zero_iff _ hs0).1 h)), rfl⟩
    · rintro ⟨ψ, hψ, e⟩
      rw [← e]
      exact (cnt_ne_zero_iff _ hs0).2 (mem_ptP.2 ((hZ ψ).1 hψ))
  have hA := PlacesK.finrank_quot_span (K := K) hs0
  have h2 := finrank_quot_of_exactPoleH hs0 hHn hs
  rw [hT, Finset.sum_image (fun a _ b _ e => ptP_injective e)] at hA
  simp only [deg_eq_one, mul_one] at hA
  have hone : ∀ φ ∈ Z, Places.cnt (ptP φ) s = 1 := fun φ hφ => by
    have := (cnt_ne_zero_iff _ hs0).2 (mem_ptP.2 ((hZ φ).1 hφ))
    have := h1 φ
    omega
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one] at hA
  rw [← hA]
  exact h2

end SecB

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

theorem ellFK_def (D : Places.Divisor K F) : ellFK K F D = finrank K (LFK K F D) := rfl

variable [IsAlgClosed K]

/-- `ℓ(D) = 1` for `D ≥ 0`: every element of `L(D)` is a constant. -/
theorem const_of_ellFK_eq_one {D : Places.Divisor K F} (hD : 0 ≤ D) (h : ellFK K F D = 1) :
    ∀ f ∈ LFK K F D, ∃ c : K, f = algebraMap K F c := by
  intro f hf
  have h1 : (⟨1, one_mem_LFK hD⟩ : LFK K F D) ≠ 0 := fun e => one_ne_zero (congrArg Subtype.val e)
  rw [ellFK_def] at h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 h ⟨f, hf⟩
  refine ⟨c, ?_⟩
  have e : c • (1 : F) = f := congrArg Subtype.val hc
  rw [← e, Algebra.smul_def, mul_one]

variable (K F) in
/-- `C` is nonspecial: `L(Zdiv C)` is the constants. -/
def IsNS (C : Finset (Places.Rfin K F →ₐ[K] K)) : Prop :=
  ∀ f ∈ LFK K F (Zdiv C), ∃ c : K, f = algebraMap K F c

theorem ellFK_zero' : ellFK K F 0 = 1 := ellFK_zero_of_bot constField_eq_bot'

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

/-- The multiplication `G ×_k G ⟶ G`. -/
noncomputable def mu : pullback (sG C.H) (sG C.H) ⟶ G C.H :=
  glueG C.H C.sGG (fun _ : C.H => pullback (sG C.H) (X ↘ Spec (.of k))) C.jB (fun τ => C.mapR τ ≫ C.act)
    C.mu_cov C.mu_over C.mu_comp

lemma mu_over' : C.mu ≫ sG C.H = C.sGG :=
  glueG_over C.H C.sGG (fun _ : C.H => pullback (sG C.H) (X ↘ Spec (.of k))) C.jB (fun τ => C.mapR τ ≫ C.act)
    C.mu_cov C.mu_over C.mu_comp

/-- The value of `μ` at a closed point: `PtT (μ t) = PtT (pr₁ t) * PtT (pr₂ t)`. -/
theorem PtT_mu (t : (pullback (sG C.H) (sG C.H) : Scheme.{u})) (ht : IsClosed {t}) :
    C.PtT (C.mu t) = C.PtT (pullback.fst (sG C.H) (sG C.H) t) * C.PtT (pullback.snd (sG C.H) (sG C.H) t) := by
  obtain ⟨τ, p, rfl⟩ := C.mu_cov t ht
  have hp : IsClosed {p} := isClosed_of_inj _ (C.jB τ).continuous (C.jB τ).isOpenEmbedding.injective p ht
  have hx := isClosed_singleton_apply C.sGX (X ↘ Spec (.of k)) _ pullback.condition.symm p hp
  have e : C.mu (C.jB τ p) = C.act (C.mapR τ p) :=
    glueG_apply C.H C.sGG (fun _ : C.H => pullback (sG C.H) (X ↘ Spec (.of k))) C.jB
      (fun τ => C.mapR τ ≫ C.act) C.mu_cov C.mu_over C.mu_comp τ p
  have f1 : pullback.fst (sG C.H) (sG C.H) (C.jB τ p) = pullback.fst (sG C.H) (X ↘ Spec (.of k)) p :=
    congrArg (fun φ => φ p) (C.jB_fst τ)
  have f2 : pullback.snd (sG C.H) (sG C.H) (C.jB τ p) = ι C.H τ (pullback.snd (sG C.H) (X ↘ Spec (.of k)) p) :=
    congrArg (fun φ => φ p) (C.jB_snd τ)
  rw [e, (C.PtT_mapR_act τ p hp).2, f1, f2, C.PtT_ι τ _ hx]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Inv =====
section

/-!
# Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point

* `Uv v`: the open `{x | (v, x) ∈ range Ψ}` of `X`; on it `sv v := trS (secL v) Ψ` picks `z ∈ Ω` with
  `m z = v`, `pr₂ z = x`, so `λ_{pr₁ z} = λ_v λ_x⁻¹`;
* `ginv`: glued over the charts `ι σ` restricted to `Uv v`, from `x ↦ R_{σ⁻¹} (ι λ_v⁻¹ (pr₁ z))`;
  `PtT (ginv g) = (PtT g)⁻¹` at closed points;
* `ptH h`: the closed point of `G` named by `h ∈ H`; `eta`: the `k`-point at `ptH 1`.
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

lemma eta_over : C.eta ≫ sG C.H = 𝟙 _ := pointOfClosedPoint_comp (sG C.H) (C.ptH 1) (C.isClosed_ptH 1)

lemma eta_apply (s : Spec (.of k)) : C.eta s = C.ptH 1 :=
  pointOfClosedPoint_apply (sG C.H) (C.ptH 1) (C.isClosed_ptH 1) s

lemma PtT_eta (s : Spec (.of k)) : C.PtT (C.eta s) = 1 := by
  rw [C.eta_apply, C.PtT_ptH, Subgroup.coe_one]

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

/-- The unit of `GO`. -/
noncomputable def oneO : 𝟙_ (Over (Spec (.of k))) ⟶ C.GO := Over.homMk C.eta C.eta_over

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_PicK =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field

For a function field `F / K(x)` over an arbitrary field `K` (S4-JacRRFam's Fintype-free divisors):
* `PrincK K F`: the principal divisors; `PicK K F = Divisor ⧸ PrincK`; `clsK`; `degPicK`; `Pic0K K F := ker degPicK`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

section PicK

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {F} in
theorem divK_inv {f : F} (hf : f ≠ 0) : (PlacesK.div f⁻¹ : Places.Divisor K F) = -PlacesK.div f := by
  rw [← one_div, PlacesK.div_div one_ne_zero hf, divK_one, zero_sub]

/-- The principal divisors of `F / K`. -/
noncomputable def PrincK : AddSubgroup (Places.Divisor K F) where
  carrier := {D | ∃ f : F, f ≠ 0 ∧ (PlacesK.div f : Places.Divisor K F) = D}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_ne_zero hf hg, PlacesK.div_mul hf hg⟩
  zero_mem' := ⟨1, one_ne_zero, divK_one K F⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f⁻¹, inv_ne_zero hf, divK_inv K hf⟩

end PicK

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

/-- The exponent `n` with `x'^n w ∈ Rfin K F'`. -/
noncomputable def convN (w : Rfin K F) : ℕ := (exists_uc_pow_mul_chartRing c0 w).choose

/-- `x'^n w` as an element of `Rfin K F'`. -/
noncomputable def convW (w : Rfin K F) : Rfin K (SynF K F c0) :=
  rfinG c0 ⟨_, (exists_uc_pow_mul_chartRing c0 w).choose_spec⟩

section ConvSym

end ConvSym

end AJConv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGen =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`

* `exists_pool`: arbitrarily large finite sets of points off the roots of `b(x)`.
* `PtY K F c0` (points of `B' = Rfin F'` off `x = ∞`), `tpY` (their `F`-points, injective).
* `goodY_ext`: nonspecial `b`-generic sets of such points extend off any finite set.
* `symPt_convPt_eq`: the converted point depends only on the support.
* **`exists_piece_through`**: every closed point `Q0` of `B'` lies on some piece `Spec LocR c0 D c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AJGen

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

/-- Good sets: nonspecial and `b`-generic. -/
def GoodY (b : K[X]) (C : Finset (PtY K F c0)) : Prop :=
  ellFK K (SynF K F c0) (Zdiv (C.map (Function.Embedding.subtype _))) = 1 ∧
    ∀ e ∈ C, b.eval (e.1 (xB K (SynF K F c0))) ≠ 0

end AJGen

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

variable (K F) in
/-- The curve `X1 = Sym¹ X`. -/
noncomputable abbrev X1 : Scheme.{u} := SymX K (algebraMap K[X] F X) 1

end AJ1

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

/-- `σ_*` on divisors. -/
noncomputable def sigD : Places.Divisor (kbar Fq Ω) (Fbar Fq F Ω) ≃+ Places.Divisor (kbar Fq Ω) (Fbar Fq F Ω) :=
  Finsupp.domCongr (sigPl Fq F Ω hk)

theorem sigD_apply (D : Places.Divisor (kbar Fq Ω) (Fbar Fq F Ω)) (Q : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) :
    sigD Fq F Ω hk D Q = D ((sigPl Fq F Ω hk).symm Q) := rfl

/-- **`div (σ f) = σ_* (div f)`**. -/
theorem div_sig (f : Fbar Fq F Ω) :
    (PlacesK.div (sig Fq F Ω hk f) : Places.Divisor (kbar Fq Ω) (Fbar Fq F Ω)) =
      sigD Fq F Ω hk (PlacesK.div f) := by
  ext Q
  obtain ⟨P, rfl⟩ := (sigPl Fq F Ω hk).surjective Q
  rw [sigD_apply, PlacesK.div_apply, PlacesK.div_apply, Equiv.symm_apply_apply, ord_sigPl,
    AlgEquiv.symm_apply_apply]

theorem deg_sigD (D : Places.Divisor (kbar Fq Ω) (Fbar Fq F Ω)) :
    Places.Divisor.deg (sigD Fq F Ω hk D) = D.deg := by
  unfold Places.Divisor.deg
  rw [show sigD Fq F Ω hk D = Finsupp.mapDomain (sigPl Fq F Ω hk) D from
      Finsupp.equivMapDomain_eq_mapDomain _ _,
    Finsupp.sum_mapDomain_index (fun _ => by ring) (fun _ _ _ => by ring)]
  simp only [placeDeg_one]

end SigPl

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrO =====
section

/-!
# S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified

* generic: `ord_liesOver_mul` (`ord_w (x) = e(w | v) · ord_v x` for `w` over `v`, from Mathlib `valuation_liesOver`);
* `ord_contFinB_mul`, `ord_contInfB_mul` (the same for the contraction to a level);
* `placeOrd_inl_bar/inr_bar` (`Place.ord` on `F-bar`, which has no `Fintype` constants);
* **`ord_contFinB`, `ord_contInfB`, `ord_contB`**: `ord_{contB j P} f = ord_P f` for `f ∈ F_{lev j}` (a uniformizer of
  `P` lies in some level `M`, forcing `e = 1` there, and the levels are unramified over each other).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section GenOrd

end GenOrd

section Unram

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]

theorem placeOrd_inl_bar (w : HeightOneSpectrum (Rfin (kbar Fq Ω) (Fbar Fq F Ω))) (f : Fbar Fq F Ω) :
    Places.Place.ord (Sum.inl w : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) f = Places.ord w f := rfl

theorem placeOrd_inr_bar (w : HeightOneSpectrum (Rinf (kbar Fq Ω) (Fbar Fq F Ω))) (f : Fbar Fq F Ω) :
    Places.Place.ord (Sum.inr w : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) f = Places.ord w f := rfl

end Unram

end RamanujanPetersson.JacFrob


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

open RamanujanPetersson.Places (Place Rfin Rinf)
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

/-- `R1 ⊆ B_{c0}[1/x']`. -/
theorem exists_uc_pow_mul_bc {z : F} (hz : z ∈ R1 F c0) :
    ∃ n : ℕ, uc (algebraMap K[X] F X) c0 ^ n * z ∈ Bc F c0 := by
  have hu := uc_mem_bc (F := F) c0
  rw [R1, Algebra.sup_def] at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | hz
    · exact ⟨0, by simpa using hz⟩
    · exact exists_uc_pow_mul_chartRing c0 ⟨z, hz⟩
  | algebraMap r => exact ⟨0, by simpa using Subalgebra.algebraMap_mem (Bc F c0) r⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n, ?_⟩
    have e : uc (algebraMap K[X] F X) c0 ^ (m + n) * (a + b) =
        uc (algebraMap K[X] F X) c0 ^ n * (uc (algebraMap K[X] F X) c0 ^ m * a) +
          uc (algebraMap K[X] F X) c0 ^ m * (uc (algebraMap K[X] F X) c0 ^ n * b) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hu n) hm) (mul_mem (pow_mem hu m) hn)
  | mul a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact mul_mem hm hn

/-- `R1 ⊆ Rfin[1/(x - c0)]`. -/
theorem exists_sub_pow_mul_rfin_R1 {z : F} (hz : z ∈ R1 F c0) :
    ∃ n : ℕ, ∃ w : Rfin K F, (w : F) = (algebraMap K[X] F X - algebraMap K F c0) ^ n * z := by
  rw [R1, Algebra.sup_def] at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | hz
    · exact exists_sub_pow_mul_rfin c0 hz
    · exact ⟨0, ⟨z, hz⟩, by rw [pow_zero, one_mul]⟩
  | algebraMap r =>
    refine ⟨0, algebraMap K[X] (Rfin K F) (C r), ?_⟩
    rw [pow_zero, one_mul]
    change algebraMap K[X] F (C r) = _
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  | add a b _ _ ha hb =>
    obtain ⟨m, w1, hw1⟩ := ha
    obtain ⟨n, w2, hw2⟩ := hb
    refine ⟨m + n, xcR F c0 ^ n * w1 + xcR F c0 ^ m * w2, ?_⟩
    push_cast
    rw [coe_xcR, hw1, hw2]
    ring
  | mul a b _ _ ha hb =>
    obtain ⟨m, w1, hw1⟩ := ha
    obtain ⟨n, w2, hw2⟩ := hb
    refine ⟨m + n, w1 * w2, ?_⟩
    push_cast
    rw [hw1, hw2]
    ring

end PlusC

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Reach =====
section

/-!
# S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`

**`reach`**: let `Z ⊆ X1^n` be closed and irreducible and `U` open with `Z ∩ U ≠ ∅`. If for every `K`-point `p`
with `p ∈ Z ∩ U` every coordinate line through `p` lies in `Z`, then `Z = X1^n`.
Proof by induction, `X1^(n+1) = X1^n ⊗ X1` with the open projection `π`: the fibre of `π` through a closed point
of `Z ∩ U` is the last line through it (`mem_range_line_last`), so `Z = π⁻¹(closure (π (Z ∩ U ∩ closed)))` (open
map + Jacobson); the image satisfies the hypothesis on `X1^n` (the other lines project to lines).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

universe u

section Reach

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The conclusion of `reach` on `X1^n`. -/
def Reach (n : ℕ) : Prop :=
  ∀ Z U : Set (PP K F n).left, IsClosed Z → IsIrreducible Z → IsOpen U → (Z ∩ U).Nonempty →
    LinesIn K F n Z U → Z = Set.univ

lemma reach_zero : Reach K F 0 := by
  unfold Reach
  intro Z U _ _ _ hZU _
  have : Subsingleton (PP K F 0).left := (inferInstance : Subsingleton (Spec (.of K)))
  obtain ⟨z, hz, -⟩ := hZU
  exact Set.eq_univ_of_forall fun x => Subsingleton.elim z x ▸ hz

end Reach

end RamanujanPetersson.ThetaCube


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

/-- Regularity at a place outside the support of `H`. -/
theorem ord_nonneg_of_mem_LFK {H : Places.Divisor K F} {f : F} (hf : f ∈ LFK K F H) {P : Place K F}
    (hP : H P = 0) : 0 ≤ P.ord f := by
  by_cases h0 : f = 0
  · subst h0
    rcases P with P | P
    · show (0 : ℤ) ≤ -WithZero.log (P.valuation F (0 : F))
      simp
    · show (0 : ℤ) ≤ -WithZero.log (P.valuation F (0 : F))
      simp
  · have h1 := Finsupp.le_def.mp ((mem_LFK h0).mp hf) P
    rw [Finsupp.zero_apply, Finsupp.add_apply, PlacesK.div_apply, hP, add_zero] at h1
    exact h1

end Eff

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_NZ =====
section

/-!
# S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
* `ellFK_add_div`, `ellFK_of_clsK_eq`: `ℓ` only depends on the divisor class;
* `sliceRow_of_ne`: the constant rows of a slice are the values at `ptC`;
* **`slice_ne_zero`**: the slice with one variable row is nonzero when `ℓ(H - Zsl) ≤ 1`;
* **`slice_ne_zero_const`**: the all-constant slice is nonzero when `ℓ(H - Zall) = 0`.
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

section NZ

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- `ℓ(D + div z) = ℓ(D)`. -/
theorem ellFK_add_div {z : F} (hz : z ≠ 0) (D : Places.Divisor K F) :
    ellFK K F (D + PlacesK.div z) = ellFK K F D := by
  have h := (ffDataK K F).ell_add_div hz D
  rwa [ffDataK_div] at h

end NZ

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Asm1 =====
section

/-!
# S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `tauS`, `j0S`: the enumeration of the block `{k | β k ∈ S}`;
* `HS`, `YS`, `Vp`, `VS`: the correction divisors; **`cancel_VS`**: their signed cube sum is `0`;
* **`test_S`**: off `bad i0`, both sides avoid and `cpull det_S = cpull Θ_S + VS_S (p_{i0})`.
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

section Asm1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- `H_S := (g + r + |block S| - 1) [P0]`. -/
noncomputable def HS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (r : ℕ) : Places.Divisor K F :=
  ((genusFK K F : ℤ) + r + (Finset.univ.filter (fun k => β k ∈ S)).card - 1) • Finsupp.single P0 (1 : ℤ)

end Asm1

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Bas =====
section

/-!
# S4-ThetaCube, file Bas (D-C3, part 2): the blocks and the bases of `L(H_S)`
* `b3 g : Fin (3g) → Fin 3`, three blocks of size `g` (`card_blk3`);
* `HS_apply_ne`, `deg_HS`: `H_S` lives at `P0`;
* `exists_fR`: a `K`-basis of `L(H)` inside `Rfin` when `H` has no finite part;
* **`exists_fR_HS`**: for an infinite `P0` and `r ≥ g`, a basis `h^S` of `L(H_S)` indexed by `Fin |S-block| ⊕ Fin r`.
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

section Bas

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

theorem HS_apply_ne (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (r : ℕ) {Q : Place K F} (hQ : Q ≠ P0) :
    HS P0 n β S r Q = 0 := by
  classical
  rw [HS, Finsupp.smul_apply, Finsupp.single_apply, if_neg fun h => hQ h.symm, smul_zero]

theorem deg_HS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (r : ℕ) :
    (HS P0 n β S r).deg = (genusFK K F : ℤ) + r + (Finset.univ.filter (fun k => β k ∈ S)).card - 1 := by
  rw [HS, Finsupp.smul_single_one, deg_single']

end Bas

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_BrSig =====
section

/-!
# S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions

* `sig_incF`: on a level, `σ` is the level Frobenius `frobF`;
* `plE_contB`: `frob⁻¹ (contB j P) = contB j (σ⁻¹ P)`;
* `psiD_actD`, **`Psi_piBar`**: `Ψ ∘ π = σ_* ∘ Ψ` on `Pic(X-bar)`; `Psi_symm_sigPic`, `Psi0Equiv_piBar`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places ZetaSB RamanujanPetersson.JacComplete

section BrSig

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

theorem isLeft_sigPl_symm (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) :
    ((sigPl Fq F Ω hk).symm P).isLeft = P.isLeft := by
  rcases P with w | w <;> rfl

theorem ord_sigPl_symm (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) (f : Fbar Fq F Ω) :
    ((sigPl Fq F Ω hk).symm P).ord f = P.ord (sig Fq F Ω hk f) := by
  have h := ord_sigPl Fq F Ω hk ((sigPl Fq F Ω hk).symm P) (sig Fq F Ω hk f)
  rw [Equiv.apply_symm_apply, AlgEquiv.symm_apply_apply] at h
  exact h.symm

end BrSig

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_EtCompact_ParT5 =====
section

/-!
# S4-EtCompact, (c) T5: sufficiency

* **`exists_resPush_eq`** (T5): every class in `H1par` comes from `H¹(P¹, j_* G)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **(T5) Sufficiency**: every unramified class comes from `H¹(P¹, j_* G)`. -/
theorem exists_resPush_eq {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    (x : CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤)
    (hx : x ∈ CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
      (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1)) :
    ∃ e : H Λ ((push j Λ).obj G) 1, h1Equiv A K hG (ParInj.resPush j G e) = x := by
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨-, hzp⟩ := hz
  let R := Classical.choice (nonempty_realExt A K hG (isCocycle_cz z) (isLocallyConstant_cz z))
  have key : ∀ τ, EssSurj.fibRep A K R.P R.lis τ R.w - R.w = gs A R.f (cz z τ) := by
    intro τ
    obtain ⟨σ, rfl⟩ := genToPi1_surjective A K τ
    exact (congrArg (· - R.w) (LinearMap.congr_fun (EssSurj.fibRep_genToPi1 A K R.P R.lis σ) R.w)).trans
      (R.real.coc σ)
  have hfix : ∀ s : P1 k, s ∉ Set.range j → ∃ w' ∈ invH (EssSurj.fibRep A K R.P R.lis) (Inert.inertP1 K j s),
      (((geomPtAt (genPt A)).stalkF Λ).map R.g).hom w' = oneStalk Λ (genPt A) := by
    intro s hs
    obtain ⟨b, hb⟩ := hzp ⟨s, hs⟩
    have h0 : gs A R.g (gs A R.f b) = 0 :=
      (gs_comp_apply A R.f R.g b).symm.trans ((congrArg (fun φ => gs A φ b) R.zero).trans (by simp [gs]))
    refine ⟨R.w - gs A R.f b, (mem_invH _ _ _).2 fun τ hτ => ?_,
      (map_sub _ _ _).trans ((congrArg₂ (· - ·) R.real.one h0).trans (sub_zero _))⟩
    have h2 : cz z τ = EssSurj.fibRep A K G hG τ b - b := hb ⟨τ, Subgroup.mem_top τ⟩ hτ
    have h3 := fibRep_natural A K hG R.lis R.f τ b
    have hw : EssSurj.fibRep A K R.P R.lis τ R.w =
        gs A R.f (EssSurj.fibRep A K G hG τ b) - gs A R.f b + R.w :=
      sub_eq_iff_eq_add.1 ((key τ).trans ((congrArg (gs A R.f) h2).trans (map_sub _ _ _)))
    exact (map_sub _ _ _).trans ((congrArg₂ (· - ·) hw h3.symm).trans (by abel))
  have : Epi R.g := R.se.epi_g
  have hep := ParSuf.epi_push j K R.lis R.g hfix
  refine ⟨(Ext.mk₀ (unitPush j)).comp (push_shortExact j R.se hep).extClass (zero_add 1), ?_⟩
  have hk : (h1Equiv A K hG).symm (CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ z) = R.se.extClass :=
    h1Equiv_symm_mk A K hG z
  rw [resPush_unitPush j R.se hep, ← hk, AddEquiv.apply_symm_apply]

end P1

end RamanujanPetersson.EtCompact.ParExt

end

end

-- ===== S4.Def_RP_EtCompact_RelA1e =====
section

/-!
# S4-EtCompact, O9c assembly A7c (RelA1e): the boundary vertical `bdE`, `α₁` is surjective

* `bdE`, `alpha1_eq`, `bdV`, `bdPre`, **`alpha1_surjective`**.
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

/-- The preimage data for `α₁`-surjectivity. -/
def bdPre (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (β : CurveCoh.bdryInv (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1)) (s : S) :
    stalk Λ (bdQ j G) s :=
  (bdE j K hG ⟨s.1, (hS s.1).1 s.2⟩).symm (bdV j K hG β ⟨s.1, (hS s.1).1 s.2⟩)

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

include hE in
theorem mem_uE_symm (x : maxUnram (Rfin Fq K) K) :
    (ιE K E).symm (x : AlgebraicClosure K) ∈ maxUnram (Rfin (Kc Fq E) E) E := by
  rw [maxUnram_rfin_Kc Fq E, mem_maxUnram_iff_of_sub Fq[X] K E hE (ιE K E), AlgEquiv.apply_symm_apply,
    ← maxUnram_rfin Fq K]
  exact x.2

/-! ### The chart of `K` over `∞` in terms of `O_∞(𝔽_q)` -/

end ChartE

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

end BlockE

section FixGen

end FixGen

section CongrGen

end CongrGen

section EOpen

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- Transport of the fixed-point property: a point of `K_U` (`Rfin` chart) fixed by `H` lies in `E`. -/
theorem mem_E_of_fix (H : Subgroup (Pi1 (Rfin Fq K) K)) (E : IntermediateField K (AlgebraicClosure K))
    (hfixE : ∀ z : maxUnram Fq[X] K,
      (∀ τ' ∈ H.comap (pi1Congr (maxUnram_rfin Fq K).symm).toMulEquiv.toMonoidHom, τ' z = z) →
        (z : AlgebraicClosure K) ∈ E)
    (y : maxUnram (Rfin Fq K) K) (hy : ∀ τ ∈ H, τ y = y) : (y : AlgebraicClosure K) ∈ E := by
  have hy2 : (y : AlgebraicClosure K) ∈ maxUnram Fq[X] K := by
    rw [← maxUnram_rfin Fq K]
    exact y.2
  have hz := mem_fixedField_of_pi1Congr Fq K
    (H.comap (pi1Congr (maxUnram_rfin Fq K).symm).toMulEquiv.toMonoidHom) y hy2
    (fun τ' hτ' => hy _ ((mem_comap_pi1Congr _ H τ').1 hτ'))
  rw [IntermediateField.mem_fixedField_iff] at hz
  have h3 := hfixE ⟨(y : AlgebraicClosure K), hy2⟩ hz
  rw [Subtype.coe_mk] at h3
  exact h3

/-- `H`-fixing transported to the `Rfin` chart. -/
theorem fix_of_mem_H (H : Subgroup (Pi1 (Rfin Fq K) K)) (E : IntermediateField K (AlgebraicClosure K))
    (hE : E ≤ maxUnram Fq[X] K)
    (hΔE : ∀ τ' : Pi1 Fq[X] K, τ' ∈ H.comap (pi1Congr (maxUnram_rfin Fq K).symm).toMulEquiv.toMonoidHom ↔
      ∀ x (hx : x ∈ E), τ' ⟨x, hE hx⟩ = ⟨x, hE hx⟩)
    (τ : Pi1 (Rfin Fq K) K) (hτ : τ ∈ H) (y : maxUnram (Rfin Fq K) K) (hy : (y : AlgebraicClosure K) ∈ E) :
    τ y = y := by
  have he : pi1Congr (maxUnram_rfin Fq K).symm ((pi1Congr (maxUnram_rfin Fq K).symm).symm τ) = τ :=
    ContinuousMulEquiv.apply_symm_apply _ τ
  have hτ' : (pi1Congr (maxUnram_rfin Fq K).symm).symm τ ∈
      H.comap (pi1Congr (maxUnram_rfin Fq K).symm).toMulEquiv.toMonoidHom := by
    rw [mem_comap_pi1Congr, he]
    exact hτ
  have h2 := pi1Congr_fix Fq K E hE _ ((hΔE _).1 hτ') y hy
  rw [he] at h2
  exact h2

end EOpen

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv3 =====
section

/-!
# S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`

`Ω = K̄ = AlgebraicClosure K`; `F_n(M) = Fc k' M Ω n`.
* `eBase`: `integralClosure (Rfin Fq K) M ≃+* Rfin k' M` (same elements).
* `restrictScalars_Fc_eq`: `F_n(M) = M ⊔ constLevel K p (e' n)` in `Ω` (`#k' = p ^ e'`); `levEquiv`.
* `eLev`: `Rfin (L_n) (F_n(M)) ≃+* integralClosure (Rfin Fq K) (M ⊔ constLevel K p (e' n))` (same elements).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer

section Gen

end Gen

section MSetup

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

theorem mem_intCl_base (x : M) :
    x ∈ integralClosure (Rfin Fq K) M ↔ x ∈ FunctionField.ringOfIntegers (Kc Fq M) M :=
  (isIntegral_iff_tower Fq[X] (Rfin Fq K) K M x).trans (isIntegral_polyKc_iff Fq M x).symm

/-- `x ∈ K̄` lying in `M`: integral over `Rfin(k', M)` iff integral over `𝔽_q[X]`. -/
theorem isIntegral_rfinKc_iff (ω : AlgebraicClosure K) :
    IsIntegral (Rfin (Kc Fq M) M) ω ↔ IsIntegral Fq[X] ω := by
  rw [isIntegral_iff_of_equiv (rfinKcEquiv Fq M) (fun r => rfl)]
  haveI : IsScalarTower Fq[X] (Rfin Fq M) (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun r =>
    IsScalarTower.algebraMap_apply Fq[X] M (AlgebraicClosure K) r
  exact ⟨fun h => isIntegral_trans _ h, fun h => h.tower_top⟩

end MSetup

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

theorem mem_base_Ω (x : M) :
    x ∈ FunctionField.ringOfIntegers (Kc Fq M) M ↔ IsIntegral (Rfin Fq K) ((RingEquiv.refl M x : M) : AlgebraicClosure K) := by
  refine (isIntegral_polyKc_iff Fq M x).trans (Iff.trans ?_ (isIntegral_tower_Ω (Rfin Fq K) Fq[X] _).symm)
  haveI : IsScalarTower Fq[X] M (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (isIntegral_algebraMap_iff (R := Fq[X]) (B := AlgebraicClosure K) Subtype.val_injective).symm

end PicU

section PicU2

end PicU2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_PlKc =====
section

/-!
# S4-GOS-B, part PlKc: a function field over `𝔽_q` and over its full constant field `k_E` (O6d glue)

`d := [k_E : 𝔽_q]`.
* `plKc`: places over `k_E` ≃ places over `𝔽_q` (`R_fin`, `R_∞` do not see the constant field);
  `ffv_plKc` (same valuations), `deg_plKc` (`deg_{𝔽_q} = d · deg_{k_E}`);
* **`genusF_Kc`**: `g(E/𝔽_q) = d · g(E/k_E)`;
* **`numPoints_Kc`**: `N_m(E/𝔽_q) = [d ∣ m] d N_{m/d}(E/k_E)` (as `dil d`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places Lefschetz RR

section PlKc

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

/-- **Genus over the full constant field**: `g(E/𝔽_q) = [k_E : 𝔽_q] g(E/k_E)`. -/
theorem genusF_Kc : genusF Fq E = Module.finrank Fq (Kc Fq E) * genusF (Kc Fq E) E :=
  genus_scl (ffData Fq E) (ffData (Kc Fq E) E) (plKc Fq E) (fun P => ffv_plKc Fq E P)
    (Module.finrank Fq (Kc Fq E)) (fun P => deg_plKc Fq E P) (ffData_axioms (Fq := Fq) (F := E))
    (ffData_axioms (Fq := Kc Fq E) (F := E)) rfl

/-- **Point counts over the full constant field**: `N_m(E/𝔽_q) = [d ∣ m] d N_{m/d}(E/k_E)`. -/
theorem numPoints_Kc (m : ℕ) : (numPoints Fq E m : ℤ) =
    dil (Module.finrank Fq (Kc Fq E)) (fun j => (numPoints (Kc Fq E) E j : ℤ)) m := by
  classical
  set d := Module.finrank Fq (Kc Fq E) with hd
  by_cases hm : m = 0
  · subst hm
    simp [dil, numPoints]
  by_cases hdm : d ∣ m
  · have hd0 : 0 < d := Module.finrank_pos
    have hmd : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdm) hd0).ne'
    rw [dil, if_pos hdm, numPoints, dif_neg hm, numPoints, dif_neg hmd]
    push_cast
    rw [Finset.mul_sum]
    refine (Finset.sum_equiv (plKc Fq E) (fun P => ?_) (fun P _ => ?_)).symm
    · rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_ofPred_eq, deg_plKc,
        ← hd, Nat.dvd_div_iff_mul_dvd hdm]
    · rw [deg_plKc, ← hd]
      push_cast
      ring
  · rw [dil, if_neg hdm, numPoints, dif_neg hm, Nat.cast_eq_zero]
    refine Finset.sum_eq_zero fun P hP => absurd ?_ hdm
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP
    exact dvd_trans (finrank_constField_dvd Fq E P) hP

end PlKc

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_WeilE =====
section

/-!
# S4-GOS-B, part WeilE: the affine point counts of any function field satisfy an integer recurrence (O6d)

For a function field `E/𝔽_q` with full constant field `k_E` (`d = [k_E : 𝔽_q]`), the sequence
`ê m = [d ∣ m] d a(m/d) - Σ_{R | ∞} [deg R ∣ m] deg R`, `a j = N_j(E/k_E)` (`j > 0`), `a 0 = 2 - 2 g(E/k_E)`:
* `weilSeq_zero`: `ê 0 = χ_c(E)`;
* `weilSeq_pos`: `ê m = #Hom_{𝔽_q}(R_fin(E), L)` for `[L : 𝔽_q] = m > 0`;
* **`exists_weil_rec`**: an integer recurrence `Σ_j b_j ê(k + j) = 0` with `l ∤ b_0` for every prime `l ∤ q`
  (Weil for `E/k_E`: `CP4a.zeta_RH_FE`, then `exists_rec_weil_fin`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places Lefschetz RR

section WeilE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

/-- `a j = N_j(E/k_E)` for `j > 0`, `a 0 = 2 - 2 g(E/k_E)`. -/
def weilA (j : ℕ) : ℤ := if j = 0 then 2 - 2 * (genusF (Kc Fq E) E : ℤ) else (numPoints (Kc Fq E) E j : ℤ)

end WeilE

end

end RamanujanPetersson.GOS


end


