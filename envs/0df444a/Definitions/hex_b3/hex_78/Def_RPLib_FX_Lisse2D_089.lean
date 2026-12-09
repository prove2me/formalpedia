-- Prove2me | Definitions.hex_b3.hex_78.Def_RPLib_FX_Lisse2D_089
-- name    : RPLib_FX_Lisse2D_089
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:07:06.344786+00:00
-- url     : https://prove2.me/theorems/b3788749-da53-5899-945c-e432fb0f0755
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 089
-- statement:
--   File 089 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
--   * `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
--   * `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacLaw_Exact`: S4-JacLaw, file O6a: exact poles from hyperplane conditions
--   * `S4.Def_RP_JacLaw_RRkH`: S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)
--   * `S4.Def_RP_JacLaw_GenDiv`: S4-JacLaw, file O9d (G3b GenDiv): divisors of sections with reduced zero sets, and the rank condition
--   * `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
--   * `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
--   * `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
--   * `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
--   * `S4.Def_RP_JacComplete_Dict`: The Jacobian (unit S4-JacComplete), part `Dict` (dictionary D3 along `σ : F ≃ₐ[K] F'`)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
--   * `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
--   * `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
--   * `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
--   * `S4.Def_RP_ThetaCube_Reach`: S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
--   * `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
--   * `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_GOS_B_WeilE`: S4-GOS-B, part WeilE: the affine point counts of any function field satisfy an integer recurrence (O6d)
--   * `S4.Def_RP_EtPi1Geo_Asm3`: S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology
--   * `S4.Def_RP_EtOrth_LpsiT`: S4-EtOrth, part 17 (COUNT, C8): `L_ψ(f)` over `k[X]` is the pullback of `L_ψ(f)` over `R_fin`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_27.hex_c4.Def_RPLib_FX_Lisse2D_085
import Definitions.hex_3e.hex_3e.Def_RPLib_FX_Lisse2D_086
import Definitions.hex_16.hex_e6.Def_RPLib_FX_Lisse2D_087
import Definitions.hex_4f.hex_29.Def_RPLib_FX_Lisse2D_088

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 089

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
* `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
* `S4.Def_RP_PicDescent_D5`: S4-PicDescent, part D5: Galois descent for `Pic` and `Pic⁰` along a constant field extension
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacLaw_Exact`: S4-JacLaw, file O6a: exact poles from hyperplane conditions
* `S4.Def_RP_JacLaw_RRkH`: S4-JacLaw, file X2: exact pole divisors `Hn` at infinity (generalising `N • P∞`)
* `S4.Def_RP_JacLaw_GenDiv`: S4-JacLaw, file O9d (G3b GenDiv): divisors of sections with reduced zero sets, and the rank condition
* `S4.Def_RP_JacLaw_GenNu`: S4-JacLaw, file O9 (part GenNu): existence of `ν`-data good at a given point
* `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
* `S4.Def_RP_JacComplete_Syn`: The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)
* `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
* `S4.Def_RP_JacComplete_Dict`: The Jacobian (unit S4-JacComplete), part `Dict` (dictionary D3 along `σ : F ≃ₐ[K] F'`)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
* `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
* `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
* `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
* `S4.Def_RP_ThetaCube_Reach`: S4-ThetaCube, file Reach (D-A, part (R)): reachability by coordinate lines in `X1^n`
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_EtLin_RelA`: S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
* `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
* `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_GOS_B_WeilE`: S4-GOS-B, part WeilE: the affine point counts of any function field satisfy an integer recurrence (O6d)
* `S4.Def_RP_EtPi1Geo_Asm3`: S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology
* `S4.Def_RP_EtOrth_LpsiT`: S4-EtOrth, part 17 (COUNT, C8): `L_ψ(f)` over `k[X]` is the pullback of `L_ψ(f)` over `R_fin`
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

theorem Omega_eq_bot_of_degD (hd : d.Axioms) {D0 D : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (hD : d.degD D0 + d.gamma < d.degD D) : d.Omega D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ω hω
  refine LinearMap.ext fun α => ?_
  exact d.mem_Omega.1 hω α (adeles_le_of_degD hd h0 hD α.2)

/-! ### Dimension of `Ω(D)` -/

theorem card_quot_adeles (hd : d.Axioms) (D : ι →₀ ℤ) :
    Nat.card (d.adeles ⧸ (d.AD D ⊔ d.Fs).comap d.adeles.subtype) = Fintype.card Fq ^ d.iota D := by
  rw [← rI_adeles hd D]
  have e : ((d.AD D ⊔ d.Fs).comap d.adeles.subtype).toAddSubgroup =
      (d.AD D ⊔ d.Fs).toAddSubgroup.comap d.adeles.subtype.toAddMonoidHom := rfl
  have e2 : d.adeles.subtype.toAddMonoidHom.range = d.adeles.toAddSubgroup := by
    ext x; simp
  show ((d.AD D ⊔ d.Fs).comap d.adeles.subtype).toAddSubgroup.index = _
  rw [e, AddSubgroup.index_comap, e2]
  rfl

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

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

theorem IsConstExt.ellF_zero (h : IsConstExt Fq F L F' c) : ellF L F' 0 = ellF Fq F 0 := by
  simpa using h.ellF_poleB 0

end ConstantFieldExtension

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

/-- `#{D ∈ Eff_n : k ≤ D(P)} = A_{n - k deg P}` (and `0` if `k deg P > n`). -/
theorem card_filter_le_eff (n k : ℕ) (P : Place Fq F) :
    ((effDivs Fq F n).filter fun D => (k : ℤ) ≤ D P).card =
      if k * P.deg ≤ n then numEff Fq F (n - k * P.deg) else 0 := by
  classical
  split_ifs with hk
  · rw [numEff]
    refine Finset.card_nbij' (fun D => D - Finsupp.single P (k : ℤ)) (fun D => D + Finsupp.single P (k : ℤ))
      ?_ ?_ ?_ ?_
    · intro D hD
      rw [Finset.mem_coe, Finset.mem_filter, mem_effDivs] at hD
      rw [Finset.mem_coe, mem_effDivs]
      refine ⟨Finsupp.le_def.mpr fun Q => ?_, ?_⟩
      · rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
        have := nonneg_apply hD.1.1 Q
        split_ifs with hQ
        · subst hQ; simp only [Finsupp.coe_zero, Pi.zero_apply]; linarith [hD.2]
        · simpa using this
      · rw [Divisor.deg_sub, Divisor.deg_single, hD.1.2]
        push_cast [Nat.cast_sub hk]; ring
    · intro D hD
      rw [Finset.mem_coe, mem_effDivs] at hD
      rw [Finset.mem_coe, Finset.mem_filter, mem_effDivs]
      refine ⟨⟨add_nonneg hD.1 (Finsupp.single_nonneg.mpr (Nat.cast_nonneg k)), ?_⟩, ?_⟩
      · rw [Divisor.deg_add, Divisor.deg_single, hD.2]
        push_cast [Nat.cast_sub hk]; ring
      · rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        linarith [nonneg_apply hD.1 P]
    · intro D _; simp
    · intro D _; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro D hD hkD
    rw [mem_effDivs] at hD
    have h1 := term_le_deg hD.1 P
    rw [hD.2] at h1
    have : (k : ℤ) * P.deg ≤ n := le_trans (mul_le_mul_of_nonneg_right hkD (Nat.cast_nonneg _)) h1
    exact hk (by exact_mod_cast this)

/-- **Newton identity** `n A_n = Σ_{m=1}^n N_m A_{n-m}`. -/
theorem newton (n : ℕ) :
    n * numEff Fq F n = ∑ m ∈ Finset.Icc 1 n, numPoints Fq F m * numEff Fq F (n - m) := by
  classical
  calc n * numEff Fq F n = ∑ D ∈ effDivs Fq F n, n := by rw [numEff, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ D ∈ effDivs Fq F n, ∑ P ∈ lowPlaces Fq F n, ∑ k ∈ Finset.Icc 1 n,
          (if (k : ℤ) ≤ D P then P.deg else 0) :=
        Finset.sum_congr rfl fun D hD => eq_sum_of_mem_effDivs hD
    _ = ∑ P ∈ lowPlaces Fq F n, ∑ k ∈ Finset.Icc 1 n,
          P.deg * ((effDivs Fq F n).filter fun D => (k : ℤ) ≤ D P).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ P ∈ lowPlaces Fq F n, ∑ k ∈ Finset.Icc 1 n,
          (if k * P.deg ≤ n then P.deg * numEff Fq F (n - k * P.deg) else 0) := by
        refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun k _ => ?_
        rw [card_filter_le_eff]
        split_ifs <;> simp
    _ = ∑ P ∈ lowPlaces Fq F n, ∑ m ∈ Finset.Icc 1 n,
          (if P.deg ∣ m then P.deg * numEff Fq F (n - m) else 0) :=
        Finset.sum_congr rfl fun P _ =>
          sum_reindex_mul n P.deg P.deg_pos (fun m => P.deg * numEff Fq F (n - m))
    _ = ∑ m ∈ Finset.Icc 1 n, ∑ P ∈ lowPlaces Fq F n,
          (if P.deg ∣ m then P.deg * numEff Fq F (n - m) else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun m hm => by
        rw [Finset.mem_Icc] at hm
        rw [← Finset.sum_filter, ← Finset.sum_mul, numPoints_eq_sum_low hm.1 hm.2]

theorem numEff_zero : numEff Fq F 0 = 1 := by
  classical
  rw [numEff, Finset.card_eq_one]
  refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_effDivs.mpr ⟨le_rfl, by simp [Divisor.deg]⟩,
    fun D hD => ?_⟩⟩
  rw [mem_effDivs] at hD
  ext P
  have h1 := apply_le_deg hD.1 P
  have h2 := nonneg_apply hD.1 P
  rw [hD.2] at h1
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  push_cast at h1
  omega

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

theorem numEff_eq_zero_of_not_dvd {n : ℕ} (hn : ¬ delta Fq F ∣ n) : numEff Fq F n = 0 := by
  rw [numEff, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro D hD
  rw [mem_effDivs] at hD
  have := delta_dvd_deg Fq F D
  rw [hD.2] at this
  exact hn (Int.natCast_dvd_natCast.mp this)

end Delta

section Classes

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

variable [DecidableEq (Divisor Fq F ⧸ princ Fq F)]

/-- A class with an effective member `E0` has `(q ^ ℓ(E0) - 1) / (q - 1)` effective members. -/
theorem card_fiber_mul (hk : constField Fq F = ⊥) {n : ℕ} {E0 : Divisor Fq F} (hE0 : E0 ∈ effDivs Fq F n) :
    ((effDivs Fq F n).filter fun E => cls Fq F E = cls Fq F E0).card * (Fintype.card Fq - 1) =
      Fintype.card Fq ^ ellF Fq F E0 - 1 := by
  classical
  set Fib := (effDivs Fq F n).filter fun E => cls Fq F E = cls Fq F E0 with hFib
  set T := (finite_LF E0).toFinset.filter (· ≠ (0 : F)) with hT
  have hTmem : ∀ f, f ∈ T ↔ f ∈ LF Fq F E0 ∧ f ≠ 0 := by
    intro f
    rw [hT, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  have hcardT : T.card = Fintype.card Fq ^ ellF Fq F E0 - 1 := by
    have h1 : Nat.card (LF Fq F E0) = (finite_LF E0).toFinset.card := Nat.card_eq_card_finite_toFinset _
    have h0 : (0 : F) ∈ (finite_LF E0).toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact (LF Fq F E0).zero_mem
    rw [hT, Finset.filter_ne', Finset.card_erase_of_mem h0, ← h1, card_LF]
  have hmaps : ∀ f ∈ T, (Places.div f + E0 : Divisor Fq F) ∈ Fib := by
    intro f hf
    obtain ⟨hfL, hf0⟩ := (hTmem f).mp hf
    rw [hFib, Finset.mem_filter, mem_effDivs]
    refine ⟨⟨(mem_LF hf0).mp hfL, ?_⟩, cls_div_add hf0 E0⟩
    rw [Divisor.deg_add, Places.deg_div hf0, zero_add]
    exact (mem_effDivs.mp hE0).2
  rw [← hcardT, Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_eq_sum_ones Fib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun E hE => ?_
  rw [one_mul]
  rw [hFib, Finset.mem_filter, mem_effDivs] at hE
  obtain ⟨⟨hEnn, -⟩, hEc⟩ := hE
  obtain ⟨f0, hf0, hdiv⟩ := (mem_princ Fq F).mp (QuotientAddGroup.eq.mp hEc.symm)
  have hE' : E = Places.div f0 + E0 := by rw [hdiv]; abel
  have hf0L : f0 ∈ LF Fq F E0 := (mem_LF hf0).mpr (hE' ▸ hEnn)
  have hfib : T.filter (fun f => Places.div f + E0 = E) =
      (Finset.univ.erase (0 : Fq)).image (fun c => algebraMap Fq F c * f0) := by
    ext f
    rw [Finset.mem_filter, hTmem, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hf⟩, hφ⟩
      rw [hE'] at hφ
      have hdd : (Places.div (f / f0) : Divisor Fq F) = 0 := by
        rw [Places.div_div hf hf0]
        exact sub_eq_zero.mpr (add_right_cancel hφ)
      have hmem := (Places.div_eq_zero_iff Fq F (div_ne_zero hf hf0)).mp hdd
      rw [hk, IntermediateField.mem_bot] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hfc : f = algebraMap Fq F c * f0 := by rw [hc, div_mul_cancel₀ f hf0]
      refine ⟨c, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hfc.symm⟩
      rintro rfl
      apply hf
      rw [hfc, map_zero, zero_mul]
    · rintro ⟨c, hc, rfl⟩
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      have hne : algebraMap Fq F c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
      refine ⟨⟨?_, mul_ne_zero hne hf0⟩, ?_⟩
      · rw [← Algebra.smul_def]
        exact (LF Fq F E0).smul_mem c hf0L
      · rw [Places.div_mul hne hf0, div_algebraMap Fq hc0, zero_add, hE']
  rw [hfib, Finset.card_image_of_injective _
      (fun a b h => (algebraMap Fq F).injective (mul_right_cancel₀ hf0 h)),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_CoreA_ZInt =====
section

/-!
# S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function

For a function field `F / Fq` with full constant field, `q = #Fq`, `g = genusF Fq F`, `A_n = numEff Fq F n`, and
ANY multiset `c ⊆ ℂ` with `N_m = 1 + q^m - Σ_i c_i^m` (`m ≥ 1`):
* `prod_eq_zeta_F` (Z1): `Π_i (1 - c_i X) = (1 - X)(1 - q X) Σ_n A_n X^n` in `ℂ⟦X⟧`;
* `exists_int_poly` (Z1): `Π_i (1 - c_i X)` has integer coefficients;
* `numEff_top'` (Z2): `(q - 1) A_{2g-2} = h (q^(g-1) - 1) + q^g - q^(g-1)` (`g ≥ 1`, `h = #Pic⁰`), from Riemann-Roch:
  a class of degree `2g - 2` has `ℓ = g` if it is canonical and `ℓ = g - 1` otherwise;
* **`card_eq_two_genus`** (Z2): if moreover `#c ≤ 2g`, then `#c = 2g`, `Π_i c_i = q^g`, and `Π_i (1 - c_i X)` is the
  image of an integer polynomial.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.CoreA

open Places RR ZetaSB PicDescent

section PS

open PowerSeries

end PS

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem eq_zero_of_deg_eq_zero {D : Divisor Fq F} (hD : 0 ≤ D) (h0 : Divisor.deg D = 0) : D = 0 := by
  classical
  have h1 : D ∈ effDivs Fq F 0 := mem_effDivs.mpr ⟨hD, by simp [h0]⟩
  have h2 : (0 : Divisor Fq F) ∈ effDivs Fq F 0 := mem_effDivs.mpr ⟨le_rfl, by simp [Divisor.deg]⟩
  have h3 : (effDivs Fq F 0).card ≤ 1 := (numEff_zero (Fq := Fq) (F := F)).le
  exact Finset.card_le_one.mp h3 D h1 0 h2

end Concrete

end RamanujanPetersson.CoreA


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

/-- `Gal(L/Fq)` acting on `Pic(F')`. -/
noncomputable def actPic (τ : L ≃ₐ[Fq] L) : Pic L F' →+ Pic L F' :=
  QuotientAddGroup.map (princ L F') (princ L F') (actD h τ).toAddMonoidHom (by
    rintro _ ⟨f, hf, rfl⟩
    rw [AddSubgroup.mem_comap]
    exact (mem_princ L F').2 ⟨gal h.linearIndependent h.span τ f, (_root_.map_ne_zero _).2 hf, div_gal h τ f⟩)

end Descent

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

theorem ord_placeEquiv (σ : F ≃ₐ[K] F') (P : Place K F) (f : F) :
    (placeEquiv σ P).ord (σ f) = P.ord f :=
  ord_placeMap σ P f

theorem ord_placeEquiv_symm (σ : F ≃ₐ[K] F') (P : Place K F') (f : F) :
    ((placeEquiv σ).symm P).ord f = P.ord (σ f) := by
  conv_rhs => rw [← (placeEquiv σ).apply_symm_apply P]
  rw [ord_placeEquiv]

end Equiv

end PlaceF

end RamanujanPetersson.JacComplete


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

open RamanujanPetersson.Places (Place)

section RatHom

end RatHom

section Bridge

end Bridge

section Gen

end Gen

section GenPlace

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]
variable (h : F) [Fact (Transcendental K h)] [FiniteDimensional K⟮h⟯ F] [Algebra.IsSeparable K⟮h⟯ F]

theorem ord_genPlace (P : Place K F) (f : F) : (genPlace h P).ord (genEquiv K F h f) = P.ord f :=
  ord_placeEquiv _ P f

end GenPlace

end RamanujanPetersson.JacComplete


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

theorem mul_mem_Linf {D₁ D₂ : Places.Divisor K F} {s y : Places.Rfin K F} (hs : s ∈ Linf K F D₁)
    (hy : y ∈ Linf K F D₂) : s * y ∈ Linf K F (D₁ + D₂) := by
  by_cases hs0 : s = 0
  · simp [hs0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hs' : incB K F s ≠ 0 := fun h => hs0 (incB_injective (h.trans (map_zero _).symm))
  have hy' : incB K F y ≠ 0 := fun h => hy0 (incB_injective (h.trans (map_zero _).symm))
  rw [mem_Linf, mem_LFK hs'] at hs
  rw [mem_Linf, mem_LFK hy'] at hy
  rw [mem_Linf, map_mul, mem_LFK (mul_ne_zero hs' hy'), PlacesK.div_mul hs' hy']
  have := add_nonneg hs hy
  rwa [add_add_add_comm] at this

/-- The pole divisor `(-div f) ⊔ 0`. -/
noncomputable def poleDiv (f : F) : Places.Divisor K F := (-PlacesK.div f) ⊔ 0

theorem mem_Linf_poleDiv (b : Places.Rfin K F) : b ∈ Linf K F (poleDiv (K := K) (incB K F b)) := by
  by_cases hb : b = 0
  · simp [hb]
  have hb' : incB K F b ≠ 0 := fun h => hb (incB_injective (h.trans (map_zero _).symm))
  rw [mem_Linf, mem_LFK hb', Finsupp.le_def]
  intro P
  simp only [poleDiv, Finsupp.coe_add, Pi.add_apply, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  omega

end RRk

section AlgClosed

end AlgClosed

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Exact =====
section

/-!
# S4-JacLaw, file O6a: exact poles from hyperplane conditions

* The places at infinity are finitely many (each contains `1/x`): `Finite` instance.
* `Linf_mono`.
* `exactPole_of_not_mem`: a nonzero `s ∈ L(N P∞) ∩ B` outside every hyperplane `L(N P∞ - P')`
  (`P'` at infinity) has an exact pole of order `N` at `P∞` and no other zero or pole at infinity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section Exact

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem Linf_mono {H H' : Places.Divisor K F} (h : H ≤ H') : Linf K F H ≤ Linf K F H' := by
  intro b hb
  by_cases hb0 : b = 0
  · rw [hb0]; exact Submodule.zero_mem _
  have hb' : incB K F b ≠ 0 := fun h => hb0 (incB_injective (h.trans (map_zero _).symm))
  rw [mem_Linf, mem_LFK hb'] at hb ⊢
  exact hb.trans (add_le_add le_rfl h)

end Exact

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

variable {s : Places.Rfin K F} {Hn : Places.Divisor K F}

theorem mem_Linf_of_exactPoleH (hHn : IsInf Hn) (hs : ExactPoleH s Hn) : s ∈ Linf K F Hn := by
  by_cases hs0 : s = 0
  · simp [hs0]
  have hs' : incB K F s ≠ 0 := fun h => hs0 (incB_injective (h.trans (map_zero _).symm))
  rw [mem_Linf, mem_LFK hs', Finsupp.le_def]
  rintro (P | P)
  · have := ord_incB_nonneg P s
    simp [hHn P, this]
  · have := hs P
    simp [this]

theorem mem_Linf_sub_of_mulH (hs0 : s ≠ 0) (hs : ExactPoleH s Hn) (hHn : IsInf Hn) {H : Places.Divisor K F}
    (hH : IsInf H) {y : Places.Rfin K F} (hz : s * y ∈ Linf K F H) : y ∈ Linf K F (H - Hn) := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hs' : incB K F s ≠ 0 := fun h => hs0 (incB_injective (h.trans (map_zero _).symm))
  have hy' : incB K F y ≠ 0 := fun h => hy0 (incB_injective (h.trans (map_zero _).symm))
  rw [mem_Linf, map_mul, mem_LFK (mul_ne_zero hs' hy'), PlacesK.div_mul hs' hy', Finsupp.le_def] at hz
  rw [mem_Linf, mem_LFK hy', Finsupp.le_def]
  rintro (P | P)
  · have := ord_incB_nonneg P y
    simp [hH P, hHn P, this]
  · have h1 := hz (Sum.inr P)
    have h2 := hs P
    simp only [Finsupp.coe_add, Pi.add_apply, PlacesK.div_apply, Places.Place.ord_inr, Finsupp.coe_zero,
      Pi.zero_apply] at h1
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, PlacesK.div_apply,
      Places.Place.ord_inr, Finsupp.coe_zero, Pi.zero_apply]
    omega

end RRkH

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenDiv =====
section

/-!
# S4-JacLaw, file O9d (G3b GenDiv): divisors of sections with reduced zero sets, and the rank condition

* `div_of_card`: `s ≠ 0` with exact pole divisor `Hn` and a zero set `Z` of size `deg Hn` has
  `div s = Zdiv Z - Hn` (all zeros simple).
* `hrank_of_const`: if moreover `Z \ A` is nonspecial (`ℓ = 1`), every `t ∈ L(Hn) ∩ B` vanishing on `A` is a
  multiple of `s` (the `hrank` hypothesis of `exists_nuData`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section GenDiv

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {s : Places.Rfin K F} {Hn : Places.Divisor K F}

/-- **Rank condition from a nonspecial complement.** -/
theorem hrank_of_const (hs0 : s ≠ 0) (hHn : IsInf Hn) {Z A : Finset (Places.Rfin K F →ₐ[K] K)}
    (hdiv : PlacesK.div (incB K F s) = Zdiv Z - Hn) (hA : A ⊆ Z)
    (hC : ∀ f ∈ LFK K F (Zdiv (Z \ A)), ∃ c : K, f = algebraMap K F c) {t : Places.Rfin K F}
    (ht : t ∈ Linf K F Hn) (htA : ∀ φ ∈ A, φ t = 0) : ∃ c : K, t = c • s := by
  by_cases ht0 : t = 0
  · exact ⟨0, by simp [ht0]⟩
  have hs' : incB K F s ≠ 0 := fun h => hs0 (incB_injective (h.trans (map_zero _).symm))
  have ht' : incB K F t ≠ 0 := fun h => ht0 (incB_injective (h.trans (map_zero _).symm))
  set f := incB K F t / incB K F s with hf
  have hf0 : f ≠ 0 := div_ne_zero ht' hs'
  have hmul : incB K F t = f * incB K F s := by rw [hf, div_mul_cancel₀ _ hs']
  have h1 := PlacesK.div_mul (K := K) hf0 hs'
  rw [← hmul, hdiv] at h1
  have hZ : Zdiv Z = Zdiv A + Zdiv (Z \ A) := by
    rw [← Zdiv_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA]
  have key : PlacesK.div f + Zdiv (Z \ A) = PlacesK.div (incB K F t) + Hn - Zdiv A := by
    rw [h1, hZ]; abel
  rw [mem_Linf, mem_LFK ht'] at ht
  have hmem : f ∈ LFK K F (Zdiv (Z \ A)) := by
    rw [mem_LFK hf0, key, Finsupp.le_def]
    rintro (P | P)
    · obtain ⟨φ, rfl⟩ := exists_ptP P
      have e1 : PlacesK.div (incB K F t) (Sum.inl (ptP φ)) = Places.ord (ptP φ) (incB K F t) :=
        PlacesK.div_apply _ _
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
      rw [e1, incB_apply, PlacesK.ord_algebraMap _ ht0, Zdiv_inl_ptP, hHn (ptP φ)]
      split_ifs with hφ
      · have := (cnt_ne_zero_iff _ ht0).2 (mem_ptP.2 (htA φ hφ))
        omega
      · omega
    · have h2 := (Finsupp.le_def.1 ht) (Sum.inr P)
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.coe_zero,
        Pi.zero_apply] at h2 ⊢
      rw [Zdiv_inr]
      omega
  obtain ⟨c, hc⟩ := hC f hmem
  refine ⟨c, incB_injective ?_⟩
  rw [map_smul, hmul, hc, Algebra.smul_def]

end GenDiv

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

end AbsNu

section GenNu

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem notMem_Linf_of_exactPoleH {s : Places.Rfin K F} {Hn : Places.Divisor K F} (hs0 : s ≠ 0)
    (hs : ExactPoleH s Hn) (P' : HeightOneSpectrum (Places.Rinf K F)) : s ∉ Linf K F (Hn - ptInf P') := by
  have hs' : incB K F s ≠ 0 := fun h => hs0 (incB_injective (h.trans (map_zero _).symm))
  intro hm
  rw [mem_Linf, mem_LFK hs', Finsupp.le_def] at hm
  have h1 := hm (Sum.inr P')
  have h2 := hs P'
  simp [ptInf] at h1
  omega

namespace NuData

end NuData

end GenNu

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

theorem ellFK_mono {D D' : Places.Divisor K F} (h : D ≤ D') : ellFK K F D ≤ ellFK K F D' := by
  have := finiteDimensional_LFK (K := K) (F := F) D'
  rw [ellFK_def, ellFK_def]
  exact Submodule.finrank_mono ((ffDataK K F).LD_mono h)

/-- The dimension step: `ℓ(D + P) + ℓ(D') ≤ ℓ(D' + P) + ℓ(D)` for `D ≤ D'` with `D'(P) = D(P)`. -/
theorem ellFK_step {D D' : Places.Divisor K F} (P : Places.Place K F) (hle : D ≤ D') (hP : D' P = D P) :
    ellFK K F (D + Finsupp.single P 1) + ellFK K F D' ≤ ellFK K F (D' + Finsupp.single P 1) + ellFK K F D := by
  have hinf : (D + Finsupp.single P 1) ⊓ D' = D := by
    ext Q
    rw [Finsupp.inf_apply, Finsupp.add_apply]
    by_cases hQ : Q = P
    · rw [hQ, Finsupp.single_eq_same, hP]
      exact inf_of_le_right (by omega)
    · rw [Finsupp.single_apply, if_neg (Ne.symm hQ), add_zero]
      exact inf_of_le_left (hle Q)
  have h0 : (0 : Places.Divisor K F) ≤ Finsupp.single P 1 := Finsupp.single_nonneg.2 zero_le_one
  have hsup : LFK K F (D + Finsupp.single P 1) ⊔ LFK K F D' ≤ LFK K F (D' + Finsupp.single P 1) :=
    sup_le ((ffDataK K F).LD_mono (add_le_add hle le_rfl))
      ((ffDataK K F).LD_mono (le_add_of_nonneg_right h0))
  have := finiteDimensional_LFK (K := K) (F := F) (D + Finsupp.single P 1)
  have := finiteDimensional_LFK (K := K) (F := F) D'
  have := finiteDimensional_LFK (K := K) (F := F) (D' + Finsupp.single P 1)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LFK K F (D + Finsupp.single P 1)) (LFK K F D')
  rw [← LFK_inf, hinf] at h1
  have h2 := Submodule.finrank_mono hsup
  rw [ellFK_def, ellFK_def, ellFK_def, ellFK_def]
  omega

end GenNS

end RamanujanPetersson.JacLaw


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

/-- The multiplication of `GO`. -/
noncomputable def mulO : C.GO ⊗ C.GO ⟶ C.GO := Over.homMk C.mu C.mu_over'

lemma kval_one' (q : 𝟙_ (Over (Spec (.of k))) ⟶ 𝟙_ (Over (Spec (.of k)))) : C.kval (q ≫ C.oneO) = 1 :=
  C.PtT_eta _

lemma kval_mul (p : 𝟙_ (Over (Spec (.of k))) ⟶ C.GO ⊗ C.GO) :
    C.kval (p ≫ C.mulO) = C.kval (p ≫ fst _ _) * C.kval (p ≫ snd _ _) := by
  have hs : IsClosed {p.left (IsLocalRing.closedPoint k)} :=
    isClosed_singleton_apply (𝟙 (Spec (.of k))) C.sGG p.left (Over.w p) _ (isClosed_specPt _)
  exact C.PtT_mu _ hs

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

theorem mem_PrincK {D : Places.Divisor K F} :
    D ∈ PrincK K F ↔ ∃ f : F, f ≠ 0 ∧ (PlacesK.div f : Places.Divisor K F) = D := Iff.rfl

theorem div_mem_PrincK {f : F} (hf : f ≠ 0) : (PlacesK.div f : Places.Divisor K F) ∈ PrincK K F :=
  ⟨f, hf, rfl⟩

/-- The degree as an additive map. -/
noncomputable def degHomK : Places.Divisor K F →+ ℤ where
  toFun := Places.Divisor.deg
  map_zero' := Finsupp.sum_zero_index
  map_add' := PlacesK.Divisor.deg_add

end PicK

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_Syn =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Syn` (dictionary D2: the chart coordinate `1/(x - c)`)

* `mobU K c = 1/(X - c)` and the Möbius automorphism `tau K c : K(X) →ₐ[K] K(X)`, `X ↦ 1/(X - c)`
  (`tau_algebraMap`, `tau_X`, `tau_surjective`, `tauEquiv`);
* `SynF K F c`: a type synonym of `F` carrying the function-field package whose coordinate is
  `x' = 1/(x - c)` (`synAlg_apply`, `synAlg_X`), with `FunctionField` and separability transported;
* `synEquiv K F c : F ≃ₐ[K] SynF K F c` and the induced bijection of places `synPlace` preserving `ord`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place)

section Mob

end Mob

section Syn

end Syn

section SynPlace

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- The places of `F` and of the chart synonym `SynF K F c` agree. -/
noncomputable def synPlace (c : K) : Place K F ≃ Place K (SynF K F c) := placeEquiv (synEquiv K F c)

end SynPlace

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

theorem placeVal_synPlace (R : Place K F) (f : F) :
    placeVal (synPlace c R) (synEquiv K F c f) = placeVal R f := by
  rw [synPlace, placeEquiv_apply, placeVal_placeMap, Valuation.comap_apply]
  have e : ((synEquiv K F c).symm : SynF K F c →+* F) (synEquiv K F c f) = f :=
    (synEquiv K F c).symm_apply_apply f
  rw [e]

end Center

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_Dict =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Dict` (dictionary D3 along `σ : F ≃ₐ[K] F'`)

For two function-field structures related by `σ : F ≃ₐ[K] F'` (e.g. `synEquiv K F c`):
* `divMap σ : Divisor K F ≃+ Divisor K F'` (along `placeEquiv σ`), `divMap_div`, `divMap_nonneg`,
  `deg_divMap` (`K` algebraically closed);
* `mem_LFK_divMap`, `LFK_divMap`, **`ellFK_divMap`**, **`genusFK_eq`**;
* `picMap σ : PicK K F ≃+ PicK K F'` with `picMap_clsK`, `degPicK_picMap`, `mem_Pic0K_picMap`, `pic0Map`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Divisor)
open RamanujanPetersson.RR

section Dict

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]
variable {F' : Type*} [Field F'] [Algebra K F'] [Algebra K[X] F'] [Algebra (RatFunc K) F']
  [IsScalarTower K[X] (RatFunc K) F'] [IsScalarTower K K[X] F'] [FunctionField K F']
  [Algebra.IsSeparable (RatFunc K) F']
variable (σ : F ≃ₐ[K] F')

/-- Transport of divisors along `σ`. -/
noncomputable def divMap : Divisor K F ≃+ Divisor K F' := Finsupp.domCongr (placeEquiv σ)

theorem divMap_apply (D : Divisor K F) (P' : Place K F') :
    divMap σ D P' = D ((placeEquiv σ).symm P') := rfl

theorem divMap_single (P : Place K F) (n : ℤ) :
    divMap σ (Finsupp.single P n) = Finsupp.single (placeEquiv σ P) n :=
  Finsupp.equivMapDomain_single _ _ _

theorem divMap_nonneg (E : Divisor K F) : 0 ≤ divMap σ E ↔ 0 ≤ E := by
  rw [Finsupp.le_def, Finsupp.le_def]
  constructor
  · intro h P
    simpa only [divMap_apply, Equiv.symm_apply_apply, Finsupp.coe_zero, Pi.zero_apply] using h (placeEquiv σ P)
  · intro h P'
    simpa only [divMap_apply, Finsupp.coe_zero, Pi.zero_apply] using h ((placeEquiv σ).symm P')

theorem deg_divMap [IsAlgClosed K] (D : Divisor K F) :
    Places.Divisor.deg (divMap σ D) = Places.Divisor.deg D := by
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero]; simp [Places.Divisor.deg]
  | add D E hD hE => rw [map_add, PlacesK.Divisor.deg_add, PlacesK.Divisor.deg_add, hD, hE]
  | single P n => rw [divMap_single, deg_single', deg_single']

end Dict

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

theorem coe_convW (w : Rfin K F) : ((convW c0 w : Rfin K (SynF K F c0)) : SynF K F c0) =
    synEquiv K F c0 (uc (algebraMap K[X] F X) c0 ^ convN c0 w * (w : F)) := rfl

/-- The transported value `e'(x'^n w) / e'(x')^n`. -/
noncomputable def tpFun (e' : Rfin K (SynF K F c0) →ₐ[K] K) (w : Rfin K F) : K :=
  e' (convW c0 w) / e' (xS K F c0) ^ convN c0 w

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

theorem goodY_empty (b : K[X]) : GoodY (K := K) (F := F) c0 b ∅ := by
  refine ⟨?_, fun e he => absurd he (Finset.notMem_empty e)⟩
  rw [Finset.map_empty, Zdiv_empty]
  exact ellFK_zero'

end AJGen

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_Def =====
section

/-!
# Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)

* `irreducibleSpace_X1`, `isIntegral_X1`: the curve `X1 = Sym¹ X` is integral (its charts are domains and pairwise meet);
* `isIntegral_PP n`: `X1^n` is integral (`IntersectA.isIntegral_pullback`);
* `W P0 := Φ_{g-1}(X1^{g-1}) ⊆ J` (`isClosed_W`, `isIrreducible_W`), `zTheta P0` its generic point;
* `Theta P0 : AlgebraicCycle J ℤ`, the prime cycle `[W_{g-1}]`.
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

section Def

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- **The curve `X1` is irreducible**: the charts are irreducible, open, cover `X1` and any two meet in a third. -/
theorem irreducibleSpace_X1 : IrreducibleSpace (X1 K F) := by
  let D := symDiagram K (algebraMap K[X] F X) 1
  let A0 : (ChartIdx K)ᵒᵖ := op ⟨{0}, Finset.singleton_nonempty 0⟩
  haveI : Nonempty (X1 K F) := by
    obtain ⟨z⟩ : Nonempty (D.obj A0) := (inferInstance : IsIntegral (cht K F A0)).nonempty
    exact ⟨colimit.ι D A0 z⟩
  refine IntersectA.irreducibleSpace_of_cover (fun A : (ChartIdx K)ᵒᵖ => Set.range (colimit.ι D A))
    (fun A => (colimit.ι D A).isOpenEmbedding.isOpen_range) (fun A => ?_) (fun y => ?_) (fun A A' => ?_)
  · haveI hA : IrreducibleSpace (D.obj A) := (inferInstance : IrreducibleSpace (cht K F A))
    have h := ((IrreducibleSpace.isIrreducible_univ (D.obj A)).image _
      (colimit.ι D A).continuous.continuousOn).isPreirreducible
    rw [Set.image_univ] at h
    exact h
  · obtain ⟨A, z, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective D y
    exact ⟨A, z, rfl⟩
  · let B : ChartIdx K := ⟨A.unop.1 ∪ A'.unop.1, A.unop.2.mono Finset.subset_union_left⟩
    obtain ⟨z⟩ : Nonempty (D.obj (op B)) := (inferInstance : IsIntegral (cht K F (op B))).nonempty
    have h1 := colimit.w D (homOfLE (show A.unop ≤ B from Finset.subset_union_left)).op
    have h2 := colimit.w D (homOfLE (show A'.unop ≤ B from Finset.subset_union_right)).op
    refine ⟨colimit.ι D (op B) z, ⟨D.map (homOfLE (show A.unop ≤ B from Finset.subset_union_left)).op z, ?_⟩,
      ⟨D.map (homOfLE (show A'.unop ≤ B from Finset.subset_union_right)).op z, ?_⟩⟩
    · rw [← h1]; rfl
    · rw [← h2]; rfl

end Def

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

/-- **`R1 = B_{c0}[1/x']`.** -/
instance isLocalization_bc_R1 : IsLocalization.Away (uc0 F c0) (R1 F c0) := by
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one _ (uc_mul_xcR c0)
  · intro s
    obtain ⟨n, hn⟩ := exists_uc_pow_mul_bc c0 s.2
    refine ⟨n, ⟨_, hn⟩, Subtype.ext ?_⟩
    rw [algebraMap_bc_R1, algebraMap_bc_R1]
    push_cast
    rw [coe_inclB, coe_inclB, coe_uc0]
    ring
  · intro a b h
    refine ⟨0, ?_⟩
    have e0 := congrArg Subtype.val h
    have e : (a : F) = b := e0
    rw [Subtype.ext e]

/-- **`R1 = Rfin[1/(x - c0)]`.** -/
instance isLocalization_rfin_R1 : IsLocalization.Away (xcR F c0) (R1 F c0) := by
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (uc_mul_xcR c0))
  · intro s
    obtain ⟨n, w, hw⟩ := exists_sub_pow_mul_rfin_R1 c0 s.2
    refine ⟨n, w, Subtype.ext ?_⟩
    rw [algebraMap_rfin_R1, algebraMap_rfin_R1]
    push_cast
    rw [coe_inclR, coe_inclR, hw, coe_xcR]
    ring
  · intro a b h
    refine ⟨0, ?_⟩
    have e0 := congrArg Subtype.val h
    have e : (a : F) = b := e0
    rw [Subtype.ext e]

end PlusC

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve1 =====
section

/-!
# Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)

* `fe P0 e = AJ ≫ transl e : X1 → J` (`p ↦ AJ(p) · e`), `feX` its underlying scheme map, `comp_fe`, `mem_W_fe`;
* **`Dc P0 e := cpull (feX P0 e) Θ`**, a cycle on the curve `X1`; `Dc_nonneg`, `Dc_eq_zero` (support in `f_e⁻¹ W`);
* `plusX` is an open immersion (`ι2`), and `plusX ≫ f_{cE · d} = τ_d ∘ κ` (`plusX_fe`);
* **`Dc_plusX_eq_one`**: `D_e` has multiplicity exactly one at the point `plusX (kpt x)` when `e = cE · c_φ⁻¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section Curve1

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isLocallyNoetherian_X1 : IsLocallyNoetherian (X1 K F) := by
  haveI : LocallyOfFiniteType (toSpecK K (algebraMap K[X] F X) 1) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (toSpecK K (algebraMap K[X] F X) 1)

end Curve1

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

lemma reach_step (n : ℕ) (ih : Reach K F n) (Z U : Set (PP K F n ⊗ X1O K F).left) (hZ : IsClosed Z)
    (hZi : IsIrreducible Z) (hU : IsOpen U) (hZU : (Z ∩ U).Nonempty) (hline : LinesIn K F (n + 1) Z U) :
    Z = Set.univ := by
  set π := (fst (PP K F n) (X1O K F)).left with hπ
  have hπo : IsOpenMap π := isOpenMap_fst _ _
  have hπc : Continuous π := π.continuous
  haveI : IsProper (PP K F n ⊗ X1O K F).hom := isProper_PP (n + 1)
  haveI : JacobsonSpace (PP K F n ⊗ X1O K F).left := LocallyOfFiniteType.jacobsonSpace (PP K F n ⊗ X1O K F).hom
  haveI : JacobsonSpace (PP K F n).left := LocallyOfFiniteType.jacobsonSpace (PP K F n).hom
  set S := Z ∩ U ∩ closedPoints (PP K F n ⊗ X1O K F).left with hS
  have hZUl : IsLocallyClosed (Z ∩ U) := hZ.isLocallyClosed.inter hU.isLocallyClosed
  have hclS : closure S = Z := by
    rw [hS, JacobsonSpace.closure_inter_closedPoints_eq_closure hZUl]
    exact (closure_mono Set.inter_subset_left).trans_eq hZ.closure_eq |>.antisymm
      (subset_closure_inter_of_isPreirreducible_of_isOpen hZi.isPreirreducible hU hZU)
  obtain ⟨s0, hs0⟩ : S.Nonempty := nonempty_inter_closedPoints hZU hZUl
  -- step 1: the fibres of `π` through `S` lie in `Z`
  have hfib : π ⁻¹' (π '' S) ⊆ Z := by
    rintro z ⟨s, ⟨⟨hsZ, hsU⟩, hsc⟩, hsz⟩
    obtain ⟨p, hp⟩ := exists_kpt_of_closed (K := K) (F := F) (n + 1) hsc
    have hz : (fst (PP K F n) (X1O K F)).left z =
        (fst (PP K F n) (X1O K F)).left (p.left (IsLocalRing.closedPoint K)) := by
      rw [hp]; exact hsz.symm
    exact hline p (by rw [hp]; exact ⟨hsZ, hsU⟩) (Fin.last n) (mem_range_line_last n p _ hz)
  set ZW := closure (π '' S) with hZWdef
  have hZW : Z = π ⁻¹' ZW := by
    refine subset_antisymm ?_ ?_
    · rw [← hclS]
      exact closure_minimal (fun s hs => subset_closure ⟨s, hs, rfl⟩) (isClosed_closure.preimage hπc)
    · rw [hZWdef, hπo.preimage_closure_eq_closure_preimage hπc]
      exact closure_minimal hfib hZ
  have himZ : π '' Z ⊆ ZW := by
    rw [← hclS]; exact image_closure_subset_closure_image hπc
  have hZWi : IsIrreducible ZW := by
    have h1 : ZW = closure (π '' Z) :=
      subset_antisymm (closure_mono (Set.image_mono (Set.inter_subset_left.trans Set.inter_subset_left)))
        (closure_minimal himZ isClosed_closure)
    rw [h1]
    exact isIrreducible_iff_closure.mpr (hZi.image π hπc.continuousOn)
  -- step 2: `ZW` satisfies the hypothesis on `X1^n` with `U_W = π(U)`
  have hlW : LinesIn K F n ZW (π '' U) := by
    unfold LinesIn
    rintro q ⟨hqZ, u, hu, hqu⟩ j
    have hT : IsLocallyClosed (π ⁻¹' {q.left (IsLocalRing.closedPoint K)} ∩ U) :=
      ((isClosed_kpt n q).preimage hπc).isLocallyClosed.inter hU.isLocallyClosed
    obtain ⟨t, ⟨htq, htU⟩, htc⟩ := nonempty_inter_closedPoints
      (Z := π ⁻¹' {q.left (IsLocalRing.closedPoint K)} ∩ U) ⟨u, hqu, hu⟩ hT
    have htZ : t ∈ Z := by
      rw [hZW]
      show π t ∈ ZW
      rw [Set.mem_singleton_iff.mp htq]
      exact hqZ
    obtain ⟨p, hp⟩ := exists_kpt_of_closed (K := K) (F := F) (n + 1) htc
    have hpq : p ≫ fst (PP K F n) (X1O K F) = q := by
      apply Over.OverMorphism.ext
      refine ext_of_apply_closedPoint_eq (PP K F n).hom (Over.w _) (Over.w _) ?_
      show (fst (PP K F n) (X1O K F)).left (p.left (IsLocalRing.closedPoint K)) = _
      rw [hp]
      exact Set.mem_singleton_iff.mp htq
    rintro _ ⟨x, rfl⟩
    have hx : (line K F n j q).left x = π ((line K F (n + 1) j.castSucc p).left x) := by
      rw [← hpq, ← line_castSucc_fst]; rfl
    rw [hx]
    exact himZ ⟨_, hline p (by rw [hp]; exact ⟨htZ, htU⟩) j.castSucc ⟨x, rfl⟩, rfl⟩
  have := ih ZW (π '' U) isClosed_closure hZWi (hπo U hU)
    ⟨π s0, subset_closure ⟨s0, hs0, rfl⟩, s0, hs0.1.2, rfl⟩ hlW
  rw [hZW, this, Set.preimage_univ]

/-- **(R) Reachability by coordinate lines in `X1^n`.** -/
theorem reach : (n : ℕ) → Reach K F n
  | 0 => reach_zero
  | n + 1 => fun Z U hZ hZi hU hZU hl => reach_step n (reach n) Z U hZ hZi hU hZU hl

end Reach

end RamanujanPetersson.ThetaCube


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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- **`Φ₀ s`: the relative class of the extension `E_s`** in `H¹_c = H¹(π₁, {I_b}; G_η̄)`. -/
def relD : CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  RelAlg.relClass (fun b : Bd j => Inert.inertP1 K j b.1) (hR j s K hG) (lift j s) (wb j s)
    (wb_p j s (lift j s) (lift_spec j s)) (wb_fix j s K hG) (hcl j s K hG (lift j s))

/-- **Any lift of `1` computes `Φ₀ s`.** -/
theorem relD_eq (w : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A))
    (hw : gs A ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom) w = oneStalk Λ (genPt A)) :
    relD j s K hG = RelAlg.relClass (fun b : Bd j => Inert.inertP1 K j b.1) (hR j s K hG) w (wb j s)
      (wb_p j s w hw) (wb_fix j s K hG) (hcl j s K hG w) :=
  RelAlg.relClass_congr _ (hR j s K hG) (lift j s) w (wb j s)
    (congrArg (unitCoord Λ (genPt A)) ((lift_spec j s).trans hw.symm)) _ _ (wb_fix j s K hG) _ _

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

section Add

variable (s₁ s₂ : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- **`Φ₀ (s₁ + s₂) = Φ₀ s₁ + Φ₀ s₂`.** -/
theorem relD_add : relD j (s₁ + s₂) K hG = relD j s₁ K hG + relD j s₂ K hG := by
  have hy : gs A ((res j Λ).map (cokernel.π (Injective.ι (bdSC j G).X₁)))
      (phi j s₁ (lift j s₁) + phi j s₂ (lift j s₂)) = gs A ((res j Λ).map (s₁ + s₂)) (gam Λ j) := by
    rw [map_add, pi_phi, pi_phi, lift_g j s₁ _ (lift_spec j s₁), lift_g j s₂ _ (lift_spec j s₂), Functor.map_add,
      gs_add_apply]
  obtain ⟨w, hw, hsum⟩ := exists_lift_of j (s₁ + s₂) _ hy
  refine (relD_eq j (s₁ + s₂) K hG w hw).trans ?_
  refine RelAlg.relClass_add _ (hR j (s₁ + s₂) K hG) w (wb j (s₁ + s₂)) _ (wb_fix j (s₁ + s₂) K hG) _
    (hR j s₁ K hG) (lift j s₁) (wb j s₁) _ (wb_fix j s₁ K hG) _
    (hR j s₂ K hG) (lift j s₂) (wb j s₂) _ (wb_fix j s₂ K hG) _ ?_
  refine RelAlg.relPair_add (hR j (s₁ + s₂) K hG) w (wb j (s₁ + s₂)) _ (hR j s₁ K hG) (lift j s₁) (wb j s₁) _
    (hR j s₂ K hG) (lift j s₂) (wb j s₂) _ (iota j G) (iota_injective j) (Top j G K)
    (phi j (s₁ + s₂)) (phi_i j (s₁ + s₂)) (phi_fib j (s₁ + s₂) K hG)
    (phi j s₁) (phi_i j s₁) (phi_fib j s₁ K hG) (phi j s₂) (phi_i j s₂) (phi_fib j s₂ K hG) hsum (fun b => ?_)
  rw [phi_wb, phi_wb, phi_wb, fst_eps_add j s₁ s₂ b.1 b.2, map_add, map_add, smul_add]

/-- **`Φ₀ (t ≫ π) = 0`**: the extension pulled back along a map that lifts to `I` has zero relative class. -/
theorem relD_comp_pi (t : unitSh Λ (P1 k) ⟶ Injective.under (bdSC j G).X₁) :
    relD j (t ≫ cokernel.π (Injective.ι (bdSC j G).X₁)) K hG = 0 := by
  have hy : gs A ((res j Λ).map (cokernel.π (Injective.ι (bdSC j G).X₁))) (gs A ((res j Λ).map t) (gam Λ j)) =
      gs A ((res j Λ).map (t ≫ cokernel.π (Injective.ι (bdSC j G).X₁))) (gam Λ j) :=
    (gs_comp_apply A _ _ _).symm.trans (congrArg (fun φ => gs A φ (gam Λ j)) ((res j Λ).map_comp _ _).symm)
  obtain ⟨w, hw, hwy⟩ := exists_lift_of j (t ≫ cokernel.π (Injective.ι (bdSC j G).X₁)) _ hy
  refine (relD_eq j _ K hG w hw).trans ?_
  refine RelAlg.relClass_eq_zero _ (hR j _ K hG) w (wb j _) _ (wb_fix j _ K hG) _ ?_
  refine RelAlg.relPair_eq_zero (hR j _ K hG) w (wb j _) _ (iota j G) (iota_injective j) (phi j _) (phi_i j _)
    (Top j G K) (phi_fib j _ K hG) (gs A ((res j Λ).map t) (gam Λ j)) (fun τ => ?_) hwy (fun b => ?_)
  · have h1 := LinearMap.congr_fun (galRep_natural Λ ((res j Λ).map t) (genPt A)
      (Function.surjInv (genToPi1_surjective A K) τ)) (gam Λ j)
    have h2 := LinearMap.congr_fun (galRep_natural Λ (resUnitIsoOf (Λ := Λ) j).inv (genPt A)
      (Function.surjInv (genToPi1_surjective A K) τ)) (oneStalk Λ (genPt A))
    rw [galRep_unitSh] at h2
    exact h1.symm.trans (congrArg (gs A ((res j Λ).map t)) h2.symm)
  · have hf : (((geomPtAt b.1).stalkF Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁))
        (t ≫ cokernel.π (Injective.ι (bdSC j G).X₁)))).hom (eps j (t ≫ cokernel.π (Injective.ι (bdSC j G).X₁)) b.1) =
        (((geomPtAt b.1).stalkF Λ).map t).hom (oneStalk Λ b.1) := by
      apply pib_injective j b
      rw [pi_fst_apply, eps_spec]
      exact congrArg (fun φ => ModuleCat.Hom.hom φ (oneStalk Λ b.1)) (((geomPtAt b.1).stalkF Λ).map_comp _ _)
    have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ (oneStalk Λ b.1))
      (((geomPtAt b.1).stalkF Λ).map_comp t ((resAdj j Λ).unit.app (Injective.under (bdSC j G).X₁)))
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ (oneStalk Λ b.1))
      (((geomPtAt b.1).stalkF Λ).map_comp ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))
        ((push j Λ).map ((res j Λ).map t)))
    have h3 := congrArg (fun φ => ModuleCat.Hom.hom (((geomPtAt b.1).stalkF Λ).map φ) (oneStalk Λ b.1))
      ((resAdj j Λ).unit.naturality t)
    have un : (((geomPtAt b.1).stalkF Λ).map ((push j Λ).map ((res j Λ).map t))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1)) =
        (((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (Injective.under (bdSC j G).X₁))).hom
          ((((geomPtAt b.1).stalkF Λ).map t).hom (oneStalk Λ b.1)) :=
      (h2.symm.trans h3.symm).trans h1
    have nat : (spHom' j b.1 (bd_closed j b) ((res j Λ).obj (Injective.under (bdSC j G).X₁))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((push j Λ).map ((res j Λ).map t))).hom
          ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1))) =
        gs A ((res j Λ).map t) ((spHom' j b.1 (bd_closed j b) ((res j Λ).obj (unitSh Λ (P1 k)))).hom
          ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1))) :=
      congrArg (fun φ => ModuleCat.Hom.hom φ
          ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1)))
        (spHom'_natural j b.1 (bd_closed j b) ((res j Λ).map t))
    have sp1 := SpOne.spOne (Λ := Λ) j b.1 (bd_closed j b)
    have hX : (spHom' j b.1 (bd_closed j b) ((res j Λ).obj (unitSh Λ (P1 k)))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1)) =
        (resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A))) :=
      (congrArg (fun φ => ModuleCat.Hom.hom φ ((spHom' j b.1 (bd_closed j b) ((res j Λ).obj (unitSh Λ (P1 k)))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1))))
        (resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).hom_inv_id).symm.trans
      (congrArg (resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom sp1)
    refine (phi_wb j _ b).trans ?_
    rw [hf, ← un, nat, hX, ← LinearMap.map_smul, ← vS_spec]

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLin_RelA =====
section

/-!
# S4-EtLin, RelA: `Φ₀ (r • s) = r • Φ₀ s` (the relative class is `Λ`-linear in the extension)

* generic (`RelAlg`): `relPair_smul`, `relClass_smul` (scaled lifts in a common injective hull);
* `gs_smul_apply`, `fst_eps_smul`, **`relD_smul`**: `relD j (r • s) = r • relD j s` (same argument as
  S4-EtCompact's `relD_add`, through `exists_lift_of` and `RelAlg.relPair_eq_of`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelAlg

open RamanujanPetersson.EtCompact

end RamanujanPetersson.EtCompact.RelAlg

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- **`Φ₀ (r • s) = r • Φ₀ s`.** -/
theorem relD_smul (r : Λ) : relD j (r • s) K hG = r • relD j s K hG := by
  have hy : gs A ((res j Λ).map (cokernel.π (Injective.ι (bdSC j G).X₁))) (r • phi j s (lift j s)) =
      gs A ((res j Λ).map (r • s)) (gam Λ j) := by
    rw [map_smul, pi_phi, lift_g j s _ (lift_spec j s), Functor.map_smul, gs_smul_apply]
  obtain ⟨w, hw, hsm⟩ := exists_lift_of j (r • s) _ hy
  refine (relD_eq j (r • s) K hG w hw).trans ?_
  refine RelAlg.relClass_smul _ (hR j (r • s) K hG) w (wb j (r • s)) _ (wb_fix j (r • s) K hG) _
    (hR j s K hG) (lift j s) (wb j s) _ (wb_fix j s K hG) _ r ?_
  refine RelAlg.relPair_smul (hR j (r • s) K hG) w (wb j (r • s)) _ (hR j s K hG) (lift j s) (wb j s) _
    (iota j G) (iota_injective j) (Top j G K) (phi j (r • s)) (phi_i j (r • s)) (phi_fib j (r • s) K hG)
    (phi j s) (phi_i j s) (phi_fib j s K hG) r hsm (fun b => ?_)
  rw [phi_wb, phi_wb, fst_eps_smul j s r b.1 b.2, map_smul, map_smul, smul_comm]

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

variable {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L)

theorem rfixEquiv_val [FiniteDimensional K E] [Algebra.IsSeparable K E] [FiniteDimensional K L] [IsGalois K L]
    (x : Rfin (Kc Fq E) E) :
    (((rfixEquiv Fq hEL x : integralClosure (Rfin Fq K) L) : L) : AlgebraicClosure K) =
      ((x : E) : AlgebraicClosure K) := rfl

end RFix

section Hyp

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

variable {p e : ℕ} [Fact p.Prime] [CharP K p]
variable {E L : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [Algebra.IsSeparable K E]

variable (hEL : E ≤ L) [FiniteDimensional K L] [IsGalois K L]

variable (Ω : Type) [Field Ω]

/-- Precomposition with `rfixEquiv⁻¹`. -/
def rfixHomEquiv : (Rfin (Kc Fq E) E →+* Ω) ≃ (rfixE Fq hEL →+* Ω) where
  toFun v := v.comp (rfixEquiv Fq hEL).symm.toRingHom
  invFun v' := v'.comp (rfixEquiv Fq hEL).toRingHom
  left_inv v := RingHom.ext fun r => by
    show v ((rfixEquiv Fq hEL).symm ((rfixEquiv Fq hEL) r)) = v r
    rw [RingEquiv.symm_apply_apply]
  right_inv v' := RingHom.ext fun r => by
    show v' ((rfixEquiv Fq hEL) ((rfixEquiv Fq hEL).symm r)) = v' r
    rw [RingEquiv.apply_symm_apply]

end PtAsm

section Main

end Main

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

/-- `B_M = Rfin(k', M)` (same elements of `M`). -/
def eBase : integralClosure (Rfin Fq K) M ≃+* Rfin (Kc Fq M) M :=
  subalgEquiv _ _ (RingEquiv.refl M) (mem_intCl_base Fq K M)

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

/-- `B_M ≃ Rfin(k', M)` with the generic instance on `B_M`. -/
def eBaseG : IC (Rfin Fq K) M ≃+* Rfin (Kc Fq M) M :=
  (eIC (Rfin Fq K) M (FunctionField.ringOfIntegers (Kc Fq M) M) (RingEquiv.refl M) (mem_base_Ω Fq K M)).symm

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem coe_eBaseG (x : IC (Rfin Fq K) M) : ((eBaseG Fq K M x : Rfin (Kc Fq M) M) : M) = (x : M) :=
  coe_eIC_symm (Rfin Fq K) M _ (RingEquiv.refl M) (mem_base_Ω Fq K M) x

end PicU

section PicU2

end PicU2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem he_A1 (g : (⊤ : Subgroup (Pi1 k[X] FK))) :
    ((eTop p Fq k FK g : _) : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) = phiG p Fq k FK g := rfl

end Asm2

end RamanujanPetersson.EtPi1Geo

end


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

/-- The extended affine point counts of `E/𝔽_q`. -/
def weilSeq (m : ℕ) : ℤ :=
  dil (Module.finrank Fq (Kc Fq E)) (weilA Fq E) m -
    ∑ R : HeightOneSpectrum (Rinf Fq E), if Places.deg Fq R ∣ m then (Places.deg Fq R : ℤ) else 0

theorem weilSeq_zero : weilSeq Fq E 0 = chiC Fq E := by
  rw [weilSeq, chiC, dil, if_pos (dvd_zero _), Nat.zero_div, weilA, if_pos rfl,
    ellF_zero (Fq := Fq) (F := E), genusF_Kc Fq E]
  simp only [dvd_zero, if_true]
  push_cast
  ring

theorem weilSeq_pos {m : ℕ} (hm : 0 < m) (L : Type) [Field L] [Algebra Fq L] [Finite L]
    (hL : Module.finrank Fq L = m) : weilSeq Fq E m = Nat.card (Rfin Fq E →ₐ[Fq] L) := by
  classical
  subst hL
  have h1 := numPoints_eq_card_algHom Fq E L
  rw [card_algHom_Rinf Fq E L] at h1
  have h2 : dil (Module.finrank Fq (Kc Fq E)) (weilA Fq E) (Module.finrank Fq L) =
      (numPoints Fq E (Module.finrank Fq L) : ℤ) := by
    rw [numPoints_Kc Fq E, dil, dil]
    split_ifs with hdm
    · have hd0 : 0 < Module.finrank Fq (Kc Fq E) := Module.finrank_pos
      have hmd : Module.finrank Fq L / Module.finrank Fq (Kc Fq E) ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hm hdm) hd0).ne'
      rw [weilA, if_neg hmd]
    · rfl
  have h3 : ∑ R : HeightOneSpectrum (Rinf Fq E),
      (if Places.deg Fq R ∣ Module.finrank Fq L then (Places.deg Fq R : ℤ) else 0) =
      ((∑ P ∈ (finite_deg_dvd_of Fq (fun N hN => piInf_pow_ne_self Fq E hN)
        (Module.finrank_pos (R := Fq) (M := L)).ne').toFinset, Places.deg Fq P : ℕ) : ℤ) := by
    rw [← Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext P
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    simp
  rw [weilSeq, h2, h3, h1]
  push_cast
  ring

end WeilE

end

end RamanujanPetersson.GOS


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

/-- **A5-CMP, `H⁰`**: `H⁰(π₁(k[X]), ρ ∘ φ) ≃ₗ[Λ] H⁰(U ⊗ 𝔽̄_q, ρ)`. -/
def h0A1 : H0 (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK)) ≃ₗ[Λ] curveH0 (Fintype.card Fq) ρ :=
  h0Tr ρ (phiG p Fq k FK) (eTop p Fq k FK) (he_A1 p Fq k FK)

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

/-- `L_ψ(f)` over `k[X]` is the pullback of `L_ψ(f)` over `R_fin` along `phiG`. -/
theorem lpsi_phiG (f0 : Fq[X]) (fR : Rfin Fq (RatFunc Fq))
    (hf : algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) fR = algebraMap Fq[X] (RatFunc Fq) f0)
    {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ) :
    lpsi Fq k[X] FK ψ (f0.map (algebraMap Fq k)) =
      (lpsi Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) ψ fR).comp (phiG p Fq k FK) :=
  MonoidHom.ext fun σ => LinearMap.ext fun x => by
    rw [MonoidHom.comp_apply, lpsi_apply, lpsi_apply, phiG_apply, asVal_rA1 p Fq k FK f0 fR hf]

end T

end RamanujanPetersson.EtOrth

end

end


