-- Prove2me | Definitions.hex_d5.hex_7b.Def_RPLib_FX_Lisse2D_082
-- name    : RPLib_FX_Lisse2D_082
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:54:34.537739+00:00
-- url     : https://prove2.me/theorems/d57b115f-2eb4-5e11-a59c-078c3b03f8b4
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 082
-- statement:
--   File 082 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
--   * `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
--   * `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
--   * `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
--   * `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--   * `S4.Def_RP_JacSymB_Exist`: S4-JacSymB, file H2c': `Sym^g X → Spec k` is universally closed and proper (L12)
--   * `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
--   * `S4.Def_RP_ThetaCube_SmPP`: S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial
--   * `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
--   * `S4.Def_RP_EtCompact_RelA1e`: S4-EtCompact, O9c assembly A7c (RelA1e): the boundary vertical `bdE`, `α₁` is surjective
--   * `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_bc.hex_91.Def_RPLib_FX_Lisse2D_080
import Definitions.hex_65.hex_08.Def_RPLib_FX_Lisse2D_081

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 082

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
* `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
* `S3.Zeta_A`: S3-ZetaSB, O5 part A: effective divisors and the Newton identity
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_PicDescent_A`: S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtCompact_FixLift`: S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point
* `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
* `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacRRFam_G`: Riemann-Roch over an arbitrary field, part G: the local axioms for function fields over `K`
* `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
* `S4.Def_RP_JacSymB_Exist`: S4-JacSymB, file H2c': `Sym^g X → Spec k` is universally closed and proper (L12)
* `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
* `S4.Def_RP_ThetaCube_SmPP`: S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial
* `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
* `S4.Def_RP_EtCompact_RelA1e`: S4-EtCompact, O9c assembly A7c (RelA1e): the boundary vertical `bdE`, `α₁` is surjective
* `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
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

/-- `A = A(D) + F` once `D ≥ D0` (`D0` of maximal defect). -/
theorem adeles_eq (hd : d.Axioms) {D0 D : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (h : D0 ≤ D) : d.adeles = d.AD D ⊔ d.Fs := by
  apply le_antisymm
  · intro α hα
    obtain ⟨E, hE⟩ := d.exists_AD_of_mem_adeles hα
    exact AD_le_AD_sup_Fs hd h0 h (le_sup_left : D ≤ D ⊔ E) (d.AD_mono le_sup_right hE)
  · exact sup_le (d.AD_le_adeles D) d.Fs_le_adeles

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

/-- Riemann's inequality `ℓ D ≥ deg D + ℓ 0 - g`. -/
theorem riemann_inequality (hd : d.Axioms) (D : ι →₀ ℤ) :
    d.degD D + d.ell 0 - d.genus ≤ d.ell D := by
  have := defect_le_gamma hd D
  have := genus_eq hd
  linarith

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

theorem card_LF (D : Places.Divisor Fq F) :
    Nat.card (LF Fq F D) = Fintype.card Fq ^ ellF Fq F D :=
  Data.card_LD ffData_axioms0 D

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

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

theorem IsConstExt.mem_LF_iff (h : IsConstExt Fq F L F' c) (n : ℕ) (f : ι → F) :
    coordMap F F' c f ∈ LF L F' (n • poleB L F') ↔ ∀ j, f j ∈ LF Fq F (n • poleB Fq F) := by
  simp only [mem_LF_poleB, coordMap_apply]
  rw [h.fin, ← h.xF_eq]
  have e : (∑ j, f j • algebraMap L F' (c j)) * (algebraMap F F' (xF Fq F))⁻¹ ^ n =
      ∑ j, (f j * (xF Fq F)⁻¹ ^ n) • algebraMap L F' (c j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_inv₀]; ring
  rw [e, h.inf, forall_and]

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

/-- The places of degree `≤ n`. -/
noncomputable def lowPlaces (n : ℕ) : Finset (Place Fq F) := (finite_place_deg_le Fq F n).toFinset

variable {Fq F}

theorem mem_lowPlaces {n : ℕ} {P : Place Fq F} : P ∈ lowPlaces Fq F n ↔ P.deg ≤ n := by
  rw [lowPlaces, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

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

theorem mem_princ {D : Divisor Fq F} :
    D ∈ princ Fq F ↔ ∃ f : F, f ≠ 0 ∧ (Places.div f : Divisor Fq F) = D := Iff.rfl

/-- The divisor class of `D`. -/
noncomputable abbrev cls (D : Divisor Fq F) : Divisor Fq F ⧸ princ Fq F := QuotientAddGroup.mk D

variable {Fq F}

theorem finite_LF (D : Divisor Fq F) : (LF Fq F D : Set F).Finite := by
  have := Data.finite_LD (ffData_axioms0 (Fq := Fq) (F := F)) D
  exact Set.finite_coe_iff.mp this

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_PicDescent_A =====
section

/-!
# S4-PicDescent, part A: the divisor class group, `Pic⁰`, and the class number `h = L(1)`

* `Pic Fq F := Divisor Fq F ⧸ princ Fq F`, `degPic`, `Pic0 Fq F := ker degPic`.
* `exists_deg_one` (**F. K. Schmidt**, from S3-ZetaSB's `delta_eq_one`): with full constant field there is a
  divisor of degree `1`.
* `finite_Pic0`, `card_Pic0_eq_hcl`: `Pic⁰` is finite and its order is the number of classes of any degree
  `N ≥ 2g - 1`; `card_Pic0_mul`: `A_N (q - 1) = h (q ^ (N + 1 - g) - 1)` with `h = #Pic⁰`.
* `prod_eq_of_newton` (abstract power-series lemma) and **`classNumber_eq_prod`**: for EVERY multiset `c ⊆ ℂ` with
  `N_m = 1 + q^m - Σ_i c_i^m` for all `m ≥ 1`, `#Pic⁰(F) = Π_i (1 - c_i)`, i.e. `h = L(1)`.
* `classNumber_zeta`: the same together with S3-ZetaSB's `zeta_shape` (`#c ≤ 2g`, `‖c_i‖ ≤ √q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Places RR ZetaSB

section PS

open PowerSeries

end PS

section Pic

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The divisor class group `Pic(F) = Div(F) / Princ(F)`. -/
abbrev Pic : Type _ := Divisor Fq F ⧸ princ Fq F

/-- The degree of a divisor class. -/
noncomputable def degPic : Pic Fq F →+ ℤ :=
  QuotientAddGroup.lift (princ Fq F) (degHom Fq F) (by
    rintro _ ⟨f, hf, rfl⟩
    rw [AddMonoidHom.mem_ker]
    exact deg_div hf)

theorem degPic_mk (D : Divisor Fq F) : degPic Fq F (QuotientAddGroup.mk D) = Divisor.deg D := rfl

/-- `Pic⁰(F)`: the divisor classes of degree `0`. -/
noncomputable def Pic0 : AddSubgroup (Pic Fq F) := (degPic Fq F).ker

theorem mem_Pic0 {x : Pic Fq F} : x ∈ Pic0 Fq F ↔ degPic Fq F x = 0 := AddMonoidHom.mem_ker

end Pic

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- **(b3b) on `P¹`**: `(j_* G)_s̄ ≃ (G_η̄)^{θ_s(II)}` for `s` closed and `G` lisse on `Spec A`. -/
def stalkEquivGen (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) (s : P1 k)
    (hs : IsClosed ({s} : Set (P1 k))) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invH (galRep Λ G (GenBr.genPt A))
      ((II (Polynomial k) (p1Pt k s)).map (thetaP1 j s : Gal (GenBr.genPt (Polynomial k)) →* Gal (GenBr.genPt A))) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  (stalkEquivP1 j G hG s hs).trans
    (invEquiv _ _ _ (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).toLinearEquiv
      (fun σ m => genIso_galRep (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G σ m)
      (II (Polynomial k) (p1Pt k s)))

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_Inert =====
section

/-!
# S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`

Generic part (any `k[X]`-algebra structures on `κ(η_A)`, `K`, `K_U`, `Ω_η` with `Φ` `k[X]`-linear, `hΦ`):
`phiA`, `phiB` (`Φ` on integral closures), `PPq = Φ(𝔓)` (prime), **`stab_iff`** (`σ ∈ II ↔ θ_s σ • 𝔓' = 𝔓'`),
`PPq_res` (`B/𝔓'` is the image of `k[X]`), `chartPrime = 𝔓' ∩ proChart A K k[X]` and **`map_II_eq`**
(`genToPi1 (θ_s (II)) = I(P_s)`, via `InGal.toPi1_mem_inertia` and `InGal.exists_lift_stab`).
`invH_genToPi1`: `Gal`-invariants are `fibRep`-invariants of the image.
On `P¹` with the base map `iotaP1 j s`: **`inertP1 K j s : Subgroup (Pi1 A K)`**, `map_II_eq_inertP1`, and
**`stalkEquivInert K j G hG s hs : (j_* G)_s̄ ≃ₗ[Λ] invH (fibRep A K G hG) (inertP1 K j s)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.Inert

open scoped Pointwise

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Gen

end Gen

section Rep

end Rep

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- **(b3) on `P¹`**: `(j_* G)_s̄ ≃ M^{I_s}` for `s` closed, `G` lisse on `U = Spec A` with fibre representation
`M = G_η̄` of `π₁(U)` (`EssSurj.fibRep`), and `I_s = inertP1 K j s`. -/
def stalkEquivInert [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
    (hG : IsLisse Λ G) (hs : IsClosed ({s} : Set (P1 k))) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (inertP1 K j s) :=
  (stalkEquivGen j G hG s hs).trans
    (LinearEquiv.ofEq _ _ (by rw [invH_genToPi1 K G hG, map_II_eq_inertP1 K j s hs]))

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

end Chain

section Gen

end Gen

section BC

end BC

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

theorem stalkEquivInert_val (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (x : stalk Λ ((push j Λ).obj G) s) :
    (Inert.stalkEquivInert K j s G hG hs x : stalk Λ G (GenBr.genPt A)) = (spHom j s hs G).hom x :=
  rfl

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

/-- **`(j_* G)_s̄ ≃ M^{I_s}` with underlying map `spHom'`.** -/
def stalkEquivInert' (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (Inert.inertP1 K j s) :=
  (thetaIso j s G).toLinearEquiv.trans (Inert.stalkEquivInert K j s G hG hs)

theorem stalkEquivInert'_val (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (x : stalk Λ ((push j Λ).obj G) s) :
    (stalkEquivInert' j s hs K G hG x : stalk Λ G (GenBr.genPt A)) = (spHom' j s hs G).hom x := by
  rw [spHom'_eq]
  exact stalkEquivInert_val j s hs K G hG ((thetaIso j s G).hom.hom x)

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtCompact_FixLift =====
section

/-!
# S4-EtCompact, (c) T7a-b: an inertia-fixed lift of `1` at a boundary point

* `eq_smul_one_of_iso`, `unitSh_stalk_span` (every element of `(Λ_X)_x̄` is `r • 1`), `resUnit_stalk_span`
  (every element of `(j^* Λ)_η̄` is `r • γ` with `γ = resTrIso⁻¹ (1_{j η̄})`);
* **`exists_fixed_lift`**: for an epi `g : E ⟶ Λ_{P¹}` with `j^* E` lisse and any `ψ : j^* Λ_{P¹} ≅ Λ_U`, some
  `w ∈ (j^* E)_η̄` is fixed by the inertia `I_s` of a closed point `s` and maps to `1` under `(j^* g ≫ ψ)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.FixLift

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.SpOne

section Span

end Span

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

include hs in
/-- **(T7b) An inertia-fixed lift of `1`.** -/
theorem exists_fixed_lift {E : EtSh Λ (P1 k)} (g : E ⟶ unitSh Λ (P1 k)) [Epi g] (hE : IsLisse Λ ((res j Λ).obj E))
    (ψ : (res j Λ).obj (unitSh Λ (P1 k)) ≅ unitSh Λ (Spec (CommRingCat.of A))) :
    ∃ w : stalk Λ ((res j Λ).obj E) (GenBr.genPt A),
      w ∈ invH (EssSurj.fibRep A K ((res j Λ).obj E) hE) (Inert.inertP1 K j s) ∧
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((res j Λ).map g ≫ ψ.hom)).hom w = oneStalk Λ (GenBr.genPt A) := by
  have hep : Epi (((geomPtAt s).stalkF Λ).map g) := (epi_iff_stalk Λ g).1 inferInstance s
  obtain ⟨w1, hw1⟩ := (ModuleCat.epi_iff_surjective _).1 hep (oneStalk Λ s)
  let x := (((geomPtAt s).stalkF Λ).map ((resAdj j Λ).unit.app E)).hom w1
  have hval := stalkEquivInert'_val j s hs K ((res j Λ).obj E) hE x
  have himg := img_spHom' j s hs g w1 hw1
  obtain ⟨v, hv⟩ := resUnit_stalk_span j (GenBr.genPt A)
    ((((geomPtAt (GenBr.genPt A)).stalkF Λ).map ψ.inv).hom (oneStalk Λ (GenBr.genPt A)))
  have hg : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((res j Λ).map g)).hom
      (stalkEquivInert' j s hs K ((res j Λ).obj E) hE x : stalk Λ ((res j Λ).obj E) (GenBr.genPt A)) =
      (resTrIso j (GenBr.genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (GenBr.genPt A))) :=
    (congrArg _ hval).trans himg
  have hiso : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ψ.hom).hom
      ((((geomPtAt (GenBr.genPt A)).stalkF Λ).map ψ.inv).hom (oneStalk Λ (GenBr.genPt A))) =
      oneStalk Λ (GenBr.genPt A) :=
    congrArg (fun φ => ModuleCat.Hom.hom φ (oneStalk Λ (GenBr.genPt A)))
      ((((geomPtAt (GenBr.genPt A)).stalkF Λ).map_comp ψ.inv ψ.hom).symm.trans
        ((congrArg (((geomPtAt (GenBr.genPt A)).stalkF Λ).map) ψ.inv_hom_id).trans
          (((geomPtAt (GenBr.genPt A)).stalkF Λ).map_id _)))
  refine ⟨v • (stalkEquivInert' j s hs K ((res j Λ).obj E) hE x : stalk Λ ((res j Λ).obj E) (GenBr.genPt A)),
    (invH _ _).smul_mem v (stalkEquivInert' j s hs K ((res j Λ).obj E) hE x).2, ?_⟩
  exact ((congrArg (fun φ => ModuleCat.Hom.hom φ
      (v • (stalkEquivInert' j s hs K ((res j Λ).obj E) hE x : stalk Λ ((res j Λ).obj E) (GenBr.genPt A))))
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map_comp ((res j Λ).map g) ψ.hom)).trans
    (congrArg (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ψ.hom).hom
      ((LinearMap.map_smul _ v _).trans ((congrArg (v • ·) hg).trans hv.symm)))).trans hiso

end P1

end RamanujanPetersson.EtCompact.FixLift

end

end

-- ===== S4.Def_RP_EtCompact_ParSuf =====
section

/-!
# S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary

* `map_shortExact_of_epi` (generic): a right adjoint keeps a short exact sequence short exact once the last map
  stays epi;
* `epi_push_stalk_range`: over `j u`, `j_* φ` is epi on stalks when `φ` is epi at `u` (`pushStkIso_natural`);
* `epi_push_stalk_bdry`: at a boundary point `s`, `(j_* g)_s̄` is epi once an `I_s`-fixed vector maps to `1`
  (`stalkEquivInert'`, `spHom'_natural`, every element of `(Λ_U)_η̄` is a multiple of `1`);
* **`epi_push`**: `j_* g` is epi when `g` is epi and every boundary point has an inertia-fixed lift of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParSuf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.SpPr

section Adj

end Adj

section Range

end Range

section Bdry

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

include hs in
/-- At a boundary point, `j_* g` is epi on stalks once some inertia-fixed vector maps to `1`. -/
theorem epi_push_stalk_bdry {E : EtSh Λ (Spec (CommRingCat.of A))} (hE : IsLisse Λ E)
    (g : E ⟶ unitSh Λ (Spec (CommRingCat.of A))) (w' : stalk Λ E (GenBr.genPt A))
    (hw' : w' ∈ invH (EssSurj.fibRep A K E hE) (Inert.inertP1 K j s))
    (h1 : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map g).hom w' = oneStalk Λ (GenBr.genPt A)) :
    Epi (((geomPtAt s).stalkF Λ).map ((push j Λ).map g)) := by
  rw [ModuleCat.epi_iff_surjective]
  intro a
  obtain ⟨r, hr⟩ := FixLift.unitSh_stalk_span (Λ := Λ) (GenBr.genPt A)
    ((spHom' j s hs (unitSh Λ (Spec (CommRingCat.of A)))).hom a)
  obtain ⟨y, hy⟩ : ∃ y : stalk Λ ((push j Λ).obj E) s, (spHom' j s hs E).hom y = r • w' :=
    ⟨_, (stalkEquivInert'_val j s hs K E hE _).symm.trans
      (congrArg Subtype.val ((stalkEquivInert' j s hs K E hE).apply_symm_apply ⟨r • w', (invH _ _).smul_mem r hw'⟩))⟩
  refine ⟨y, (stalkEquivInert' j s hs K (unitSh Λ (Spec (CommRingCat.of A)))
    (isLisse_unitSh (Λ := Λ) (X := Spec (CommRingCat.of A)))).injective
    (Subtype.ext (((stalkEquivInert'_val j s hs K _ _ _).trans ?_).trans (stalkEquivInert'_val j s hs K _ _ _).symm))⟩
  exact (congrArg (fun ψ => ModuleCat.Hom.hom ψ y) (spHom'_natural j s hs g)).trans
    ((congrArg (((geomPtAt (GenBr.genPt A)).stalkF Λ).map g).hom hy).trans
      ((LinearMap.map_smul _ r w').trans ((congrArg (r • ·) h1).trans hr.symm)))

/-- **`j_* g` is epi** when `g` is epi and every boundary point has an inertia-fixed lift of `1`. -/
theorem epi_push {E : EtSh Λ (Spec (CommRingCat.of A))} (hE : IsLisse Λ E)
    (g : E ⟶ unitSh Λ (Spec (CommRingCat.of A))) [Epi g]
    (hfix : ∀ s : P1 k, s ∉ Set.range j → ∃ w' ∈ invH (EssSurj.fibRep A K E hE) (Inert.inertP1 K j s),
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map g).hom w' = oneStalk Λ (GenBr.genPt A)) :
    Epi ((push j Λ).map g) := by
  refine (epi_iff_stalk Λ _).2 fun x => ?_
  by_cases hx : x ∈ Set.range j
  · obtain ⟨u, rfl⟩ := hx
    exact epi_push_stalk_range j g u ((epi_iff_stalk Λ g).1 inferInstance u)
  · obtain ⟨w', hw', h1⟩ := hfix x hx
    exact epi_push_stalk_bdry j x (PushStk.isClosed_of_not_mem_range j x hx) K hE g w' hw' h1

end Bdry

end RamanujanPetersson.EtCompact.ParSuf

end

end

-- ===== S4.Def_RP_PicDescent_E2 =====
section

/-!
# S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius

Wrappers over parts D and E1 whose only instance binders are `NeZero` and `Fact (n ∣ N)`, so that part E3 can use
them at `n = N` without instance diamonds (never apply a generic part-D lemma to a pair with `n = N`):
* `contractNN`, `conormNN`, `conNN` (conorm on `Pic`), `conNN_trans`, `conNN_self`, `conNN_injective`, `degPic_conNN`;
* `frobN N`: the arithmetic Frobenius of `L_N / Fq` acting on `Pic(F_N)`; `frobN_conNN` (compatibility);
* `actPic_rel`: the Frobenius of `L_N / L_n` acts on `Pic(F_N)` as `(frobN N)^[n]`;
  `exists_conNN_eq` (descent from level `N` to level `n`), `frobN_iterate_conNN`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Generic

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

theorem isLeft_contract (P : Place L F') : (contract h P).isLeft = P.isLeft := by
  rcases P with w | w <;> rfl

theorem isLeft_plE (τ : L ≃ₐ[Fq] L) (P : Place L F') : (plE h τ P).isLeft = P.isLeft := by
  rcases P with w | w <;> rfl

end Generic

section Levels

/-! ### Inclusions `F_n → F_N` -/

/-! ### Wrappers -/

section Pair

end Pair

/-! ### Transitivity and the identity -/

/-! ### Frobenius compatibility -/

/-! ### The Frobenius of `L_N / L_n` and descent -/

section Rel

end Rel

end Levels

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

/-- The place of `F'` corresponding to a place of `F` under `σ`. -/
noncomputable def placeMap (σ : F ≃ₐ[K] F') (P : Place K F) : Place K F' :=
  (exists_placeVal_comap σ P).choose

theorem placeVal_placeMap (σ : F ≃ₐ[K] F') (P : Place K F) :
    placeVal (placeMap σ P) = (placeVal P).comap (σ.symm : F' →+* F) :=
  (exists_placeVal_comap σ P).choose_spec

end Equiv

end PlaceF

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

end LocalIndexK

/-! ### The data of a function field over an arbitrary field -/

section FunctionFieldK

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {K F}

variable (K F)

variable {K F}

@[simp] theorem ffDataK_v (P : Places.Place K F) : (ffDataK K F).v P = ffv K F P := rfl

@[simp] theorem ffDataK_deg (P : Places.Place K F) : (ffDataK K F).deg P = P.deg := rfl

theorem ffDataK_div (f : F) : (ffDataK K F).div f = PlacesK.div f := by
  ext P
  rw [Data.div_apply, PlacesK.div_apply, ord_eq_neg_logK]; rfl

theorem ffDataK_degD (D : Places.Divisor K F) : (ffDataK K F).degD D = D.deg := rfl

theorem ffDataK_localIndex (P : Places.Place K F) (n : ℤ) :
    cd ((ffDataK K F).ball P n) ((ffDataK K F).ball P (n + 1)) = (ffDataK K F).deg P := by
  rcases P with P | P
  · have e : ∀ m : ℤ, (ffDataK K F).ball (Sum.inl P) m = ballK K P m :=
      fun m => Submodule.ext fun _ => Iff.rfl
    rw [e, e, cd_ballK]; rfl
  · have e : ∀ m : ℤ, (ffDataK K F).ball (Sum.inr P) m = ballK K P m :=
      fun m => Submodule.ext fun _ => Iff.rfl
    rw [e, e, cd_ballK]; rfl

theorem ffDataK_mem_constField (f : (ffDataK K F).LD 0) : (f : F) ∈ Places.constField K F :=
  PlacesK.mem_constField_of_ord_nonneg K F fun P => by
    have h := (ffDataK K F).mem_LD.1 f.2 P
    rw [Finsupp.coe_zero, Pi.zero_apply, exp_zero] at h
    rcases P with P | P
    · exact Places.neg_log_nonneg_of_valuation_le_one P h
    · exact Places.neg_log_nonneg_of_valuation_le_one P h

theorem ffDataK_finite_L0 : FiniteDimensional K ((ffDataK K F).LD 0) := by
  let φ : (ffDataK K F).LD 0 →ₗ[K] Places.constField K F :=
    { toFun := fun f => ⟨f, ffDataK_mem_constField f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective φ fun f g h => Subtype.ext (congrArg Subtype.val h :)

end FunctionFieldK

end RamanujanPetersson.RR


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

/-- The structure map of `G ×_k G`. -/
noncomputable abbrev sGG : pullback (sG C.H) (sG C.H) ⟶ Spec (.of k) := pullback.fst (sG C.H) (sG C.H) ≫ sG C.H

lemma jB_sGG (τ : C.H) : C.jB τ ≫ C.sGG = C.sGX := by
  show C.jB τ ≫ pullback.fst (sG C.H) (sG C.H) ≫ sG C.H = pullback.fst _ _ ≫ sG C.H
  rw [C.jB_fst_assoc]

lemma mu_over (τ : C.H) : (C.mapR τ ≫ C.act) ≫ sG C.H = C.jB τ ≫ C.sGG :=
  (C.mapR_act_over τ).trans (C.jB_sGG τ).symm

lemma mu_cov (t : (pullback (sG C.H) (sG C.H) : Scheme.{u})) (ht : IsClosed {t}) :
    ∃ τ : C.H, ∃ p : (pullback (sG C.H) (X ↘ Spec (.of k)) : Scheme.{u}), C.jB τ p = t := by
  have h1 : IsClosed {pullback.fst (sG C.H) (sG C.H) t} :=
    isClosed_singleton_apply C.sGG (sG C.H) _ rfl t ht
  have h2 : IsClosed {pullback.snd (sG C.H) (sG C.H) t} :=
    isClosed_singleton_apply C.sGG (sG C.H) _ pullback.condition.symm t ht
  obtain ⟨τ, x, hx⟩ := exists_chart C.H (pullback.snd (sG C.H) (sG C.H) t)
  have hxc : IsClosed {x} := isClosed_of_ι C.H τ x (by rw [hx]; exact h2)
  obtain ⟨p, hp, hp1, hp2⟩ := exists_closedPoint_pullback (sG C.H) (X ↘ Spec (.of k)) _ h1 x hxc
  refine ⟨τ, p, ?_⟩
  have hc : IsClosed {C.jB τ p} := isClosed_singleton_apply C.sGX C.sGG (C.jB τ) (C.jB_sGG τ) p hp
  have f1 : pullback.fst (sG C.H) (sG C.H) (C.jB τ p) = pullback.fst (sG C.H) (X ↘ Spec (.of k)) p :=
    congrArg (fun φ => φ p) (C.jB_fst τ)
  have f2 : pullback.snd (sG C.H) (sG C.H) (C.jB τ p) = ι C.H τ (pullback.snd (sG C.H) (X ↘ Spec (.of k)) p) :=
    congrArg (fun φ => φ p) (C.jB_snd τ)
  exact closedPoint_pullback_ext (sG C.H) (sG C.H) _ t hc ht (f1.trans hp1)
    (f2.trans ((congrArg (ι C.H τ) hp2).trans hx))

lemma PtT_mapR_act (τ : C.H) (p : (pullback (sG C.H) (X ↘ Spec (.of k)) : Scheme.{u})) (hp : IsClosed {p}) :
    IsClosed {C.act (C.mapR τ p)} ∧ C.PtT (C.act (C.mapR τ p)) =
      C.PtT (pullback.fst (sG C.H) (X ↘ Spec (.of k)) p) *
        ((τ : Bir k X) * C.lamT (pullback.snd (sG C.H) (X ↘ Spec (.of k)) p)) := by
  have hg := isClosed_singleton_apply C.sGX (sG C.H) _ rfl p hp
  have hm := isClosed_singleton_apply C.sGX C.sGX (C.mapR τ) (C.mapR_sGX τ) p hp
  refine ⟨isClosed_singleton_apply C.sGX (sG C.H) (C.mapR τ ≫ C.act) (C.mapR_act_over τ) p hp, ?_⟩
  have f1 : pullback.fst (sG C.H) (X ↘ Spec (.of k)) (C.mapR τ p) = C.Rt τ (pullback.fst (sG C.H) (X ↘ Spec (.of k)) p) :=
    congrArg (fun φ => φ p) (C.mapR_fst τ)
  have f2 : pullback.snd (sG C.H) (X ↘ Spec (.of k)) (C.mapR τ p) = pullback.snd (sG C.H) (X ↘ Spec (.of k)) p :=
    congrArg (fun φ => φ p) (C.mapR_snd τ)
  rw [C.PtT_act _ hm, f1, f2, C.PtT_Rt τ _ hg, mul_assoc]

lemma mu_comp (τ τ' : C.H) (p p' : (pullback (sG C.H) (X ↘ Spec (.of k)) : Scheme.{u}))
    (hp : IsClosed {p}) (hp' : IsClosed {p'}) (e : C.jB τ p = C.jB τ' p') :
    (C.mapR τ ≫ C.act) p = (C.mapR τ' ≫ C.act) p' := by
  have e1 : pullback.fst (sG C.H) (X ↘ Spec (.of k)) p = pullback.fst (sG C.H) (X ↘ Spec (.of k)) p' :=
    (congrArg (fun φ => φ p) (C.jB_fst τ)).symm.trans
      ((congrArg (pullback.fst (sG C.H) (sG C.H)) e).trans (congrArg (fun φ => φ p') (C.jB_fst τ')))
  have e2 : ι C.H τ (pullback.snd (sG C.H) (X ↘ Spec (.of k)) p) =
      ι C.H τ' (pullback.snd (sG C.H) (X ↘ Spec (.of k)) p') :=
    (congrArg (fun φ => φ p) (C.jB_snd τ)).symm.trans
      ((congrArg (pullback.snd (sG C.H) (sG C.H)) e).trans (congrArg (fun φ => φ p') (C.jB_snd τ')))
  have hx := isClosed_singleton_apply C.sGX (X ↘ Spec (.of k)) _ pullback.condition.symm p hp
  have hx' := isClosed_singleton_apply C.sGX (X ↘ Spec (.of k)) _ pullback.condition.symm p' hp'
  have h3 := (C.ι_eq_iff_mulT τ τ' _ hx _ hx').1 e2
  obtain ⟨c, v⟩ := C.PtT_mapR_act τ p hp
  obtain ⟨c', v'⟩ := C.PtT_mapR_act τ' p' hp'
  refine C.PtT_inj _ _ c c' ?_
  show C.PtT (C.act (C.mapR τ p)) = C.PtT (C.act (C.mapR τ' p'))
  rw [v, v', e1, h3]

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

/-- The unit `k`-point of `G`. -/
noncomputable def eta : Spec (.of k) ⟶ G C.H := pointOfClosedPoint (sG C.H) (C.ptH 1) (C.isClosed_ptH 1)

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

/-- The inverse of `GO`. -/
noncomputable def invO : C.GO ⟶ C.GO := Over.homMk C.ginv C.ginv_over'

lemma kval_inv (a : 𝟙_ (Over (Spec (.of k))) ⟶ C.GO) : C.kval (a ≫ C.invO) = (C.kval a)⁻¹ :=
  C.PtT_ginv _ (C.isClosed_kpt a)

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

theorem divK_one : (PlacesK.div (1 : F) : Places.Divisor K F) = 0 :=
  (PlacesK.div_eq_zero_iff (K := K) (F := F) one_ne_zero).2 (one_mem _)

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

/-- **`Rfin K F ⊆ B_{c0}[1/x']`.** -/
theorem exists_uc_pow_mul_chartRing (w : Rfin K F) :
    ∃ n : ℕ, uc (algebraMap K[X] F X) c0 ^ n * (w : F) ∈ chartRing (algebraMap K[X] F X) {c0} :=
  exists_pow_mul_isIntegral (uc_mem_polyA _ (Finset.mem_singleton_self c0))
    (fun _ hy => exists_uc_pow_mul_polyA c0 hy) ((isIntegral_polyX_iff _).1 w.2)

/-- **`B_{c0} ⊆ Rfin K F [1/(x - c0)]`.** -/
theorem exists_sub_pow_mul_rfin {b : F} (hb : b ∈ chartRing (algebraMap K[X] F X) {c0}) :
    ∃ n : ℕ, ∃ w : Rfin K F, (w : F) = (algebraMap K[X] F X - algebraMap K F c0) ^ n * b := by
  have hw : algebraMap K[X] F X - algebraMap K F c0 ∈ polyX K F :=
    Subalgebra.sub_mem _ (Algebra.self_mem_adjoin_singleton K _) (Subalgebra.algebraMap_mem _ c0)
  obtain ⟨n, hn⟩ := exists_pow_mul_isIntegral hw (fun _ hy => exists_sub_pow_mul_polyX c0 hy) hb
  exact ⟨n, ⟨_, (isIntegral_polyX_iff _).2 hn⟩, rfl⟩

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

instance finiteType_chartIdx (A : ChartIdx K) : Algebra.FiniteType K (chartRing (algebraMap K[X] F X) A.1) :=
  finiteType_chartRing (transcendental_xF K F) A.2

end AJ1

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Exist =====
section

/-!
# S4-JacSymB, file H2c': `Sym^g X → Spec k` is universally closed and proper (L12)

Valuative existence: a `K`-point of `Sym^g X` lies in a singleton chart `{c}` (`exists_mem_range_ι_single`); the
ring-level lemma `exists_valuative_lift` moves it to the chart `{d}` where the `O`-point exists. With quasi-compactness
(Cover), separatedness (Sep) and local finite type (Cover) this gives `IsProper (toSpecK k x g)`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace RamanujanPetersson.JacSym

section ExistScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

include hx

set_option backward.isDefEq.respectTransparency.types false in
/-- **L12**: `Sym^g X → Spec k` is proper. -/
instance isProper_toSpecK [Infinite k] [FiniteDimensional (IntermediateField.adjoin k {x}) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k {x}) F] : IsProper (toSpecK k x g) where

end ExistScheme

end RamanujanPetersson.JacSym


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

/-- `iform` vanishes when any slot is a principal divisor. -/
theorem iform_update_div (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ n) (D : Fin n → AlgebraicCycle A.left ℤ)
    (i : Fin n) {f : A.left.functionField} (hf : f ≠ 0) :
    iform A n hdim (Function.update D i (div A.left f)) = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [← iform_perm A (m + 1) hdim _ (Equiv.swap 0 i), update_swap]
    exact iform_cons_div A hufd m hdim hf _

end Iform

end RamanujanPetersson.IntersectB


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

variable (K F) in
/-- The singleton charts `Sym¹ B_c` of `X1` are smooth over `K`. -/
theorem smooth_chart (c : K) : Algebra.Smooth K (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1) := by
  have := isDedekindDomain_chartRing_single (transcendental_xF K F) c
  have := finiteType_chartRing (transcendental_xF K F) (Finset.singleton_nonempty c)
  have := smooth_of_dedekind (K := K) (not_isField_chartRing_single (transcendental_xF K F) c)
  exact Algebra.Smooth.of_equiv sym1Equiv.symm

end SmPP

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Ord =====
section

/-!
# S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders

* `val_chart_algebraMap`: on a singleton chart, the stalk valuation at `kpt ψ0` is `≤ 1` on the chart ring
  and `< 1` exactly on `ker ψ0`;
* `ord_chart_kpt`: `ord_{kpt ψ0} h = P.ord (psiA h)` for the center `P` of `ψ0`;
* **`ord_kpt`**: `ord_{q} g = (kPl q).ord (PsiX g)`; `ord_phiX_kpt`; `ord_genericPoint_X1 = 0`;
* `isClosed_of_coheight_X1`; **`eq_of_kpt_X1`**: Weil divisors on `X1` agree if they agree at `K`-points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.JacLaw RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Ord

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isNoetherianRing_single (c : K) :
    IsNoetherianRing (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1) := by
  haveI : Algebra.FiniteType K (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1) :=
    Algebra.FiniteType.equiv (finiteType_chartRing (transcendental_xF K F) (Finset.singleton_nonempty c))
      sym1Equiv.symm
  exact Algebra.FiniteType.isNoetherianRing K _

end Ord

end RamanujanPetersson.ThetaCube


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

/-- The boundary vertical `Q_b̄ ≅ (j_* G)_b̄ ≅ M^{I_b}`. -/
def bdE (b : Bd j) : stalk Λ (bdQ j G) b.1 ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (Inert.inertP1 K j b.1) :=
  (bdStkIso j G b.1 b.2).toLinearEquiv.trans (stalkEquivInert' j b.1 (bd_closed j b) K G hG)

/-- `β_b ∈ M^{I_b}`. -/
def bdV (β : CurveCoh.bdryInv (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1)) (b : Bd j) :
    invH (EssSurj.fibRep A K G hG) (Inert.inertP1 K j b.1) :=
  ⟨(β : Bd j → stalk Λ G (genPt A)) b, by
    intro σ hσ
    exact (CurveCoh.mem_bdryInv _ _ _ _).1 β.2 _ ⟨σ, Subgroup.mem_top σ⟩ hσ⟩

end RamanujanPetersson.EtCompact.RelDat

end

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

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

theorem mem_comap_pi1Congr (h : maxUnram A K = maxUnram B K) (H : Subgroup (Pi1 B K)) (τ : Pi1 A K) :
    τ ∈ H.comap (pi1Congr h).toMulEquiv.toMonoidHom ↔ pi1Congr h τ ∈ H := by
  rw [Subgroup.mem_comap, cme_toMonoidHom_apply]

theorem isOpen_comap_pi1Congr (h : maxUnram A K = maxUnram B K) (H : Subgroup (Pi1 B K))
    (hH : IsOpen (H : Set (Pi1 B K))) :
    IsOpen ((H.comap (pi1Congr h).toMulEquiv.toMonoidHom : Subgroup (Pi1 A K)) : Set (Pi1 A K)) :=
  hH.preimage (pi1Congr h).continuous

end CongrGen

section EOpen

end EOpen

end

end Lefschetz
end RamanujanPetersson


end


