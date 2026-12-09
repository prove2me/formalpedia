-- Prove2me | Definitions.hex_42.hex_fa.Def_RPLib_FX_Lisse2D_095
-- name    : RPLib_FX_Lisse2D_095
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:10:00.992304+00:00
-- url     : https://prove2.me/theorems/42fa0ec7-a085-544b-9f20-3706512ac557
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 095
-- statement:
--   File 095 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
--   * `S4.Def_RP_JacComplete_PicLw`: The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)
--   * `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
--   * `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
--   * `S4.Def_RP_JacComplete_Dict`: The Jacobian (unit S4-JacComplete), part `Dict` (dictionary D3 along `σ : F ≃ₐ[K] F'`)
--   * `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
--   * `S4.Def_RP_JacComplete_AJVal2`: The Jacobian (unit S4-JacComplete), part `AJVal2`: values of the AJ piece on the chart `Spec B'`, `B' = Rfin (SynF K F c0)`
--   * `S4.Def_RP_JacComplete_AJGlue`: The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--   * `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
--   * `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
--   * `S4.Def_RP_Cone_ResTr`: S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation
--   * `S4.Def_RP_EtCompact_ParExt`: S4-EtCompact, (c) T8: `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`
--   * `S4.Def_RP_EtCompact_RelSq3`: S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`
--   * `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
--   * `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
--   * `S4.Def_RP_Cone_TwNorm`: S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation
--   * `S4.Def_RP_Cone_ResAsm2`: S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart
--   * `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_b3.hex_78.Def_RPLib_FX_Lisse2D_089
import Definitions.hex_87.hex_6f.Def_RPLib_FX_Lisse2D_090
import Definitions.hex_e1.hex_43.Def_RPLib_FX_Lisse2D_091

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 095

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacComplete_PicK`: The Jacobian (unit S4-JacComplete), part `PicK`: divisor classes over an arbitrary constant field
* `S4.Def_RP_JacComplete_PicLw`: The Jacobian (unit S4-JacComplete), part `PicLw` (L20: Weil's law in `Pic`)
* `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
* `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
* `S4.Def_RP_JacComplete_Dict`: The Jacobian (unit S4-JacComplete), part `Dict` (dictionary D3 along `σ : F ≃ₐ[K] F'`)
* `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
* `S4.Def_RP_JacComplete_AJVal2`: The Jacobian (unit S4-JacComplete), part `AJVal2`: values of the AJ piece on the chart `Spec B'`, `B' = Rfin (SynF K F c0)`
* `S4.Def_RP_JacComplete_AJGlue`: The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
* `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
* `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
* `S4.Def_RP_Cone_ResTr`: S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation
* `S4.Def_RP_EtCompact_ParExt`: S4-EtCompact, (c) T8: `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`
* `S4.Def_RP_EtCompact_RelSq3`: S4-EtCompact, O9c assembly A5 (Sq3): `Φ₀` forgets to the `H¹(π₁)`-class of `j^* E_s`
* `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_PtAsm`: S4-Lefschetz, L5c4c: the `k_E`-points of a block cover `E`, summed over the points of `U`
* `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
* `S4.Def_RP_Cone_TwNorm`: S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation
* `S4.Def_RP_Cone_ResAsm2`: S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart
* `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
-/

set_option autoImplicit false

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

@[simp] theorem degHomK_apply (D : Places.Divisor K F) : degHomK K F D = D.deg := rfl

/-- The degree of a divisor class. -/
noncomputable def degPicK : PicK K F →+ ℤ :=
  QuotientAddGroup.lift (PrincK K F) (degHomK K F) (by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := hx
    simpa using PlacesK.deg_div hf)

theorem degPicK_clsK (D : Places.Divisor K F) : degPicK K F (clsK K F D) = D.deg := rfl

/-- **`Pic⁰(F / K)`**: the divisor classes of degree `0`. -/
noncomputable def Pic0K : AddSubgroup (PicK K F) := (degPicK K F).ker

theorem mem_Pic0K {x : PicK K F} : x ∈ Pic0K K F ↔ degPicK K F x = 0 := AddMonoidHom.mem_ker

theorem clsK_mem_Pic0K {D : Places.Divisor K F} (h : D.deg = 0) : clsK K F D ∈ Pic0K K F :=
  (mem_Pic0K K F).2 h

end PicK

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

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {T : Type*} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]
  {r3 r2 : ℕ} (D3 : NuData K F (genusFK K F + genusFK K F + r3)) (D2 : NuData K F (genusFK K F + r2))
  (c0 : Fin r3 → (Places.Rfin K F →ₐ[K] K)) (c1 : Fin r2 → (Places.Rfin K F →ₐ[K] K))

/-- The divisor `Θ = Hn3 - Hn2 - c0 + c1` of the law data. -/
noncomputable def ThetaD : Places.Divisor K F :=
  D3.Hn - D2.Hn - Zdiv (Finset.univ.image c0) + Zdiv (Finset.univ.image c1)

end Pt

section Law

end Law

end RamanujanPetersson.JacComplete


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

/-- **Generators of `Pic⁰`**: a subgroup containing `[v] - [Q0]` for every `v ∉ S` contains `Pic⁰`. -/
theorem pic0_le_of_gen (R : AddSubgroup (PicK K F)) (Q0 : Places.Place K F) (S : Finset (Places.Place K F))
    (hQ0 : Q0 ∉ S)
    (hU : ∀ v, v ∉ S → clsK K F (Finsupp.single v 1) - clsK K F (Finsupp.single Q0 1) ∈ R) :
    Pic0K K F ≤ R := by
  classical
  let R' : AddSubgroup (Places.Divisor K F) := R.comap (clsQ Q0)
  have hsing : ∀ v, v ∉ S → Finsupp.single v (1 : ℤ) ∈ R' := fun v hv => by
    show clsQ Q0 (Finsupp.single v 1) ∈ R
    rw [clsQ_apply, deg_single_one, one_zsmul]
    exact hU v hv
  have hsupp : ∀ E : Places.Divisor K F, (∀ v ∈ S, E v = 0) → E ∈ R' := by
    intro E hE
    rw [← Finsupp.sum_single E]
    refine AddSubmonoidClass.finsuppSum_mem R' E _ fun v hv => ?_
    rw [← Finsupp.smul_single_one]
    exact R'.zsmul_mem (hsing v fun hvS => hv (hE v hvS)) _
  have hdiv : ∀ h : F, h ≠ 0 → PlacesK.div h ∈ R' := fun h hh => by
    show clsQ Q0 (PlacesK.div h) ∈ R
    rw [clsQ_apply, PlacesK.deg_div hh, zero_zsmul, sub_zero]
    have : clsK K F (PlacesK.div h) = 0 := (QuotientAddGroup.eq_zero_iff _).2 (div_mem_PrincK K F hh)
    rw [this]
    exact R.zero_mem
  have hQ : Finsupp.single Q0 (1 : ℤ) ∈ R' := by
    show clsQ Q0 _ ∈ R
    rw [clsQ_apply, deg_single_one, one_zsmul, sub_self]
    exact R.zero_mem
  have hall : ∀ P, Finsupp.single P (1 : ℤ) ∈ R' := by
    intro P
    by_cases hPQ : P = Q0
    · rw [hPQ]; exact hQ
    obtain ⟨h, hh, E, -, hES, he⟩ := exists_move (insert P S) (Finset.mem_insert_self P S)
      (by rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hPQ, hQ0⟩)
    have hE : E ∈ R' := hsupp E fun v hv => hES v (Finset.mem_insert_of_mem hv)
    have key : Finsupp.single P (1 : ℤ) =
        PlacesK.div h - E + Finsupp.single Q0 (2 * (genusFK K F : ℤ) + 1) := by
      rw [he]; abel
    rw [key]
    refine R'.add_mem (R'.sub_mem (hdiv h hh) hE) ?_
    rw [← Finsupp.smul_single_one]
    exact R'.zsmul_mem hQ _
  intro c hc
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hD : D.deg = 0 := by rw [← degPicK_clsK]; exact (mem_Pic0K K F).1 hc
  have hDR : D ∈ R' := by
    rw [← Finsupp.sum_single D]
    refine AddSubmonoidClass.finsuppSum_mem R' D _ fun v _ => ?_
    rw [← Finsupp.smul_single_one]
    exact R'.zsmul_mem (hall v) _
  have h3 : clsQ Q0 D ∈ R := hDR
  rw [clsQ_apply, hD, zero_zsmul, sub_zero] at h3
  exact h3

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

variable [IsAlgClosed K]

/-- **The place of a `K`-point of the chart `{c}`.** -/
noncomputable def plc (ψ : chartRing (algebraMap K[X] F X) {c} →ₐ[K] K) : Place K F :=
  (synPlace c).symm (Sum.inl (ptP (ptSyn c ψ)))

theorem synPlace_plc (ψ : chartRing (algebraMap K[X] F X) {c} →ₐ[K] K) :
    synPlace c (plc c ψ) = Sum.inl (ptP (ptSyn c ψ)) :=
  Equiv.apply_symm_apply _ _

theorem placeVal_plc (ψ : chartRing (algebraMap K[X] F X) {c} →ₐ[K] K) (y : chartRing (algebraMap K[X] F X) {c}) :
    placeVal (plc c ψ) (y : F) = (ptP (ptSyn c ψ)).valuation (SynF K F c)
      (algebraMap (Rfin K (SynF K F c)) (SynF K F c) (rfinG c y)) := by
  rw [← placeVal_synPlace c, synPlace_plc, placeVal_inl]
  rfl

/-- **Uniqueness of the center on the chart `{c}`.** -/
theorem eq_plc_of_isCenter {R : Place K F} {ψ : chartRing (algebraMap K[X] F X) {c} →ₐ[K] K}
    (hR : IsCenter R ψ) : R = plc c ψ := by
  apply (synPlace c).injective
  rw [synPlace_plc]
  have hbv : ∀ b : Rfin K (SynF K F c), placeVal (synPlace c R) (b : SynF K F c) =
      placeVal R (((rfinG c).symm b : chartRing (algebraMap K[X] F X) {c}) : F) := fun b => by
    have e : (b : SynF K F c) = synEquiv K F c (((rfinG c).symm b : chartRing (algebraMap K[X] F X) {c}) : F) := by
      rw [← rfinG_coe, AlgEquiv.apply_symm_apply]
    rw [e, placeVal_synPlace]
  rcases hRc : synPlace c R with P | Q
  · obtain ⟨φ, rfl⟩ := exists_ptP P
    have h1 : ∀ b, ptSyn c ψ b = 0 → φ b = 0 := fun b hb0 => by
      have h2 : placeVal R (((rfinG c).symm b : chartRing (algebraMap K[X] F X) {c}) : F) < 1 :=
        (hR.2 _).2 hb0
      rw [← hbv b, hRc, placeVal_inl] at h2
      exact mem_ptP.1 ((HeightOneSpectrum.valuation_lt_one_iff_mem (K := SynF K F c) _ b).1 h2)
    suffices hφ : φ = ptSyn c ψ by rw [hφ]
    refine AlgHom.ext fun b => ?_
    have ht := h1 (b - algebraMap K (Rfin K (SynF K F c)) (ptSyn c ψ b))
      (by rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at ht
    exact ht
  · exfalso
    have h1 := one_lt_placeVal_inr_x (K := K) (F := SynF K F c) Q
    have h2 := hR.1 ((rfinG c).symm (algebraMap K[X] (Rfin K (SynF K F c)) X))
    rw [← hbv, hRc] at h2
    have e : ((algebraMap K[X] (Rfin K (SynF K F c)) X : Rfin K (SynF K F c)) : SynF K F c) =
        algebraMap K[X] (SynF K F c) X := rfl
    rw [e] at h2
    exact absurd h2 (not_le.2 h1)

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

theorem divMap_div (f : F) : divMap σ (PlacesK.div f) = PlacesK.div (σ f) := by
  ext P'
  rw [divMap_apply, PlacesK.div_apply, PlacesK.div_apply, ord_placeEquiv_symm]

theorem mem_LFK_divMap (D : Divisor K F) (f : F) :
    σ f ∈ LFK K F' (divMap σ D) ↔ f ∈ LFK K F D := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [map_zero, Submodule.zero_mem]
  · rw [mem_LFK hf, mem_LFK ((map_ne_zero σ).2 hf), ← divMap_div, ← map_add, divMap_nonneg]

theorem LFK_divMap (D : Divisor K F) :
    LFK K F' (divMap σ D) = (LFK K F D).map (σ.toLinearEquiv : F →ₗ[K] F') := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · intro hy
    refine ⟨σ.symm y, ?_, by simp⟩
    rw [← mem_LFK_divMap σ, AlgEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨f, hf, rfl⟩
    exact (mem_LFK_divMap σ D f).2 hf

/-- `ℓ` is invariant under the transport. -/
theorem ellFK_divMap (D : Divisor K F) : ellFK K F' (divMap σ D) = ellFK K F D := by
  show Module.finrank K (LFK K F' (divMap σ D)) = Module.finrank K (LFK K F D)
  rw [LFK_divMap]
  exact LinearEquiv.finrank_map_eq σ.toLinearEquiv _

theorem map_PrincK :
    (PrincK K F).map (divMap σ : Divisor K F →+ Divisor K F') = PrincK K F' := by
  ext D'
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨D, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨σ f, (map_ne_zero σ).2 hf, (divMap_div σ f).symm⟩
  · rintro ⟨f', hf', rfl⟩
    refine ⟨PlacesK.div (σ.symm f'), div_mem_PrincK K F ((map_ne_zero σ.symm).2 hf'), ?_⟩
    show divMap σ (PlacesK.div (σ.symm f')) = _
    rw [divMap_div, AlgEquiv.apply_symm_apply]

/-- Transport of divisor classes. -/
noncomputable def picMap : PicK K F ≃+ PicK K F' :=
  QuotientAddGroup.congr (PrincK K F) (PrincK K F') (divMap σ) (map_PrincK σ)

theorem picMap_clsK (D : Divisor K F) : picMap σ (clsK K F D) = clsK K F' (divMap σ D) := rfl

end Dict

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJPiece =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`

In `F' = SynF K F c0` (coordinate `x' = 1/(x - c0)`), the `ν`-piece `pieceMap D c : Sym^g(B') → B'[1/f]` of
`AJLoc` is localized at `N(x')` (`ConvR`), converted to `F`-coordinates by `convSym` (`convS`), and localized at
the image of `u0` (`LocR`). This gives **`lawMapP : LawRing K F → LocR`**, i.e. `Spec LocR → X0`, on the open
`Spec LocR ⊆ Spec B'` (`pieceIn`), with the class formula **`psiJ_lawMapP`**: `ψ(piece(Q)) = κ - [Θ] - [Q]`.
`exists_pieceIn`: a point `Q` of `B'` lies on the piece when `f`, `N(x')` and `u0` do not vanish there.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AwayPt

end AwayPt

section AJPiece

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

omit [IsAlgClosed K] in
theorem clsK_single_syn (P' : Place K (SynF K F c0)) :
    (picMap (synEquiv K F c0)).symm (clsK K (SynF K F c0) (Finsupp.single P' 1)) =
      clsK K F (Finsupp.single ((synPlace c0).symm P') 1) := by
  rw [AddEquiv.symm_apply_eq, picMap_clsK, divMap_single]
  show clsK K (SynF K F c0) (Finsupp.single P' 1) =
    clsK K (SynF K F c0) (Finsupp.single (synPlace c0 ((synPlace c0).symm P')) 1)
  rw [Equiv.apply_symm_apply]

end AJPiece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJVal2 =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJVal2`: values of the AJ piece on the chart `Spec B'`, `B' = Rfin (SynF K F c0)`

* `plC c0 Q` (the place of `F` at a `K`-point `Q` of `B'`), `plP c0 D c x`, `psiJ_plP`.
* **`kptO_ajPiece`**, **`ajPiece_kpt`**: the piece takes the value `ajPt P0 (plP c0 D c x)` (class `[Q] - [P0]`).
* `isOpenImmersion_pieceIn`: `Spec LocR → Spec B'` is an open immersion; `pieceIn_over`.
* **`ajChart P0 c0 : Spec B' ⟶ J`** glued (`JacChunk.glueY`) from the pieces; `ajChart_over`,
  **`ajChart_kpt`**: value `ajPt P0 (plC c0 Q)` at every closed point `kpt Q`.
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

section PlP

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

/-- The place of `F` at a `K`-point of the chart ring `B' = Rfin (SynF K F c0)`. -/
noncomputable def plC (Q : Rfin K (SynF K F c0) →ₐ[K] K) : Place K F :=
  (synPlace c0).symm (Sum.inl (ptP Q))

end PlP

section PieceVal

open Classical
open CategoryTheory AlgebraicGeometry

end PieceVal

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGlue =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces

`B' = Rfin (SynF K F c0)`.
* `locallyOfFiniteType_sR`; the piece index `PIdx K F c0` and the open immersions `pj c0 i : Spec LocR → Spec B'`.
* `pj_kpt` (closed points), `pj_cov` (the pieces cover the closed points), `pj_over`.
The glued map `ajChart` is in part `AJGlue2`.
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

section Glue

open Classical
open CategoryTheory AlgebraicGeometry

variable {K : Type u} [Field K]

variable [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The index type of the AJ pieces on the chart `c0`. -/
abbrev PIdx (c0 : K) : Type u :=
  Σ r : ℕ, Σ _ : NuData K (SynF K F c0) (1 + r), Fin r → (Rfin K (SynF K F c0) →ₐ[K] K)

end Glue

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

/-- The center of a `K`-point `θ` of `B_A` (the chart-`{c}` center for the chosen `c ∈ A`). -/
noncomputable def plA (A : ChartIdx K) (θ : chartRing (algebraMap K[X] F X) A.1 →ₐ[K] K) : Place K F :=
  plc A.2.choose (θ.comp (Subalgebra.inclusion (chartRing_mono _ (Finset.singleton_subset_iff.2 A.2.choose_spec))))

variable (K F) in
/-- `Rfin (SynF c) ≅ B_{c} ⊆ B_A → Sym¹ B_A` for the chosen `c ∈ A`. -/
noncomputable def cPt (A : ChartIdx K) :
    Rfin K (SynF K F A.2.choose) →ₐ[K] SymRing K (chartRing (algebraMap K[X] F X) A.1) 1 :=
  diag1.comp ((Subalgebra.inclusion (chartRing_mono _ (Finset.singleton_subset_iff.2 A.2.choose_spec))).comp
    (rfinG A.2.choose).symm.toAlgHom)

end AJ1

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_Curve3 =====
section

/-!
# Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)

* `div_pow_of_div`, `le_ell_single`: if `div f = [Q'] - [Q]` with `Q ≠ Q'` then `ℓ(n[Q]) ≥ n + 1` for all `n`;
* **`eq_of_clsK_single`** (Abel for one point, `g ≥ 1`): `[Q] ~ [Q'] ⇒ Q = Q'`; `ajK_injective`;
* `kPl_kptO_plusX`: the place of the plus-curve point at `x` is `ptR2 x`; `kPl_chart`: the place of a chart point;
* **`exists_chart0`**: every `K`-point `q` of `X1` lies in a chart `{c0}`, at a point centered at `kPl q`;
  `xcR_ne_of_isCenter`: then `x - c0` does not vanish at that place;
* **`eq_iota2`**: if `ptR2 x` is the place of `q` (chart `{c0}` from `exists_chart0`), then `q = ι2 (kpt x)`.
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

section Abel

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Abel for one point**: for `g ≥ 1`, `[Q] ~ [Q']` forces `Q = Q'`. -/
theorem eq_of_clsK_single (hg : 0 < genusFK K F) {Q Q' : Place K F}
    (h : clsK K F (Finsupp.single Q 1) = clsK K F (Finsupp.single Q' 1)) : Q = Q' := by
  by_contra hne
  obtain ⟨f, hf, hd⟩ := (mem_PrincK K F).1 ((clsK_eq_iff K F).1 h)
  have h1 := le_ell_single hf hne hd (2 * genusFK K F)
  have hk := constField_eq_bot' (K := K) (F := F)
  have h2 := ellFK_eq_of_deg hk (D := Finsupp.single Q ((2 * genusFK K F : ℕ) : ℤ))
    (by rw [deg_single']; push_cast; omega)
  rw [deg_single'] at h2
  omega

end Abel

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Geom

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve8 =====
section

/-!
# Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)

* `exists_pt_coord`: a `K`-point of `X1^n` with prescribed coordinates;
* `coe_sum_ajCls`, `deg_sum_single`: classes and degrees of `Σ [t_i]`;
* `exists_c3`: the constant `c_3` of class `[W0] - (g-2)[P0] - g[P0]`;
* `eM c3 : X1^g ⟶ J`, `p ↦ c_3 Φ_g(p)⁻¹`, of class `[W0 - Σ [p_i]] - (g-2)[P0]` (`cls_eM`), surjective on
  `K`-points (`eM_surj`);
* `ell_eq_one_of_not_mem`: `ℓ(G) = 1` when the class `[W0 - G] - (g-2)[P0]` is off `W`;
* `exists_t_swap`: the Riemann-Roch step for the chart condition at a coordinate.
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

section Curve8

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem deg_sum_single {n : ℕ} (t : Fin n → Place K F) :
    (∑ i, Finsupp.single (t i) (1 : ℤ) : Places.Divisor K F).deg = n := by
  have h := degPicK_clsK (K := K) (F := F) (∑ i, Finsupp.single (t i) (1 : ℤ))
  rw [clsK_sum, map_sum] at h
  simp only [degPicK_clsK, deg_single_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, _root_.mul_one] at h
  exact h.symm

end Curve8

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_Cone_ResTr =====
section

/-!
# S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation

* `inclU_restrict`, `exists_valuation_transport` (L3): if `τ` is the restriction of `g` to a normal level `L`, the
  place of `L` under `g • Q` is the transport of the place under `Q`, and `v_{gQ}(τ b) = v_Q(b)`.
* `norm_conj` (L4, one level): a generator normalised at `(L, Q)` conjugates by `x` (fixing `ζ_N`) to a generator
  normalised at `(L, x • Q)`.
* `NormAll`, `normAll_conj` (L4, S3 chart): the same at all constant levels `M ⊔ K(𝔽_{p^(e k)})`, `k₀ ∣ k`.
* `chi_eq_of_norm` (L5): two generators normalised at the same prime have the same value under every locally
  constant hom `Γ_H → ℤ/N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Transport

end Transport

section Conj

end Conj

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p]
variable (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **(L4)** Conjugating a normalised geometric generator by `x` (fixing `ζ_N`) gives a normalised generator at
`x • Q`. -/
theorem normAll_conj {N : ℕ} [NeZero N] {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {J J' : Subgroup (Pi1 (Places.Rfin Fq F) F)} (τ : J)
    (hτg : (τ : Pi1 (Places.Rfin Fq F) F) ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq))
    (hτM : (τ : Pi1 (Places.Rfin Fq F) F) ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    {x : Pi1 (Places.Rfin Fq F) F} (hx : x ζN = ζN) (hτ' : x * (τ : Pi1 (Places.Rfin Fq F) F) * x⁻¹ ∈ J')
    {Q : Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))} {k₀ : ℕ}
    (hn : NormAll p e hζN M Q J τ k₀) :
    NormAll p e hζN M (x • Q) J' ⟨x * (τ : Pi1 (Places.Rfin Fq F) F) * x⁻¹, hτ'⟩ k₀ := by
  intro k hk hdvd hLU hD hF v' hv' α b hαb
  have hLM : M ⊔ constLevel F p (e * k) ∈ unramSet (Places.Rfin Fq F) F :=
    sup_mem_unramSet (Places.Rfin Fq F) F hM (constLevel_mem_unramSet (Places.Rfin Fq F) (Nat.mul_pos he hk))
  have : IsGalois F ↥(M ⊔ constLevel F p (e * k)) := hLM.2.1
  have hCU : constLevel F p (e * k) ≤ maxUnram (Places.Rfin Fq F) F := le_sup_right.trans hLU
  have hτC : (τ : Pi1 (Places.Rfin Fq F) F) ∈ (IntermediateField.restrict hCU).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact fixed_of_mem_constLevel he (Nat.mul_pos he hk) ((IntermediateField.mem_restrict hCU _).1 hy) _
      (by rw [← hq]; exact hτg)
  have hτL' := mem_fix_sup hMU hCU hτM hτC
  have hτL : ∀ y : ↥(M ⊔ constLevel F p (e * k)), (τ : Pi1 (Places.Rfin Fq F) F)
      (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU y := fun y =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτL' _ ((IntermediateField.mem_restrict _ _).2 y.2)
  exact norm_conj (hD := hD) (hF := hF) hLU hζN τ hx hτ' hτL Q (fun v hv => @hn k hk hdvd hLU hD hF v hv)
    v' hv' α b hαb

end S3

end

end Residue
end RamanujanPetersson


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

/-- **(T8) `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`** for `j : Spec A ⟶ P¹` open and `G` lisse. -/
def h1ParEquiv : H Λ ((push j Λ).obj G) 1 ≃+ CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
    (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1) :=
  AddEquiv.ofBijective (h1ParHom j K hG) (h1ParHom_bijective j K hG)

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

omit [IsNoetherianRing A] in
theorem h1cToH1_relD :
    CurveCoh.h1cToH1 (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) (relD j s K hG) =
      CurveCoh.H1.mk (EssSurj.fibRep A K G hG) ⊤ (zS j s K hG) := rfl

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

/-- `π₁(E) →* π₁(U)` over the CP4 charts of both sides. -/
def thetaE : Pi1 (Rfin (Kc Fq E) E) E →* Pi1 (Rfin Fq K) K :=
  (pi1Congr (maxUnram_rfin Fq K).symm).toMulEquiv.toMonoidHom.comp
    ((theta Fq[X] K E hE).comp (pi1Kc Fq E).toMulEquiv.toMonoidHom)

/-! ### The chart of `K` over `∞` in terms of `O_∞(𝔽_q)` -/

end ChartE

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

variable {p e : ℕ} [Fact p.Prime] [CharP K p]
variable {E L : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem kcInc_pow (hEU : E ≤ maxUnram (Rfin Fq K) K) {m : ℕ}
    (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) (c : Kc Fq E) :
    kcInc Fq hEU c ^ (Fintype.card Fq ^ m) = kcInc Fq hEU c := by
  rw [← map_pow, ← hcard, FiniteField.pow_card]

theorem isConst_kcInc (hEU : E ≤ maxUnram (Rfin Fq K) K) {m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) (c : Kc Fq E) :
    IsConst (Fintype.card Fq) (kcInc Fq hEU c) :=
  ⟨m, hm, kcInc_pow Fq hEU hcard c⟩

variable (hEL : E ≤ L) [FiniteDimensional K L] [IsGalois K L]

theorem kappaE_val (c : Kc Fq E) :
    (((kappaE Fq hEL c : integralClosure (Rfin Fq K) L) : L) : AlgebraicClosure K) =
      ((c : E) : AlgebraicClosure K) := rfl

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

theorem algebraMap_rfixE_fq (c : Fq) :
    algebraMap (Rfin Fq K) (rfixE Fq hEL) (algebraMap Fq (Rfin Fq K) c) =
      kappaE Fq hEL (algebraMap Fq (Kc Fq E) c) := by
  apply rfixE_ext Fq hEL
  rw [kappaE_val, coe_algebraMap_kc]
  rfl

variable (Ω : Type) [Field Ω]

theorem rfixHomEquiv_kappaE (v : Rfin (Kc Fq E) E →+* Ω) (c : Kc Fq E) :
    rfixHomEquiv Fq hEL Ω v (kappaE Fq hEL c) = v (algebraMap (Kc Fq E) (Rfin (Kc Fq E) E) c) := by
  show v ((rfixEquiv Fq hEL).symm ((rfixEquiv Fq hEL) (algebraMap (Kc Fq E) (Rfin (Kc Fq E) E) c))) = _
  rw [RingEquiv.symm_apply_apply]

/-- **`k_E`-points of `R_E` as normalized `Fr`-fixed points of `rfixE`.** -/
theorem card_fixed_rfin_eq {m : ℕ} (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) (Fr : Ω →+* Ω)
    (hFr : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m)) (ι : Kc Fq E →+* Ω) :
    Nat.card {v : Rfin (Kc Fq E) E →+* Ω // v.comp (algebraMap (Kc Fq E) (Rfin (Kc Fq E) E)) = ι ∧
        ∀ r, v r ^ Fintype.card (Kc Fq E) = v r} =
      Nat.card {v : rfixE Fq hEL →+* Ω // Fr.comp v = v ∧ ∀ c, v (kappaE Fq hEL c) = ι c} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (rfixHomEquiv Fq hEL Ω) fun v => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨RingHom.ext fun r => ?_, fun c => ?_⟩
    · show Fr (v ((rfixEquiv Fq hEL).symm r)) = v ((rfixEquiv Fq hEL).symm r)
      rw [hFr, ← hcard]
      exact h2 _
    · rw [rfixHomEquiv_kappaE]
      exact RingHom.congr_fun h1 c
  · rintro ⟨h1, h2⟩
    refine ⟨RingHom.ext fun c => ?_, fun r => ?_⟩
    · exact (rfixHomEquiv_kappaE Fq hEL Ω v c).symm.trans (h2 c)
    · have h3 : Fr (v ((rfixEquiv Fq hEL).symm ((rfixEquiv Fq hEL) r))) =
          v ((rfixEquiv Fq hEL).symm ((rfixEquiv Fq hEL) r)) := RingHom.congr_fun h1 ((rfixEquiv Fq hEL) r)
      rw [RingEquiv.symm_apply_apply, hFr, ← hcard] at h3
      exact h3

end PtAsm

section Main

end Main

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CurveTr1 =====
section

/-!
# S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups

For a finite `E ⊆ K_U` (constant field `k' = Kc Fq E`), with `H = range thetaE ≤ π₁(U)`:

* `isOpen_range_theta`, `isOpen_range_thetaE`: `H` is open;
* `thE : π₁(E) ≃ₜ* H` (compact to Hausdorff), `eE : π₁^geo(E) ≃ₜ* Γ ∩ H` (its restriction);
* `intwE`, `intwIE`: `eE` intertwines the trivial coefficients and the boundary inertia (`bdJE`);
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section RangeOpen

end RangeOpen

section CurveTr

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

theorem thetaE_continuous : Continuous (thetaE Fq K E hE) :=
  (pi1Congr (maxUnram_rfin Fq K).symm).continuous.comp
    ((theta_continuous Fq[X] K E hE).comp (pi1Kc Fq E).continuous)

end CurveTr

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwNorm =====
section

/-!
# S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation

The twisted forms of `kchar_conj`, `norm_conj`, `normAll_conj` and `chi_eq_of_norm` (`Def_RP_Cone_ResTr`): if `x`
acts on `ζ_N` by `x ζ_N = ζ_N ^ w` (e.g. a Frobenius lift, `w = q`), then conjugating a normalised generator by `x`
gives a generator `w`-normalised at `x • Q` (`NormAllTw`), and a `w`-normalised generator has `w` times the
`χ`-value of a normalised one at the same prime (`chi_eq_of_normTw`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section ConjTw

end ConjTw

section Conj

end Conj

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p]
variable (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Twisted (L4)**: conjugating a normalised geometric generator by `x` with `x ζ_N = ζ_N ^ w` gives a
`w`-normalised generator at `x • Q`. -/
theorem normAll_conj_tw {N : ℕ} [NeZero N] {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {J J' : Subgroup (Pi1 (Places.Rfin Fq F) F)} (τ : J)
    (hτg : (τ : Pi1 (Places.Rfin Fq F) F) ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq))
    (hτM : (τ : Pi1 (Places.Rfin Fq F) F) ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    {x : Pi1 (Places.Rfin Fq F) F} {w : ZMod N} (hx : x ζN = epow ζN w)
    (hτ' : x * (τ : Pi1 (Places.Rfin Fq F) F) * x⁻¹ ∈ J')
    {Q : Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))} {k₀ : ℕ}
    (hn : NormAll p e hζN M Q J τ k₀) :
    NormAllTw p e hζN M (x • Q) J' ⟨x * (τ : Pi1 (Places.Rfin Fq F) F) * x⁻¹, hτ'⟩ k₀ w := by
  intro k hk hdvd hLU hD hF v' hv' α b hαb
  have hLM : M ⊔ constLevel F p (e * k) ∈ unramSet (Places.Rfin Fq F) F :=
    sup_mem_unramSet (Places.Rfin Fq F) F hM (constLevel_mem_unramSet (Places.Rfin Fq F) (Nat.mul_pos he hk))
  have : IsGalois F ↥(M ⊔ constLevel F p (e * k)) := hLM.2.1
  have hCU : constLevel F p (e * k) ≤ maxUnram (Places.Rfin Fq F) F := le_sup_right.trans hLU
  have hτC : (τ : Pi1 (Places.Rfin Fq F) F) ∈ (IntermediateField.restrict hCU).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact fixed_of_mem_constLevel he (Nat.mul_pos he hk) ((IntermediateField.mem_restrict hCU _).1 hy) _
      (by rw [← hq]; exact hτg)
  have hτL' := mem_fix_sup hMU hCU hτM hτC
  have hτL : ∀ y : ↥(M ⊔ constLevel F p (e * k)), (τ : Pi1 (Places.Rfin Fq F) F)
      (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU y := fun y =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτL' _ ((IntermediateField.mem_restrict _ _).2 y.2)
  exact norm_conj_tw (hD := hD) (hF := hF) hLU hζN τ hx hτ' hτL Q (fun v hv => @hn k hk hdvd hLU hD hF v hv)
    v' hv' α b hαb

end S3

end

end Residue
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
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

section Tau

variable {Gf : Type} [Group Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf) {S : Type} (P : S → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))) (I : S → Subgroup (Pi1 (Places.Rfin Fq F) F)) (τ : ∀ t : CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I, Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t))

set_option maxHeartbeats 400000 in
theorem normAll_base {N : ℕ} [NeZero N] {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    {M : IntermediateField F (AlgebraicClosure F)} {k₀ : ℕ}
    (hn : ∀ t, NormAll p e hζN M (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)
      (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)) (τ t) k₀) (s : S) :
    NormAll p e hζN M (P s) (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s)))
      (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s)) k₀ := by
  have key : ∀ X, X = cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s) →
      NormAll p e hζN M X (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
        (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s)))
        (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s)) k₀ := by
    rintro X rfl
    exact hn _
  exact key (P s) (cosQA_base π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P s).symm

end Tau

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ZFin2 =====
section

/-!
# S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)

* `finite_homLC_of_gen`: locally constant homomorphisms `J → ℤ/N` determined by their value at `τ` form a finite set.
* `finite_Z1_triv_of_eq`, `finite_homLC_of_Z1`: `Z¹(Δ, Λ)` (trivial action) and `Hom_lc(Δ, Λ)` are the same set.
* `finite_Z1_geo`: for a curve `U/𝔽_q` with full constant field, `Z¹(π₁^geo, ℤ/l^n)` is finite: `H¹_c` is finite
  (`free_curveH1c`) and each inertia group has a tame generator (`exists_norm_tau_fin` with `π = 1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places CurveCoh Kummer GalCover CP4a Residue PerfectCx

section Gen

end Gen

section Base

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Every boundary inertia group `π₁^geo ∩ I_s` has finitely many locally constant characters to `ℤ/N`. -/
theorem finite_Z1_triv_inertia [Fintype (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    {N : ℕ} [NeZero N] (hNF : (N : F) ≠ 0) (s : BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F)) :
    Finite (Z1 (Representation.trivial (ZMod N) (Pi1 (Rfin Fq F) F) (ZMod N))
      (pi1geo (Rfin Fq F) F (Fintype.card Fq) ⊓ (bdryInf Fq F).inertia s)) := by
  obtain ⟨ζ, hζ, hζΓ⟩ := exists_zeta_geo hq he hNF
  have hQt : ∀ t, IsBdryPrime (Rfin Fq F) F (Rinf Fq F) ((bdryInf Fq F).P t) := fun t =>
    (bdryData_B _ _ _ _ _).1 ((bdryInf Fq F).mem t)
  have hfix : ∀ g : Pi1 (Rfin Fq F) F, g ∈ (IntermediateField.restrict
      (bot_le : (⊥ : IntermediateField F (AlgebraicClosure F)) ≤ maxUnram (Rfin Fq F) F)).fixingSubgroup :=
    fun g => (one_iff_fix_bot' g).1 rfl
  have hJΓ : ∀ t, Jt (1 : Pi1 (Rfin Fq F) F →* PUnit.{1}) ((bdryInf Fq F).P t) ≤
      pi1geo (Rfin Fq F) F (Fintype.card Fq) := fun t σ hσ =>
    Kummer.inertia_le_pi1geo he hq (hP := (hQt t).1) (Subgroup.mem_inf.1 hσ).1
  obtain ⟨-, -, τ, hT, -, -⟩ := exists_norm_tau_fin hq he hNF hζ hζΓ (bot_mem_unramSet _ _) bot_le
    (1 : Pi1 (Rfin Fq F) F →* PUnit.{1}) one_iff_fix_bot' (bdryInf Fq F).P hQt
    (fun Q hQ => by
      obtain ⟨t, g, hg, hQg⟩ := (bdryInf Fq F).cover Q ((bdryData_B _ _ _ _ Q).2 hQ)
      exact ⟨t, g, hg, hfix g, hQg⟩)
    (fun t t' g hg _ h => (bdryInf Fq F).disj t t' g hg h)
    (pi1geo (Rfin Fq F) F (Fintype.card Fq)) (fun σ => ⟨fun h => ⟨h, hfix σ⟩, fun h => h.1⟩) hJΓ
  obtain ⟨θ, -, -, -, -, hθ⟩ := hT s
  refine finite_Z1_triv_of_eq _ (Jt (1 : Pi1 (Rfin Fq F) F →* PUnit.{1}) ((bdryInf Fq F).P s)) ?_
    (finite_homLC_of_gen _ N (τ s) θ hθ)
  ext σ
  refine ⟨fun h => Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 h).2, MonoidHom.mem_ker.2 rfl⟩,
    fun h => Subgroup.mem_inf.2 ⟨hJΓ s h, (Subgroup.mem_inf.1 h).1⟩⟩

end Base

end

end Lefschetz
end RamanujanPetersson


end


