-- Prove2me | Definitions.hex_ea.hex_ac.Def_RPLib_FX_Lisse2D_144
-- name    : RPLib_FX_Lisse2D_144
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:27:33.425392+00:00
-- url     : https://prove2.me/theorems/eaacda12-e8fd-5be5-ba08-07a4868919bc
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 144
-- statement:
--   File 144 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacComplete_Ext`: The Jacobian (unit S4-JacComplete), part `Ext`: rational maps to `J` (first half of L21)
--   * `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
--   * `S4.Def_RP_ThetaSquare_Ne`: Unit S4-ThetaSquare, file Ne: `W_{g-1} ≠ J`, so `Θ` has codimension `≥ 1`
--   * `S4.Def_RP_ThetaSquare_Codim`: Unit S4-ThetaSquare, file Codim: `Θ` is a prime Weil divisor (`coheight (zTheta P0) = 1`)
--   * `S4.Def_RP_ThetaSquare_Sep`: Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)
--   * `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
--   * `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
--   * `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
--   * `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
--   * `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
--   * `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
--   * `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
--   * `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
--   * `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
--   * `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
--   * `S4.Def_RP_ThetaCube_TrOpen`: S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
--   * `S4.Def_RP_ThetaCube_TrNe`: S4-ThetaCube, file TrNe (D-C1, part 6): the open `ψ_S⁻¹ VJ` is nonempty
--   * `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_39.hex_32.Def_RPLib_FX_Lisse2D_143

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 144

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacComplete_Ext`: The Jacobian (unit S4-JacComplete), part `Ext`: rational maps to `J` (first half of L21)
* `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
* `S4.Def_RP_ThetaSquare_Ne`: Unit S4-ThetaSquare, file Ne: `W_{g-1} ≠ J`, so `Θ` has codimension `≥ 1`
* `S4.Def_RP_ThetaSquare_Codim`: Unit S4-ThetaSquare, file Codim: `Θ` is a prime Weil divisor (`coheight (zTheta P0) = 1`)
* `S4.Def_RP_ThetaSquare_Sep`: Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)
* `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
* `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
* `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
* `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
* `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
* `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
* `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
* `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
* `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
* `S4.Def_RP_ThetaCube_TrOpen`: S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
* `S4.Def_RP_ThetaCube_TrNe`: S4-ThetaCube, file TrNe (D-C1, part 6): the open `ψ_S⁻¹ VJ` is nonempty
* `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
-/

set_option autoImplicit false

-- ===== S4.Def_RP_JacComplete_Ext =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Ext`: rational maps to `J` (first half of L21)

Weil's extension theorem (S4-JacDivisors, Milne I.3.2) applied to the proper group `J` (L19, `isProper_Jac`):
* `domain_eq_top_Jac`: a rational map over `K` from a smooth `V` (with `V`, `V ×_K V` integral) to `J` is defined
  everywhere;
* `extJ f hf : V ⟶ J`, `ι_extJ` (it restricts to `f` on the domain of `f`), `eq_extJ` (unique);
* `UO V U`, `ιU V U` (a dense open `U ⊆ V` over `K`) and `eq_of_kpt_eq`: maps `V ⟶ J` from a reduced `V` locally of
  finite type are determined by their values at the `K`-points of a dense open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacLaw

universe u

section Ext

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {V : Over (Spec (.of K))} [IsReduced V.left]

/-- **The extension `V ⟶ J`** of a partial map over `K` from a smooth `V`. -/
noncomputable def extJ [Smooth V.hom] [IsIntegral V.left] [IsIntegral (V ⊗ V).left]
    (f : V.left.PartialMap (Jac K F).left) (hf : f.hom ≫ (Jac K F).hom = f.domain.ι ≫ V.hom) : V ⟶ Jac K F :=
  Over.homMk (extL f (domain_eq_top_Jac f hf)) (extL_over f hf (domain_eq_top_Jac f hf))

theorem ι_extJ [Smooth V.hom] [IsIntegral V.left] [IsIntegral (V ⊗ V).left]
    (f : V.left.PartialMap (Jac K F).left) (hf : f.hom ≫ (Jac K F).hom = f.domain.ι ≫ V.hom) :
    f.domain.ι ≫ (extJ f hf).left = f.hom :=
  ι_extL f (domain_eq_top_Jac f hf)

end Ext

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

variable (P0 : Place K F)

theorem isGenericPoint_zTheta : IsGenericPoint (zTheta P0) (W P0) :=
  (isIrreducible_W P0).isGenericPoint_genericPoint (isClosed_W P0)

theorem closure_zTheta : closure {zTheta P0} = W P0 := isGenericPoint_zTheta P0

/-- **The theta divisor** `Θ = [W_{g-1}]`, as a prime cycle on `J`. -/
noncomputable def Theta : AlgebraicCycle (Jac K F).left ℤ := Function.locallyFinsuppWithin.single (zTheta P0) 1

theorem Theta_apply (z : (Jac K F).left) : Theta P0 z = if z = zTheta P0 then 1 else 0 :=
  Function.locallyFinsuppWithin.single_apply

theorem Theta_nonneg : 0 ≤ Theta P0 := Function.locallyFinsuppWithin.single_nonneg.mpr zero_le_one

end Def

end RamanujanPetersson.ThetaSquare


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

variable (P0 : Place K F)

/-- **`Θ` has codimension `≥ 1`.** -/
theorem one_le_coheight_zTheta (hg : 0 < genusFK K F) : 1 ≤ Order.coheight (zTheta P0) := by
  obtain ⟨x, hx⟩ := exists_not_mem_W P0 hg
  have hne : zTheta P0 ≠ genericPoint (Jac K F).left := by
    intro h
    apply hx
    rw [← closure_zTheta P0, h, (genericPoint_spec (Jac K F).left).def]
    trivial
  have hle : zTheta P0 ≤ genericPoint (Jac K F).left := genericPoint_specializes (zTheta P0)
  have hlt : zTheta P0 < genericPoint (Jac K F).left := lt_of_le_not_ge hle fun h =>
    hne (Specializes.antisymm (show zTheta P0 ⤳ genericPoint (Jac K F).left from h) hle).eq
  exact le_trans le_add_self (Order.coheight_add_one_le hlt)

end Ne

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Codim =====
section

/-!
# Unit S4-ThetaSquare, file Codim: `Θ` is a prime Weil divisor (`coheight (zTheta P0) = 1`)

`coheight_zTheta_le_one` (Krull on the chart `X0 = Spec LawRing`): pick a chart point `y0`, one of its points `φ0`
and `u = x - x(φ0) ∈ Rfin` (nonzero: `exists_pool`), `N = Nm(u) ∈ LawRing`; a minimal prime `q` of `(N)` has height
`≤ 1` (Krull's principal ideal theorem). Every closed point `A'` of `V(N)` contains a zero `φ` of `u`, so
`jX0 A' - c_φ ∈ W` (`mem_transl_W`); `V(N)` is closed in the Jacobson `X0` and the finite union of the translates
`W + c_φ` is closed, so `jX0 q` lies in one of them, whence `coheight zTheta ≤ coheight (jX0 q) = ht q ≤ 1`.
`theta_mem_weilDivisors`: with `one_le_coheight_zTheta`, `Θ ∈ weilDivisors J`.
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

section Codim

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

set_option maxHeartbeats 1000000 in
/-- **`Θ` has codimension `≤ 1`** (Krull's principal ideal theorem on the chart `X0`). -/
theorem coheight_zTheta_le_one (hg : 0 < genusFK K F) : Order.coheight (zTheta P0) ≤ 1 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (LawRing K F)
  obtain ⟨y0, -⟩ := JacLaw.exists_kpt (K := K) (A := LawRing K F)
    ((⟨m, hm.isPrime⟩ : PrimeSpectrum (LawRing K F)) : X0 K F)
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm)
  obtain ⟨φ0, hφ0⟩ : (ptSet (y0.comp (awayι (K := K) (lawPre K F).u0))).Nonempty :=
    Finset.card_pos.1 (by rw [card_lawPt]; exact hg)
  set u : Rfin K F := xB K F - algebraMap K (Rfin K F) (φ0 (xB K F)) with hu_def
  have hφ0u : φ0 u = 0 := by
    rw [hu_def, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hu : u ≠ 0 := by
    intro h0
    obtain ⟨T, hT, hTb⟩ := JacComplete.exists_pool (K := K) (F := F) (X - C (φ0 (xB K F)))
      (X_sub_C_ne_zero _) 1
    obtain ⟨ψ, hψ⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    apply hTb ψ hψ
    have h1 : ψ u = 0 := by rw [h0, map_zero]
    rw [hu_def, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [eval_sub, eval_X, eval_C]
    exact h1
  set N : LawRing K F := awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) u) with hN_def
  have hN : ∀ yR : LawRing K F →ₐ[K] K, yR N = 0 →
      ∃ φ ∈ ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)), φ u = 0 := by
    intro yR h
    rw [hN_def, eval_normS] at h
    obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 h
    exact ⟨_, (mem_ptSet _ _).2 ⟨l, rfl⟩, hl⟩
  have hy0N : y0 N = 0 := by
    obtain ⟨l, hl⟩ := (mem_ptSet _ _).1 hφ0
    rw [hN_def, eval_normS]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl]; exact hφ0u)
  -- the minimal prime `q` of `(N)` (Krull: height `≤ 1`)
  have hNk : Ideal.span {N} ≤ RingHom.ker (y0 : LawRing K F →+* K) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).2 hy0N
  haveI : (RingHom.ker (y0 : LawRing K F →+* K)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, hqmin, -⟩ := Ideal.exists_minimalPrimes_le hNk
  haveI : IsNoetherianRing (LawRing K F) := Algebra.FiniteType.isNoetherianRing K _
  have hq1 : q.height ≤ 1 := by
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := ({N} : Finset (LawRing K F))) (p := q)
      (by rw [Finset.coe_singleton]; exact hqmin)
    rwa [Finset.card_singleton, Nat.cast_one] at h1
  let xq : X0 K F := ((⟨q, hqmin.1.1⟩ : PrimeSpectrum (LawRing K F)) : X0 K F)
  -- the finite union of translates `W + c_φ`, `φ(u) = 0`, is closed and contains `jX0 (V(N))`
  choose c hc using exists_cJ P0 hg
  let Sset : Set (Jac K F).left :=
    ⋃ φ ∈ {φ : Rfin K F →ₐ[K] K | φ u = 0}, (transl (Jac K F) (c φ)⁻¹).left ⁻¹' W P0
  have hS : IsClosed Sset := (finite_zeros hu).isClosed_biUnion fun φ _ =>
    (isClosed_W P0).preimage (transl (Jac K F) (c φ)⁻¹).left.continuous
  haveI hJ : JacobsonSpace (X0 K F) := LocallyOfFiniteType.jacobsonSpace (jX0 K F ≫ (Jac K F).hom)
  haveI : JacobsonSpace (PrimeSpectrum ↑(CommRingCat.of (LawRing K F))) := hJ
  have hV : IsClosed (PrimeSpectrum.zeroLocus ({N} : Set (LawRing K F)) : Set (X0 K F)) :=
    PrimeSpectrum.isClosed_zeroLocus _
  have hsub : (PrimeSpectrum.zeroLocus ({N} : Set (LawRing K F)) : Set (X0 K F)) ⊆ jX0 K F ⁻¹' Sset := by
    rw [← closure_inter_closedPoints hV]
    refine closure_minimal ?_ (hS.preimage (jX0 K F).continuous)
    rintro p ⟨hpN, hpc⟩
    obtain ⟨yR, rfl⟩ := JacLaw.exists_kpt (K := K) (A := LawRing K F) p hpc
    have hyN : yR N = 0 := by
      have h1 : N ∈ PrimeSpectrum.asIdeal (R := LawRing K F) (kpt yR) :=
        (PrimeSpectrum.mem_zeroLocus _ _).1 hpN (Set.mem_singleton N)
      rwa [kpt_asIdeal, RingHom.mem_ker] at h1
    obtain ⟨φ, hφ, hφu⟩ := hN yR hyN
    exact Set.mem_biUnion (x := φ) hφu (mem_transl_W P0 c hc yR φ hφ)
  have hxq : jX0 K F xq ∈ Sset := hsub ((PrimeSpectrum.mem_zeroLocus _ _).2
    (Set.singleton_subset_iff.2 (hqmin.1.2 (Ideal.subset_span rfl))))
  obtain ⟨φ, -, hφW⟩ := Set.mem_iUnion₂.1 hxq
  -- coheight
  have hspec : (transl (Jac K F) (c φ)⁻¹).left (jX0 K F xq) ≤ zTheta P0 := by
    have h2 : (transl (Jac K F) (c φ)⁻¹).left (jX0 K F xq) ∈ closure {zTheta P0} := by
      rw [closure_zTheta P0]; exact hφW
    exact specializes_iff_mem_closure.2 h2
  haveI := isIso_translL (Jac K F) (c φ)⁻¹
  calc Order.coheight (zTheta P0)
      ≤ Order.coheight ((transl (Jac K F) (c φ)⁻¹).left (jX0 K F xq)) := Order.coheight_anti hspec
    _ = Order.coheight (jX0 K F xq) := (transl (Jac K F) (c φ)⁻¹).left.isOpenEmbedding.coheight_eq
    _ = Order.coheight xq := (jX0 K F).isOpenEmbedding.coheight_eq
    _ = q.height := (idealHeight_eq_coheight (.of (LawRing K F)) xq).symm
    _ ≤ 1 := hq1

/-- **`Θ` is a prime Weil divisor** of `J` (for `g ≥ 1`). -/
theorem coheight_zTheta (hg : 0 < genusFK K F) : Order.coheight (zTheta P0) = 1 :=
  le_antisymm (coheight_zTheta_le_one P0 hg) (one_le_coheight_zTheta P0 hg)

end Codim

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Sep =====
section

/-!
# Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)

* **`eq_one_of_stab`**: a `K`-point `c` of `J` with `W(K) · c ⊆ W` is `1` (Riemann's theorem `mem_W_iff` and the
  divisor form `mem_PrincK_of_stab`);
* `hsep_W`: translates of `W` separate `K`-points: for `b ≠ b'` some `a` has `b a ∈ W`, `b' a ∉ W`;
* `support_effI_Theta`: the support of the ideal sheaf `effI Θ` is `W`; `support_effI_Theta_ne_top`;
* **`hsep_Theta`**: the `hsep` hypothesis of `inum_pos` for `D = Θ`.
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
open RamanujanPetersson.IntersectC

universe u

section Sep

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

theorem finite_support_Theta : (Function.support (Theta P0)).Finite :=
  (Set.finite_singleton (zTheta P0)).subset fun z hz => by
    rw [Function.mem_support, Theta_apply] at hz
    split_ifs at hz with h
    · exact h
    · exact absurd rfl hz

end Sep

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_ThetaX0 =====
section

/-!
# Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`

* `pullback_openImm`: the pull-back of a Weil divisor along an open immersion is its restriction;
* `tauX d`, an open immersion, dominant; `pullback_tauX_apply`: `τ_d^* Θ` is the indicator of `τ_d⁻¹ (zTheta)`;
* `exists_eta`: if `τ_d y ∈ W`, then `zTheta = τ_d η'` for some `η' ⤳ y`;
* `exists_sep`: finitely many `K`-points of `Rfin` off a finite set `S` are common zeros of an `s` that has no zero on `S`;
* `normS_mem_eta` (the upper-bound input of the plus-curve trick): if `φ(t) = 0` and some chart point `A` contains `φ`
  but no other zero of `t`, then `Nm(t)` vanishes at the point `η'` with `τ_{c_φ⁻¹} η' = zTheta`. Proof: a minimal prime
  `q ⊆ m_A` of `(Nm t)` has height `≤ 1` (Krull); every closed point of `V(Nm t)` contains a zero of `t`, so it lies on
  `τ⁻¹ W` (if that zero is `φ`, `mem_transl_W`) or on `V(Nm s)` (`s` vanishing at the other zeros, none on `A`); by
  Jacobson `q ∈ τ⁻¹ W`, and `coheight zTheta = 1` forces `τ q = zTheta`.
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

section General

open CategoryTheory AlgebraicGeometry

end General

section ThetaX0

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- If `τ_d y ∈ W`, the generic point `zTheta` is `τ_d η'` for a generization `η'` of `y`. -/
theorem exists_eta (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {y : X0 K F} (hy : tauX d y ∈ W P0) :
    ∃ z : X0 K F, tauX d z = zTheta P0 ∧ z ⤳ y := by
  have h1 : zTheta P0 ⤳ tauX d y := specializes_iff_mem_closure.2 (by rw [closure_zTheta P0]; exact hy)
  obtain ⟨z, hz⟩ : zTheta P0 ∈ Set.range (tauX d) :=
    h1.mem_open (tauX d).isOpenEmbedding.isOpen_range ⟨y, rfl⟩
  refine ⟨z, hz, ?_⟩
  rw [← (tauX d).isOpenEmbedding.toIsEmbedding.toIsInducing.specializes_iff, hz]
  exact h1

set_option maxHeartbeats 1000000 in
/-- **Upper-bound input**: `Nm(t)` vanishes at the point `η'` over `zTheta` of the chart translated by `c_φ⁻¹`, as soon
as one chart point `A` contains `φ` and no other zero of `t`. -/
theorem normS_mem_eta (hg : 0 < genusFK K F) (c : (Rfin K F →ₐ[K] K) → (𝟙_ (Over (Spec (.of K))) ⟶ Jac K F))
    (hc : ∀ φ, ((Multiplicative.toAdd (jacPicEquiv K F (c φ)) : Pic0K K F) : PicK K F) =
      clsK K F (Finsupp.single (Sum.inl (ptP φ)) 1) + n0 K F • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (φ : Rfin K F →ₐ[K] K) {t : Rfin K F} (ht0 : t ≠ 0) (ht : φ t = 0)
    (yA : LawRing K F →ₐ[K] K) (hφA : φ ∈ ptSet (yA.comp (awayι (K := K) (lawPre K F).u0)))
    (hA : ∀ ψ ∈ ptSet (yA.comp (awayι (K := K) (lawPre K F).u0)), ψ t = 0 → ψ = φ)
    {z : X0 K F} (hz : tauX (c φ)⁻¹ z = zTheta P0) :
    awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) t) ∈
      PrimeSpectrum.asIdeal (R := LawRing K F) z := by
  obtain ⟨s, hsT, hsA⟩ := exists_sep (ptSet (yA.comp (awayι (K := K) (lawPre K F).u0)))
    ((finite_zeros ht0).toFinset.erase φ) (by
      rw [Finset.disjoint_right]
      intro e he heA
      have h1 := Finset.mem_erase.1 he
      exact h1.1 (hA e heA ((finite_zeros ht0).mem_toFinset.1 h1.2)))
  set N : LawRing K F := awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) t) with hN_def
  set M : LawRing K F := awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) s) with hM_def
  have hN : ∀ yR : LawRing K F →ₐ[K] K, yR N = 0 →
      ∃ ψ ∈ ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)), ψ t = 0 := by
    intro yR h
    rw [hN_def, eval_normS] at h
    obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 h
    exact ⟨_, (mem_ptSet _ _).2 ⟨l, rfl⟩, hl⟩
  have hyAN : yA N = 0 := by
    obtain ⟨l, hl⟩ := (mem_ptSet _ _).1 hφA
    rw [hN_def, eval_normS]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl]; exact ht)
  have hyAM : yA M ≠ 0 := by
    rw [hM_def, eval_normS]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hsA _ ((mem_ptSet _ _).2 ⟨l, rfl⟩)
  -- the minimal prime `q ⊆ m_A` of `(N)` (Krull: height `≤ 1`)
  have hNk : Ideal.span {N} ≤ RingHom.ker (yA : LawRing K F →+* K) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).2 hyAN
  haveI : (RingHom.ker (yA : LawRing K F →+* K)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, hqmin, hqk⟩ := Ideal.exists_minimalPrimes_le hNk
  have hq1 : q.height ≤ 1 := by
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := ({N} : Finset (LawRing K F))) (p := q)
      (by rw [Finset.coe_singleton]; exact hqmin)
    rwa [Finset.card_singleton, Nat.cast_one] at h1
  let xq : X0 K F := ((⟨q, hqmin.1.1⟩ : PrimeSpectrum (LawRing K F)) : X0 K F)
  have hMq : M ∉ q := fun h => hyAM (RingHom.mem_ker.1 (hqk h))
  -- `V(N) ⊆ τ⁻¹ W ∪ V(M)` (closed points, then Jacobson)
  let Sset : Set (X0 K F) :=
    tauX (c φ)⁻¹ ⁻¹' W P0 ∪ (PrimeSpectrum.zeroLocus ({M} : Set (LawRing K F)) : Set (X0 K F))
  have hS : IsClosed Sset :=
    ((isClosed_W P0).preimage (tauX (c φ)⁻¹).continuous).union (PrimeSpectrum.isClosed_zeroLocus _)
  haveI hJ : JacobsonSpace (X0 K F) := LocallyOfFiniteType.jacobsonSpace (jX0 K F ≫ (Jac K F).hom)
  haveI : JacobsonSpace (PrimeSpectrum ↑(CommRingCat.of (LawRing K F))) := hJ
  have hV : IsClosed (PrimeSpectrum.zeroLocus ({N} : Set (LawRing K F)) : Set (X0 K F)) :=
    PrimeSpectrum.isClosed_zeroLocus _
  have hsub : (PrimeSpectrum.zeroLocus ({N} : Set (LawRing K F)) : Set (X0 K F)) ⊆ Sset := by
    rw [← closure_inter_closedPoints hV]
    refine closure_minimal ?_ hS
    rintro p ⟨hpN, hpc⟩
    obtain ⟨yR, rfl⟩ := JacLaw.exists_kpt (K := K) (A := LawRing K F) p hpc
    have hyN : yR N = 0 := by
      have h1 : N ∈ PrimeSpectrum.asIdeal (R := LawRing K F) (kpt yR) :=
        (PrimeSpectrum.mem_zeroLocus _ _).1 hpN (Set.mem_singleton N)
      rwa [kpt_asIdeal, RingHom.mem_ker] at h1
    obtain ⟨ψ, hψ, hψt⟩ := hN yR hyN
    by_cases hψφ : ψ = φ
    · refine Or.inl ?_
      show tauX (c φ)⁻¹ (kpt yR) ∈ W P0
      rw [tauX_apply]
      rw [hψφ] at hψ
      exact mem_transl_W P0 c hc yR φ hψ
    · refine Or.inr ((PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 ?_))
      show M ∈ PrimeSpectrum.asIdeal (R := LawRing K F) (kpt yR)
      rw [kpt_asIdeal, RingHom.mem_ker]
      obtain ⟨l, hl⟩ := (mem_ptSet _ _).1 hψ
      rw [hM_def, eval_normS]
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by
        rw [hl]
        exact hsT ψ (Finset.mem_erase.2 ⟨hψφ, (finite_zeros ht0).mem_toFinset.2 hψt⟩))
  have hxq : xq ∈ Sset := hsub ((PrimeSpectrum.mem_zeroLocus _ _).2
    (Set.singleton_subset_iff.2 (hqmin.1.2 (Ideal.subset_span rfl))))
  have hxqW : tauX (c φ)⁻¹ xq ∈ W P0 := by
    rcases (Set.mem_union _ _ _).1 hxq with h | h
    · exact h
    · exact absurd ((PrimeSpectrum.mem_zeroLocus _ _).1 h (Set.mem_singleton M)) hMq
  -- coheight: `τ xq = zTheta`
  have hspec : tauX (c φ)⁻¹ xq ≤ zTheta P0 :=
    specializes_iff_mem_closure.2 (by rw [closure_zTheta P0]; exact hxqW)
  have hco : Order.coheight (tauX (c φ)⁻¹ xq) ≤ 1 := by
    rw [(tauX (c φ)⁻¹).isOpenEmbedding.coheight_eq, ← idealHeight_eq_coheight (.of (LawRing K F)) xq]
    exact hq1
  have heq : tauX (c φ)⁻¹ xq = zTheta P0 := by
    by_contra hne
    have hlt := Order.coheight_strictAnti (lt_of_le_not_ge hspec fun h =>
      hne (Specializes.antisymm (show tauX (c φ)⁻¹ xq ⤳ zTheta P0 from h)
        (show zTheta P0 ⤳ tauX (c φ)⁻¹ xq from hspec)).eq)
      (by rw [coheight_zTheta P0 hg]; exact ENat.one_lt_top)
    rw [coheight_zTheta P0 hg] at hlt
    exact absurd (lt_of_lt_of_le hlt hco) (lt_irrefl _)
  have hzq : z = xq := (tauX (c φ)⁻¹).isOpenEmbedding.injective (hz.trans heq.symm)
  rw [hzq]
  exact hqmin.1.2 (Ideal.subset_span rfl)

end ThetaX0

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

variable (P0 : Place K F)

variable (c0 : K) (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

/-- `plusX ≫ f_{cE · d} = jMap (lawMapPlus) ≫ transl d` (over `Spec K`). -/
theorem plusX_fe_over (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    plusX c0 a i0 ≫ fe P0 (cE a i0 P0 * d) = jMap K F (lawMapPlus c0 a i0) ≫ transl (Jac K F) d := by
  rw [fe, ← transl_comp_transl, ← plus_eq c0 a i0 P0]
  simp only [← Category.assoc]
  congr 1
  rw [comp_transl, mul_comm]

/-- **The plus-curve is the translated Abel-Jacobi map**: `ι2 ≫ f_{cE · d} = κ ≫ τ_d`. -/
theorem plusX_fe (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    ι2 c0 a i0 ≫ feX P0 (cE a i0 P0 * d) = kappa c0 a i0 ≫ tauX d := by
  have h := congrArg (fun f => f.left) (plusX_fe_over P0 c0 a i0 d)
  simp only [Over.comp_left] at h
  exact h.trans (jMap_transl c0 a i0 d)

end Curve1

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve7 =====
section

/-!
# Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)

* `kapM cK : J ⟶ J`, `e ↦ c_K e⁻¹`; `mu1 P0 : J × X1 ⟶ J`, `(e, q) ↦ AJ(q) e`; `mu2 P0 c2`, `(e, q) ↦ AJ(q)² e c_2`;
* `Bad P0 c2 := mu1⁻¹ W ∩ mu2⁻¹ (J \ jX0 (X0))`, closed in `J × X1`;
* **`Ogood P0 cK c2 := Wᶜ ∩ kapM⁻¹ (jX0 (X0)) ∩ (pr_J Bad)ᶜ`**, open (`isOpen_Ogood`: `pr_J` is closed, `X1` proper);
* **`isGoodFor_of_mem`**: every `K`-point of `Ogood` is good;
* `not_mem_image_Bad`, `mem_Ogood_of`: the converse criterion (all `K`-points `(e, q)` off `Bad`).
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

section Curve7

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F) (cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)

theorem isOpen_Ogood : IsOpen (Ogood P0 cK c2) :=
  ((isClosed_W P0).isOpen_compl.inter (isOpen_range_jX0.preimage (kapM cK).left.continuous)).inter
    ((fst (Jac K F) (X1O K F)).left.isClosedMap _ (isClosed_Bad P0 c2)).isOpen_compl

/-- **Criterion for `Ogood`**: `e ∉ W`, `c_K e⁻¹ ∈ jX0 (X0)`, and `AJ(q)² e c_2 ∈ jX0 (X0)` whenever `f_e (q) ∈ W`. -/
theorem mem_Ogood_of (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (ha : e.left (IsLocalRing.closedPoint K) ∉ W P0)
    (hb : (cK * e⁻¹).left (IsLocalRing.closedPoint K) ∈ Set.range (jX0 K F))
    (hc : ∀ q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F, feX P0 e (q.left (IsLocalRing.closedPoint K)) ∈ W P0 →
      ((q ≫ ajO P0) * (q ≫ ajO P0) * e * c2).left (IsLocalRing.closedPoint K) ∈ Set.range (jX0 K F)) :
    e.left (IsLocalRing.closedPoint K) ∈ Ogood P0 cK c2 := by
  refine ⟨⟨ha, by
    show (kapM cK).left (e.left (IsLocalRing.closedPoint K)) ∈ Set.range (jX0 K F)
    rw [← pt_comp_kapM]; exact hb⟩, not_mem_image_Bad P0 c2 e fun q ⟨h1, h2⟩ => h2 ?_⟩
  have h1' : (lift e q ≫ mu1 P0).left (IsLocalRing.closedPoint K) ∈ W P0 := h1
  rw [comp_mu1] at h1'
  show (lift e q ≫ mu2 P0 c2).left (IsLocalRing.closedPoint K) ∈ Set.range (jX0 K F)
  rw [comp_mu2]
  exact hc q h1'

end Curve7

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve9 =====
section

/-!
# Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)

On `X1^g` (irreducible) the three open conditions on `p`, with `e := e_M(p) = c_3 Φ_g(p)⁻¹`:
* `Ua`: `c_K e⁻¹ ∈ jX0 (X0)`; `Ub`: `e ∉ W`; `Uj j`: `AJ(p_j)² e c_2 ∈ jX0 (X0)` (each nonempty);
* `mem_Ogood_of_U`: a `K`-point `p` in all of them gives `e ∈ Ogood` (`f_e (q) ∈ W` forces `q = p_j` for some `j`);
* **`exists_kpt_Ogood`**, **`nonempty_Ogood`**, **`dense_Ogood`**: `Ogood P0 cK c2` has a `K`-point and is dense in `J`.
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

section Curve9

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F) (cK c2 c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)

theorem isOpen_Ub : IsOpen (Ub P0 c3) :=
  (isClosed_W P0).isOpen_compl.preimage (eM P0 c3).left.continuous

theorem nonempty_Ub (hg : 0 < genusFK K F) : (Ub P0 c3).Nonempty := by
  obtain ⟨x, hx⟩ := exists_not_mem_W P0 hg
  obtain ⟨p, hp⟩ := eM_surj P0 c3 x
  refine ⟨p.left (IsLocalRing.closedPoint K), ?_⟩
  show (p ≫ eM P0 c3).left (IsLocalRing.closedPoint K) ∉ W P0
  rw [hp]
  exact hx

theorem nonempty_Uj (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0)
    {c2 c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hc3 : ((Multiplicative.toAdd (jacPicEquiv K F c3) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) -
          (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1))
    (j : Fin (genusFK K F)) : (Uj P0 c2 c3 j).Nonempty := by
  obtain ⟨y0⟩ := exists_y0 (K := K) (F := F)
  obtain ⟨s, hs⟩ := exists_sum_single_of_nonneg (genusFK K F)
    (Zdiv_nonneg (ptSet (y0.comp (awayι (K := K) (lawPre K F).u0)))) (by rw [deg_Zdiv, card_lawPt])
  obtain ⟨t, htj, hts⟩ := exists_t_swap hW s j
  obtain ⟨p, hp⟩ := exists_pt_coord hg P0 (genusFK K F) t
  have hv : p ≫ (lift (eM P0 c3) (prj K F (genusFK K F) j) ≫ mu2 P0 c2) = kJ y0 := by
    rw [← Category.assoc, comp_lift, comp_mu2]
    apply (jacPicEquiv K F).injective
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rw [cls_kJ]
    simp only [_root_.map_mul, toAdd_mul, AddSubgroup.coe_add]
    rw [jacPicEquiv_ajO, toAdd_ofAdd, coe_ajCls, cls_eM P0 hc3, hc2]
    simp only [hp]
    rw [htj, hs, ← hts, sub_zsmul]
    have h2 : (Finsupp.single (s j) (2 : ℤ) : Places.Divisor K F) =
        Finsupp.single (s j) 1 + Finsupp.single (s j) 1 := by
      rw [← Finsupp.single_add]
      norm_num
    rw [h2, clsK_add (K := K) (F := F), clsK_add (K := K) (F := F)]
    abel
  refine ⟨p.left (IsLocalRing.closedPoint K), ?_⟩
  show (p ≫ (lift (eM P0 c3) (prj K F (genusFK K F) j) ≫ mu2 P0 c2)).left (IsLocalRing.closedPoint K) ∈
    Set.range (jX0 K F)
  rw [hv, pt_kJ]
  exact ⟨_, rfl⟩

/-- A `K`-point of `X1^g` in `Ua ∩ Ub ∩ ⋂ Uj` gives a point `e_M(p)` of `Ogood`. -/
theorem mem_Ogood_of_U (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0)
    {c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (hc3 : ((Multiplicative.toAdd (jacPicEquiv K F c3) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) -
          (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (genusFK K F))
    (ha : p.left (IsLocalRing.closedPoint K) ∈ Ua P0 cK c3) (hb : p.left (IsLocalRing.closedPoint K) ∈ Ub P0 c3)
    (hc : ∀ j, p.left (IsLocalRing.closedPoint K) ∈ Uj P0 c2 c3 j) :
    (p ≫ eM P0 c3).left (IsLocalRing.closedPoint K) ∈ Ogood P0 cK c2 := by
  have he := cls_eM P0 hc3 p
  have hD0 : (0 : Places.Divisor K F) ≤ ∑ i, Finsupp.single (kPl (p ≫ prj K F (genusFK K F) i)) 1 :=
    Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 zero_le_one
  have hd : (∑ i, Finsupp.single (kPl (p ≫ prj K F (genusFK K F) i)) (1 : ℤ) : Places.Divisor K F).deg =
      genusFK K F := deg_sum_single _
  have hb' : (p ≫ eM P0 c3).left (IsLocalRing.closedPoint K) ∉ W P0 := hb
  have h1 := ell_eq_one_of_not_mem hg P0 hW hd he hb'
  refine mem_Ogood_of P0 cK c2 _ hb' ?_ fun q hq => ?_
  · rw [pt_comp_kapM]
    exact ha
  · have hv := (mem_W_fe_iff hg P0 hW hD0 hd h1 _ he q).1 hq
    obtain ⟨j, hj⟩ : ∃ j, kPl (p ≫ prj K F (genusFK K F) j) = kPl q := by
      by_contra hne
      simp only [not_exists] at hne
      have h0 : (∑ i, Finsupp.single (kPl (p ≫ prj K F (genusFK K F) i)) (1 : ℤ) : Places.Divisor K F)
          (kPl q) = 0 := by
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [Finsupp.single_apply, if_neg (hne i)]
      omega
    have hq' : q ≫ ajO P0 = (p ≫ prj K F (genusFK K F) j) ≫ ajO P0 := by
      rw [kPl_spec P0 q, kPl_spec P0 (p ≫ prj K F (genusFK K F) j), hj]
    rw [hq', ← comp_mu2 P0 c2 (p ≫ eM P0 c3) (p ≫ prj K F (genusFK K F) j), ← comp_lift, Category.assoc]
    exact hc j

end Curve9

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Lines =====
section

/-!
# S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection

For objects `W`, `C` over `Spec K` (`K` a field):
* `isOpenMap_fst`: the projection `W ⊗ C ⟶ W` is open (Mathlib: every morphism to `Spec K` is universally open);
* `cline W C w : C ⟶ W ⊗ C`, `c ↦ (w, c)` for a `K`-point `w` of `W`; `isPullback_cline`: it is the fibre of the
  projection over `w`; **`mem_range_cline`**: every point of `W ⊗ C` over `w` lies on it.
For `PP n = X1^n` (unit JacComplete):
* `line n i p : X1 ⟶ X1^n`, the `i`-th coordinate line through the `K`-point `p`; `line_val`: it passes through `p`;
  `line_castSucc_fst`: projecting a line of `X1^(n+1)` in a direction `< n` gives a line of `X1^n`;
  `mem_range_line_last`: the fibre of `X1^(n+1) ⟶ X1^n` through `p` is the last line through `p`;
* `exists_kpt_of_closed`: every closed point of `X1^n` is the value of a `K`-point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacComplete
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

universe u

section CLine

end CLine

section Lines

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **The `i`-th line through `p` passes through `p`** (at the parameter `p_i`). -/
theorem line_val : (n : ℕ) → (i : Fin n) → (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) →
    (p ≫ prj K F n i) ≫ line K F n i p = p
  | 0, i, _ => i.elim0
  | n + 1, i, p => by
    induction i using Fin.lastCases with
    | last =>
      rw [line_last, prj_last]
      exact line_val_last n p
    | cast j =>
      rw [line_castSucc, prj_castSucc]
      exact line_val_cast n j p (line_val n j _)

end Lines

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Slice =====
section

/-!
# S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `line_prj_self`, `line_prj_ne`: a line against the projections;
* `cval q g` (the constant `g(q)` as an element of `F`), **`cval_mem`**: it lies in `K`;
* `exists_stalk_of_ord`: nonnegative place order at `q` ⇒ regular at the point `q`;
* `zPP`, `detPP` (the determinant `det_k`), `sliceRow`;
* **`slice_detPP`**: `PsiX (fpull line (detPP ..)) = det (sliceRow ..)`; **`avoid_detPP`**.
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

section Slice

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem line_prj_self : (n : ℕ) → (i : Fin n) → (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) →
    line K F n i p ≫ prj K F n i = 𝟙 _
  | 0, i, _ => i.elim0
  | n + 1, i, p => by
    induction i using Fin.lastCases with
    | last =>
      rw [line_last, prj_last]
      exact cline_snd _ _ _
    | cast j =>
      rw [prj_castSucc]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ prj K F n j) (line_castSucc_fst n j p)).trans (line_prj_self n j _))

theorem line_prj_ne : (n : ℕ) → (i j : Fin n) → j ≠ i → (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) →
    line K F n i p ≫ prj K F n j = toUnit _ ≫ p ≫ prj K F n j
  | 0, i, _, _, _ => i.elim0
  | n + 1, i, j, hji, p => by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hji
      | cast j =>
        rw [line_last, prj_castSucc]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ prj K F n j) (cline_fst _ _ _)).trans
            ((Category.assoc _ _ _).trans (congrArg (toUnit (X1O K F) ≫ ·) (Category.assoc _ _ _))))
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [line_castSucc, prj_last]
        exact lift_snd _ _
      | cast j =>
        rw [prj_castSucc]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ prj K F n j) (line_castSucc_fst n i p)).trans
            ((line_prj_ne n i j (fun h => hji (congrArg Fin.castSucc h)) _).trans
              (congrArg (toUnit (X1O K F) ≫ ·) (Category.assoc _ _ _))))

variable (K F) in
/-- **`det_k`**: `det [ pr_{τ j}^# h_l ; h_l(m_i) ]` in the function field of `X1^n`. -/
noncomputable def detPP (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (h : Fin N ⊕ Fin r → F) : (PP K F n).left.functionField :=
  (Matrix.of fun a l => fpull (zPP K F n τ m a) (phiX K F (h l))).det

lemma line_zPP_self (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (j : Fin N) (hj : τ j = i0) :
    (line K F n i0 p).left ≫ zPP K F n τ m (Sum.inl j) = 𝟙 _ := by
  show (line K F n i0 p).left ≫ (prj K F n (τ j)).left = 𝟙 _
  rw [← Over.comp_left, hj, line_prj_self]
  rfl

lemma line_zPP_ne (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (j : Fin N) (hj : τ j ≠ i0) :
    (line K F n i0 p).left ≫ zPP K F n τ m (Sum.inl j) = (toUnit (X1O K F) ≫ (p ≫ prj K F n (τ j))).left := by
  show (line K F n i0 p).left ≫ (prj K F n (τ j)).left = _
  rw [← Over.comp_left, line_prj_ne n i0 (τ j) hj]

lemma line_zPP_inr (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (i : Fin r) :
    (line K F n i0 p).left ≫ zPP K F n τ m (Sum.inr i) = (toUnit (X1O K F) ≫ m i).left := by
  show (line K F n i0 p).left ≫ (toUnit (PP K F n) ≫ m i).left = _
  rw [← Over.comp_left, ← Category.assoc, toUnit_unique (line K F n i0 p ≫ toUnit (PP K F n)) (toUnit (X1O K F))]

end Slice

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

variable (K F) in
/-- The divisor of the constant rows (all rows but `inl j0`). -/
noncomputable def Zsl (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (j0 : Fin N) : Places.Divisor K F :=
  ∑ a ∈ Finset.univ.erase (Sum.inl j0), Finsupp.single (kPl (ptC K F n τ m p a)) 1

lemma ptRow_of_ne (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) {j0 : Fin N} (hj0 : ∀ j, τ j = i0 → j = j0)
    (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) {a : Fin N ⊕ Fin r} (ha : a ≠ Sum.inl j0) :
    ptRow K F n τ m i0 p q a = ptC K F n τ m p a := by
  rcases a with j | i
  · have hj : τ j ≠ i0 := fun e => ha (by rw [hj0 j e])
    simp only [ptRow, ptC, Sum.elim_inl, if_neg hj]
  · rfl

theorem deg_Zsl (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (j0 : Fin N) :
    (Zsl K F n τ m p j0).deg + 1 = N + r := by
  rw [Zsl, deg_finsetSum_single, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have : 1 ≤ N + r := by have := j0.2; omega
  omega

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

variable (K F) in
/-- The divisor of all rows (used when no row is variable). -/
noncomputable def Zall (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) : Places.Divisor K F :=
  ∑ a, Finsupp.single (kPl (ptC K F n τ m p a)) 1

end NZ

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Maps =====
section

/-!
# S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
* `cpull_pbTh_X1`, **`cpull_cubeZ_X1`**: the cube divisor pulled back along any `f : X1 ⟶ J^3`;
* `comp_finprod`: composition distributes over finite products in the hom-group;
* `psiS P0 n β S := Π_{k : β k ∈ S} pr_k ≫ aj` (blocks given by `β : Fin n → Fin 3`), `psiS_mul`;
* `Phi3 P0 n β := (psiS {0}, psiS {1}, psiS {2})`, `Phi3_q1`, `Phi3_q2`, `Phi3_q3`;
* **`line_psiS_transl`**: along the `i0`-th line through `p`, `psiS S ≫ τ_{x0}` is `f_e` (if `β i0 ∈ S`) or the
  constant `e`, for `e = (p ≫ psiE S i0) * x0`;
* `cpull_const_Theta`: a constant map off `W` pulls `Θ` back to `0`.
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

section Maps

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

theorem comp_psiS_mul {X : Over (Spec (.of K))} {n : ℕ} (L : X ⟶ PP K F n) (β : Fin n → Fin 3) {S T : Finset (Fin 3)}
    (hST : Disjoint S T) : (L ≫ psiS P0 n β S) * (L ≫ psiS P0 n β T) = L ≫ psiS P0 n β (S ∪ T) := by
  rw [← MonObj.comp_mul, psiS_mul P0 n β hST]

/-- `Φ3 := (ψ_{0}, ψ_{1}, ψ_{2}) : X1^n ⟶ J^3`. -/
noncomputable def Phi3 (n : ℕ) (β : Fin n → Fin 3) : PP K F n ⟶ Jac K F ⊗ (Jac K F ⊗ Jac K F) :=
  lift (psiS P0 n β {0}) (lift (psiS P0 n β {1}) (psiS P0 n β {2}))

lemma Phi3_q1 (n : ℕ) (β : Fin n → Fin 3) : Phi3 P0 n β ≫ q1 K F = psiS P0 n β {0} := lift_fst _ _

lemma Phi3_q2 (n : ℕ) (β : Fin n → Fin 3) : Phi3 P0 n β ≫ q2 K F = psiS P0 n β {1} := by
  rw [q2, ← Category.assoc, Phi3, lift_snd, lift_fst]

lemma Phi3_q3 (n : ℕ) (β : Fin n → Fin 3) : Phi3 P0 n β ≫ q3 K F = psiS P0 n β {2} := by
  rw [q3, ← Category.assoc, Phi3, lift_snd, lift_snd]

end Maps

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Test =====
section

/-!
# S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
At `z = p_{i0}` on the `i0`-th line through `p`:
* `cpull_detPP_kpt`: the determinant side is `ord_{p_{i0}}` of the slice;
* `ord_slice_const`: an all-constant slice has order `0` everywhere;
* `ord_slice_eq`: the order of a one-variable slice is `G (p_{i0})` once `G ∼ H - Zsl`, `ℓ(G) = 1`;
* `cube_side_mem`, `cube_side_not_mem`: the `Θ` side via `line_psiS_transl`, `Dc_kpt_eq`, `cpull_const_Theta`;
* **`test_mem`**, **`test_not_mem`**: the two sides agree at `z` (both avoid);
* `Zsl_eq`, `jacPic_psiE`, `cls_good_eq`, **`cls_test`**: the class bookkeeping `[G_S] = [H - Zsl_S]`.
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

section Test

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- `Zsl` for a block enumeration `τ` of `{k | β k ∈ S}` with `τ j0 = i0`. -/
theorem Zsl_eq (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (i0 : Fin n)
    (j0 : Fin N) (hτ0 : τ j0 = i0) (hτi : Function.Injective τ) (hτS : ∀ k, β k ∈ S ↔ ∃ j, τ j = k) :
    Zsl K F n τ m p j0 = ∑ k ∈ (Finset.univ.filter (fun k => β k ∈ S)).erase i0,
        Finsupp.single (kPl (p ≫ prj K F n k)) (1 : ℤ) + ∑ i, Finsupp.single (kPl (m i)) (1 : ℤ) := by
  have him : Finset.univ.image τ = Finset.univ.filter (fun k => β k ∈ S) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, hτS k]
  have hi0 : i0 ∈ Finset.univ.filter (fun k => β k ∈ S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hτS i0).mpr ⟨j0, hτ0⟩⟩
  have hall : Finsupp.single (kPl (p ≫ prj K F n i0)) (1 : ℤ) + Zsl K F n τ m p j0 =
      ∑ a, Finsupp.single (kPl (ptC K F n τ m p a)) (1 : ℤ) := by
    rw [Zsl, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Sum.inl j0 : Fin N ⊕ Fin r)), ← hτ0]
    all_goals rfl
  have hsplit : ∑ a, Finsupp.single (kPl (ptC K F n τ m p a)) (1 : ℤ) =
      Finsupp.single (kPl (p ≫ prj K F n i0)) (1 : ℤ) +
        (∑ k ∈ (Finset.univ.filter (fun k => β k ∈ S)).erase i0, Finsupp.single (kPl (p ≫ prj K F n k)) (1 : ℤ) +
          ∑ i, Finsupp.single (kPl (m i)) (1 : ℤ)) := by
    rw [← add_assoc, Finset.add_sum_erase _ (fun k => Finsupp.single (kPl (p ≫ prj K F n k)) (1 : ℤ)) hi0, ← him,
      Finset.sum_image (fun x _ y _ e => hτi e), Fintype.sum_sum_type]
    all_goals rfl
  exact add_left_cancel (hall.trans hsplit)

end Test

end RamanujanPetersson.ThetaCube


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
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Good

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- `e_S := ψ_{S - i} · x0 : X1^n ⟶ J`. -/
noncomputable def epsS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i : Fin n)
    (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : PP K F n ⟶ Jac K F :=
  psiE P0 n β S i * (toUnit (PP K F n) ≫ x0)

theorem comp_epsS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i : Fin n)
    (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) :
    p ≫ epsS P0 n β S i x0 = (p ≫ psiE P0 n β S i) * x0 := by
  rw [epsS, MonObj.comp_mul, ← Category.assoc, toUnit_unique (p ≫ toUnit _) (𝟙 _), Category.id_comp]

variable (n : ℕ) (β : Fin n → Fin 3) (i : Fin n) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {s : ℕ}
  (A : Fin s → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))

/-- The pieces of the bad set for direction `i`. -/
noncomputable def badC : Finset (Fin 3) ⊕ (Fin n × Fin s) ⊕ (Fin n × Fin n) → Set (PP K F n).left
  | Sum.inl S => (epsS P0 n β S i x0).left ⁻¹' (Ogood P0 cK c2)ᶜ
  | Sum.inr (Sum.inl kl) => if kl.1 = i then ∅ else
      (prj K F n kl.1 ≫ ajO P0).left ⁻¹' {pt (Jac K F) (A kl.2 ≫ ajO P0)}
  | Sum.inr (Sum.inr kk) => if kk.1 = i ∨ kk.2 = i ∨ kk.1 = kk.2 then ∅ else
      ((prj K F n kk.1 ≫ ajO P0) * (prj K F n kk.2 ≫ ajO P0)⁻¹).left ⁻¹' {pt (Jac K F) 1}

lemma badC_inl (S : Finset (Fin 3)) :
    badC P0 n β i x0 cK c2 A (Sum.inl S) = (epsS P0 n β S i x0).left ⁻¹' (Ogood P0 cK c2)ᶜ := rfl

end Good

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

/-- The correction of the line test for `S` in direction `i0` (`0` when `β i0 ∉ S`). -/
noncomputable def VS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) {r : ℕ} (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) :
    Places.Divisor K F :=
  if β i0 ∈ S then Vp P0 n β S i0 p m else 0

/-- **The corrections cancel in the signed cube sum.** -/
theorem cancel_VS (n : ℕ) (β : Fin n → Fin 3) (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) :
    VS P0 n β {0, 1, 2} i0 p m - VS P0 n β {0, 1} i0 p m - VS P0 n β {0, 2} i0 p m - VS P0 n β {1, 2} i0 p m +
      VS P0 n β {0} i0 p m + VS P0 n β {1} i0 p m + VS P0 n β {2} i0 p m = 0 := by
  have hu : ∀ (a : Fin 3) (s : Finset (Fin 3)), a ∉ s →
      Vp P0 n β (insert a s) i0 p m = Vp P0 n β {a} i0 p m + Vp P0 n β s i0 p m - Vp P0 n β ∅ i0 p m := by
    intro a s ha
    rw [Finset.insert_eq]
    exact Vp_union P0 n β i0 p m (Finset.disjoint_singleton_left.mpr ha)
  have h12 := hu 1 {2} (by decide)
  have h012 := hu 0 {1, 2} (by decide)
  have h01 := hu 0 {1} (by decide)
  have h02 := hu 0 {2} (by decide)
  have hb : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hb (β i0) with h | h | h <;> simp +decide [VS, h, h012, h01, h02, h12] <;> abel

theorem Zall_split (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hτi : Function.Injective τ) (hτS : ∀ k, β k ∈ S ↔ ∃ j, τ j = k) :
    Zall K F n τ m p = ∑ k ∈ Finset.univ.filter (fun k => β k ∈ S),
        Finsupp.single (kPl (p ≫ prj K F n k)) (1 : ℤ) + ∑ i, Finsupp.single (kPl (m i)) (1 : ℤ) := by
  have him : Finset.univ.image τ = Finset.univ.filter (fun k => β k ∈ S) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, hτS k]
  rw [Zall, Fintype.sum_sum_type, ← him, Finset.sum_image (fun x _ y _ e => hτi e)]
  all_goals rfl

theorem deg_Zall (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) : (Zall K F n τ m p).deg = (N : ℤ) + r := by
  have h := degPicK_clsK (K := K) (F := F) (Zall K F n τ m p)
  rw [Zall, clsK_sum, map_sum] at h
  simp only [degPicK_clsK, deg_single_one, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, nsmul_eq_mul, _root_.mul_one] at h
  push_cast at h
  rw [Zall]
  exact h.symm

end Asm1

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Pick =====
section

/-!
# S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
* `xM c3 : X1^g ⟶ J`, `p ↦ c_3 Φ_g(p)` (class `[W0 + Σ [p_i]] - (3g-2)[P0]`, `cls_xM`), onto on `K`-points;
* `badM`: the closed conditions "`x0 ∉ Ogood`", "`p_l = P0`", "`p_l = p_l'`" on `X1^g`, each missing a point;
* **`exists_m_x0`**: `g` distinct points `m_l ≠ P0` with `x0 := c_3 Φ_g(m) ∈ Ogood` of the class `cube_PP` needs.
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

section Pick

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

variable (cK c2 c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)

theorem isClosed_badM (c : Unit ⊕ Fin (genusFK K F) ⊕ (Fin (genusFK K F) × Fin (genusFK K F))) :
    IsClosed (badM P0 cK c2 c3 c) := by
  rcases c with _ | l | ⟨l, l'⟩
  · exact (isOpen_Ogood P0 cK c2).isClosed_compl.preimage (xM P0 c3).left.continuous
  · exact (JacChunk.GrpPt.isClosed_ev (Jac K F) 1).preimage
      (prj K F (genusFK K F) l ≫ ajO P0).left.continuous
  · show IsClosed (if l = l' then ∅ else _)
    split_ifs
    · exact isClosed_empty
    · exact (JacChunk.GrpPt.isClosed_ev (Jac K F) 1).preimage
        ((prj K F (genusFK K F) l ≫ ajO P0) * (prj K F (genusFK K F) l' ≫ ajO P0)⁻¹).left.continuous

end Pick

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_TrOpen =====
section

/-!
# S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
* `jacPic_psiS`, `cls_psiS`: the class of `p ≫ ψ_S` is `[Σ_{k ∈ blk} p_k] - #blk [P0]`;
* `ell_one_of_cls`: off `W`, a degree-`g` divisor in the class `[e] + g[P0]` has `ℓ = 1`;
* `blocks_of_Zdiv`: `Zdiv T = Σ_{k ∈ s} [v k]` with `#s = #T` makes `v` a bijection onto the points of `T`;
* `VJ P0 d := {x | x d⁻¹ ∈ jX0 (X0)} \ W` (open), `exists_yR_of_mem_VJ`;
* **`hH_of_mem`**: hypothesis (H) of `trPP` at every `K`-point of `ψ_S⁻¹ VJ` (`#blk = g`, `[d] = [Θ] - g[P0]`);
* **`trPP_open`**: the block trace identity once `ψ_S⁻¹ VJ` is nonempty.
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

section TrOpen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

theorem isOpen_VJ (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : IsOpen (VJ P0 d) :=
  ((jX0 K F).isOpenEmbedding.isOpen_range.preimage (transl (Jac K F) d⁻¹).left.continuous).inter
    (isClosed_W P0).isOpen_compl

open Classical in
/-- **Hypothesis (H) of `trPP`** at the `K`-points of `ψ_S⁻¹ VJ`. -/
theorem hH_of_mem (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3))
    (hS : (blk n β S).card = genusFK K F) (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hd : ((Multiplicative.toAdd (jacPicEquiv K F d) : Pic0K K F) : PicK K F) =
      thetaK K F - (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hp : p.left (genericPoint _) ∈ (psiS P0 n β S).left ⁻¹' VJ P0 d) :
    ∃ yR : LawRing K F →ₐ[K] K,
        (p ≫ psiS P0 n β S).left = Spec.map (CommRingCat.ofHom (yR : LawRing K F →+* K)) ≫ tauX d ∧
        ∃ a' : Fin n → (Places.Rfin K F →ₐ[K] K),
          (∀ k ∈ blk n β S, kPl (p ≫ prj K F n k) = Sum.inl (ptP (a' k))) ∧ Set.InjOn a' (blk n β S) ∧
            (blk n β S).image a' = ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)) := by
  have hgc : (IsLocalRing.closedPoint K : Spec (.of K)) = genericPoint (𝟙_ (Over (Spec (.of K)))).left :=
    Subsingleton.elim _ _
  have hpt : (p ≫ psiS P0 n β S).left (IsLocalRing.closedPoint K) ∈ VJ P0 d := by
    rw [hgc]
    exact hp
  obtain ⟨yR, hyR, hmul⟩ := exists_yR_of_mem_VJ P0 d _ hpt
  refine ⟨yR, hyR, ?_⟩
  have hcls2 : ((Multiplicative.toAdd (jacPicEquiv K F (p ≫ psiS P0 n β S)) : Pic0K K F) : PicK K F) =
      clsK K F (Zdiv (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)))) -
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) := by
    rw [← hmul, map_mul, toAdd_mul, AddSubgroup.coe_add, cls_kJ, hd]
    abel
  have hcls : clsK K F (Zdiv (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)))) =
      clsK K F (∑ k ∈ blk n β S, Finsupp.single (kPl (p ≫ prj K F n k)) (1 : ℤ)) := by
    have h := hcls2.symm.trans (cls_psiS P0 n β S p)
    rw [hS] at h
    exact sub_left_inj.mp h
  have hell := ell_one_of_cls P0 hg (by rw [deg_Zdiv, card_lawPt]) _ hcls2 hpt.2
  have hZ := eq_of_ell_one (Zdiv_nonneg _)
    (Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.2 zero_le_one) hell hcls
  have hc := card_lawPt (K := K) (F := F) yR
  exact blocks_of_Zdiv _ _ _ (Finset.card_pos.mp (by rw [hc]; exact hg)) hZ (hS.trans hc.symm)

end TrOpen

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_TrNe =====
section

/-!
# S4-ThetaCube, file TrNe (D-C1, part 6): the open `ψ_S⁻¹ VJ` is nonempty
* `VJ_nonempty`: `VJ P0 d` is a nonempty open of `J` (`J` irreducible, `W ≠ J`, translated chart);
* `exists_blocks`: a map `a` with `Σ_{k ∈ s} [a k] = Zdiv T` when `#s = #T`;
* **`psiS_VJ_nonempty`**: `ψ_S⁻¹ VJ ≠ ∅` when `#blk = g` and `[d] = [Θ] - g[P0]`;
* **`trPP_blk`**: the block trace identity `ψ_S^* trJ d f = Σ_{k ∈ blk} pr_k^* f`, unconditionally.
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

section TrNe

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- `VJ P0 d` is nonempty: the translated chart and `J \ W` are nonempty opens of the irreducible `J`. -/
theorem VJ_nonempty (hg : 0 < genusFK K F) (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : (VJ P0 d).Nonempty := by
  obtain ⟨x, hx⟩ := exists_not_mem_W P0 hg
  obtain ⟨z⟩ := (inferInstance : Nonempty (X0 K F))
  have h1 : ((transl (Jac K F) d⁻¹).left ⁻¹' Set.range (jX0 K F)).Nonempty := by
    refine ⟨(transl (Jac K F) d).left (jX0 K F z), z, ?_⟩
    show jX0 K F z = ((transl (Jac K F) d ≫ transl (Jac K F) d⁻¹).left) (jX0 K F z)
    rw [transl_comp_transl, mul_inv_cancel, transl_one]
    rfl
  exact nonempty_preirreducible_inter
    ((jX0 K F).isOpenEmbedding.isOpen_range.preimage (transl (Jac K F) d⁻¹).left.continuous)
    (isClosed_W P0).isOpen_compl h1 ⟨_, hx⟩

end TrNe

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_GrA =====
section

/-!
# S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `fpull_eq_ffMap`, `fpull_comp_dom`: along dominant maps `fpull` is the field map `ffMap`;
* `surjective_hom_of_nonempty`, `surjective_fst_left`, `surjective_snd_left`; `surjective_prj`, `isDominant_prj`;
* `qb b` (the three projections `J^3 ⟶ J`), `isDominant_qb`, `Phi3_qb`;
* **`ffMap_Phi3_fpull`**: `Φ3^# (q_b^# G) = ψ_{b}^# G`.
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

section Dom

end Dom

section GrA

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The three projections `J^3 ⟶ J`. -/
noncomputable def qb : Fin 3 → (Jac K F ⊗ (Jac K F ⊗ Jac K F) ⟶ Jac K F) := ![q1 K F, q2 K F, q3 K F]

theorem surjective_qb (b : Fin 3) : Surjective (qb K F b).left := by
  fin_cases b
  · exact surjective_fst_left _ _
  · show Surjective ((snd (Jac K F) (Jac K F ⊗ Jac K F)).left ≫ (fst (Jac K F) (Jac K F)).left)
    have := surjective_snd_left (Jac K F) (Jac K F ⊗ Jac K F)
    have := surjective_fst_left (Jac K F) (Jac K F)
    infer_instance
  · show Surjective ((snd (Jac K F) (Jac K F ⊗ Jac K F)).left ≫ (snd (Jac K F) (Jac K F)).left)
    have := surjective_snd_left (Jac K F) (Jac K F ⊗ Jac K F)
    have := surjective_snd_left (Jac K F) (Jac K F)
    infer_instance

instance isDominant_qb (b : Fin 3) : IsDominant (qb K F b).left := by
  have := surjective_qb (K := K) (F := F) b
  infer_instance

end GrA

end RamanujanPetersson.ThetaCube


end


