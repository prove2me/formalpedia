-- Prove2me | Definitions.hex_39.hex_32.Def_RPLib_FX_Lisse2D_143
-- name    : RPLib_FX_Lisse2D_143
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:18:25.288654+00:00
-- url     : https://prove2.me/theorems/39329610-a971-5aa4-9b1b-0b72a05b7f80
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 143
-- statement:
--   File 143 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CoreB_Dim`: Core B, O1: the heights on the Jacobian are bounded
--   * `S4.Def_RP_JacComplete_Ext`: The Jacobian (unit S4-JacComplete), part `Ext`: rational maps to `J` (first half of L21)
--   * `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
--   * `S4.Def_RP_ThetaSquare_Riem`: Unit S4-ThetaSquare, file Riem: the `K`-points of `W_{g-1}` (Riemann's theorem, point form; Milne III.5.2)
--   * `S4.Def_RP_ThetaSquare_Ne`: Unit S4-ThetaSquare, file Ne: `W_{g-1} ≠ J`, so `Θ` has codimension `≥ 1`
--   * `S4.Def_RP_ThetaSquare_Pts`: Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`
--   * `S4.Def_RP_ThetaSquare_Sep`: Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)
--   * `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
--   * `S4.Def_RP_ThetaSquare_Curve2`: Unit S4-ThetaSquare, file Curve2: the support of `D_e` on `K`-points (T4c, part 2; Riemann-Roch only)
--   * `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
--   * `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
--   * `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
--   * `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
--   * `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
--   * `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
--   * `S4.Def_RP_ThetaCube_Cof`: S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
--   * `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
--   * `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
--   * `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_Gen`: S4-ThetaCube, file Gen (D-B4, part 6a): the line test at every point of the line
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
--   * `S4.Def_RP_ThetaCube_TrOpen`: S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
--   * `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
--   * `S4.Def_RP_JacFrob_PolyG`: S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_77.hex_1b.Def_RPLib_FX_Lisse2D_142

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 143

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CoreB_Dim`: Core B, O1: the heights on the Jacobian are bounded
* `S4.Def_RP_JacComplete_Ext`: The Jacobian (unit S4-JacComplete), part `Ext`: rational maps to `J` (first half of L21)
* `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
* `S4.Def_RP_ThetaSquare_Riem`: Unit S4-ThetaSquare, file Riem: the `K`-points of `W_{g-1}` (Riemann's theorem, point form; Milne III.5.2)
* `S4.Def_RP_ThetaSquare_Ne`: Unit S4-ThetaSquare, file Ne: `W_{g-1} ≠ J`, so `Θ` has codimension `≥ 1`
* `S4.Def_RP_ThetaSquare_Pts`: Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`
* `S4.Def_RP_ThetaSquare_Sep`: Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)
* `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
* `S4.Def_RP_ThetaSquare_Curve2`: Unit S4-ThetaSquare, file Curve2: the support of `D_e` on `K`-points (T4c, part 2; Riemann-Roch only)
* `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
* `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
* `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
* `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
* `S4.Def_RP_ThetaCube_Lines`: S4-ThetaCube, file Lines (D-A, part LP1): coordinate lines in `X1^n` and the open projection
* `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `S4.Def_RP_ThetaCube_Cof`: S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
* `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
* `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
* `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_Gen`: S4-ThetaCube, file Gen (D-B4, part 6a): the line test at every point of the line
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
* `S4.Def_RP_ThetaCube_TrOpen`: S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
* `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `S4.Def_RP_JacFrob_PolyG`: S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CoreB_Dim =====
section

/-!
# Core B, O1: the heights on the Jacobian are bounded

* `ringKrullDim_le_of_finiteType`: a finite type algebra over a field has finite Krull dimension.
* `exists_coheight_le_of_isAffineOpen`: on an affine open of a scheme locally of finite type over a field,
  the coheights are bounded.
* `exists_height_le`: a quasi-compact scheme locally of finite type over a field has bounded heights
  (for the specialization order).
* `exists_height_max`: a bound on heights is attained by a least bound `g`.
* `exists_dim_Jac`: `∃ g, (∀ x, height x ≤ g) ∧ ∃ x, g ≤ height x` on `Jac K F`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open CategoryTheory AlgebraicGeometry Order

universe u

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open RamanujanPetersson.JacComplete in
theorem exists_dim_Jac :
    ∃ g : ℕ, (∀ x : (Jac K F).left, height x ≤ g) ∧ ∃ x : (Jac K F).left, (g : ℕ∞) ≤ height x := by
  have : CompactSpace (Jac K F).left := QuasiCompact.compactSpace_of_compactSpace (Jac K F).hom
  obtain ⟨N, hN⟩ := exists_height_le (Jac K F).hom
  exact exists_height_max N hN

end RamanujanPetersson.CoreB


end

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

/-- **Weil extension for `J`**: a rational map over `K` from a smooth `V` to `J` is defined everywhere. -/
theorem domain_eq_top_Jac {V : Over (Spec (.of K))} [Smooth V.hom] [IsIntegral V.left] [IsIntegral (V ⊗ V).left]
    (f : V.left.PartialMap (Jac K F).left) (hf : f.hom ≫ (Jac K F).hom = f.domain.ι ≫ V.hom) :
    f.toRationalMap.domain = ⊤ :=
  JacDivisors.domain_eq_top_of_smooth_of_isProper (G := Jac K F) f hf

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

theorem isClosed_W : IsClosed (W P0) := (PhiN P0 (n0 K F)).left.isClosedMap.isClosed_range

/-- The generic point of `W_{g-1}`. -/
noncomputable def zTheta : (Jac K F).left := (isIrreducible_W P0).genericPoint

end Def

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Riem =====
section

/-!
# Unit S4-ThetaSquare, file Riem: the `K`-points of `W_{g-1}` (Riemann's theorem, point form; Milne III.5.2)

**`mem_W_iff`**: a `K`-point `x` of `J` lies on `W_{g-1}` iff its class is `Σ_{i<g-1} ([t_i] - [P0])` for some places
`t_i`, i.e. iff `x + (g-1)[P0]` is the class of an effective divisor of degree `g - 1`.
(→: the fibre of the proper map `Φ_{g-1}` over the closed point `x` is a nonempty closed subset of the Jacobson
scheme `X1^{g-1}`, so it has a closed point, i.e. a `K`-point `p`, and `PhiN_val` computes `Φ(p)`; ←: `exists_pt`.)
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

section Riem

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **Riemann's theorem, point form** (Milne III.5.2): `x ∈ W_{g-1}` iff `x = Σ_{i<g-1} ([t_i] - [P0])`. -/
theorem mem_W_iff (x : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    x.left (IsLocalRing.closedPoint K) ∈ W P0 ↔
      ∃ t : Fin (n0 K F) → Place K F, jacPicEquiv K F x = Multiplicative.ofAdd (∑ i, ajCls K F P0 (t i)) := by
  constructor
  · intro hx
    obtain ⟨p, e⟩ := exists_kpt_of_mem_range P0 (n0 K F) x hx
    exact ⟨fun i => kPl (p ≫ prj K F (n0 K F) i), by rw [← e, PhiN_val]⟩
  · rintro ⟨t, ht⟩
    obtain ⟨p, hp⟩ := exists_pt P0 (n0 K F) t
    have e : p ≫ PhiN P0 (n0 K F) = x := (jacPicEquiv K F).injective (hp.trans ht.symm)
    exact ⟨p.left (IsLocalRing.closedPoint K), by rw [← e]; rfl⟩

end Riem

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

/-- **`W_{g-1} ≠ J`** (`g ≥ 1`): the class `Σ_{φ∈C}([φ]-[P0]) - ([R]-[P0])` is not on `W`. -/
theorem exists_not_mem_W (hg : 0 < genusFK K F) :
    ∃ x : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, x.left (IsLocalRing.closedPoint K) ∉ W P0 := by
  obtain ⟨T, hT, -⟩ := JacComplete.exists_pool (K := K) (F := F) 1 one_ne_zero (2 * genusFK K F + 1)
  obtain ⟨R, -⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨C, -, hCR, hCc, hC⟩ := exists_nonspecial_avoid T {R} (by rw [Finset.card_singleton]; omega)
  have hR : R ∉ C := Finset.disjoint_singleton_right.1 hCR
  let c : Pic0K K F := ∑ φ ∈ C, ajCls K F P0 (Sum.inl (ptP φ)) - ajCls K F P0 (Sum.inl (ptP R))
  refine ⟨(jacPicEquiv K F).symm (Multiplicative.ofAdd c), fun hx => ?_⟩
  obtain ⟨t, ht⟩ := (mem_W_iff P0 _).1 hx
  rw [MulEquiv.apply_symm_apply] at ht
  have hc := congrArg (fun z : Pic0K K F => (z : PicK K F)) (Multiplicative.ofAdd.injective ht)
  simp only [c, AddSubgroup.coe_sub, AddSubmonoidClass.coe_finsetSum, coe_ajCls] at hc
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hCc, ← clsK_sum, ← clsK_sum] at hc
  have hgn : genusFK K F = n0 K F + 1 := by simp only [n0]; omega
  rw [hgn, succ_nsmul] at hc
  refine not_clsK_eq_eff hC hR (E := ∑ i, Finsupp.single (t i) 1)
    (Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 zero_le_one) ?_
  rw [clsK_sub, ← sub_eq_zero]
  have hZ : clsK K F (Zdiv C) = clsK K F (∑ φ ∈ C, Finsupp.single (Sum.inl (ptP φ)) 1) := rfl
  rw [hZ]
  set a := clsK K F (Finsupp.single P0 1)
  set z := clsK K F (∑ φ ∈ C, Finsupp.single (Sum.inl (ptP φ) : Place K F) (1 : ℤ))
  set r := clsK K F (Finsupp.single (Sum.inl (ptP R) : Place K F) (1 : ℤ))
  set e := clsK K F (∑ i, Finsupp.single (t i) (1 : ℤ))
  have : z - r - e = (z - (n0 K F • a + a) - (r - a)) - (e - n0 K F • a) := by abel
  rw [this, hc, sub_self]

end Ne

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Pts =====
section

/-!
# Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`

Input for `coheight (zTheta P0) ≤ 1` (file `Codim`, Krull on the chart `X0`):
* `kJ yR`: the `K`-point of `J` at the closed point `yR` of `X0`; `pt_kJ` (it is `jX0 (kpt yR)`) and `cls_kJ`
  (its class is `[Zdiv A] - [Θ]`, `A` the `g` points of `yR`); `deg_thetaK : deg [Θ] = g`;
* `exists_cJ`: the `K`-point `c_φ` with class `[φ] + (g-1)[P0] - [Θ]`;
* `mem_W_of_cls`: a class `[Zdiv S] - (g-1)[P0]` with `#S = g-1` lies on `W`;
* `mem_transl_W`: if `φ` is one of the points of `yR`, then `jX0 (kpt yR) - c_φ ∈ W`;
* `finite_zeros`: a nonzero `u ∈ Rfin` has finitely many zeros.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB

universe u

section Pts

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- A class `[Zdiv S] - (g-1)[P0]` with `#S = g - 1` lies on `W`. -/
theorem mem_W_of_cls (x : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (S : Finset (Rfin K F →ₐ[K] K))
    (hS : S.card = n0 K F)
    (h : ((Multiplicative.toAdd (jacPicEquiv K F x) : Pic0K K F) : PicK K F) =
      clsK K F (Zdiv S) - n0 K F • clsK K F (Finsupp.single P0 1)) :
    x.left (IsLocalRing.closedPoint K) ∈ W P0 := by
  let e : Fin (n0 K F) ≃ S := (finCongr hS.symm).trans S.equivFin.symm
  refine (mem_W_iff P0 x).2 ⟨fun i => Sum.inl (ptP (e i).1), ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [toAdd_ofAdd, h, AddSubmonoidClass.coe_finsetSum]
  simp only [coe_ajCls]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Zdiv, clsK_sum, ← Finset.sum_coe_sort S]
  exact (e.sum_comp (fun z : S => clsK K F (Finsupp.single (Sum.inl (ptP z.1) : Place K F) (1 : ℤ)))).symm

/-- If `φ` is one of the `g` points of `yR`, then `jX0 (kpt yR) - c_φ ∈ W`. -/
theorem mem_transl_W (c : (Rfin K F →ₐ[K] K) → (𝟙_ (Over (Spec (.of K))) ⟶ Jac K F))
    (hc : ∀ φ, ((Multiplicative.toAdd (jacPicEquiv K F (c φ)) : Pic0K K F) : PicK K F) =
      clsK K F (Finsupp.single (Sum.inl (ptP φ)) 1) + n0 K F • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (yR : LawRing K F →ₐ[K] K) (φ : Rfin K F →ₐ[K] K)
    (hφ : φ ∈ ptSet (yR.comp (awayι (K := K) (lawPre K F).u0))) :
    (transl (Jac K F) (c φ)⁻¹).left (jX0 K F (kpt yR)) ∈ W P0 := by
  rw [← pt_kJ]
  change (transl (Jac K F) (c φ)⁻¹).left (pt (Jac K F) (kJ yR)) ∈ W P0
  rw [transl_pt]
  have hcard : ((ptSet (yR.comp (awayι (K := K) (lawPre K F).u0))).erase φ).card = n0 K F := by
    rw [Finset.card_erase_of_mem hφ, card_lawPt]
  apply mem_W_of_cls P0 _ _ hcard
  have hZ : Zdiv (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0))) =
      Zdiv ((ptSet (yR.comp (awayι (K := K) (lawPre K F).u0))).erase φ) +
        Finsupp.single (Sum.inl (ptP φ)) 1 := by
    conv_lhs => rw [← Finset.insert_erase hφ]
    exact Zdiv_insert (Finset.notMem_erase φ _)
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv, AddSubgroup.coe_add, AddSubgroup.coe_neg, cls_kJ, hc, hZ,
    clsK_add]
  abel

end Pts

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

/-- **Trivial stabiliser of `W_{g-1}`**: a `K`-point `c` with `W(K) · c ⊆ W` is `1`. -/
theorem eq_one_of_stab (hg : 0 < genusFK K F) (c : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hc : ∀ w : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, w.left (IsLocalRing.closedPoint K) ∈ W P0 →
      (w * c).left (IsLocalRing.closedPoint K) ∈ W P0) : c = 1 := by
  obtain ⟨B, hB⟩ : ∃ B : Places.Divisor K F,
      clsK K F B = ((Multiplicative.toAdd (jacPicEquiv K F c) : Pic0K K F) : PicK K F) :=
    QuotientAddGroup.mk_surjective _
  have hd : B.deg = 0 := by
    have := (mem_Pic0K K F).1 (Multiplicative.toAdd (jacPicEquiv K F c)).2
    rwa [← hB, degPicK_clsK] at this
  have hP : B ∈ PrincK K F := by
    refine mem_PrincK_of_stab hg B hd fun S hS => ?_
    have hm : clsK K F (Zdiv S) - n0 K F • clsK K F (Finsupp.single P0 1) ∈ Pic0K K F := by
      rw [mem_Pic0K, map_sub, map_nsmul, degPicK_clsK, degPicK_clsK, deg_Zdiv, deg_single_one, hS]
      simp
    obtain ⟨w, hwc⟩ : ∃ w : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F,
        ((Multiplicative.toAdd (jacPicEquiv K F w) : Pic0K K F) : PicK K F) =
          clsK K F (Zdiv S) - n0 K F • clsK K F (Finsupp.single P0 1) :=
      ⟨(jacPicEquiv K F).symm (Multiplicative.ofAdd ⟨_, hm⟩), by rw [MulEquiv.apply_symm_apply]; rfl⟩
    obtain ⟨t, ht⟩ := (mem_W_iff P0 (w * c)).1 (hc w (mem_W_of_cls P0 w S hS hwc))
    refine ⟨∑ i, Finsupp.single (t i) 1,
      Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 zero_le_one, ?_⟩
    rw [map_mul] at ht
    have h1 := congrArg (fun z : Multiplicative (Pic0K K F) => ((Multiplicative.toAdd z : Pic0K K F) : PicK K F)) ht
    simp only [toAdd_mul, toAdd_ofAdd, AddSubgroup.coe_add, AddSubmonoidClass.coe_finsetSum, coe_ajCls] at h1
    rw [hwc, ← hB, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← clsK_sum] at h1
    rw [clsK_add (K := K) (F := F)]
    calc clsK K F (∑ i, Finsupp.single (t i) 1)
        = (clsK K F (∑ i, Finsupp.single (t i) 1) - n0 K F • clsK K F (Finsupp.single P0 1)) +
            n0 K F • clsK K F (Finsupp.single P0 1) := by abel
      _ = (clsK K F (Zdiv S) - n0 K F • clsK K F (Finsupp.single P0 1) + clsK K F B) +
            n0 K F • clsK K F (Finsupp.single P0 1) := by rw [h1]
      _ = clsK K F (Zdiv S) + clsK K F B := by abel
  have h0 : Multiplicative.toAdd (jacPicEquiv K F c) = 0 := by
    apply Subtype.ext
    rw [← hB, ZeroMemClass.coe_zero]
    exact (QuotientAddGroup.eq_zero_iff B).2 hP
  apply (jacPicEquiv K F).injective
  rw [map_one]
  exact toAdd_eq_zero.1 h0

/-- **Translates of `W` separate `K`-points.** -/
theorem hsep_W (hg : 0 < genusFK K F) (b b' : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hbb : b ≠ b') :
    ∃ a, pt (Jac K F) (b * a) ∈ W P0 ∧ pt (Jac K F) (b' * a) ∉ W P0 := by
  by_contra hne
  push Not at hne
  apply hbb
  have h1 := eq_one_of_stab P0 hg (b⁻¹ * b') fun w hw => by
    have hw' : b * (b⁻¹ * w) = w := by rw [← _root_.mul_assoc, _root_.mul_inv_cancel, _root_.one_mul]
    have h2 := hne (b⁻¹ * w) (by rw [hw']; exact hw)
    have heq : b' * (b⁻¹ * w) = w * (b⁻¹ * b') := (jacPicEquiv K F).injective (by
      simp only [map_mul, map_inv]
      ac_rfl)
    rw [← heq]
    exact h2
  rw [_root_.inv_mul_eq_one] at h1
  exact h1

end Sep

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

/-- `f_e (q) ∈ W` in terms of classes (Riemann's theorem). -/
theorem mem_W_fe (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :
    feX P0 e (q.left (IsLocalRing.closedPoint K)) ∈ W P0 ↔
      ∃ t : Fin (n0 K F) → Place K F, jacPicEquiv K F ((q ≫ ajO P0) * e) =
        Multiplicative.ofAdd (∑ i, ajCls K F P0 (t i)) := by
  rw [feX_kpt, mem_W_iff, comp_fe]

variable (c0 : K) (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

instance isOpenImmersion_ι2 : IsOpenImmersion (ι2 (F := F) c0 a i0) := by
  have h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (awayι (K := K) (plusH c0 a i0) : R1 F c0 →+* R2 c0 a i0))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (R1 F c0)) (plusH c0 a i0)
  have h2 := isOpenImmersion_bc_R1 (K := K) (F := F) c0
  have h3 : IsIso (Spec.map (CommRingCat.ofHom
      ((sym1Equiv (k := K) (B := Bc F c0)).toAlgHom : SymRing K (Bc F c0) 1 →+* Bc F c0))) :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso
      (sym1Equiv (k := K) (B := Bc F c0)).toRingEquiv).hom))
  have e4 : Spec.map (CommRingCat.ofHom (symToR2 c0 a i0 : SymRing K (Bc F c0) 1 →+* R2 c0 a i0)) =
      Spec.map (CommRingCat.ofHom (awayι (K := K) (plusH c0 a i0) : R1 F c0 →+* R2 c0 a i0)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Bc F c0) (R1 F c0))) ≫
          Spec.map (CommRingCat.ofHom
            ((sym1Equiv (k := K) (B := Bc F c0)).toAlgHom : SymRing K (Bc F c0) 1 →+* Bc F c0)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have h4 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (symToR2 c0 a i0 : SymRing K (Bc F c0) 1 →+* R2 c0 a i0))) := by
    rw [e4]
    infer_instance
  haveI : IsOpenImmersion (ιO K F (op (idx0 c0))).left := isOpenImmersion_ιX1 (K := K) (F := F) (op (idx0 c0))
  have e : ι2 (F := F) c0 a i0 =
      Spec.map (CommRingCat.ofHom (symToR2 c0 a i0 : SymRing K (Bc F c0) 1 →+* R2 c0 a i0)) ≫
        (ιO K F (op (idx0 c0))).left := rfl
  rw [e]
  infer_instance

end Curve1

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

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

/-- **Support of `D_e` on `K`-points, set form** (Milne III.6.7): if the class of `e` is `[W0 - G] - (g-2)[P0]`
with `G ≥ 0`, `deg G = g`, `ℓ(G) = 1`, then `f_e(q) ∈ W` iff `q ∈ supp G`. -/
theorem mem_W_fe_iff (hg : 0 < genusFK K F) (P0 : Place K F) {W0 G : Places.Divisor K F}
    (hW : IsCanonicalFK K F W0) (hG : 0 ≤ G) (hd : G.deg = genusFK K F) (h1 : ellFK K F G = 1)
    (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (he : ((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F) =
      clsK K F (W0 - G) - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1))
    (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :
    feX P0 e (q.left (IsLocalRing.closedPoint K)) ∈ W P0 ↔ 1 ≤ G (kPl q) := by
  rw [mem_W_fe, ← eff_iff_mem_supp hW hG hd h1 (kPl q), ← exists_sum_ajCls_iff hg P0 hW hd _ he (kPl q)]
  refine exists_congr fun t => ?_
  rw [_root_.map_mul, jacPicEquiv_ajO, ← ofAdd_toAdd (jacPicEquiv K F e), ← ofAdd_add]
  exact Multiplicative.ofAdd.injective.eq_iff

end Geom

end Curve2

end RamanujanPetersson.ThetaSquare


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

end Abel

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **The plus chart through a `K`-point**: if `ptR2 x` is the place of `q` and `q` sits in the chart `{c0}`
(`exists_chart0`), then `q = ι2 (kpt x)`. -/
theorem eq_iota2 {q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F} {c0 : K} {ψ0 : SymRing K (Bc F c0) 1 →ₐ[K] K}
    (hc : IsCenter (kPl q) (ψ0.comp diag1))
    (hq : q.left (IsLocalRing.closedPoint K) = colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (op (idx0 c0))
        (kpt (A := SymRing K (Bc F c0) 1) ψ0))
    (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F)) (x : R2 c0 a i0 →ₐ[K] K)
    (hx : (Sum.inl (ptP (ptR2 c0 a i0 x)) : Place K F) = kPl q) :
    q.left (IsLocalRing.closedPoint K) = ι2 c0 a i0 (kpt x) := by
  have h2 : IsCenter (kPl q) ((x.comp (symToR2 c0 a i0)).comp diag1) := by
    rw [symToR2_diag1, ← hx]
    exact isCenter_R1 c0 (x.comp (awayι (K := K) (plusH c0 a i0)))
  have heq : ψ0.comp diag1 = (x.comp (symToR2 c0 a i0)).comp diag1 :=
    eq_of_zero_imp fun b hb => (h2.2 b).1 ((hc.2 b).2 hb)
  have heq' : ψ0 = x.comp (symToR2 c0 a i0) := by
    refine AlgHom.ext fun s => ?_
    have h5 := congrArg (fun φ => φ (undiag1 s)) heq
    simpa only [AlgHom.comp_apply, diag1_undiag1] using h5
  rw [hq, heq', ← SpecMap_kpt]
  rfl

end Geom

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

theorem isClosed_Bad : IsClosed (Bad P0 c2) :=
  ((isClosed_W P0).preimage (mu1 P0).left.continuous).inter
    (isOpen_range_jX0.isClosed_compl.preimage (mu2 P0 c2).left.continuous)

/-- **The open set of good points**: `Wᶜ ∩ κ⁻¹ (jX0 (X0)) ∩ (pr_J Bad)ᶜ`. -/
def Ogood : Set (Jac K F).left :=
  (W P0)ᶜ ∩ (kapM cK).left ⁻¹' Set.range (jX0 K F) ∩ ((fst (Jac K F) (X1O K F)).left '' Bad P0 c2)ᶜ

/-- If no `K`-point `(e, q)` is bad, the closed point `e` is off `pr_J Bad`
(a closed point of the fibre over `e` is a `K`-point). -/
theorem not_mem_image_Bad (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (h : ∀ q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F, (lift e q).left (IsLocalRing.closedPoint K) ∉ Bad P0 c2) :
    e.left (IsLocalRing.closedPoint K) ∉ (fst (Jac K F) (X1O K F)).left '' Bad P0 c2 := by
  rintro ⟨z, hz, hze⟩
  have hcl : IsClosed ({e.left (IsLocalRing.closedPoint K)} : Set (Jac K F).left) :=
    (pointEquivClosedPoint (Jac K F).hom ⟨e.left, Over.w e⟩).2
  haveI : LocallyOfFiniteType (Jac K F ⊗ X1O K F).hom := by
    show LocallyOfFiniteType (pullback.fst (Jac K F).hom (toSpecK K (algebraMap K[X] F X) 1) ≫ (Jac K F).hom)
    infer_instance
  haveI : JacobsonSpace (Jac K F ⊗ X1O K F).left := LocallyOfFiniteType.jacobsonSpace (Jac K F ⊗ X1O K F).hom
  obtain ⟨z', ⟨hz'B, hz'e⟩, hz'c⟩ := nonempty_inter_closedPoints
    (Z := Bad P0 c2 ∩ (fst (Jac K F) (X1O K F)).left ⁻¹' {e.left (IsLocalRing.closedPoint K)}) ⟨z, hz, hze⟩
    ((isClosed_Bad P0 c2).inter (hcl.preimage (fst (Jac K F) (X1O K F)).left.continuous)).isLocallyClosed
  let p : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F ⊗ X1O K F :=
    Over.homMk (pointOfClosedPoint (Jac K F ⊗ X1O K F).hom z' hz'c) (pointOfClosedPoint_comp _ _ _)
  have hp : p.left (IsLocalRing.closedPoint K) = z' :=
    pointOfClosedPoint_apply (Jac K F ⊗ X1O K F).hom z' hz'c _
  have hpe : p ≫ fst (Jac K F) (X1O K F) = e := by
    apply Over.OverMorphism.ext
    refine ext_of_apply_closedPoint_eq (Jac K F).hom (Over.w _) (Over.w _) ?_
    show (fst (Jac K F) (X1O K F)).left (p.left (IsLocalRing.closedPoint K)) = _
    rw [hp]
    exact hz'e
  apply h (p ≫ snd (Jac K F) (X1O K F))
  rw [← hpe, lift_comp_fst_snd, hp]
  exact hz'B

end Curve7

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

theorem cls_eM (P0 : Place K F) {W0 : Places.Divisor K F} {c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (hc3 : ((Multiplicative.toAdd (jacPicEquiv K F c3) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) -
          (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (genusFK K F)) :
    ((Multiplicative.toAdd (jacPicEquiv K F (p ≫ eM P0 c3)) : Pic0K K F) : PicK K F) =
      clsK K F (W0 - ∑ i, Finsupp.single (kPl (p ≫ prj K F (genusFK K F) i)) 1) -
        ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) := by
  rw [comp_eM]
  simp only [_root_.map_mul, map_inv, toAdd_mul, toAdd_inv, AddSubgroup.coe_add, AddSubgroup.coe_neg]
  rw [PhiN_val, toAdd_ofAdd, coe_sum_ajCls, hc3, clsK_sub]
  abel

/-- `ℓ(G) = 1` when `deg G = g` and the class `[W0 - G] - (g-2)[P0]` of `e` is off `W`. -/
theorem ell_eq_one_of_not_mem (hg : 0 < genusFK K F) (P0 : Place K F) {W0 G : Places.Divisor K F}
    (hW : IsCanonicalFK K F W0) (hd : G.deg = genusFK K F) {e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (he : ((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F) =
      clsK K F (W0 - G) - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1))
    (ha : e.left (IsLocalRing.closedPoint K) ∉ W P0) : ellFK K F G = 1 := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have hrr := riemannRochFK' hk hW G
  rw [hd] at hrr
  have h0 : ellFK K F (W0 - G) = 0 := by
    by_contra hne
    obtain ⟨E, hE, hcE⟩ := (one_le_ell_iff (W0 - G)).1 (by omega)
    have hex : ∃ E' : Places.Divisor K F, 0 ≤ E' ∧
        clsK K F E' = clsK K F (W0 - G + Finsupp.single P0 1) :=
      ⟨E + Finsupp.single P0 1, add_nonneg hE (Finsupp.single_nonneg.2 zero_le_one), by
        rw [clsK_add (K := K) (F := F), hcE, ← clsK_add (K := K) (F := F)]⟩
    obtain ⟨t, ht⟩ := (exists_sum_ajCls_iff hg P0 hW hd _ he P0).2 hex
    rw [ajCls_self, zero_add] at ht
    exact ha ((mem_W_iff P0 e).2 ⟨t, by rw [← ht, ofAdd_toAdd]⟩)
  omega

end Curve8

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

/-- `c_K e_M(p)⁻¹ ∈ jX0 (X0)`. -/
def Ua : Set (PP K F (genusFK K F)).left :=
  (eM P0 c3).left ⁻¹' ((kapM cK).left ⁻¹' Set.range (jX0 K F))

/-- `e_M(p) ∉ W`. -/
def Ub : Set (PP K F (genusFK K F)).left := (eM P0 c3).left ⁻¹' (W P0)ᶜ

/-- `AJ(p_j)² e_M(p) c_2 ∈ jX0 (X0)`. -/
def Uj (j : Fin (genusFK K F)) : Set (PP K F (genusFK K F)).left :=
  (lift (eM P0 c3) (prj K F (genusFK K F) j) ≫ mu2 P0 c2).left ⁻¹' Set.range (jX0 K F)

theorem isOpen_Ua : IsOpen (Ua P0 cK c3) :=
  (isOpen_range_jX0.preimage (kapM cK).left.continuous).preimage (eM P0 c3).left.continuous

theorem isOpen_Uj (j : Fin (genusFK K F)) : IsOpen (Uj P0 c2 c3 j) :=
  isOpen_range_jX0.preimage (lift (eM P0 c3) (prj K F (genusFK K F) j) ≫ mu2 P0 c2).left.continuous

theorem nonempty_Ua : (Ua P0 cK c3).Nonempty := by
  obtain ⟨y0⟩ := exists_y0 (K := K) (F := F)
  obtain ⟨p, hp⟩ := eM_surj P0 c3 ((kJ y0)⁻¹ * cK)
  refine ⟨p.left (IsLocalRing.closedPoint K), ?_⟩
  show (kapM cK).left ((p ≫ eM P0 c3).left (IsLocalRing.closedPoint K)) ∈ Set.range (jX0 K F)
  rw [← pt_comp_kapM, hp, mul_inv_rev, inv_inv, mul_inv_cancel_left, pt_kJ]
  exact ⟨_, rfl⟩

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

lemma prj_last (n : ℕ) : prj K F (n + 1) (Fin.last n) = snd (PP K F n) (X1O K F) := by
  rw [prj]; exact Fin.lastCases_last

lemma prj_castSucc (n : ℕ) (j : Fin n) :
    prj K F (n + 1) j.castSucc = fst (PP K F n) (X1O K F) ≫ prj K F n j := by
  rw [prj]; exact Fin.lastCases_castSucc j

lemma line_val_cast (n : ℕ) (j : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n ⊗ X1O K F)
    (ih : ((p ≫ fst _ _) ≫ prj K F n j) ≫ line K F n j (p ≫ fst _ _) = p ≫ fst _ _) :
    (p ≫ fst _ _ ≫ prj K F n j) ≫ lift (line K F n j (p ≫ fst _ _)) (toUnit _ ≫ p ≫ snd _ _) = p := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, ← Category.assoc p, ih]
  · rw [Category.assoc, lift_snd, ← Category.assoc, toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp]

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

variable (K F) in
/-- The rows of `det_k`: coordinates `τ j` of `X1^n`, then constant maps to the fixed points `m i`. -/
noncomputable def zPP (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) :
    Fin N ⊕ Fin r → ((PP K F n).left ⟶ (X1O K F).left) :=
  Sum.elim (fun j => (prj K F n (τ j)).left) (fun i => (toUnit (PP K F n) ≫ m i).left)

end Slice

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Cof =====
section

/-!
# S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
* `det_mem_range`: a matrix with entries in `K` has its determinant in `K`;
* **`slice_mem_LFK`** (Laplace along the variable row): the slice lies in `L(D)` when every `h l` does;
* `ptRow` (the point of each row, `q` in the variable rows), `comp_line_zPP`;
* **`ord_slice_pos`**: the slice vanishes at `q` when two rows sit at `q`.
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

section Cof

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The point of each row of the slice, with `q` in the variable rows. -/
noncomputable def ptRow (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :
    Fin N ⊕ Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :=
  Sum.elim (fun j => if τ j = i0 then q else p ≫ prj K F n (τ j)) m

end Cof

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
/-- The points of the constant rows (the value at the variable row is unused). -/
noncomputable def ptC (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) : Fin N ⊕ Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :=
  Sum.elim (fun j => p ≫ prj K F n (τ j)) m

end Eff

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

/-- `ψ_S := Π_{k : β k ∈ S} pr_k ≫ aj : X1^n ⟶ J`. -/
noncomputable def psiS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) : PP K F n ⟶ Jac K F :=
  ∏ k ∈ Finset.univ.filter (fun k => β k ∈ S), prj K F n k ≫ ajO P0

/-- The same product without the coordinate `i0`. -/
noncomputable def psiE (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n) : PP K F n ⟶ Jac K F :=
  ∏ k ∈ (Finset.univ.filter (fun k => β k ∈ S)).erase i0, prj K F n k ≫ ajO P0

theorem psiS_mul (n : ℕ) (β : Fin n → Fin 3) {S T : Finset (Fin 3)} (hST : Disjoint S T) :
    psiS P0 n β S * psiS P0 n β T = psiS P0 n β (S ∪ T) := by
  rw [psiS, psiS, psiS, ← Finset.prod_union]
  · congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [Finset.disjoint_filter]
    intro k _ hS hT
    exact Finset.disjoint_left.mp hST hS hT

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

variable (P0 : Place K F)

/-- Regularity of the basis at the constant rows, from `H = 0` there. -/
lemma reg_of_H (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (h : Fin N ⊕ Fin r → F) (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (j0 : Fin N)
    (hτ0 : τ j0 = i0) (H : Places.Divisor K F) (hH : ∀ l, h l ∈ LFK K F H)
    (hH0 : ∀ a, a ≠ Sum.inl j0 → H (kPl (ptC K F n τ m p a)) = 0) :
    (∀ j, τ j ≠ i0 → ∀ l, 0 ≤ (kPl (p ≫ prj K F n (τ j))).ord (h l)) ∧ (∀ i l, 0 ≤ (kPl (m i)).ord (h l)) :=
  ⟨fun j hj l => ord_nonneg_of_mem_LFK (hH l) (hH0 (Sum.inl j) fun e => hj (by rw [Sum.inl_injective e, hτ0])),
    fun i l => ord_nonneg_of_mem_LFK (hH l) (hH0 (Sum.inr i) (by simp))⟩

/-- The class of `p ≫ ψ'_S`: `Σ_{k ∈ T} ([p_k] - [P0])`. -/
theorem jacPic_psiE (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) :
    jacPicEquiv K F (p ≫ psiE P0 n β S i0) = Multiplicative.ofAdd
      (∑ k ∈ (Finset.univ.filter (fun k => β k ∈ S)).erase i0, ajCls K F P0 (kPl (p ≫ prj K F n k))) := by
  rw [psiE, comp_finprod, map_prod, ofAdd_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Category.assoc, jacPicEquiv_ajO]

/-- **Class bookkeeping**: `[G] = [H - Σ_T [p_k] - Σ [m_i]]` from `IsGoodFor.cls` and the class of `x0`. -/
theorem cls_good_eq {W0 G H : Places.Divisor K F} (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (hx0 : ((Multiplicative.toAdd (jacPicEquiv K F x0) : Pic0K K F) : PicK K F) =
      clsK K F (W0 + ∑ i, Finsupp.single (kPl (m i)) 1) -
        (2 * (genusFK K F : ℤ) + r - 2) • clsK K F (Finsupp.single P0 1))
    (hH : clsK K F H = ((genusFK K F : ℤ) + r + ((Finset.univ.filter (fun k => β k ∈ S)).erase i0).card) •
      clsK K F (Finsupp.single P0 1))
    (hcls : ((Multiplicative.toAdd (jacPicEquiv K F ((p ≫ psiE P0 n β S i0) * x0)) : Pic0K K F) : PicK K F) =
      clsK K F (W0 - G) - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1)) :
    clsK K F G = clsK K F (H - (∑ k ∈ (Finset.univ.filter (fun k => β k ∈ S)).erase i0,
        Finsupp.single (kPl (p ≫ prj K F n k)) 1 + ∑ i, Finsupp.single (kPl (m i)) 1)) := by
  rw [map_mul, jacPic_psiE, toAdd_mul, toAdd_ofAdd, AddSubgroup.coe_add, AddSubmonoidClass.coe_finsetSum, hx0,
    clsK_sub] at hcls
  simp only [coe_ajCls] at hcls
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← clsK_sum, clsK_add] at hcls
  rw [clsK_sub, clsK_add, hH]
  have key : clsK K F G = clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) -
      (clsK K F W0 - clsK K F G - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1)) := by abel
  rw [key, ← hcls]
  module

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

/-- At the point with all coordinates `P0`, `ψ_{S - i} = 1`. -/
theorem psiE_of_P0 (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i : Fin n)
    (p0 : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (hp0 : ∀ k, kPl (p0 ≫ prj K F n k) = P0) :
    p0 ≫ psiE P0 n β S i = 1 := by
  unfold psiE
  rw [comp_finprod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [← Category.assoc, kPl_spec P0, hp0 k, ajK_self]

end Good

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Gen =====
section

/-!
# S4-ThetaCube, file Gen (D-B4, part 6a): the line test at every point of the line
* `ord_slice_gen`: `ord_q (slice) = G q - H q + Zsl q` (no condition on `q`);
* **`test_mem_gen`**: the `β i0 ∈ S` test with the correction `- H q + Zsl q` (it cancels in the cube sum);
* **`ell_zero_of_not_mem_W`**: `deg D = g - 1`, `[e] = [W0 - D] - (g-1)[P0]`, `e ∉ W` give `ℓ(D) = 0`.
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

section Gen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **Off `W`, a divisor of degree `g - 1` in the matching class has no sections.** -/
theorem ell_zero_of_not_mem_W (hg : 0 < genusFK K F) {W0 D : Places.Divisor K F} (hW : IsCanonicalFK K F W0)
    (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hd : D.deg = (genusFK K F : ℤ) - 1)
    (he : ((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F) =
      clsK K F (W0 - D) - ((genusFK K F : ℤ) - 1) • clsK K F (Finsupp.single P0 1))
    (ha : e.left (IsLocalRing.closedPoint K) ∉ W P0) : ellFK K F D = 0 := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have hrr := riemannRochFK' hk hW D
  rw [hd] at hrr
  have hdG : (D + Finsupp.single P0 1).deg = (genusFK K F : ℤ) := by
    rw [PlacesK.Divisor.deg_add, hd, deg_single_one (K := K) (F := F) P0]
    ring
  have heG : ((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F) =
      clsK K F (W0 - (D + Finsupp.single P0 1)) - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) := by
    rw [he, sub_add_eq_sub_sub, clsK_sub (K := K) (F := F) (W0 - D)]
    module
  have h0 : ellFK K F (W0 - D) = 0 := by
    by_contra hne
    obtain ⟨E, hE, hcE⟩ := (one_le_ell_iff (W0 - D)).1 (by omega)
    have hex : ∃ E' : Places.Divisor K F, 0 ≤ E' ∧
        clsK K F E' = clsK K F (W0 - (D + Finsupp.single P0 1) + Finsupp.single P0 1) :=
      ⟨E, hE, by rw [hcE]; congr 1; abel⟩
    obtain ⟨t, ht⟩ := (exists_sum_ajCls_iff hg P0 hW hdG _ heG P0).2 hex
    rw [ajCls_self, zero_add] at ht
    exact ha ((mem_W_iff P0 e).2 ⟨t, by rw [← ht, ofAdd_toAdd]⟩)
  omega

end Gen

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

/-- The correction `Y_S - H_S`. -/
noncomputable def Vp (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) {r : ℕ} (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) :
    Places.Divisor K F :=
  YS n β S i0 p m - HS P0 n β S r

theorem Vp_union (n : ℕ) (β : Fin n → Fin 3) (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) {S T : Finset (Fin 3)} (hST : Disjoint S T) :
    Vp P0 n β (S ∪ T) i0 p m = Vp P0 n β S i0 p m + Vp P0 n β T i0 p m - Vp P0 n β ∅ i0 p m := by
  have hU : Finset.univ.filter (fun k => β k ∈ S ∪ T) =
      Finset.univ.filter (fun k => β k ∈ S) ∪ Finset.univ.filter (fun k => β k ∈ T) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  have hD : Disjoint (Finset.univ.filter (fun k => β k ∈ S)) (Finset.univ.filter (fun k => β k ∈ T)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => Finset.disjoint_left.mp hST h1 h2
  have hE : Finset.univ.filter (fun k : Fin n => β k ∈ (∅ : Finset (Fin 3))) = ∅ := by
    ext k
    simp
  have hD' : Disjoint ((Finset.univ.filter (fun k => β k ∈ S)).erase i0)
      ((Finset.univ.filter (fun k => β k ∈ T)).erase i0) :=
    Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hD)
  simp only [Vp, YS, HS]
  rw [hU, hE, Finset.erase_union_distrib, Finset.sum_union hD', Finset.card_union_of_disjoint hD,
    Finset.erase_empty, Finset.sum_empty, Finset.card_empty]
  push_cast
  module

theorem H0_ptC (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (i0 : Fin n)
    (hP0 : ∀ k, k ≠ i0 → kPl (p ≫ prj K F n k) ≠ P0) (hm0 : ∀ l, kPl (m l) ≠ P0) (a : Fin N ⊕ Fin r)
    (ha : ∀ j, a = Sum.inl j → τ j ≠ i0) : HS P0 n β S r (kPl (ptC K F n τ m p a)) = 0 := by
  classical
  have hne : kPl (ptC K F n τ m p a) ≠ P0 := by
    rcases a with j | l
    · exact hP0 _ (ha j rfl)
    · exact hm0 l
  rw [HS, Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hne), smul_zero]

theorem inj_ptC (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (i0 : Fin n) (hτi : Function.Injective τ)
    (hpm : ∀ k l, k ≠ i0 → kPl (p ≫ prj K F n k) ≠ kPl (m l))
    (hpp : ∀ k k', k ≠ i0 → k' ≠ i0 → k ≠ k' → kPl (p ≫ prj K F n k) ≠ kPl (p ≫ prj K F n k'))
    (hmm : ∀ l l', kPl (m l) = kPl (m l') → l = l') (a b : Fin N ⊕ Fin r)
    (ha : ∀ j, a = Sum.inl j → τ j ≠ i0) (hb : ∀ j, b = Sum.inl j → τ j ≠ i0)
    (e : kPl (ptC K F n τ m p a) = kPl (ptC K F n τ m p b)) : a = b := by
  rcases a with j | l <;> rcases b with j' | l'
  · by_cases hjj : τ j = τ j'
    · rw [hτi hjj]
    · exact absurd e (hpp _ _ (ha j rfl) (hb j' rfl) hjj)
  · exact absurd e (hpm _ l' (ha j rfl))
  · exact absurd e.symm (hpm _ l (hb j' rfl))
  · rw [hmm l l' e]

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

theorem cls_xM {W0 : Places.Divisor K F} {c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (hc3 : ((Multiplicative.toAdd (jacPicEquiv K F c3) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) -
          (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1))
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (genusFK K F)) :
    ((Multiplicative.toAdd (jacPicEquiv K F (p ≫ xM P0 c3)) : Pic0K K F) : PicK K F) =
      clsK K F (W0 + ∑ i, Finsupp.single (kPl (p ≫ prj K F (genusFK K F) i)) 1) -
        (2 * (genusFK K F : ℤ) + (genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) := by
  rw [comp_xM, _root_.map_mul, toAdd_mul, AddSubgroup.coe_add, PhiN_val, toAdd_ofAdd, coe_sum_ajCls, hc3,
    clsK_add]
  module

theorem xM_surj (c3 x : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (genusFK K F), p ≫ xM P0 c3 = x := by
  obtain ⟨p, hp⟩ := eM_surj P0 1 (x⁻¹ * c3)
  refine ⟨p, ?_⟩
  rw [comp_eM, _root_.one_mul] at hp
  have h2 : p ≫ PhiN P0 (genusFK K F) = c3⁻¹ * x := by
    rw [← inv_inv (p ≫ PhiN P0 (genusFK K F)), hp, mul_inv_rev, inv_inv]
  rw [comp_xM, h2, mul_inv_cancel_left]

variable (cK c2 c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)

/-- The closed conditions to avoid on `X1^g`. -/
noncomputable def badM : Unit ⊕ Fin (genusFK K F) ⊕ (Fin (genusFK K F) × Fin (genusFK K F)) →
    Set (PP K F (genusFK K F)).left
  | Sum.inl _ => (xM P0 c3).left ⁻¹' (Ogood P0 cK c2)ᶜ
  | Sum.inr (Sum.inl l) => (prj K F (genusFK K F) l ≫ ajO P0).left ⁻¹' {pt (Jac K F) 1}
  | Sum.inr (Sum.inr ll) => if ll.1 = ll.2 then ∅ else
      ((prj K F (genusFK K F) ll.1 ≫ ajO P0) * (prj K F (genusFK K F) ll.2 ≫ ajO P0)⁻¹).left ⁻¹'
        {pt (Jac K F) 1}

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

/-- The class of `p ≫ ψ_S`: `Σ_{k ∈ blk} ([p_k] - [P0])`. -/
theorem jacPic_psiS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) :
    jacPicEquiv K F (p ≫ psiS P0 n β S) = Multiplicative.ofAdd
      (∑ k ∈ blk n β S, ajCls K F P0 (kPl (p ≫ prj K F n k))) := by
  rw [psiS, comp_finprod, map_prod, ofAdd_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Category.assoc, jacPicEquiv_ajO]

theorem cls_psiS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) :
    ((Multiplicative.toAdd (jacPicEquiv K F (p ≫ psiS P0 n β S)) : Pic0K K F) : PicK K F) =
      clsK K F (∑ k ∈ blk n β S, Finsupp.single (kPl (p ≫ prj K F n k)) (1 : ℤ)) -
        ((blk n β S).card : ℤ) • clsK K F (Finsupp.single P0 1) := by
  rw [jacPic_psiS, toAdd_ofAdd, AddSubmonoidClass.coe_finsetSum]
  simp only [coe_ajCls]
  rw [Finset.sum_sub_distrib, Finset.sum_const, clsK_sum, natCast_zsmul]

/-- **Off `W`, an effective... degree-`g` divisor in the class `[e] + g[P0]` has `ℓ = 1`.** -/
theorem ell_one_of_cls (hg : 0 < genusFK K F) {G : Places.Divisor K F} (hd : G.deg = genusFK K F)
    (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (he : ((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F) =
      clsK K F G - (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1))
    (ha : e.left (IsLocalRing.closedPoint K) ∉ W P0) : ellFK K F G = 1 := by
  obtain ⟨W0, hW⟩ := exists_isCanonicalFK (K := K) (F := F)
  have hk := constField_eq_bot' (K := K) (F := F)
  have hD : (W0 - G + Finsupp.single P0 1).deg = (genusFK K F : ℤ) - 1 := by
    rw [PlacesK.Divisor.deg_add, PlacesK.Divisor.deg_sub, degFK_canonical hk hW, hd,
      deg_single_one (K := K) (F := F) P0]
    ring
  have h0 := ell_zero_of_not_mem_W P0 hg hW e hD (by
    rw [he, show W0 - (W0 - G + Finsupp.single P0 1) = G - Finsupp.single P0 1 by abel,
      clsK_sub (K := K) (F := F), sub_smul, one_smul]
    abel) ha
  have h1 : ellFK K F (W0 - G) = 0 := by
    have := ellFK_mono (K := K) (F := F) (le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one) :
      W0 - G ≤ W0 - G + Finsupp.single P0 1)
    omega
  have hrr := riemannRochFK' hk hW G
  rw [hd, h1] at hrr
  omega

/-- The open of `J` where the trace identity is checked: `x d⁻¹` on the chart and `x ∉ W`. -/
def VJ (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : Set (Jac K F).left :=
  (transl (Jac K F) d⁻¹).left ⁻¹' Set.range (jX0 K F) ∩ (W P0)ᶜ

theorem exists_yR_of_mem_VJ (d e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (he : e.left (IsLocalRing.closedPoint K) ∈ VJ P0 d) :
    ∃ yR : LawRing K F →ₐ[K] K, e.left = Spec.map (CommRingCat.ofHom (yR : LawRing K F →+* K)) ≫ tauX d ∧
      kJ yR * d = e := by
  obtain ⟨yR, hy⟩ := exists_kJ (e * d⁻¹) (by
    rw [← point_comp_transl (Jac K F) e d⁻¹]
    exact he.1)
  have h2 : kJ yR * d = e := by rw [hy, inv_mul_cancel_right]
  exact ⟨yR, by rw [← kJ_transl_left d yR, point_comp_transl, h2], h2⟩

end TrOpen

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

/-- The projections `X1^n ⟶ X1` are surjective. -/
theorem surjective_prj : ∀ (n : ℕ) (k : Fin n), Surjective (prj K F n k).left
  | 0, k => k.elim0
  | n + 1, k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · show Surjective (Fin.lastCases (snd (PP K F n) (X1O K F))
        (fun j => fst (PP K F n) (X1O K F) ≫ prj K F n j) (Fin.last n) : PP K F n ⊗ X1O K F ⟶ X1O K F).left
      rw [Fin.lastCases_last]
      exact surjective_snd_left _ _
    · show Surjective (Fin.lastCases (snd (PP K F n) (X1O K F))
        (fun j => fst (PP K F n) (X1O K F) ≫ prj K F n j) (Fin.castSucc j) : PP K F n ⊗ X1O K F ⟶ X1O K F).left
      rw [Fin.lastCases_castSucc, Over.comp_left]
      have := surjective_fst_left (PP K F n) (X1O K F)
      have := surjective_prj n j
      infer_instance

instance isDominant_prj (n : ℕ) (k : Fin n) : IsDominant (prj K F n k).left := by
  have := surjective_prj (K := K) (F := F) n k
  infer_instance

end GrA

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_PolyG =====
section

/-!
# S4-JacFrob, part PolyG: `ℤ[π] → End(J)` on points, generically

For a map `ψ : J ⟶ J` whose action on the classes of the `K`-points is `πM` (through an additive map `t`
from `Pic⁰`): `cls_piter`, **`cls_polyEnd`** (`F(ψ)` acts as `aeval πM F`), `hom_ext_kpt` (maps `J ⟶ J` agreeing
on `K`-points are equal), `polyEnd_X`, **`polyEnd_mul_of_cls`** (`F G ↦ (FG)(ψ) = G(ψ) ≫ F(ψ)`: the ring map
`ℤ[π] → End(J)`), `polyEnd_eq_one_iff`, **`kerPtsEquiv`** (`Ker F(ψ)(K) ≃ ker (aeval πM F)`),
**`degree_polyEnd_eq_card_ker`** (`deg F(ψ) = #ker (aeval πM F)` when `dψ = 1`, `p ∤ F(0)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {M : Type*} [AddCommGroup M]

/-- **`deg F(ψ) = #ker (aeval πM F)`** for `dψ = 1` and `p ∤ F(0)`. -/
theorem degree_polyEnd_eq_card_ker (ψ : Jac K F ⟶ Jac K F) [IsMonHom ψ] (hπ : IsogDegB.dφ ψ = 1)
    (p : ℕ) [CharP K p] (e : Pic0K K F ≃+ M) (πM : Module.End ℤ M)
    (hψ : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F,
      e (Multiplicative.toAdd (jacPicEquiv K F (a ≫ ψ))) = πM (e (Multiplicative.toAdd (jacPicEquiv K F a))))
    (P : ℤ[X]) (hp : ¬ (p : ℤ) ∣ P.coeff 0) :
    IsogDegA.degree (IsogDegB.polyEnd ψ P).left = Nat.card (LinearMap.ker (aeval πM P)) := by
  rw [IsogDegB.degree_polyEnd ψ hπ p P hp]
  exact Nat.card_congr (kerPtsEquiv ψ e πM hψ P)

end Gen

end RamanujanPetersson.JacFrob


end


