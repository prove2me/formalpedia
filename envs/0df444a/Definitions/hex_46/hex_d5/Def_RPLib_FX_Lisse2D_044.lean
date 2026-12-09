-- Prove2me | Definitions.hex_46.hex_d5.Def_RPLib_FX_Lisse2D_044
-- name    : RPLib_FX_Lisse2D_044
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:12:36.054536+00:00
-- url     : https://prove2.me/theorems/46d58912-58b2-5eee-805d-b1d02c39c4c7
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 044
-- statement:
--   File 044 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--   * `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
--   * `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
--   * `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
--   * `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
--   * `S4.Def_RP_IsogDegB_DomB`: S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)
--   * `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
--   * `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
--   * `S4.Def_RP_ThetaCube_Zero`: S4-ThetaCube, T8z: the input `hzero` of DegPoly for the theta divisor
--   * `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
--   * `S4.Def_RP_ThetaCube_Line`: S4-ThetaCube, file Line (D-A, part LT1): the curve test for Weil divisors
--   * `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
--   * `S4.Def_RP_ThetaCube_Surj`: S4-ThetaCube, file Surj (D-C2): a surjection from `X1^n` detects Weil divisors by lines
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--   * `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
--   * `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
--   * `S4.Def_RP_EtLpsi_BrPt`: S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point
--   * `S4.Def_RP_GOS_A_Hilb`: S4-GOS-A, part 6: Hilbert's different formula
--   * `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
--   * `S4.Def_RP_GOS_B_Inv`: S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_0f.hex_cb.Def_RPLib_FX_Lisse2D_031
import Definitions.hex_1d.hex_70.Def_RPLib_FX_Lisse2D_032
import Definitions.hex_35.hex_88.Def_RPLib_FX_Lisse2D_034
import Definitions.hex_04.hex_12.Def_RPLib_FX_Lisse2D_035
import Definitions.hex_11.hex_98.Def_RPLib_FX_Lisse2D_036
import Definitions.hex_95.hex_e5.Def_RPLib_FX_Lisse2D_037
import Definitions.hex_ac.hex_34.Def_RPLib_FX_Lisse2D_038

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 044

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
* `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacComplete_PicH`: The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)
* `S4.Def_RP_JacDivisors_L`: S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
* `S4.Def_RP_ThetaSquare_CPull`: S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)
* `S4.Def_RP_IsogDegA`: S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)
* `S4.Def_RP_IsogDegB_DomB`: S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)
* `S4.Def_RP_ThetaSquare_CPullOpen`: S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)
* `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
* `S4.Def_RP_ThetaCube_Zero`: S4-ThetaCube, T8z: the input `hzero` of DegPoly for the theta divisor
* `S4.Def_RP_ThetaCube_Cube`: S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples
* `S4.Def_RP_ThetaCube_Line`: S4-ThetaCube, file Line (D-A, part LT1): the curve test for Weil divisors
* `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
* `S4.Def_RP_ThetaCube_Surj`: S4-ThetaCube, file Surj (D-C2): a surjection from `X1^n` detects Weil divisors by lines
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
* `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
* `S4.Def_RP_EtCompact_RelBd`: S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2
* `S4.Def_RP_EtLpsi_BrPt`: S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point
* `S4.Def_RP_GOS_A_Hilb`: S4-GOS-A, part 6: Hilbert's different formula
* `S4.Def_RP_Swan_GlobPc`: S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place
* `S4.Def_RP_GOS_B_Inv`: S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order
-/

set_option autoImplicit false

-- ===== S3.RR_A =====
section

/-!
# Riemann-Roch, part A: the abstract repartition (adele) calculus

Weil's proof of Riemann-Roch (Stichtenoth, *Algebraic Function Fields and Codes*, ch. 1) with
repartitions whose entries lie in `F` itself (no completions).  Everything here is ABSTRACT:
a field `F` over a finite field `Fq` with a family `v : ι → Valuation F ℤᵐ⁰` of valuations
(the places) and degrees `deg : ι → ℕ`.  The axioms used are collected in `Data.Axioms`;
part C discharges them for function fields (`RamanujanPetersson.Places`).

All index bookkeeping is done with `AddSubgroup.relIndex` (unconditionally multiplicative,
`0` encodes an infinite index) and converted to `Module.finrank` only for `L(D)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

/-! ### Group-theoretic index lemmas -/

section Index

end Index

/-! ### Exponential helpers -/

/-! ### Abstract data -/

namespace Data

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! #### Divisors -/

/-! #### Balls, adeles and Riemann-Roch spaces -/

/-! #### Divisors of functions -/

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

variable [Fintype Fq]

variable {d}

theorem finite_LD (hd : d.Axioms0) (D : ι →₀ ℤ) : Finite (d.LD D) := by
  have := hd.finite_L0
  have h1 : (0 : ι →₀ ℤ) ≤ D ⊔ 0 := le_sup_right
  have h2 : D ≤ D ⊔ 0 := le_sup_left
  have hne : rI (d.LD 0) (d.LD (D ⊔ 0)) ≠ 0 := by
    intro h0
    have := rI_LD_mul hd h1
    rw [h0, zero_mul] at this
    exact absurd this.symm (pow_ne_zero _ Fintype.card_ne_zero)
  have hc : Nat.card (d.LD (D ⊔ 0)) ≠ 0 := by
    rw [← card_LD_mul h1]
    exact mul_ne_zero Nat.card_pos.ne' hne
  have : Finite (d.LD (D ⊔ 0)) := Nat.finite_of_card_ne_zero hc
  exact Finite.of_injective (Submodule.inclusion (d.LD_mono h2)) (Submodule.inclusion_injective _)

end Data

end RamanujanPetersson.RR


end

-- ===== S3.SB_Upper =====
section

/-!
# S3-ZetaSB, D1: the Galois-twist upper bound

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`) and `F` with full constant field `Fq`:
* `exists_lift_tower` (U1): Frobenius-fixed points of `R` lift to `S` for a tower `R0 → R → S` with `S` free of
  finite rank over `R0`;
* `piInfR_mem`, `Cinf` (U2): every place over `x = ∞` contains `1/x`, so these places are finite in number;
  `Cinf` is the sum of their degrees;
* `numPoints_le_fixed_add` (U3): `N_m(F) ≤ #{w : Rfin F → L, Frob^m-fixed} + Cinf`;
* `card_Hs_eq` (U4): `|Gal(E/F)| = ℓ0 · |Gal(E/F) ⊓ ker constRes|`;
* `sum_twisted_H_eq` (U5): `Σ_{h ∈ Gal(E/F)} N(h) = |Gal(E/F)| · #{w fixed}`;
* `upper_bound_core` (U6): `N_m(F) ≤ q ^ m + (2 g_E + 1) q ^ (m/2) + Cinf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem piInfR_ne_zero : piInfR Fq F ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (Places.Oinf Fq) (Places.Rinf Fq F)),
    (Places.algebraMap_Oinf_Rinf_injective Fq F).eq_iff]
  exact Places.piInf_ne_zero Fq

variable (Fq F) in
theorem finite_infPlaces :
    {P : HeightOneSpectrum (Places.Rinf Fq F) | P.asIdeal ∣ Ideal.span {piInfR Fq F}}.Finite :=
  Ideal.finite_factors (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact piInfR_ne_zero)

variable (Fq F) in
/-- `C_∞`: the total degree of the places over `x = ∞`. -/
noncomputable def Cinf : ℕ := ∑ P ∈ (finite_infPlaces Fq F).toFinset, Places.deg Fq P

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_EtCompact_PtSec =====
section

/-!
# S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points

`Y` locally noetherian and quasi-compact, `S` a finite set of closed points with trivial `Gal`, `Q` with zero stalks
off `S`:
* `h0Pt Q S : H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` (the stalk values `α_s̄(1)`); `h0Pt_injective`;
* `sc_homEquiv`: `c(1)` over the terminal object is the adjunct of `c`; `h0Eval_ofSec`: the map attached to a global
  section `q` has stalk value the germ of `q`;
* **`h0Pt_surjective`** (sections with prescribed germs, `Cech.exists_ux_eq`), **`h0PtEquiv`**;
* on `P¹`: **`P1.h0BdEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} Q_s̄` for the boundary sheaf `Q = coker(j_! G → j_* G)` of a
  nonempty open `j : U ⟶ P¹` with finite complement `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact Cech Supp

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- **The stalk value of `ofSec q` is the germ of `q`.** -/
theorem h0Eval_ofSec {F : EtSh Λ Y} (q : F.obj.obj (op (etId Y))) (y : Y) :
    h0Eval Λ F y (Abelian.Ext.addEquiv₀.symm (ofSec q)) =
      ((geomPtAt y).point.toPresheafFiber (etId Y) (geomPtAt y).top F.obj).hom q := by
  rw [h0Eval_apply, AddEquiv.apply_symm_apply, stalk_sc (ofSec q) y (etId Y) (geomPtAt y).top, sc_ofSec]

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact BdSeq PtSec

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

variable {x0 G}

variable (x0 G)

variable {x0 G} {b : (geomPtAt x0).point.fiber.obj V} {m : stalk Λ G x0}

/-- **A section with germ `m` at `b`**, for `m` fixed by the stabilizer of `b`. -/
theorem exists_sec_orb (hgen : ∀ O : Set X, IsOpen O → O.Nonempty → x0 ∈ O) (hG : IsLocConst Λ G)
    (hch : FullAbs.HChart x0 G)
    (hst : ∀ σ : Gal x0, (galAct x0 σ).app V b = b → galRep Λ G x0 σ m = m) :
    ∃ y : G.obj.obj (op V), ((geomPtAt x0).point.toPresheafFiber V b G.obj).hom y = m := by
  obtain ⟨y, hy⟩ := exists_sec hgen hG hch (orbFun_equi hst)
  exact ⟨y, (hy b).trans (orbFun_self hst)⟩

end RamanujanPetersson.EtCompact.RelFull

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

end Generic

section Levels

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]

/-! ### Inclusions `F_n → F_N` -/

theorem algebraMap_FF_L {N M : ℕ} [Fact (N ∣ M)] (l : Lc Fq Ω N) :
    algebraMap (Fc Fq F Ω N) (Fc Fq F Ω M) (algebraMap (Lc Fq Ω N) (Fc Fq F Ω N) l) =
      algebraMap (Lc Fq Ω M) (Fc Fq F Ω M) (algebraMap (Lc Fq Ω N) (Lc Fq Ω M) l) :=
  (IsScalarTower.algebraMap_apply (Lc Fq Ω N) (Fc Fq F Ω N) (Fc Fq F Ω M) l).symm.trans
    (IsScalarTower.algebraMap_apply (Lc Fq Ω N) (Lc Fq Ω M) (Fc Fq F Ω M) l)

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

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}

theorem ptSet_symPt (a : Fin n → (B →ₐ[k] k)) : ptSet (symPt a) = Finset.univ.image a :=
  image_eq_of_symPt_eq _ _ (symPt_liftTuple _)

end Pts

section Morph

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B]
  {R : Type*} [CommRing R] [Algebra k R] [IsReduced R] [Algebra.FiniteType k R]

open Classical in
theorem ptSet_padPt {n r d : ℕ} (φ : SymRing k B n →ₐ[k] R) (c : Fin r → (B →ₐ[k] k)) (hd : n + r = d)
    (x : R →ₐ[k] k) : ptSet (padPt φ c hd x) = ptSet (x.comp φ) ∪ Finset.univ.image c := by
  rw [padPt, ptSet_symPt, image_cast_append _ _ hd]
  rfl

open Classical in
theorem ptSet_sumPt {n m : ℕ} (φ : SymRing k B n →ₐ[k] R) (ψ : SymRing k B m →ₐ[k] R) (x : R →ₐ[k] k) :
    ptSet (sumPt φ ψ x) = ptSet (x.comp φ) ∪ ptSet (x.comp ψ) := by
  rw [sumPt, ptSet_symPt, image_append]
  rfl

end Morph

section Uniq

namespace NuData

end NuData

end Uniq

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_PicH =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicH` (L20, abstract half)

For a strict group chunk `C` with commutative group `H` and a function `ψ : X → A` to an additive group that is
additive for the chunk law at closed points (`ChunkAdd C ψ`):
* `lam_add`: `ψ (λ_a z) = ψ a + ψ z`; `add_eq_of_lamB`: `λ_a λ_b = λ_c λ_d → ψ a + ψ b = ψ c + ψ d`;
* `Phi ψ σ = ψ y - ψ x` for any closed `x`, `y` with `σ x = y` (`Phi_spec`); `Phi_mul`, `Phi_lamB`;
* `PhiHom : C.H →* Multiplicative A`; `PhiHom_injective` when `ψ` is rigid at the outputs of the law.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section PicH

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

variable {C : StrictChunk (X ↘ Spec (.of k))} {A : Type*} [AddCommGroup A] {ψ : X → A}

lemma Phi_spec (hψ : ChunkAdd C ψ) (hcomm : ∀ σ τ : C.H, σ * τ = τ * σ) (σ : Bir k X) (hσ : σ ∈ C.H)
    {x y : X} (hx : IsClosed {x}) (hy : IsClosed {y}) (h : Takes σ x y) : Phi ψ σ = ψ y - ψ x := by
  obtain ⟨h1, h2, h3⟩ := (exists_takes σ).choose_spec.choose_spec
  exact takes_sub_eq hψ hcomm σ hσ h1 h2 hx hy h3 h

lemma eq_one_of_Phi (hψ : ChunkAdd C ψ) (hcomm : ∀ σ τ : C.H, σ * τ = τ * σ) (hrig : ChunkRigid C ψ)
    (σ : Bir k X) (hσ : σ ∈ C.H) (h0 : Phi ψ σ = 0) : σ = 1 := by
  obtain ⟨a, ha⟩ := exists_closedPoint (X := X) k
  haveI := pi_isDominant (C.lam a ha)
  haveI := pi_isOver _ (C.lam_isOver a ha)
  obtain ⟨z, hz, hzc⟩ := exists_closed_in k ((C.lam a ha).toPartialMap.comp (rep σ)).domain
    ((C.lam a ha).toPartialMap.comp (rep σ)).dense_domain.nonempty
  obtain ⟨h1, h2⟩ := (mem_comp_domain _ _).1 hz
  have hx := isClosed_hom_apply (k := k) (C.lam a ha).toPartialMap z h1 hzc
  have hy := isClosed_hom_apply (k := k) (rep σ) _ h2 hx
  have t := takes_self σ _ h2
  rw [Phi_spec hψ hcomm σ hσ hx hy t, sub_eq_zero] at h0
  have e := hrig a ha z h1 hzc _ hy h0
  have e1 := C.RC_fwd σ hσ _ hx _ hy t
  exact mul_right_cancel (e1.trans ((lamB_congr C hy hx e).trans (one_mul _).symm))

end PicH

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacDivisors_L =====
section

/-!
# S4-JacDivisors L (O13: pull-back of Weil divisors along dominant morphisms)
For a dominant morphism `φ : X ⟶ Y` of integral locally Noetherian schemes with `Y` locally factorial,
a Weil divisor `D` on `Y` is locally `div f` (file K); `φ^* D` is locally `div (φ^* f)`.
* `ffMap_algebraMap`: `φ^*` on `K(Y)` restricts to the stalk maps.
* `exists_isUnit_of_ord_eq_zero`: `div g = 0` near a factorial point makes `g` a unit of the stalk.
* `pullback φ D`, `pullback_eq_div_of`, `pullback_div`, `pullback_add`, `pullback_neg`, `pullback_sub`,
  `pullback_mem_weilDivisors`, `pullback_linEquiv`, `pullback_id`, `pullback_comp` (translates are the case of
  automorphisms).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.IsogDegA

universe u

section

end

section

end

section

end

section

end

section
variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y] (φ : X ⟶ Y) [IsDominant φ]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

lemma ord_ffMap_locEq {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) {f : Y.functionField}
    (hf : f ≠ 0) {V : Set Y} (hV : IsOpen V) (hDV : ∀ w ∈ V, D w = div Y f w) {x : X} (hx : φ x ∈ V) :
    Scheme.ord ((ffMap φ).hom (locEq D (φ x))) x = Scheme.ord ((ffMap φ).hom f) x := by
  obtain ⟨hg, V', hV', hxV', hDV'⟩ := isLocEq_locEq hD (φ x)
  exact ord_ffMap_eq φ x hg hf (hV'.inter hV) ⟨hxV', hx⟩
    fun w hw => (hDV' w hw.1).symm.trans (hDV w hw.2)

lemma locallyFinite_pullback {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (x₀ : X) :
    ∃ t ∈ 𝓝 x₀, (t ∩ Function.support
      (fun x => Scheme.ord ((ffMap φ).hom (locEq D (φ x))) x)).Finite := by
  obtain ⟨hf, V, hV, hx₀, hDV⟩ := isLocEq_locEq hD (φ x₀)
  obtain ⟨t, ht, hfin⟩ := locallyFinite_ord ((ffMap φ).hom (locEq D (φ x₀))) x₀
  refine ⟨t ∩ φ ⁻¹' V, Filter.inter_mem ht ((hV.preimage φ.continuous).mem_nhds hx₀),
    hfin.subset ?_⟩
  rintro x ⟨⟨hxt, hxV⟩, hx⟩
  refine ⟨hxt, ?_⟩
  rw [Function.mem_support, ord_ffMap_locEq φ hD hf hV hDV hxV] at hx
  exact hx

open Classical in
/-- The pull-back `φ^* D` of a Weil divisor (junk `0` for cycles that are not Weil divisors). -/
noncomputable def pullback (D : AlgebraicCycle Y ℤ) : AlgebraicCycle X ℤ :=
  if hD : D ∈ weilDivisors Y then
    { toFun := fun x => Scheme.ord ((ffMap φ).hom (locEq D (φ x))) x
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' := fun x _ => locallyFinite_pullback φ hD x }
  else 0

lemma pullback_apply {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (x : X) :
    pullback φ D x = Scheme.ord ((ffMap φ).hom (locEq D (φ x))) x := by
  rw [pullback, dif_pos hD]
  rfl

/-- Pull-back through any local equation. -/
lemma pullback_eq_div_of {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) {f : Y.functionField}
    (hf : f ≠ 0) {V : Set Y} (hV : IsOpen V) (hDV : ∀ w ∈ V, D w = div Y f w) {x : X} (hx : φ x ∈ V) :
    pullback φ D x = div X ((ffMap φ).hom f) x := by
  rw [pullback_apply φ hD, div_apply, ord_ffMap_locEq φ hD hf hV hDV hx]

lemma pullback_div {f : Y.functionField} (hf : f ≠ 0) :
    pullback φ (div Y f) = div X ((ffMap φ).hom f) := by
  ext x
  exact pullback_eq_div_of φ (div_mem_weilDivisors f) hf isOpen_univ (fun _ _ => rfl) trivial

lemma pullback_mem_weilDivisors (D : AlgebraicCycle Y ℤ) : pullback φ D ∈ weilDivisors X := by
  by_cases hD : D ∈ weilDivisors Y
  · intro x hx
    rw [pullback_apply φ hD] at hx
    by_contra h
    exact hx (Scheme.ord_eq_zero_of_coheight_neq_one h _)
  · rw [pullback, dif_neg hD]
    exact (weilDivisors X).zero_mem

lemma pullback_add {D E : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hE : E ∈ weilDivisors Y) :
    pullback φ (D + E) = pullback φ D + pullback φ E := by
  ext x
  obtain ⟨hf, V, hV, hxV, hDV⟩ := isLocEq_locEq hD (φ x)
  obtain ⟨hg, V', hV', hxV', hEV'⟩ := isLocEq_locEq hE (φ x)
  have hDE : ∀ w ∈ V ∩ V', (D + E) w = div Y (locEq D (φ x) * locEq E (φ x)) w := by
    intro w hw
    rw [div_mul hf hg, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hDV w hw.1, hEV' w hw.2]
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    pullback_eq_div_of φ ((weilDivisors Y).add_mem hD hE) (mul_ne_zero hf hg) (hV.inter hV') hDE
      ⟨hxV, hxV'⟩, pullback_eq_div_of φ hD hf hV hDV hxV, pullback_eq_div_of φ hE hg hV' hEV' hxV',
    map_mul, div_mul (ffMap_ne_zero φ hf) (ffMap_ne_zero φ hg),
    Function.locallyFinsuppWithin.coe_add, Pi.add_apply]

lemma pullback_zero : pullback φ (0 : AlgebraicCycle Y ℤ) = 0 := by
  have h := pullback_add φ (weilDivisors Y).zero_mem (weilDivisors Y).zero_mem
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

lemma pullback_neg {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) :
    pullback φ (-D) = -pullback φ D := by
  have h := pullback_add φ hD ((weilDivisors Y).neg_mem hD)
  rw [add_neg_cancel, pullback_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma pullback_sub {D E : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hE : E ∈ weilDivisors Y) :
    pullback φ (D - E) = pullback φ D - pullback φ E := by
  rw [sub_eq_add_neg, pullback_add φ hD ((weilDivisors Y).neg_mem hE), pullback_neg φ hE,
    sub_eq_add_neg]

end

section

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_ThetaSquare_CPull =====
section

/-!
# S4-ThetaSquare, file CPull: pulling Weil divisors back along non-dominant morphisms (T4a)

For `f : C ⟶ Y` between integral locally Noetherian schemes, `Y` locally factorial, and a Weil divisor `D` on `Y`
whose support avoids `ξ = f (η_C)` (`Avoid f D`), the local equations of `D` are units at `ξ`, so they pull back to
`K(C)` through the stalk map at `η_C`; `cpull f D` is the cycle `x ↦ ord_x (f^* (locEq D (f x)))`.
* `fpull f`: rational functions regular at `ξ` pulled back to `K(C)`; `fpull_algebraMap_at`: on `O_{Y, f x}` it is
  the stalk map at `x`.
* `cpull`, `cpull_apply`, `cpull_eq_of` (any local equation), `cpull_add`, `cpull_div`, `cpull_eq_zero_of` (off the
  support), `cpull_nonneg` and `cpull_pos` (effective divisors), `cpull_comp` (`f ≫ φ` with `φ` dominant).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaSquare

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.JacDivisors
  RamanujanPetersson.IsogDegA

universe u

section

end

section

end

section
variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

lemma ord_fpull_locEq {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) {x : C}
    {g : Y.functionField} (hg : IsLocEq D (f x) g) :
    Scheme.ord (fpull f (locEq D (f x))) x = Scheme.ord (fpull f g) x :=
  ord_fpull_eq_of f hA (isLocEq_locEq hD (f x)) hg

lemma locallyFinite_cpull {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) (x₀ : C) :
    ∃ t ∈ 𝓝 x₀, (t ∩ Function.support
      (fun x => Scheme.ord (fpull f (locEq D (f x))) x)).Finite := by
  obtain ⟨hf, V, hV, hx₀, hDV⟩ := isLocEq_locEq hD (f x₀)
  obtain ⟨t, ht, hfin⟩ := locallyFinite_ord (fpull f (locEq D (f x₀))) x₀
  refine ⟨t ∩ f ⁻¹' V, Filter.inter_mem ht ((hV.preimage f.continuous).mem_nhds hx₀),
    hfin.subset ?_⟩
  rintro x ⟨⟨hxt, hxV⟩, hx⟩
  refine ⟨hxt, ?_⟩
  rw [Function.mem_support, ord_fpull_locEq f hD hA ⟨hf, V, hV, hxV, hDV⟩] at hx
  exact hx

open Classical in
/-- The pull-back `f^* D` of a Weil divisor whose support avoids `f (η_C)` (junk `0` otherwise). -/
noncomputable def cpull (D : AlgebraicCycle Y ℤ) : AlgebraicCycle C ℤ :=
  if hD : D ∈ weilDivisors Y ∧ Avoid f D then
    { toFun := fun x => Scheme.ord (fpull f (locEq D (f x))) x
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' := fun x _ => locallyFinite_cpull f hD.1 hD.2 x }
  else 0

lemma cpull_apply {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) (x : C) :
    cpull f D x = Scheme.ord (fpull f (locEq D (f x))) x := by
  rw [cpull, dif_pos ⟨hD, hA⟩]
  rfl

/-- `cpull` through any local equation. -/
lemma cpull_eq_of {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) {x : C}
    {g : Y.functionField} (hg : IsLocEq D (f x) g) : cpull f D x = Scheme.ord (fpull f g) x := by
  rw [cpull_apply f hD hA, ord_fpull_locEq f hD hA hg]

lemma cpull_eq_zero_of {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) {x : C}
    {V : Set Y} (hV : IsOpen V) (hxV : f x ∈ V) (h0 : ∀ w ∈ V, D w = 0) : cpull f D x = 0 := by
  rw [cpull_eq_of f hD hA (g := 1) ⟨one_ne_zero, V, hV, hxV, fun w hw => by
    rw [h0 w hw, JacDivisors.div_one]; rfl⟩, fpull_one]
  change div C 1 x = 0
  rw [JacDivisors.div_one]
  rfl

lemma cpull_add {D E : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hE : E ∈ weilDivisors Y)
    (hAD : Avoid f D) (hAE : Avoid f E) : cpull f (D + E) = cpull f D + cpull f E := by
  ext x
  obtain ⟨hg, V, hV, hxV, hDV⟩ := isLocEq_locEq hD (f x)
  obtain ⟨hh, V', hV', hxV', hEV'⟩ := isLocEq_locEq hE (f x)
  obtain ⟨ug, hug, hg'⟩ := exists_unit_of_isLocEq f hAD (isLocEq_locEq hD (f x))
  obtain ⟨uh, huh, hh'⟩ := exists_unit_of_isLocEq f hAE (isLocEq_locEq hE (f x))
  have hDE : IsLocEq (D + E) (f x) (locEq D (f x) * locEq E (f x)) := by
    refine ⟨mul_ne_zero hg hh, V ∩ V', hV.inter hV', ⟨hxV, hxV'⟩, fun w hw => ?_⟩
    rw [div_mul hg hh, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hDV w hw.1, hEV' w hw.2]
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    cpull_eq_of f ((weilDivisors Y).add_mem hD hE) (avoid_add f hAD hAE) hDE,
    cpull_apply f hD hAD, cpull_apply f hE hAE, ← hg', ← hh', fpull_mul,
    Scheme.ord_mul (fpull_ne_zero f hug) (fpull_ne_zero f huh)]

/-- The pull-back of a principal divisor. -/
lemma cpull_div {g : Y.functionField} (hg : g ≠ 0) (hA : Avoid f (div Y g)) :
    cpull f (div Y g) = div C (fpull f g) := by
  ext x
  rw [cpull_eq_of f (div_mem_weilDivisors g) hA ⟨hg, Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩,
    div_apply]

lemma cpull_nonneg {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) (x : C)
    (h : ∀ z : Y, z ⤳ f x → coheight z = 1 → 0 ≤ D z) : 0 ≤ cpull f D x := by
  obtain ⟨a, ha⟩ := exists_stalk_of_nonneg hD (f x) h
  rw [cpull_apply f hD hA, ← ha, fpull_algebraMap_at]
  by_cases hx : coheight x = 1
  · exact ord_algebraMap_nonneg hx _
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hx]

lemma cpull_pos {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) {x : C}
    (hx : coheight x = 1) (h : ∀ z : Y, z ⤳ f x → coheight z = 1 → 0 ≤ D z) {z₀ : Y}
    (hz₀ : z₀ ⤳ f x) (hpos : 0 < D z₀) : 0 < cpull f D x := by
  obtain ⟨a, ha⟩ := exists_stalk_of_nonneg hD (f x) h
  obtain ⟨hg0, V, hV, hxV, hDV⟩ := isLocEq_locEq hD (f x)
  obtain ⟨ug, hug, hg'⟩ := exists_unit_of_isLocEq f hA (isLocEq_locEq hD (f x))
  have hna : ¬ IsUnit a := by
    intro hu
    have h1 : D z₀ = 0 := by
      rw [hDV z₀ (hz₀.mem_open hV hxV), div_apply, ← ha,
        ← algebraMap_stalkSpecializes hz₀ a]
      exact ord_algebraMap_isUnit z₀ (hu.map _)
    omega
  have hne : (f.stalkMap x).hom a ≠ 0 := by
    intro h0
    have := fpull_ne_zero f hug
    rw [hg', ← ha, fpull_algebraMap_at, h0, map_zero] at this
    exact this rfl
  have hmem : (f.stalkMap x).hom a ∈ maximalIdeal (C.presheaf.stalk x) :=
    (mem_maximalIdeal _).mpr fun hu => hna (isUnit_of_map_unit (f.stalkMap x).hom a hu)
  rw [cpull_apply f hD hA, ← ha, fpull_algebraMap_at]
  exact ord_algebraMap_stalk_pos hx hne hmem

end

section
variable {C Y Z : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [IsIntegral Z] [IsLocallyNoetherian Z]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
  [∀ z : Z, UniqueFactorizationMonoid (Z.presheaf.stalk z)] (f : C ⟶ Y) (φ : Y ⟶ Z) [IsDominant φ]

lemma avoid_pullback {D : AlgebraicCycle Z ℤ} (hD : D ∈ weilDivisors Z) (hA : Avoid (f ≫ φ) D) :
    Avoid f (pullback φ D) := by
  obtain ⟨V, hV, hξ, h0⟩ := hA
  refine ⟨φ ⁻¹' V, hV.preimage φ.continuous, hξ, fun w hw => ?_⟩
  rw [pullback_eq_div_of φ hD one_ne_zero hV (fun w' hw' => by rw [h0 w' hw', JacDivisors.div_one]; rfl) hw,
    map_one, JacDivisors.div_one]
  rfl

/-- Pull-back along `f ≫ φ` is pull-back along `φ` (dominant) and then along `f`. -/
lemma cpull_comp {D : AlgebraicCycle Z ℤ} (hD : D ∈ weilDivisors Z) (hA : Avoid (f ≫ φ) D) :
    cpull (f ≫ φ) D = cpull f (pullback φ D) := by
  ext x
  obtain ⟨hg, V, hV, hxV, hDV⟩ := isLocEq_locEq hD (φ (f x))
  have hloc : IsLocEq D ((f ≫ φ) x) (locEq D (φ (f x))) := ⟨hg, V, hV, hxV, hDV⟩
  obtain ⟨ug, -, hg'⟩ := exists_unit_of_isLocEq (f ≫ φ) hA hloc
  have hloc' : IsLocEq (pullback φ D) (f x) ((ffMap φ).hom (locEq D (φ (f x)))) :=
    ⟨ffMap_ne_zero φ hg, φ ⁻¹' V, hV.preimage φ.continuous, hxV,
      fun w hw => pullback_eq_div_of φ hD hg hV hDV hw⟩
  rw [cpull_eq_of (f ≫ φ) hD hA hloc,
    cpull_eq_of f (pullback_mem_weilDivisors φ D) (avoid_pullback f φ hD hA) hloc', ← hg']
  exact congrArg (fun t => Scheme.ord t x) (fpull_ffMap f φ ug).symm

end

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_IsogDegA =====
section

/-!
# S4-IsogDegA: isogeny degree of an abelian variety (lemmas L24-L26 of S4_COREB_ROUTE.md §3)

`A : Over (Spec k)` a proper integral group scheme over an algebraically closed field `k`
(an abelian variety), `φ : A ⟶ A` a homomorphism.
* L24: `degree φ = [K(A) : φ^* K(A)]` if `φ` is dominant, `0` otherwise; it is multiplicative;
  a dominant `φ` is finite and surjective.
* L25: `degree φ = sepdeg * insepdeg`, `insepdeg` a power of the exponential characteristic.
* L26: `sepdeg = #Ker φ (k)`, where `Ker φ (k) = {c : 𝟙_ ⟶ A // c ≫ φ = 1}`; every fibre over a
  closed point has `#Ker φ (k)` points (translations).
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Topology MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IsogDegA

section Variety

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

variable (φ : A ⟶ A) [IsMonHom φ]

variable [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left]

/-- **L26.** `#Ker φ (k) = [K(A) : φ^* K(A)]_s`, and every closed fibre has `#Ker φ (k)` points. -/
theorem card_kerPts [IsDominant φ.left] :
    Finite (kerPts A φ) ∧
      Nat.card (kerPts A φ) = @Field.finSepDegree _ _ _ _ (ffAlgebra φ.left) ∧
      ∀ y : A.left, IsClosed ({y} : Set A.left) →
        Nat.card (φ.left ⁻¹' {y}) = Nat.card (kerPts A φ) := by
  obtain ⟨y, hy, hF, hC⟩ := exists_closed_card_fiber A φ
  let e := (kerEquivFiber A φ).trans (fiberEquivFiber A φ y hy)
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans hC, fun y' hy' ↦
    (Nat.card_congr ((kerEquivFiber A φ).trans (fiberEquivFiber A φ y' hy'))).symm⟩

end Variety

end RamanujanPetersson.IsogDegA


end

-- ===== S4.Def_RP_IsogDegB_DomB =====
section

/-!
# S4-IsogDegB, file DomB: finite kernel ⇔ dominant ⇔ deg ≠ 0 (O4, part 2)

`Ker φ(k)` finite ⇒ the fibre `φ⁻¹{e}` is finite (it is closed, and in the Jacobson space `A` its
closed points, which are the kernel points, are dense) ⇒ `φ` is quasi-finite at `e`
(the fibre scheme is finite, hence discrete) ⇒ `φ` is dominant (DomA).
Conversely a dominant `φ` has a finite kernel (IsogDegA, L26), and `deg φ = 0` iff `φ` is not dominant.
-/

set_option autoImplicit false

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory
  TopologicalSpace

namespace RamanujanPetersson.IsogDegB

open RamanujanPetersson.IsogDegA

universe u

section Variety

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- **Finite kernel ⇔ dominant.** -/
theorem isDominant_iff_finite_ker (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    [IsIntegral A.left] : IsDominant φ.left ↔ Finite (kerPts A φ) :=
  ⟨fun _ ↦ (card_kerPts A φ).1, isDominant_of_finite_ker φ⟩

/-- **deg φ = 0 ⇔ Ker φ(k) infinite** (the `deg_eq_zero_iff` field of `DegreeData`). -/
theorem degree_eq_zero_iff (φ : A ⟶ A) [IsMonHom φ] [IsAlgClosed k] [IsProper A.hom]
    [IsIntegral A.left] : degree φ.left = 0 ↔ Infinite (kerPts A φ) := by
  rw [← not_finite_iff_infinite, ← isDominant_iff_finite_ker φ]
  constructor
  · intro h0 hd
    rw [(isogDeg_L24 A φ).1] at h0
    exact finrank_ne_zero_of_finite (hKL := ffAlgebra φ.left) (hfin := ffMap_finite A φ) h0
  · exact isogDeg_L24_zero A φ

end Variety

end RamanujanPetersson.IsogDegB


end

-- ===== S4.Def_RP_ThetaSquare_CPullOpen =====
section

/-!
# S4-ThetaSquare, file CPullOpen: `cpull` along open immersions, and monotonicity (F4)

* `ringOrd_ringEquiv`: `Ring.ord` is invariant under ring isomorphisms.
* `ord_algebraMap_stalkMap`, `ord_ffMap_openImm`: an open immersion `ι` keeps orders of vanishing
  (`ord_x (ι^* h) = ord_{ι x} h`).
* `fpull_comp_left`, `avoid_comp_left`, **`cpull_comp_openImm`**: `cpull (ι ≫ f) D x = cpull f D (ι x)`.
* `isDominant_openImm`; `cpull_mono` (`D ≤ E` near `f x`) and `cpull_le_ord` (`D ≤ div g` near `f x`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RamanujanPetersson.ThetaSquare

open AlgebraicGeometry CategoryTheory Order Topology IsLocalRing RamanujanPetersson.JacDivisors
  RamanujanPetersson.IsogDegA

universe u

section
variable {U C : Scheme.{u}} [IsIntegral U] [IsLocallyNoetherian U] [IsIntegral C] [IsLocallyNoetherian C]
  (ι : U ⟶ C) [IsOpenImmersion ι]

variable [IsDominant ι]

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] (f : C ⟶ Y)

variable [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

/-- **Pull-back along `ι ≫ f` (`ι` an open immersion) is pull-back along `f` read on `U`.** -/
lemma cpull_comp_openImm {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) (x : U) :
    cpull (ι ≫ f) D x = cpull f D (ι x) := by
  have hloc : IsLocEq D ((ι ≫ f) x) (locEq D (f (ι x))) := isLocEq_locEq hD (f (ι x))
  obtain ⟨w, -, hw⟩ := exists_unit_of_isLocEq f hA (isLocEq_locEq hD (f (ι x)))
  rw [cpull_eq_of (ι ≫ f) hD (avoid_comp_left ι f hA) hloc, cpull_apply f hD hA, ← hw,
    fpull_comp_left, ord_ffMap_openImm]

end

section
variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

/-- **Monotonicity**: `D ≤ E` near `f x` gives `cpull f D x ≤ cpull f E x`. -/
lemma cpull_mono {D E : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hE : E ∈ weilDivisors Y)
    (hAD : Avoid f D) (hAE : Avoid f E) (x : C) (h : ∀ z : Y, z ⤳ f x → coheight z = 1 → D z ≤ E z) :
    cpull f D x ≤ cpull f E x := by
  have hED : E - D ∈ weilDivisors Y := (weilDivisors Y).sub_mem hE hD
  have hAED : Avoid f (E - D) := avoid_sub f hAD hAE
  have e : cpull f E = cpull f D + cpull f (E - D) := by
    rw [← cpull_add f hD hED hAD hAED]
    congr 1
    abel
  have hn := cpull_nonneg f hED hAED x fun z hz h1 => by
    rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply]
    linarith [h z hz h1]
  rw [e, Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
  linarith

/-- **`D ≤ div g` near `f x`** gives `cpull f D x ≤ ord_x (f^* g)`. -/
lemma cpull_le_ord {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hAD : Avoid f D)
    {g : Y.functionField} (hg : g ≠ 0) (hA : Avoid f (div Y g)) (x : C)
    (h : ∀ z : Y, z ⤳ f x → coheight z = 1 → D z ≤ div Y g z) :
    cpull f D x ≤ Scheme.ord (fpull f g) x := by
  have := cpull_mono f hD (div_mem_weilDivisors g) hAD hA x h
  rwa [cpull_div f hg hA, div_apply] at this

end

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Proj =====
section

/-!
# S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)

For an abelian variety `A` (proper integral group object over an algebraically closed field) with
factorial stalks, an endomorphism `φ`, a point `b` and an effective Weil divisor `D` whose support
avoids the image of the generic point under `φ ≫ transl b`:
* `cpull_mem_weilDivisors`: the Cartier pull-back of a Weil divisor is a Weil divisor.
* `iform_cpull_comp`: `((φ ≫ τ_b)^* D)^g = deg φ · (D^g)` (projection formula, `deg φ = 0` if not dominant).
* `iform_cpull_transl`: `((τ_b)^* D)^g = (D^g)`.
* `iform_Theta_pos`: `0 < (Θ^g)` on the Jacobian.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB RamanujanPetersson.IntersectC RamanujanPetersson.ThetaSquare

universe u

section Weil

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

/-- The Cartier pull-back of a Weil divisor is a Weil divisor. -/
lemma cpull_mem_weilDivisors {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) :
    cpull f D ∈ weilDivisors C := fun z hz => by
  by_contra h1
  exact hz (by rw [cpull_apply f hD hA, Scheme.ord_eq_zero_of_coheight_neq_one h1])

end Weil

section Proj

end Proj

section Theta

open Polynomial
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Zero =====
section

/-!
# S4-ThetaCube, T8z: the input `hzero` of DegPoly for the theta divisor

* `polyEnd_zero`: `0(π) = 1` (the constant map to the origin).
* `cpull_eq_zero_of_eq_one`: the Cartier pull-back along a constant map `1 ≫ τ_b` is `0`.
* `hzero_Th`: `cTh (polyEnd π 0) ∈ numKer (formTh ..)` (it is the zero cycle).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Poly

end Poly

section Const

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsIntegral A.left]
  [IsLocallyNoetherian A.left] [∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x)]

/-- The Cartier pull-back along a constant map is `0`. -/
lemma cpull_eq_zero_of_eq_one (φ : A ⟶ A) (hφ : φ = 1) (b : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    {D : AlgebraicCycle A.left ℤ} (hD : D ∈ weilDivisors A.left) (hA : Avoid (φ ≫ transl A b).left D) :
    cpull (φ ≫ transl A b).left D = 0 := by
  subst hφ
  have hc : ∀ x y : A.left,
      ((1 : A ⟶ A) ≫ transl A b).left x = ((1 : A ⟶ A) ≫ transl A b).left y := by
    have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
      (inferInstance : Subsingleton (Spec (.of k)))
    intro x y
    rw [comp_transl, _root_.one_mul, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      Subsingleton.elim ((toUnit A).left x) ((toUnit A).left y)]
  obtain ⟨V, hV, hηV, h0⟩ := id hA
  ext x
  rw [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  exact cpull_eq_zero_of _ hD hA hV (by rw [hc x (genericPoint A.left)]; exact hηV) h0

end Const

section Theta

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Cube =====
section

/-!
# S4-ThetaCube, file Cube (T5a): numerical triviality of pulled-back principal multiples

* general `cpull` facts: `avoid_zero`, `cpull_zero`, `avoid_neg`, `cpull_neg`, `avoid_sub`, `cpull_sub`,
  `avoid_nsmul`, `cpull_nsmul`;
* `div_mem_numKer`: principal divisors of `J` lie in `numKer` of the intersection form;
* **`mem_numKer_of_cpull_div`**: if `n • Z = div h` on any `P` and `L : J ⟶ P` avoids `Z`, then `L^* Z ∈ numKer`
  (the interface for the J^3 cube: `P = J^3`, `L = (α, β, γ)`);
* `cubeC c p q r`: the seven-term cube combination (hom-group law `*`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

lemma cpull_zero : cpull f (0 : AlgebraicCycle Y ℤ) = 0 := by
  have h := cpull_div f (one_ne_zero (α := Y.functionField))
    (by rw [JacDivisors.div_one]; exact avoid_zero f)
  rw [JacDivisors.div_one, fpull_one, JacDivisors.div_one] at h
  exact h

lemma cpull_neg {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) :
    cpull f (-D) = -cpull f D := by
  have h := cpull_add f hD ((weilDivisors Y).neg_mem hD) hA (avoid_neg f hA)
  rw [add_neg_cancel, cpull_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma cpull_sub {D E : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hE : E ∈ weilDivisors Y)
    (hAD : Avoid f D) (hAE : Avoid f E) : cpull f (D - E) = cpull f D - cpull f E := by
  rw [sub_eq_add_neg, cpull_add f hD ((weilDivisors Y).neg_mem hE) hAD (avoid_neg f hAE),
    cpull_neg f hE hAE, ← sub_eq_add_neg]

lemma cpull_nsmul {D : AlgebraicCycle Y ℤ} (hD : D ∈ weilDivisors Y) (hA : Avoid f D) (n : ℕ) :
    cpull f (n • D) = n • cpull f D := by
  induction n with
  | zero => rw [zero_smul, zero_smul, cpull_zero]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul,
      cpull_add f ((weilDivisors Y).nsmul_mem hD n) hD (avoid_nsmul f hA n) hA, ih]

end General

section Theta

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Line =====
section

/-!
# S4-ThetaCube, file Line (D-A, part LT1): the curve test for Weil divisors

Let `X` be integral, locally Noetherian, locally factorial and Jacobson, `E` a Weil divisor on `X`, `y` a point of
coheight one and `O` an open set containing `y`. Suppose that through every closed point `p ∈ O` there is a
curve `ℓ : C ⟶ X` (`ℓ x = p`, `x` of coheight one in `C`) avoiding `E` with `ℓ^* E = 0` at `x`. Then `E y = 0`.
Proof: pick a closed point `p` of `closure {y} ∩ O` off the other components of `supp E` near `y`
(Jacobson); `cpull_pos` at `x` gives `ℓ^* E x > 0` (or `< 0`).
* `not_specializes_of_coheight`: distinct points of coheight one are incomparable;
* **`eq_zero_of_test`** (one point), **`eq_zero_of_tests`** (every point of coheight one has such an `O`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry Order Topology RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare

universe u

section LineTest

variable {C X : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral X] [IsLocallyNoetherian X]
  [∀ y : X, UniqueFactorizationMonoid (X.presheaf.stalk y)]

variable [JacobsonSpace X]

lemma false_of_test_pos {E : AlgebraicCycle X ℤ} (hE : E ∈ weilDivisors X) {y : X} (hy : coheight y = 1)
    (hpos : 0 < E y) {O : Set X} (hO : IsOpen O) (hyO : y ∈ O)
    (htest : ∀ p ∈ O, IsClosed {p} → ∃ (ℓ : C ⟶ X) (x : C), ℓ x = p ∧ coheight x = 1 ∧ Avoid ℓ E ∧
      cpull ℓ E x = 0) : False := by
  obtain ⟨t, ht, hfin⟩ := E.supportLocallyFiniteWithinDomain' y (Set.mem_univ y)
  obtain ⟨t', ht't, ht'o, hyt'⟩ := mem_nhds_iff.mp ht
  set S : Set X := (t ∩ Function.support E) \ {y} with hS
  have hSfin : S.Finite := hfin.sdiff
  set Z : Set X := ⋃ z ∈ S, closure {z} with hZdef
  have hZ : IsClosed Z := hSfin.isClosed_biUnion fun z _ => isClosed_closure
  have hyZ : y ∉ Z := by
    rw [hZdef, Set.mem_iUnion₂]
    rintro ⟨z, ⟨⟨_, hz⟩, hzy⟩, hyz⟩
    exact not_specializes_of_coheight hy (hE z hz) hzy (specializes_iff_mem_closure.mpr hyz)
  set U : Set X := (O ∩ t') ∩ Zᶜ with hU
  have hUo : IsOpen U := (hO.inter ht'o).inter hZ.isOpen_compl
  have hyU : y ∈ U := ⟨⟨hyO, hyt'⟩, hyZ⟩
  obtain ⟨p, ⟨hpU, hpy⟩, hpc⟩ := nonempty_inter_closedPoints (Z := U ∩ closure {y})
    ⟨y, hyU, subset_closure rfl⟩ (hUo.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
  obtain ⟨ℓ, x, hxp, hx1, hA, h0⟩ := htest p hpU.1.1 hpc
  have hyp : y ⤳ ℓ x := by
    rw [hxp]
    exact specializes_iff_mem_closure.mpr hpy
  have hnn : ∀ z : X, z ⤳ ℓ x → coheight z = 1 → 0 ≤ E z := by
    intro z hz _
    by_contra hneg
    replace hneg := not_le.mp hneg
    by_cases hzy : z = y
    · rw [hzy] at hneg
      omega
    · have hzt : z ∈ t := ht't (hz.mem_open ht'o (hxp ▸ hpU.1.2))
      apply hpU.2
      rw [hZdef, Set.mem_iUnion₂]
      exact ⟨z, ⟨⟨hzt, hneg.ne⟩, hzy⟩, specializes_iff_mem_closure.mp (hxp ▸ hz)⟩
  have key := cpull_pos ℓ hE hA hx1 hnn hyp hpos
  rw [h0] at key
  exact lt_irrefl _ key

/-- **Curve test at one point.** -/
theorem eq_zero_of_test {E : AlgebraicCycle X ℤ} (hE : E ∈ weilDivisors X) {y : X} (hy : coheight y = 1)
    {O : Set X} (hO : IsOpen O) (hyO : y ∈ O)
    (htest : ∀ p ∈ O, IsClosed {p} → ∃ (ℓ : C ⟶ X) (x : C), ℓ x = p ∧ coheight x = 1 ∧ Avoid ℓ E ∧
      cpull ℓ E x = 0) : E y = 0 := by
  rcases lt_trichotomy (E y) 0 with h | h | h
  · exfalso
    refine false_of_test_pos (C := C) ((weilDivisors X).neg_mem hE) hy ?_ hO hyO fun p hp hpc => ?_
    · rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply]
      omega
    · obtain ⟨ℓ, x, h1, h2, h3, h4⟩ := htest p hp hpc
      refine ⟨ℓ, x, h1, h2, avoid_neg ℓ h3, ?_⟩
      rw [cpull_neg ℓ hE h3, Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, h4, neg_zero]
  · exact h
  · exact (false_of_test_pos hE hy h hO hyO htest).elim

/-- **Curve test.** A Weil divisor is `0` if every point of coheight one has a neighbourhood whose closed points
all carry an avoiding test curve along which the pull-back vanishes. -/
theorem eq_zero_of_tests {E : AlgebraicCycle X ℤ} (hE : E ∈ weilDivisors X)
    (hcov : ∀ y : X, coheight y = 1 → ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ ∀ p ∈ O, IsClosed {p} →
      ∃ (ℓ : C ⟶ X) (x : C), ℓ x = p ∧ coheight x = 1 ∧ Avoid ℓ E ∧ cpull ℓ E x = 0) : E = 0 := by
  ext y
  rw [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  by_cases hy : coheight y = 1
  · obtain ⟨O, hO, hyO, ht⟩ := hcov y hy
    exact eq_zero_of_test hE hy hO hyO ht
  · by_contra h
    exact hy (hE y h)

end LineTest

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_CubeZ =====
section

/-!
# S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`

* instances on `J ⊗ J` and `P := J ⊗ (J ⊗ J)`: integral, locally Noetherian, factorial stalks;
* `q1 q2 q3 : P ⟶ J` (projections), `cubeMap α β ga = lift α (lift β ga)`;
* `cubeZ P0 x0`: the seven-term combination of `(m_S ≫ τ_{x0})^* Θ` on `P`;
* **`cpull_cubeZ`**: `(α, β, ga)^* cubeZ = cubeC (φ ↦ (φ ≫ τ_{x0})^* Θ) α β ga` (seven `Avoid` hypotheses);
* `cpull_cubeZ_hom`: the same for homomorphisms, when `x0 ∉ W`;
* **`cubeC_mem_numKer`**: if a positive multiple of `cubeZ P0 x0` is principal on `P`, the cube relation holds
  numerically for `c φ := (φ ≫ τ_{x0})^* Θ` and all homomorphisms `α β ga`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] (f : C ⟶ Y)

/-- `cpull` of a seven-term combination. -/
lemma cpull_cube7 {D1 D2 D3 D4 D5 D6 D7 : AlgebraicCycle Y ℤ}
    (h1 : D1 ∈ weilDivisors Y) (h2 : D2 ∈ weilDivisors Y) (h3 : D3 ∈ weilDivisors Y)
    (h4 : D4 ∈ weilDivisors Y) (h5 : D5 ∈ weilDivisors Y) (h6 : D6 ∈ weilDivisors Y)
    (h7 : D7 ∈ weilDivisors Y) (a1 : Avoid f D1) (a2 : Avoid f D2) (a3 : Avoid f D3) (a4 : Avoid f D4)
    (a5 : Avoid f D5) (a6 : Avoid f D6) (a7 : Avoid f D7) :
    cpull f (D1 - D2 - D3 - D4 + D5 + D6 + D7) =
      cpull f D1 - cpull f D2 - cpull f D3 - cpull f D4 + cpull f D5 + cpull f D6 + cpull f D7 := by
  have s12 := (weilDivisors Y).sub_mem h1 h2
  have s3 := (weilDivisors Y).sub_mem s12 h3
  have s4 := (weilDivisors Y).sub_mem s3 h4
  have s5 := (weilDivisors Y).add_mem s4 h5
  have s6 := (weilDivisors Y).add_mem s5 h6
  have b12 := avoid_sub f a1 a2
  have b3 := avoid_sub f b12 a3
  have b4 := avoid_sub f b3 a4
  have b5 := avoid_add f b4 a5
  have b6 := avoid_add f b5 a6
  rw [cpull_add f s6 h7 b6 a7, cpull_add f s5 h6 b5 a6, cpull_add f s4 h5 b4 a5, cpull_sub f s3 h4 b3 a4,
    cpull_sub f s12 h3 b12 a3, cpull_sub f h1 h2 a1 a2]

end General

section Theta

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Surj =====
section

/-!
# S4-ThetaCube, file Surj (D-C2): a surjection from `X1^n` detects Weil divisors by lines

Let `Φ : X1^n ⟶ Y` be surjective (`Y` integral, locally Noetherian, factorial stalks) and `E` a Weil divisor on `Y`
such that for every `K`-point `p` of `X1^n` and every direction `i`, the composite `line i p ≫ Φ`, whenever it avoids
`E`, pulls `E` back to `0` at the parameter of `p`. Then `E = 0`.
Proof: if `E y > 0` (`y` of codimension one), `exists_open_test` gives an open `U ∋ y` on which (a) every avoiding
test curve through `closure {y} ∩ U` has positive pull-back and (b) every curve through `U` whose generic point
leaves `closure {y}` avoids `E`. Take a component `T'` of `Φ⁻¹ (closure {y})` maximal among those meeting the fibre
over `y`; its generic point lies over `y`. Off the other components, every line through a point of `T' ∩ Φ⁻¹ U`
stays in `T'` (else (b) and (a) contradict the hypothesis), so `T' = X1^n` by `reach`, and `y` would be generic.
* `exists_open_test` (general curves and schemes);
* **`eq_zero_of_surj`** (line hypothesis), **`eq_zero_of_cpull_surj`** (`Φ` dominant, `cpull Φ E = 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Test

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

/-- Near a point `y` of codimension one with `E y > 0`: (a) avoiding test curves through `closure {y}` have positive
pull-back, (b) curves whose generic point leaves `closure {y}` avoid `E`. -/
lemma exists_open_test {E : AlgebraicCycle Y ℤ} (hE : E ∈ weilDivisors Y) {y : Y} (hy : Order.coheight y = 1)
    (hpos : 0 < E y) : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      (∀ (ℓ : C ⟶ Y) (x : C), ℓ x ∈ U → ℓ x ∈ closure {y} → Order.coheight x = 1 → Avoid ℓ E →
        0 < cpull ℓ E x) ∧
      (∀ (ℓ : C ⟶ Y) (x : C), ℓ x ∈ U → ℓ (genericPoint C) ∉ closure {y} → Avoid ℓ E) := by
  obtain ⟨t, ht, hfin⟩ := E.supportLocallyFiniteWithinDomain' y (Set.mem_univ y)
  obtain ⟨t', ht't, ht'o, hyt'⟩ := mem_nhds_iff.mp ht
  set S : Set Y := (t ∩ Function.support E) \ {y} with hS
  have hSfin : S.Finite := hfin.sdiff
  set Z : Set Y := ⋃ z ∈ S, closure {z} with hZdef
  have hZ : IsClosed Z := hSfin.isClosed_biUnion fun z _ => isClosed_closure
  have hyZ : y ∉ Z := by
    rw [hZdef, Set.mem_iUnion₂]
    rintro ⟨z, ⟨⟨_, hz⟩, hzy⟩, hyz⟩
    exact not_specializes_of_coheight hy (hE z hz) hzy (specializes_iff_mem_closure.mpr hyz)
  refine ⟨t' ∩ Zᶜ, ht'o.inter hZ.isOpen_compl, ⟨hyt', hyZ⟩, fun ℓ x hxU hxy hx1 hA => ?_,
    fun ℓ x hxU hη => ?_⟩
  · have hnn : ∀ z : Y, z ⤳ ℓ x → Order.coheight z = 1 → 0 ≤ E z := by
      intro z hz _
      by_contra hneg
      replace hneg := not_le.mp hneg
      by_cases hzy : z = y
      · rw [hzy] at hneg
        omega
      · have hzt : z ∈ t := ht't (hz.mem_open ht'o hxU.1)
        apply hxU.2
        rw [hZdef, Set.mem_iUnion₂]
        exact ⟨z, ⟨⟨hzt, hneg.ne⟩, hzy⟩, specializes_iff_mem_closure.mp hz⟩
    exact cpull_pos ℓ hE hA hx1 hnn (specializes_iff_mem_closure.mpr hxy) hpos
  · have hsp := xi_specializes ℓ x
    refine ⟨t' ∩ (Z ∪ closure {y})ᶜ, ht'o.inter (hZ.union isClosed_closure).isOpen_compl,
      ⟨hsp.mem_open ht'o hxU.1, fun h => h.elim (fun hZ' => hxU.2 (hsp.mem_closed hZ hZ')) hη⟩,
      fun w hw => ?_⟩
    by_contra hw0
    apply hw.2
    left
    rw [hZdef, Set.mem_iUnion₂]
    refine ⟨w, ⟨⟨ht't hw.1, hw0⟩, fun hwy => hw.2 (Or.inr ?_)⟩, subset_closure rfl⟩
    rw [Set.mem_singleton_iff.mp hwy]
    exact subset_closure rfl

end Test

section Surj

open Classical

end Surj

end RamanujanPetersson.ThetaCube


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

variable (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] in
theorem phi_f (x : stalk Λ ((res j Λ).obj (bdSC j G).X₁) (genPt A)) :
    phi j s (gs A ((res j Λ).map (pbSES s).f) x) = gs A ((res j Λ).map (Injective.ι (bdSC j G).X₁)) x := by
  have e : (res j Λ).map (pbSES s).f ≫ (res j Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s) =
      (res j Λ).map (Injective.ι (bdSC j G).X₁) := by
    rw [← Functor.map_comp]
    exact congrArg _ (pullback.lift_fst _ _ _)
  exact (gs_comp_apply A _ _ x).symm.trans (congrArg (fun φ => gs A φ x) e)

omit [IsAlgClosed k] in
theorem phi_i (m : stalk Λ G (genPt A)) : phi j s (gs A (SU j s).f m) = iota j G m := by
  have e : (SU j s).f ≫ (res j Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s) =
      (aIso j G).inv ≫ (res j Λ).map (Injective.ι (bdSC j G).X₁) := by
    show ((aIso j G).inv ≫ (res j Λ).map (pbSES s).f) ≫ _ = _
    rw [Category.assoc, ← Functor.map_comp]
    exact congrArg _ (congrArg _ (pullback.lift_fst _ _ _))
  exact (gs_comp_apply A _ _ m).symm.trans (congrArg (fun φ => gs A φ m) e)

omit [IsAlgClosed k] in
/-- `π'(φ_s w) = (j^* s)_η̄ ((j^* g)_η̄ w)`. -/
theorem pi_phi (w : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A)) :
    gs A ((res j Λ).map (cokernel.π (Injective.ι (bdSC j G).X₁))) (phi j s w) =
      gs A ((res j Λ).map s) (gs A ((res j Λ).map (pbSES s).g) w) := by
  have e : (res j Λ).map (pullback.fst (cokernel.π (Injective.ι (bdSC j G).X₁)) s) ≫
      (res j Λ).map (cokernel.π (Injective.ι (bdSC j G).X₁)) = (res j Λ).map (pbSES s).g ≫ (res j Λ).map s := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  exact (gs_comp_apply A _ _ w).symm.trans ((congrArg (fun φ => gs A φ w) e).trans (gs_comp_apply A _ _ w))

section Add

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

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

omit [IsAlgClosed k] [IsDomain A] in
theorem cls_eq (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁)) :
    cls j s = (Ext.mk₀ s).comp (injPres_shortExact (bdSC j G).X₁).extClass (zero_add 1) := by
  have := (pbSES_shortExact s).extClass_naturality (injPres_shortExact (bdSC j G).X₁) (pbHom s)
  rw [pbHom_τ₁, pbHom_τ₃, Ext.comp_mk₀_id] at this
  exact this

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelBd =====
section

/-!
# S4-EtCompact, O9c assembly A6a (RelBd): boundary-map data for Sq2

* `rr : j_* G ⟶ I` extends `ι` along `X₁ ↪ j_* G`; `rbar : Q ⟶ I/X₁`; `bdHom : bdSC ⟶ injPres`;
  **`bdδ_eq_cls`**: `bdδ (mk₀ q) = cls (q ≫ rbar)`;
* `isZero_res_bdQ`: `j^* Q = 0`; `gs_res_zero`;
* `g_bdStk`, `g_bdStk_apply`: `bdStkIso` inverts `(Q ← j_* G)_s̄`;
* `iota_cu`: `(j^* rr)_η̄ = ι ∘ (counit)_η̄`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

universe u

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
/-- **`bdδ (mk₀ q) = cls (q ≫ rbar)`.** -/
theorem bdδ_eq_cls (q : unitSh Λ (P1 k) ⟶ bdQ j G) : bdδ j G 0 (Ext.mk₀ q) = cls j (q ≫ rbar j G) := by
  have h := (bd_shortExact j G).extClass_naturality (injPres_shortExact (bdSC j G).X₁) (bdHom j G)
  rw [show (bdHom j G).τ₁ = 𝟙 _ from rfl, show (bdHom j G).τ₃ = rbar j G from rfl, Ext.comp_mk₀_id] at h
  rw [cls_eq]
  show (Ext.mk₀ q).comp (bd_shortExact j G).extClass (zero_add 1) = _
  rw [h, Ext.mk₀_comp_mk₀_assoc]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLpsi_BrPt =====
section

/-!
# S4-EtLpsi, part 13: the bridge `fibRep (L_ψ(f)) ≅ lpsi f` at the generic point

`A` a domain with fraction field `K`, an `F_q`-algebra; `f ∈ A` is `γA f ∈ Γ(Spec A, ⊤)` and `ιA` the `F_q`-structure.
At the generic geometric point `η̄` (`Ω = κ(η)^sep`), `topHom η̄ (γA a)` is `a` seen in `Ω` through
`genEmb : K_U → Ω` (**`topHom_gen'`**). With `r = asRoot f` (`r^q - r + f = 0`), `y := genEmb (-r)` solves
`y^q - y = f` (**`yGen_root`**); `σ ∈ Gal(Ω/κ(η))` moves it by `-asVal (genToPi1 σ) f` (**`actOfL_gen`**), so
`σ` acts on the stalk isomorphism `bridgeStalk : L_ψ(f)_η̄ ≅ Λ` (through the lift at `y`) by
`lpsiChar f (genToPi1 σ)` (**`bridgeStalk_aut`**, morphism form; the `fibRep` form is in part 14). Everything is
stated with `pull (cls ..)`, not `Lpsi` (kernel rule).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.ArtinSchreier

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Top

end Top

section Gen

variable (Fq : Type) [Field Fq] [Fintype Fq] (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A]

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K]

/-- **The root over `η̄`**: `y = genEmb (-r)`. -/
def yGen (f : A) : (etaA A).Ω := genEmb A K (-asRootU Fq A K f)

end Gen

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_GOS_A_Hilb =====
section

/-!
# S4-GOS-A, part 6: Hilbert's different formula

`S / R` finite torsion-free extension of Dedekind domains with Galois group `G`, `Q` a height-one prime of `S` with
finite residue field and inertia group `I_Q`. The different of `S / R` has the same `Q`-exponent as that of
`S / S^(I_Q)` (part 5: `S^(I_Q)` is unramified at `Q`), and `S / S^(I_Q)` is totally ramified (part 4), so
* `ordI_differentIdeal`: `v_Q(𝔇_{S/R}) = ∑_{σ ∈ I_Q, σ ≠ 1} v_Q(ϖ - σ ϖ)` for any uniformizer `ϖ`;
* `ordI_differentIdeal_eq_sum_ramFn`: `v_Q(𝔇_{S/R}) = ∑_{σ ∈ I_Q, σ ≠ 1} i_Q(σ)` with S4-Swan's ramification
  function of `Swan.inertiaLocData`;
* `ordI_differentIdeal_eq_sum_lower`: `v_Q(𝔇_{S/R}) = ∑_{u ≥ 0} (|G_u| - 1)` (lower numbering).
The subgroup version (`S^H ⊆ S`) is the case `R := FixedPoints.subalgebra R S H`, `G := H` (instances of part 5).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Classical Pointwise nonZeroDivisors

namespace RamanujanPetersson.GOS

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Hilb

end Hilb

section Lower

end Lower

section Ram

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)] [Fintype (Q.asIdeal.inertia G)]

omit [IsDedekindDomain R] [Module.Finite R S] [Module.IsTorsionFree R S]
  [Fintype (Q.asIdeal.inertia G)] in
include hc in
/-- `i_Q(σ) = v_Q(σ ϖ - ϖ)` for `σ ≠ 1` in the inertia group. -/
theorem ramFn_i_eq_ordI {ϖ : S} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2)
    (σ : Q.asIdeal.inertia G) (hσ : σ ≠ 1) :
    (Swan.inertiaLocData (R := R) hc Q).ramFn.i σ = ordI Q (Ideal.span {ϖ - (σ : G) • ϖ}) := by
  have hϖ : ϖ ≠ 0 := by
    rintro rfl
    exact h2 (Ideal.zero_mem _)
  have hv : (Swan.inertiaLocData (R := R) hc Q).v (algebraMap S L ϖ) = 1 := by
    rw [Swan.inertiaLocData_v, adicAdd_algebraMap_eq Q hϖ, ordI_span_eq_one Q h1 h2]
    rfl
  rw [Swan.LocData.ramFn_i_of_unif _ hv, Subgroup.smul_def, hc, ← map_sub, Swan.inertiaLocData_v]
  by_cases h0 : (σ : G) • ϖ - ϖ = 0
  · exfalso
    apply (Swan.inertiaLocData (R := R) hc Q).ramFn.i_ne_top hσ
    rw [Swan.LocData.ramFn_i_of_unif _ hv, Subgroup.smul_def, hc, ← map_sub, h0, map_zero,
      AddValuation.map_zero, Swan.toENat_top]
  rw [adicAdd_algebraMap_eq Q h0, Swan.toENat_coe, Int.toNat_natCast, ← neg_sub,
    Ideal.span_singleton_neg]

include hc in
/-- Hilbert's formula with the ramification function: `v_Q(𝔇_{S/R}) = ∑_{σ ∈ I_Q, σ ≠ 1} i_Q(σ)`. -/
theorem ordI_differentIdeal_eq_sum_ramFn :
    ordI Q (differentIdeal R S) = ∑ σ ∈ Finset.univ.erase (1 : Q.asIdeal.inertia G),
      ((Swan.inertiaLocData (R := R) hc Q).ramFn.i σ).toNat := by
  obtain ⟨ϖ, h1, h2⟩ := exists_unif Q
  rw [ordI_differentIdeal (R := R) (G := G) Q h1 h2]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [ramFn_i_eq_ordI hc Q h1 h2 σ (Finset.ne_of_mem_erase hσ), ENat.toNat_natCast]

end Ram

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_Swan_GlobPc =====
section

/-!
# S4-Swan (K2), part 20: Swan conductors and breaks at `∞` do not depend on the place

If `τ • P = P'` for two height-one primes of a Dedekind domain with a Galois action, then
`v_{P'}(τ x) = v_P(x)` (`adicAdd_smul_eq`), conjugation `σ ↦ τ⁻¹ σ τ` maps the inertia group of `P'` onto that
of `P` (`conjInertia`), and the two inertia local data form a `LocData.Tower` along `τ` with trivial kernel
(`conjTower`). Isomorphic representations have equal Swan conductors and breaks (`RamFn.swan_equiv`,
`RamFn.allBrk_equiv`), so the Swan conductor and breaks of `ρ` restricted to inertia agree at `P` and `P'`.
At `∞` the base `O_∞` is local, so the cover group acts transitively on the places over `∞`
(`GalCover.exists_smul_inf`), giving `GalCover.swanInf_eq` and `GalCover.allBrkInf_eq`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson

namespace Swan

section AdicConj

end AdicConj

section ConjInertia

end ConjInertia

section ConjTower

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S] [Algebra R S] {G : Type*}
  [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (τ : G) {P P' : HeightOneSpectrum S} (h : τ • P.asIdeal = P'.asIdeal)
  [Finite (S ⧸ P.asIdeal)] [Finite (S ⧸ P'.asIdeal)]

/-- The inertia local data at `P` and at `τ • P` form a tower along conjugation by `τ`. -/
theorem conjTower [Fintype (conjInertia τ h).ker] :
    LocData.Tower (inertiaLocData (R := R) hc P) (inertiaLocData (R := R) hc P')
      (MulSemiringAction.toRingHom G L τ) (conjInertia τ h) where
  surj := conjInertia_surjective τ h
  compat σ x := by
    show (σ : G) • τ • x = τ • ((τ⁻¹ * σ * τ) • x)
    rw [mul_smul, mul_smul, smul_inv_smul]
  v_iota x m hx := by
    rw [card_ker_conjInertia, Nat.cast_one, one_mul, ← hx]
    exact adicAdd_smul_eq hc τ h x
  val x _ hx0 := by
    rw [card_ker_conjInertia]
    exact ⟨-WithZero.log (P'.valuation L x), by rw [Nat.cast_one, one_mul]; exact negLogV_of_ne P' hx0⟩

end ConjTower

section RepEquiv

namespace RamFn

end RamFn

end RepEquiv

section ConjRep

end ConjRep

section ConjSwan

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S] [Algebra R S] {G : Type*}
  [Group G] [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]
  (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
  (τ : G) {P P' : HeightOneSpectrum S} (h : τ • P.asIdeal = P'.asIdeal)
  [Finite (S ⧸ P.asIdeal)] [Finite (S ⧸ P'.asIdeal)]
  [Fintype (P.asIdeal.inertia G)] [Fintype (P'.asIdeal.inertia G)]
  {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V)

include h in
/-- The Swan conductor of `ρ` at `P` equals the one at `τ • P`. -/
theorem swan_inertia_conj [FiniteDimensional k V] :
    (inertiaLocData (R := R) hc P').ramFn.swan (ρ.comp (P'.asIdeal.inertia G).subtype) =
      (inertiaLocData (R := R) hc P).ramFn.swan (ρ.comp (P.asIdeal.inertia G).subtype) := by
  classical
  have : Fintype (conjInertia τ h).ker := Fintype.ofFinite _
  rw [← (conjTower hc τ h).swan_comp]
  exact RamFn.swan_equiv _ _ (repEquiv ρ τ) (conj_rep_intertwine ρ τ h) _

end ConjSwan

end Swan

namespace GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Place

end Place

end GalCover

end RamanujanPetersson

end

end

-- ===== S4.Def_RP_GOS_B_Inv =====
section

/-!
# S4-GOS-B, part Inv: `Φ` is invariant under powers prime to the order

* `i_pow_of_coprime`: for a ramification function `R`, `R.i (σ ^ c) = R.i σ` when `c` is prime to `ord σ`;
* `iQ_pow_of_coprime`: the same for `i_Q` on the inertia group `I_Q`;
* **`Phi_pow_of_coprime`**: `Φ(τ ^ c) = Φ(τ)` for `c` prime to `ord τ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Rfin Rinf Oinf)
open RamanujanPetersson.RR

section RamPow

end RamPow

section IQ

variable (L : Type*) [Field L] {G : Type*} [Group G] [Finite G] [MulSemiringAction G L]
variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
  [MulSemiringAction G S] {R : Type*} [CommRing R] [Algebra R S] [IsGaloisGroup G R S]

include R in
theorem iQ_pow_of_coprime (hc : ∀ (σ : G) (s : S), σ • algebraMap S L s = algebraMap S L (σ • s))
    (Q : HeightOneSpectrum S) [Finite (S ⧸ Q.asIdeal)] {σ : G} (hσ : σ ∈ Q.asIdeal.inertia G) {c : ℕ}
    (hcop : Nat.Coprime c (orderOf σ)) : iQ L (σ ^ c) Q = iQ L σ Q := by
  have h1 : iQ L σ Q = ((Swan.inertiaLocData (R := R) hc Q).ramFn.i ⟨σ, hσ⟩).toNat := rfl
  have h2 : iQ L (σ ^ c) Q = ((Swan.inertiaLocData (R := R) hc Q).ramFn.i (⟨σ, hσ⟩ ^ c)).toNat := rfl
  have ho : orderOf (⟨σ, hσ⟩ : Q.asIdeal.inertia G) = orderOf σ := Subgroup.orderOf_mk σ hσ
  rw [h1, h2, i_pow_of_coprime _ _ (ho ▸ hcop)]

end IQ

section Tow

end Tow

end RamanujanPetersson.GOS

end

end


