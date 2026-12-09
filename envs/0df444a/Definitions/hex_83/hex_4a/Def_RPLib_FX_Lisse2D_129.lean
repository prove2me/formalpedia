-- Prove2me | Definitions.hex_83.hex_4a.Def_RPLib_FX_Lisse2D_129
-- name    : RPLib_FX_Lisse2D_129
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:11:47.619981+00:00
-- url     : https://prove2.me/theorems/834ab4a5-44ac-5cbf-85a3-33184b7d3301
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 129
-- statement:
--   File 129 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
--   * `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
--   * `S4.Def_RP_JacComplete_Ext`: The Jacobian (unit S4-JacComplete), part `Ext`: rational maps to `J` (first half of L21)
--   * `S4.Def_RP_ThetaSquare_Sep`: Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)
--   * `S4.Def_RP_ThetaSquare_Mult1`: Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)
--   * `S4.Def_RP_ThetaSquare_Mult2`: Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)
--   * `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
--   * `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
--   * `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
--   * `S4.Def_RP_JacFrob_JJ`: S4-JacFrob, part JJ: instances on `J` and `J ⊗ J` over an algebraically closed field
--   * `S4.Def_RP_JacFrob_Mor`: S4-JacFrob, part Mor: the morphism `J ⟶ J` induced by an endomorphism of `S_g`
--   * `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
--   * `S4.Def_RP_JacFrob_Val3`: S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
--   * `S4.Def_RP_JacFrob_All`: S4-JacFrob, part All: `[a ≫ π_J] = σ_*[a]` for every `K`-point; `π_J` is the arithmetic Frobenius on `Pic(X-bar)`
--   * `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
--   * `S4.Def_RP_GOS_B_WeilE`: S4-GOS-B, part WeilE: the affine point counts of any function field satisfy an integer recurrence (O6d)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_cb.hex_fd.Def_RPLib_FX_Lisse2D_126
import Definitions.hex_d5.hex_65.Def_RPLib_FX_Lisse2D_127
import Definitions.hex_85.hex_13.Def_RPLib_FX_Lisse2D_128

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 129

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_C2`: S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`
* `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
* `S4.Def_RP_JacComplete_Ext`: The Jacobian (unit S4-JacComplete), part `Ext`: rational maps to `J` (first half of L21)
* `S4.Def_RP_ThetaSquare_Sep`: Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)
* `S4.Def_RP_ThetaSquare_Mult1`: Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)
* `S4.Def_RP_ThetaSquare_Mult2`: Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)
* `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
* `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
* `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
* `S4.Def_RP_JacFrob_JJ`: S4-JacFrob, part JJ: instances on `J` and `J ⊗ J` over an algebraically closed field
* `S4.Def_RP_JacFrob_Mor`: S4-JacFrob, part Mor: the morphism `J ⟶ J` induced by an endomorphism of `S_g`
* `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
* `S4.Def_RP_JacFrob_Val3`: S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
* `S4.Def_RP_JacFrob_All`: S4-JacFrob, part All: `[a ≫ π_J] = σ_*[a]` for every `K`-point; `π_J` is the arithmetic Frobenius on `Pic(X-bar)`
* `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
* `S4.Def_RP_GOS_B_WeilE`: S4-GOS-B, part WeilE: the affine point counts of any function field satisfy an integer recurrence (O6d)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_PicDescent_C2 =====
section

/-!
# S4-PicDescent, part C2: class numbers of the constant field extensions, `h_n = L_n(1)`

`F_n = Fc Fq F Ω n` over `L_n = Lc Fq Ω n` (`Ω` algebraically closed, `#L_n = q ^ n`).
* `numPoints_Fc`: `N_k(F_n) = N_{nk}(F)`.
* `classNumber_Fc`: for any multiset `c` with `N_m(F) = 1 + q^m - Σ c_i^m` (`m ≥ 1`),
  `#Pic⁰(F_n) = Π (1 - c_i ^ n)`.
* `Lpoly c n = Π (1 - c_i^n t)`, the `L`-polynomial of `F_n`; `classNumber_Fc_zeta`: with the zeta multiset of
  `F` (`|c_i| ≤ √q`, at most `2g` roots), `h_n = #Pic⁰(F_n) = L_n(1) = Π (1 - c_i ^ n)` for every `n ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.PicDescent

open Polynomial

section ClassNumber

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω] [IsAlgClosed Ω]

variable {Fq F}

/-- **`h_n = L_n(1) = Π (1 - ω_i ^ n)`** for all constant field extensions `F_n`, with the zeta multiset
`ω` of `F` (`|ω_i| ≤ √q`, at most `2g` of them, `N_m(F) = 1 + q^m - Σ ω_i^m`); `Pic⁰(F_n)` is finite and
`N_m(F_n) = 1 + (q^n)^m - Σ (ω_i^n)^m`. -/
theorem classNumber_Fc_zeta (hk : Places.constField Fq F = ⊥) :
    ∃ c : Multiset ℂ, Multiset.card c ≤ 2 * RR.genusF Fq F ∧
      (∀ x ∈ c, ‖x‖ ≤ Real.sqrt (Fintype.card Fq)) ∧
      (∀ m : ℕ, 1 ≤ m →
        (Places.numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (c.map (· ^ m)).sum) ∧
      ∀ (n : ℕ) [NeZero n], Finite (Pic0 (Lc Fq Ω n) (Fc Fq F Ω n)) ∧
        (∀ m : ℕ, 1 ≤ m → (Places.numPoints (Lc Fq Ω n) (Fc Fq F Ω n) m : ℂ) =
          1 + ((Fintype.card Fq : ℂ) ^ n) ^ m - (c.map fun z => (z ^ n) ^ m).sum) ∧
        (Nat.card (Pic0 (Lc Fq Ω n) (Fc Fq F Ω n)) : ℂ) = (Lpoly c n).eval 1 ∧
        (Lpoly c n).eval 1 = (c.map fun z => 1 - z ^ n).prod := by
  obtain ⟨c, h1, h2, h3, -⟩ := classNumber_zeta hk
  refine ⟨c, h1, h2, h3, fun n _ => ⟨finite_Pic0 (constField_Fc Fq F Ω hk n), fun m hm => ?_, ?_,
    eval_one_Lpoly c n⟩⟩
  · rw [numPoints_Fc_formula Ω hk c h3 n m hm, card_Lc_fintype Fq Ω n, Multiset.map_map]
    push_cast
    rfl
  · rw [eval_one_Lpoly, classNumber_Fc Ω hk c h3 n]

end ClassNumber

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacComplete_AJVal =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values

* `specO K R`, `kptO x` (the `K`-point of `Spec R` at `x : R →ₐ[K] K`), `SpecMap_closedPoint`.
* `jMap φ : Spec R ⟶ J` (`Spec φ ≫ jX0`); its `K`-points have value `ψ(x ∘ φ)` (`jacPicEquiv_jMap`).
* `ajCls P0 Q = [Q] - [P0] ∈ Pic⁰`, `ajK P0 Q = jacPicEquiv⁻¹ (ajCls P0 Q)`, `ajPt P0 Q` (its point of `J`).
* **`ajMap P0 φ κ = const (κ - [Θ] - [P0]) * (jMap φ)⁻¹`** (group law on `Spec R ⟶ J`), with value
  `ajK P0 Q` at every `K`-point `x` with `ψ(x ∘ φ) = κ - [Θ] - [Q]` (`kptO_ajMap`, `ajMap_kpt`).
* **`ajPiece P0 c0 D c := ajMap P0 (lawMapP c0 D c) (kapP c0 D c)`** on the piece `Spec LocR`: value `ajPt P0 Q`
  (value lemmas for the piece: next file; see NOTES session 19).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section SpecPt

end SpecPt

section JMap

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **`[Q] - [P0] ∈ Pic⁰`**. -/
noncomputable def ajCls (Q : Place K F) : Pic0K K F :=
  ⟨clsK K F (Finsupp.single Q 1) - clsK K F (Finsupp.single P0 1), by
    rw [← clsK_sub]
    exact clsK_mem_Pic0K K F (by rw [PlacesK.Divisor.deg_sub, deg_single_one, deg_single_one, sub_self])⟩

end JMap

section Piece

open Classical

end Piece

end RamanujanPetersson.JacComplete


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

variable (K F) in
instance isSeparated_Jac_left : (Jac K F).left.IsSeparated :=
  ⟨by rw [← terminal.comp_from (Jac K F).hom]; infer_instance⟩

variable {V : Over (Spec (.of K))} [IsReduced V.left]

/-- The morphism `V ⟶ J` of a partial map whose rational map is defined everywhere. -/
noncomputable def extL (f : V.left.PartialMap (Jac K F).left) (h : f.toRationalMap.domain = ⊤) :
    V.left ⟶ (Jac K F).left :=
  V.left.topIso.inv ≫ V.left.homOfLE (show (⊤ : V.left.Opens) ≤ f.toRationalMap.toPartialMap.domain from h.ge) ≫
    f.toRationalMap.toPartialMap.hom

theorem ι_extL (f : V.left.PartialMap (Jac K F).left) (h : f.toRationalMap.domain = ⊤) :
    f.domain.ι ≫ extL f h = f.hom := by
  have e : V.left.homOfLE (show f.domain ≤ f.toRationalMap.toPartialMap.domain from f.le_domain_toRationalMap) ≫
      f.toRationalMap.toPartialMap.hom = f.hom :=
    f.toPartialMap_toRationalMap_restrict
  rw [← e, extL, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (f.toRationalMap.toPartialMap.domain.ι), Category.assoc, Scheme.homOfLE_ι,
    Category.assoc, Scheme.toIso_inv_ι, Category.comp_id, Scheme.homOfLE_ι]

theorem extL_over (f : V.left.PartialMap (Jac K F).left) (hf : f.hom ≫ (Jac K F).hom = f.domain.ι ≫ V.hom)
    (h : f.toRationalMap.domain = ⊤) : extL f h ≫ (Jac K F).hom = V.hom := by
  rw [extL, Category.assoc, Category.assoc, JacDivisors.toPartialMap_comp V.hom (Jac K F).hom f hf,
    ← Category.assoc (V.left.homOfLE _), Scheme.homOfLE_ι, ← Category.assoc, Scheme.toIso_inv_ι,
    Category.id_comp]

/-- Two maps `V ⟶ J` over `K` that agree on a dense open are equal. -/
theorem eq_of_comp_eq {U : V.left.Opens} (hU : Dense (U : Set V.left)) (φ ψ : V ⟶ Jac K F)
    (h : U.ι ≫ φ.left = U.ι ≫ ψ.left) : φ = ψ := by
  haveI := AlgebraicGeometry.Opens.isDominant_ι hU
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (Jac K F).hom (by rw [Over.w φ, Over.w ψ])
    U.ι h)

end Ext

end RamanujanPetersson.JacComplete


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

instance isIntegral_Jac_left : IsIntegral (Jac K F).left := isIntegral_of_irreducibleSpace_of_isReduced _

end Sep

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Mult1 =====
section

/-!
# Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)

* `ufd_X0T`: the stalks of the chart `X0` are factorial (they are stalks of `J`);
* `span_eq_maximalIdeal_of_dedekind`: in `A_P` (`A` Dedekind), any `t ∈ P \ P²` generates the maximal ideal;
* `eq_of_zero_imp`, `exists_unif`: a uniformizer `t` at a point `φ` of `Rfin` with no zero on a finite set `S ∌ φ`;
* on the plus-curve `Spec R2`: `plusH_ne_zero`, `isDomain_R2`, `isNoetherianRing_R2`, `isLocalization_rfin_R2`
  (`R2` is a localization of `Rfin`), `dvr_stalk_R2` (the stalk at a `K`-point is `Rfin` localized at `ptP`),
  **`coheight_kpt_R2`** (`K`-points have codimension one) and **`ord_kpt_R2`** (a uniformizer has order one).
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

section Alg

open IsLocalRing

end Alg

section Chart

open CategoryTheory AlgebraicGeometry

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **A uniformizer avoiding finitely many points**: for `φ ∉ S` there is `t ∈ m_φ \ m_φ²` with no zero on `S`. -/
theorem exists_unif (φ : Rfin K F →ₐ[K] K) (S : Finset (Rfin K F →ₐ[K] K)) (hφ : φ ∉ S) :
    ∃ t : Rfin K F, φ t = 0 ∧ t ∉ (ptP φ).asIdeal ^ 2 ∧ ∀ ψ ∈ S, ψ t ≠ 0 := by
  classical
  by_contra hne
  push Not at hne
  let f : (Rfin K F →ₐ[K] K) → Ideal (Rfin K F) := fun ψ =>
    if ψ = φ then (ptP φ).asIdeal ^ 2 else (ptP ψ).asIdeal
  have hsub : ((ptP φ).asIdeal : Set (Rfin K F)) ⊆
      ⋃ ψ ∈ (↑(insert φ S) : Set (Rfin K F →ₐ[K] K)), (f ψ : Set (Rfin K F)) := by
    intro s hs
    by_cases h2 : s ∈ (ptP φ).asIdeal ^ 2
    · refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_insert_self φ S)) ?_
      show s ∈ f φ
      simp only [f, if_pos rfl]
      exact h2
    · obtain ⟨ψ, hψ, h0⟩ := hne s (mem_ptP.1 hs) h2
      have hne' : ψ ≠ φ := fun h => hφ (h ▸ hψ)
      refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_insert_of_mem hψ)) ?_
      show s ∈ f ψ
      simp only [f, if_neg hne']
      exact mem_ptP.2 h0
  obtain ⟨ψ, -, hle⟩ := (Ideal.subset_union_prime φ φ (fun ψ _ h1 _ => by
    simp only [f, if_neg h1]
    exact (ptP ψ).isPrime)).1 hsub
  by_cases hψ : ψ = φ
  · simp only [f, if_pos hψ] at hle
    haveI := (ptP φ).isPrime
    exact (Ideal.pow_succ_lt_pow (ptP φ).ne_bot 1).not_ge (by rw [pow_one]; exact hle)
  · simp only [f, if_neg hψ] at hle
    exact hψ (eq_of_zero_imp (fun b hb => mem_ptP.1 (hle (mem_ptP.2 hb)))).symm

end Chart

section R2

open CategoryTheory AlgebraicGeometry IsLocalRing Order

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K) (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

/-- `h ≠ 0` as soon as `R2 = R1[1/h]` has a `K`-point. -/
theorem plusH_ne_zero (x : R2 c0 a i0 →ₐ[K] K) : plusH c0 a i0 ≠ 0 := by
  intro h
  have h1 : IsUnit (((x : R2 c0 a i0 →+* K).comp (algebraMap (R1 F c0) (R2 c0 a i0))) (plusH c0 a i0)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := R2 c0 a i0) (plusH c0 a i0)).map x
  generalize ((x : R2 c0 a i0 →+* K).comp (algebraMap (R1 F c0) (R2 c0 a i0))) = g at h1
  rw [h, map_zero, isUnit_zero_iff] at h1
  exact zero_ne_one h1

/-- `R2` is a domain as soon as it has a `K`-point. -/
theorem isDomain_R2 (x : R2 c0 a i0 →ₐ[K] K) : IsDomain (R2 c0 a i0) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (plusH_ne_zero c0 a i0 x))

end R2

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Mult2 =====
section

/-!
# Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)

* `avoid_Theta`: a map to `J` with one point off `W` avoids `Θ`;
* `kappa`: the plus-curve chart map `κ = Spec (lawMapPlus) : Spec R2 → X0`, `jMap_transl`, `kappa_kpt`;
* `lawMapPlus_normS`: `κ^* (Nm t) = t · ∏_{i ≠ i0} a_i(t)`;
* `fpull_kappa`, `ord_fpull_kappa`: `κ^* (Nm t)` has order one at a `K`-point `x` when `t` is a uniformizer at
  `ptR2 x` with no zero at the other points `a_i`;
* **`cpull_kappa_eq_one`**: `(τ ∘ κ)^* Θ` has multiplicity exactly one at every `K`-point `x` of the plus-curve
  (`τ = τ_{c_φ⁻¹}`, `φ = ptR2 x`): lower bound by `exists_eta` + `cpull_pos`, upper bound by `cpull_le_ord` with the
  norm `Nm t` (`normS_mem_eta`).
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

section Mult2

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

variable (c0 : K) (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

/-- `κ^* (Nm t) = t · ∏_{i ≠ i0} a_i(t)`. -/
theorem lawMapPlus_normS (t : Rfin K F) :
    lawMapPlus c0 a i0 (awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) t)) =
      algebraMap (Rfin K F) (R2 c0 a i0) t *
        algebraMap K (R2 c0 a i0) (∏ i ∈ Finset.univ.erase i0, a i t) := by
  have h1 := AlgHom.congr_fun (lawMapPlus_comp c0 a i0) (normS K (g := genusFK K F) t)
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h1
  rw [h1, show plusR c0 a i0 = plusMap (inclR c0) a i0 from rfl, plusMap_normS, map_mul, map_prod, map_prod]
  congr 1

theorem injective_ΓSpecIso_inv (R : CommRingCat.{u}) : Function.Injective (Scheme.ΓSpecIso R).inv.hom :=
  (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.injective

theorem mem_ptSet_plus (x : R2 c0 a i0 →ₐ[K] K) :
    ptR2 c0 a i0 x ∈ ptSet ((x.comp (lawMapPlus c0 a i0)).comp (awayι (K := K) (lawPre K F).u0)) := by
  rw [comp_lawMapPlus, ptSet_symPt]
  exact Finset.mem_image.2 ⟨i0, Finset.mem_univ _, Function.update_self _ _ _⟩

theorem not_mem_image_plus (x : R2 c0 a i0 →ₐ[K] K) : ptR2 c0 a i0 x ∉ (Finset.univ.erase i0).image a := by
  intro h
  obtain ⟨i, hi, hia⟩ := Finset.mem_image.1 h
  have h2 : Function.update a i0 (ptR2 c0 a i0 x) i = Function.update a i0 (ptR2 c0 a i0 x) i0 := by
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hi), hia]
  exact Finset.ne_of_mem_erase hi (injective_update c0 a i0 x h2)

end Mult2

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

variable (cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)

/-- `κ : J ⟶ J`, `e ↦ c_K e⁻¹`. -/
noncomputable def kapM : Jac K F ⟶ Jac K F := toUnit (Jac K F) ≫ cK * (𝟙 (Jac K F))⁻¹

theorem comp_kapM (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : e ≫ kapM cK = cK * e⁻¹ := by
  rw [kapM, MonObj.comp_mul, ← Category.assoc, toUnit_unique (e ≫ toUnit _) (𝟙 _), Category.id_comp,
    GrpObj.comp_inv, Category.comp_id]

instance universallyClosed_fstJ : UniversallyClosed (fst (Jac K F) (X1O K F)).left := by
  show UniversallyClosed (pullback.fst (Jac K F).hom (toSpecK K (algebraMap K[X] F X) 1))
  infer_instance

end Curve7

end RamanujanPetersson.ThetaSquare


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
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

end General

section Theta

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isIntegral_J2 : IsIntegral (Jac K F ⊗ Jac K F).left :=
  IntersectA.isIntegral_pullback (Jac K F).hom (Jac K F).hom

instance isIntegral_J3 : IsIntegral (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left :=
  IntersectA.isIntegral_pullback (Jac K F).hom (Jac K F ⊗ Jac K F).hom

instance smooth_J2 : Smooth (Jac K F ⊗ Jac K F).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

instance smooth_J3 : Smooth (Jac K F ⊗ (Jac K F ⊗ Jac K F)).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

instance isLocallyNoetherian_J3 : IsLocallyNoetherian (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left :=
  LocallyOfFiniteType.isLocallyNoetherian (Jac K F ⊗ (Jac K F ⊗ Jac K F)).hom

instance ufd_J3 (y : (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left) :
    UniqueFactorizationMonoid ((Jac K F ⊗ (Jac K F ⊗ Jac K F)).left.presheaf.stalk y) :=
  uniqueFactorizationMonoid_stalk_of_smooth (Jac K F ⊗ (Jac K F ⊗ Jac K F)).hom y

variable (K F) in
/-- First projection `J^3 ⟶ J`. -/
noncomputable def q1 : Jac K F ⊗ (Jac K F ⊗ Jac K F) ⟶ Jac K F := fst _ _

variable (K F) in
/-- Second projection `J^3 ⟶ J`. -/
noncomputable def q2 : Jac K F ⊗ (Jac K F ⊗ Jac K F) ⟶ Jac K F := snd _ _ ≫ fst _ _

variable (K F) in
/-- Third projection `J^3 ⟶ J`. -/
noncomputable def q3 : Jac K F ⊗ (Jac K F ⊗ Jac K F) ⟶ Jac K F := snd _ _ ≫ snd _ _

/-- The map `(α, β, ga) : J ⟶ J^3`. -/
noncomputable def cubeMap (α β ga : Jac K F ⟶ Jac K F) : Jac K F ⟶ Jac K F ⊗ (Jac K F ⊗ Jac K F) :=
  lift α (lift β ga)

lemma cubeMap_q1 (α β ga : Jac K F ⟶ Jac K F) : cubeMap α β ga ≫ q1 K F = α := lift_fst _ _

lemma cubeMap_q2 (α β ga : Jac K F ⟶ Jac K F) : cubeMap α β ga ≫ q2 K F = β := by
  rw [q2, ← Category.assoc, cubeMap, lift_snd, lift_fst]

lemma cubeMap_q3 (α β ga : Jac K F ⟶ Jac K F) : cubeMap α β ga ≫ q3 K F = ga := by
  rw [q3, ← Category.assoc, cubeMap, lift_snd, lift_snd]

/-- A map `J^3 ⟶ J` with a section `(α, β, ga)` is dominant after any translation. -/
lemma isDominant_of_cubeMap (m : Jac K F ⊗ (Jac K F ⊗ Jac K F) ⟶ Jac K F) (α β ga : Jac K F ⟶ Jac K F)
    (h : cubeMap α β ga ≫ m = 𝟙 _) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant (m ≫ transl (Jac K F) x0).left := by
  have hs : (transl (Jac K F) x0⁻¹ ≫ cubeMap α β ga) ≫ m ≫ transl (Jac K F) x0 = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (cubeMap α β ga), h, Category.id_comp, transl_comp_transl,
      inv_mul_cancel, transl_one]
  have : IsDominant ((transl (Jac K F) x0⁻¹ ≫ cubeMap α β ga).left ≫ (m ≫ transl (Jac K F) x0).left) := by
    rw [← Over.comp_left, hs, Over.id_left]
    infer_instance
  exact IsDominant.of_comp (transl (Jac K F) x0⁻¹ ≫ cubeMap α β ga).left _

instance isDominant_q123 (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant ((q1 K F * q2 K F * q3 K F) ≫ transl (Jac K F) x0).left :=
  isDominant_of_cubeMap _ (𝟙 _) 1 1 (by rw [comp_mul, comp_mul, cubeMap_q1, cubeMap_q2, cubeMap_q3,
    _root_.mul_one, _root_.mul_one]) x0

instance isDominant_q12 (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant ((q1 K F * q2 K F) ≫ transl (Jac K F) x0).left :=
  isDominant_of_cubeMap _ (𝟙 _) 1 1 (by rw [comp_mul, cubeMap_q1, cubeMap_q2, _root_.mul_one]) x0

instance isDominant_q13 (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant ((q1 K F * q3 K F) ≫ transl (Jac K F) x0).left :=
  isDominant_of_cubeMap _ (𝟙 _) 1 1 (by rw [comp_mul, cubeMap_q1, cubeMap_q3, _root_.mul_one]) x0

instance isDominant_q23 (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant ((q2 K F * q3 K F) ≫ transl (Jac K F) x0).left :=
  isDominant_of_cubeMap _ 1 (𝟙 _) 1 (by rw [comp_mul, cubeMap_q2, cubeMap_q3, _root_.mul_one]) x0

instance isDominant_q1 (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant (q1 K F ≫ transl (Jac K F) x0).left :=
  isDominant_of_cubeMap _ (𝟙 _) 1 1 (cubeMap_q1 _ _ _) x0

instance isDominant_q2 (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant (q2 K F ≫ transl (Jac K F) x0).left :=
  isDominant_of_cubeMap _ 1 (𝟙 _) 1 (cubeMap_q2 _ _ _) x0

instance isDominant_q3 (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant (q3 K F ≫ transl (Jac K F) x0).left :=
  isDominant_of_cubeMap _ 1 1 (𝟙 _) (cubeMap_q3 _ _ _) x0

lemma one_comp_mul (φ ψ : Jac K F ⟶ Jac K F) (hφ : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≫ φ = 1)
    (hψ : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≫ ψ = 1) :
    (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≫ (φ * ψ) = 1 := by
  rw [comp_mul, hφ, hψ, _root_.one_mul]

end Theta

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

/-- Composition distributes over finite products of maps to `J`. -/
theorem comp_finprod {X Y : Over (Spec (.of K))} (f : X ⟶ Y) {I : Type*} (s : Finset I)
    (g : I → (Y ⟶ Jac K F)) : f ≫ ∏ i ∈ s, g i = ∏ i ∈ s, f ≫ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact MonObj.comp_one f
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonObj.comp_mul, ih]

lemma toUnit_comp_apply_J (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (x : (X1O K F).left) :
    (toUnit (X1O K F) ≫ e).left x = pt (Jac K F) e :=
  congrArg (fun y => e.left y) (Subsingleton.elim (α := Spec (.of K)) _ _)

end Maps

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

theorem constAlong_mul {n : ℕ} {i : Fin n} {φ ψ : PP K F n ⟶ Jac K F} (hφ : ConstAlong n i φ)
    (hψ : ConstAlong n i ψ) : ConstAlong n i (φ * ψ) := fun p => by
  simp only [MonObj.comp_mul, hφ p, hψ p]

theorem constAlong_inv {n : ℕ} {i : Fin n} {φ : PP K F n ⟶ Jac K F} (hφ : ConstAlong n i φ) :
    ConstAlong n i φ⁻¹ := fun p => by
  simp only [GrpObj.comp_inv, hφ p]

end Good

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Tr =====
section

/-!
# S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
* `invFF_algebraMap`, `fpull_invFF`: along an open immersion `ι`, `(ffMap ι)⁻¹ H` is regular at `ι (ℓ η)` when `H` is
  regular at `ℓ η`, and `fpull (ℓ ≫ ι) ((ffMap ι)⁻¹ H) = fpull ℓ H`;
* `gff a`: a global function of `Spec R` as a rational function; `kff c := gff c` (constants on `Spec K`);
  `fpull_SpecMap_gff`: `Spec φ^* (gff a) = gff (φ a)` (and regularity);
* `trX0 f := gff (tr f)` on the chart `X0`, `trJ d f := (ffMap τ_d)⁻¹ (trX0 f) ∈ K(J)` (`f ∈ Rfin`);
* `kJ_transl_left`, **`trJ_val`**: at `kJ yR ≫ t_d`, `trJ d f` is regular with value `kff (yR (tr f))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open Polynomial

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory Topology RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place Rfin)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.IsogDegA
open RamanujanPetersson.JacDivisors

universe u

section OpenImm

end OpenImm

section SpecVal

end SpecVal

section Trace

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The trace function `trJ d f := (τ_d^*)⁻¹ (trX0 f) ∈ K(J)`. -/
noncomputable def trJ (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (f : Rfin K F) : (Jac K F).left.functionField :=
  (inv (ffMap (tauX d))).hom (trX0 K F f)

/-- **Value of `trJ` on the translated chart.** -/
theorem trJ_val_of (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (yR : LawRing K F →ₐ[K] K) (f : Rfin K F)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hp : p.left = Spec.map (CommRingCat.ofHom (yR : LawRing K F →+* K)) ≫ tauX d) :
    RegAt (p.left (genericPoint _)) (trJ d f) ∧
      fpull p.left (trJ d f) = kff (yR (awayι (K := K) (lawPre K F).u0 (traceS K f))) := by
  rw [hp]
  obtain ⟨h1, h2⟩ := fpull_SpecMap_gff (yR : LawRing K F →+* K) (awayι (K := K) (lawPre K F).u0 (traceS K f))
  obtain ⟨h3, h4⟩ := fpull_invFF (tauX d) (Spec.map (CommRingCat.ofHom (yR : LawRing K F →+* K))) h1
  exact ⟨h3, h4.trans h2⟩

end Trace

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_JJ =====
section

/-!
# S4-JacFrob, part JJ: instances on `J` and `J ⊗ J` over an algebraically closed field

* `isIntegral_JacL : IsIntegral (Jac K F).left`;
* `isIntegral_JacJac : IsIntegral (Jac K F ⊗ Jac K F).left` (S4-IntersectA `isIntegral_pullback`);
* `isReduced_JacJac`, `lft_JacJac`, `smooth_JacJac`: what `extJ` (with `V = J`) and `eq_of_kpt_eq`
  (on `J ⊗ J`) ask for.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory RamanujanPetersson.JacComplete

universe u

section JJ

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isIntegral_JacL : IsIntegral (Jac K F).left := isIntegral_of_irreducibleSpace_of_isReduced _

instance isIntegral_JacJac : IsIntegral (Jac K F ⊗ Jac K F).left :=
  IntersectA.isIntegral_pullback (Jac K F).hom (Jac K F).hom

instance isReduced_JacJac : IsReduced (Jac K F ⊗ Jac K F).left := inferInstance

instance lft_JacJac : LocallyOfFiniteType (Jac K F ⊗ Jac K F).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

instance smooth_JacJac : Smooth (Jac K F ⊗ Jac K F).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

end JJ

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Mor =====
section

/-!
# S4-JacFrob, part Mor: the morphism `J ⟶ J` induced by an endomorphism of `S_g`

Generic (JacComplete context `K F : Type u`, `[IsAlgClosed K]`): a `K`-algebra map `φ : S_g → S_g` with
`φ u0 ≠ 0` gives `rho φ : S_g[1/u0] → S_g[1/u0][1/φ u0]`, hence the partial map `jX0(D(φ u0)) ⇢ J`
(`Spec (rho φ)` followed by `jX0`), and Weil extension (`extJ`) turns it into `mor φ hφ : J ⟶ J` over `K`:
`eJ φ : Spec S_g[1/u0][1/φ u0] ⟶ J`; `eJ_mor`, `eq_mor` are in `Def_RP_JacFrob_MorE`.
The special case `piJ0 hk := mor (PhiS hk g)` is in `Def_RP_JacFrob_PiJ0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Mor

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

/-- `D(φ u0) ⊆ X0 ⊆ J`. -/
noncomputable def eJ : Spec (.of (BRing φ)) ⟶ (Jac K F).left := eB φ ≫ jX0 K F

instance isOpenImmersion_eJ : IsOpenImmersion (eJ φ) := by
  unfold eJ; infer_instance

theorem dense_eJ (hφ : φ (lawPre K F).u0 ≠ 0) : Dense ((eJ φ).opensRange : Set (Jac K F).left) := by
  have : IsDomain (BRing φ) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (vA_ne φ hφ))
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (BRing φ)) := inferInstance
  exact (eJ φ).opensRange.isOpen.dense ⟨(eJ φ).base p, Scheme.Hom.mem_opensRange.2 ⟨p, rfl⟩⟩

/-- **The partial map `J ⇢ J`** on `jX0(D(φ u0))`: `Spec (rho φ)` followed by `jX0`. -/
noncomputable def pmap (hφ : φ (lawPre K F).u0 ≠ 0) : (Jac K F).left.PartialMap (Jac K F).left where
  domain := (eJ φ).opensRange
  dense_domain := dense_eJ φ hφ
  hom := (eJ φ).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (rho φ).toRingHom) ≫ jX0 K F

theorem spec_rho_over :
    Spec.map (CommRingCat.ofHom (rho φ).toRingHom) ≫ (X0 K F ↘ Spec (.of K)) =
      eB φ ≫ (X0 K F ↘ Spec (.of K)) := by
  rw [eB, specOverSpec_over, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext c
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
  exact ((rho φ).commutes c).trans (IsScalarTower.algebraMap_apply K (LawRing K F) (BRing φ) c)

theorem pmap_over (hφ : φ (lawPre K F).u0 ≠ 0) :
    (pmap φ hφ).hom ≫ (Jac K F).hom = (pmap φ hφ).domain.ι ≫ (Jac K F).hom := by
  show ((eJ φ).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (rho φ).toRingHom) ≫ jX0 K F) ≫ (Jac K F).hom =
    (eJ φ).opensRange.ι ≫ (Jac K F).hom
  rw [← cancel_epi (eJ φ).isoOpensRange.hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.isoOpensRange_hom_ι_assoc]
  rw [jX0_over, eJ, Category.assoc, jX0_over, spec_rho_over]

end Mor

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Val =====
section

/-!
# S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`

Generic (JacComplete context `K F : Type u`, `[IsAlgClosed K]`):
* `kptEquiv_of_jX0`, `jacPicEquiv_of_jX0`: a `K`-point `a` of `J` with closed point `jX0 x` (`x` closed in `X0`) has value
  `lamB x` in `H` and class `psiJ x` in `Pic⁰`;
* `eJ_kpt`, `mor_kpt`: `mor φ hφ` sends `jX0 (kpt (z ∘ ι))` to `jX0 (kpt (z ∘ rho φ))` for `z : S_g[1/u0][1/φ u0] →ₐ[K] K`;
* `jacPicEquiv_mor`: the class of `a ≫ mor φ hφ` is `psiJ (kpt (z ∘ rho φ))`;
* `zOf`, `zOf_comp`: every `y` with `y (φ u0) ≠ 0` factors through `S_g[1/u0][1/φ u0]`;
* `comp_rho_S`: on `S_g`, `z ∘ rho φ` is `(z ∘ ι) ∘ φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Val

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

theorem eJ_kpt (z : BRing φ →ₐ[K] K) :
    eJ φ (kpt z) = jX0 K F (kpt (z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ)))) := by
  rw [eJ, Scheme.Hom.comp_apply]
  exact congrArg (fun p => jX0 K F p) (SpecMap_kpt (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ)) z)

end Val

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Val3 =====
section

/-!
# S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`

Generic: `cls_mul` (classes of products of `K`-points add), `comp_mul_toUnit` (`a ≫ (ψ * (toUnit ≫ c)) = (a ≫ ψ) * c`).
For `J = J_{F-bar}`: `cPt` (the point of class `-cTheta`), `cls_cPt`, **`piJ`**, **`jacPicEquiv_piJ`**.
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

theorem comp_mul_toUnit (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (ψ : Jac K F ⟶ Jac K F)
    (c : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    a ≫ (ψ * (toUnit _ ≫ c)) = (a ≫ ψ) * c := by
  rw [MonObj.comp_mul, ← Category.assoc, toUnit_unique (a ≫ toUnit _) (𝟙 _), Category.id_comp]

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Hom =====
section

/-!
# S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects

Generic (JacComplete context): `ptW` (a `K`-point of `J` inside `jX0(D(φ u0))` comes from a `K`-point of
`S_g[1/u0][1/φ u0]`), `UJ W` (the dense open `fst⁻¹W ∩ snd⁻¹W ∩ μ⁻¹W` of `J × J`), and `isMonHom_of_cls`:
a map `ψ : J ⟶ J` acting on the classes of the `K`-points over a dense open `W` through an additive map `s`
is a homomorphism of group objects. For `J = J_{F-bar}`: **`isMonHom_piJ`**.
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

variable (K F) in
/-- `fst⁻¹W ∩ snd⁻¹W ∩ μ⁻¹W ⊆ J × J`. -/
noncomputable def UJ (W : (Jac K F).left.Opens) : (Jac K F ⊗ Jac K F).left.Opens :=
  (fst (Jac K F) (Jac K F)).left ⁻¹ᵁ W ⊓ (snd (Jac K F) (Jac K F)).left ⁻¹ᵁ W ⊓ (μ[Jac K F]).left ⁻¹ᵁ W

variable (ψ : Jac K F ⟶ Jac K F)

theorem one_hom_of_mul_hom (h : μ ≫ ψ = (ψ ⊗ₘ ψ) ≫ μ) : η ≫ ψ = η := by
  have hx : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≫ ψ =
      ((1 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≫ ψ) * ((1 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≫ ψ) :=
    calc (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≫ ψ
        = ((1 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) * 1) ≫ ψ := by rw [_root_.mul_one]
      _ = lift 1 1 ≫ μ ≫ ψ := by rw [CategoryTheory.Hom.mul_def, Category.assoc]
      _ = lift 1 1 ≫ (ψ ⊗ₘ ψ) ≫ μ := by rw [h]
      _ = _ := by rw [← Category.assoc, lift_map, CategoryTheory.Hom.mul_def]
  rw [MonObj.one_eq_one]
  exact (mul_left_cancel ((_root_.mul_one _).trans hx)).symm

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

/-- A `K`-point of `J` inside `jX0(D(φ u0))` comes from a `K`-point of `S_g[1/u0][1/φ u0]`. -/
theorem ptW (b : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hb : b.left (IsLocalRing.closedPoint K) ∈ (eJ φ).opensRange) :
    ∃ z : BRing φ →ₐ[K] K, b.left (IsLocalRing.closedPoint K) =
      jX0 K F (kpt (z.comp (IsScalarTower.toAlgHom K (LawRing K F) (BRing φ)))) := by
  obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.1 hb
  have hc : IsClosed ({b.left (IsLocalRing.closedPoint K)} : Set (Jac K F).left) :=
    (pointEquivClosedPoint (Jac K F).hom ⟨b.left, Over.w b⟩).2
  have hxc : IsClosed ({x} : Set (Spec (.of (BRing φ)))) := by
    have e : ({x} : Set (Spec (.of (BRing φ)))) = (⇑(eJ φ)) ⁻¹' {b.left (IsLocalRing.closedPoint K)} := by
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ hx, fun h => (eJ φ).isOpenEmbedding.injective (h.trans hx.symm)⟩
    rw [e]
    exact hc.preimage (eJ φ).continuous
  obtain ⟨z, rfl⟩ := exists_kpt (K := K) x hxc
  exact ⟨z, hx.symm.trans (eJ_kpt φ z)⟩

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_All =====
section

/-!
# S4-JacFrob, part All: `[a ≫ π_J] = σ_*[a]` for every `K`-point; `π_J` is the arithmetic Frobenius on `Pic(X-bar)`

Generic: `exists_kpt_mem` (every nonempty open of `J` contains a `K`-point), `invMul a` (`x ↦ x⁻¹ * a`),
`cls_all` (a homomorphism acting through `s` on the classes of the `K`-points over a dense open does so everywhere).
For `J = J_{F-bar}`: **`jacPicEquiv_piJ_all`**, **`piBar_jacPicEquiv_piJ`** (review R4, through `Ψ : PicBar ≃+ PicK`).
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

/-- Every nonempty open of `J` contains a `K`-point. -/
theorem exists_kpt_mem (U : (Jac K F).left.Opens) (hU : (U : Set (Jac K F).left).Nonempty) :
    ∃ b : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, b.left (IsLocalRing.closedPoint K) ∈ U := by
  have : JacobsonSpace (Jac K F).left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) (Jac K F).hom
  obtain ⟨x, hxU, hx⟩ := nonempty_inter_closedPoints hU U.isOpen.isLocallyClosed
  refine ⟨Over.homMk ((pointEquivClosedPoint (Jac K F).hom).symm ⟨x, hx⟩).1
    ((pointEquivClosedPoint (Jac K F).hom).symm ⟨x, hx⟩).2, ?_⟩
  show ((pointEquivClosedPoint (Jac K F).hom ((pointEquivClosedPoint (Jac K F).hom).symm ⟨x, hx⟩) :
    (Jac K F).left)) ∈ U
  rw [Equiv.apply_symm_apply]
  exact hxU

/-- `x ↦ x⁻¹ * a` as a map `J ⟶ J`. -/
noncomputable def invMul (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : Jac K F ⟶ Jac K F :=
  (𝟙 (Jac K F))⁻¹ * (toUnit _ ≫ a)

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_TanG =====
section

/-!
# S4-JacFrob, part TanG: the differential of `mor φ` (generic)

For `φ : S_g →ₐ S_g` with `φ u0 ≠ 0` and `W = jX0(D(φ u0)) ⊆ J`:
* `eJ_over`: `eJ φ` lies over `Spec K` via `Spec (algebraMap K BRing)`;
* `exists_lift_DS`: a `K[ε]`-point of `J` whose closed point lies in `W` comes from a `K`-algebra map `BRing φ → K[ε]`;
* `comp_mor_const`: if every `f : BRing φ →ₐ[K] K[ε]` kills the `ε`-part of `φ(S_g)`, such a point composed with
  `mor φ` is constant;
* `tan_eq_one_of_const`: a constant tangent vector is `1`;
* **`dφ_eq_one`**: then `dψ = 1` for `ψ = mor φ · (translation)` a homomorphism.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section TanG

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

theorem eJ_over : eJ φ ≫ (Jac K F).hom = Spec.map (CommRingCat.ofHom (algebraMap K (BRing φ))) := by
  rw [eJ, Category.assoc, jX0_over, eB, specOverSpec_over, ← Spec.map_comp]
  congr 1

theorem range_sub_eJ (g : IsogDegB.DS K ⟶ Jac K F)
    (hg : g.left (IsLocalRing.closedPoint (DualNumber K)) ∈ (eJ φ).opensRange) :
    Set.range g.left ⊆ Set.range (eJ φ) := by
  rintro _ ⟨x, rfl⟩
  have hx := IsogDegB.DS_eq_closedPoint K x
  subst hx
  exact Scheme.Hom.mem_opensRange.1 hg

theorem exists_lift_DS (g : IsogDegB.DS K ⟶ Jac K F)
    (hg : g.left (IsLocalRing.closedPoint (DualNumber K)) ∈ (eJ φ).opensRange) :
    ∃ f : BRing φ →ₐ[K] DualNumber K, Spec.map (CommRingCat.ofHom f.toRingHom) ≫ eJ φ = g.left := by
  obtain ⟨l, hl⟩ : ∃ l, l ≫ eJ φ = g.left := ⟨_, IsOpenImmersion.lift_fac _ _ (range_sub_eJ φ g hg)⟩
  obtain ⟨f0, hf0⟩ : ∃ f0, Spec.map f0 = l := ⟨_, Spec.map_preimage l⟩
  have hK : CommRingCat.ofHom (algebraMap K (BRing φ)) ≫ f0 =
      CommRingCat.ofHom (algebraMap K (DualNumber K)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hf0, ← eJ_over, ← Category.assoc, hl]
    exact Over.w g
  have hK' : ∀ c : K, f0.hom (algebraMap K (BRing φ) c) = algebraMap K (DualNumber K) c := fun c => by
    have h := congrArg (fun h => CommRingCat.Hom.hom h c) hK
    simpa using h
  let f : BRing φ →ₐ[K] DualNumber K := { toRingHom := f0.hom, commutes' := hK' }
  have hf : CommRingCat.ofHom f.toRingHom = f0 := CommRingCat.ofHom_hom f0
  exact ⟨f, by rw [hf, hf0, hl]⟩

omit φ in
/-- The `K`-point `Spec K → Spec S_g[1/u0] = X0 → J` of a `K`-algebra map `y : S_g[1/u0] → K`. -/
noncomputable def kptJ (y : LawRing K F →ₐ[K] K) : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F :=
  Over.homMk (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ jX0 K F) (kpt_w y)

end TanG

end RamanujanPetersson.JacFrob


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

/-- **The Weil recurrence of the affine point counts.** -/
theorem exists_weil_rec : ∃ D : ℕ, ∃ b : Fin (D + 1) → ℤ, (∀ k, ∑ j, b j * weilSeq Fq E (k + j) = 0) ∧
    ∀ l : ℕ, l.Prime → ¬ l ∣ Fintype.card Fq → ¬ (l : ℤ) ∣ b 0 := by
  classical
  obtain ⟨c, hcard, -, hprod, hN, -, -, -, P0, -, hP0⟩ :=
    CP4a.zeta_RH_FE (Fq := Kc Fq E) (F := E) (constField_eq_bot Fq E)
  have hd0 : 0 < Module.finrank Fq (Kc Fq E) := Module.finrank_pos
  have ha : ∀ j, (weilA Fq E j : ℂ) = 1 + (Fintype.card (Kc Fq E) : ℂ) ^ j - (c.map (· ^ j)).sum := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [weilA, if_pos rfl]
      simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul, mul_one]
      push_cast
      ring
    · rw [weilA, if_neg hj.ne', Int.cast_natCast, hN j hj]
  obtain ⟨D, b, hb, hbl⟩ := exists_rec_weil_fin hd0 (Fintype.card (Kc Fq E)) (genusF (Kc Fq E) E) c hprod P0 hP0
    (weilA Fq E) ha (fun R : HeightOneSpectrum (Rinf Fq E) => Places.deg Fq R)
    (fun R => Places.deg_pos Fq R) (weilSeq Fq E) (fun m => rfl)
  refine ⟨D, b, hb, fun l hl hlq => hbl l hl fun h => hlq ?_⟩
  rw [Module.card_eq_pow_finrank (K := Fq) (V := Kc Fq E)] at h
  exact hl.dvd_of_dvd_pow h

end WeilE

end

end RamanujanPetersson.GOS


end


