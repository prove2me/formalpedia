-- Prove2me | Definitions.hex_d5.hex_65.Def_RPLib_FX_Lisse2D_127
-- name    : RPLib_FX_Lisse2D_127
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:06:54.594933+00:00
-- url     : https://prove2.me/theorems/d5653c0a-dd0b-587f-bdb4-a699226912ed
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 127
-- statement:
--   File 127 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
--   * `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
--   * `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_89.hex_5c.Def_RPLib_FX_Lisse2D_124

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 127

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
* `S4.Def_RP_ThetaSquare_PlusX`: Unit S4-ThetaSquare, file PlusX: the plus-curve is a translate of the Abel-Jacobi map
* `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ThetaSquare_PlusJ =====
section

/-!
# Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula

For `g` points `a_i` of `Rfin` and a slot `i0`, `plusR = plusMap inclR a i0 : Sym^g Rfin → R1`; with `h = plusR(u0)`
and `R2 = R1[1/h]` it induces **`lawMapPlus : LawRing → R2`**, whose `K`-points have class
`[P] + [E] - [Θ]` (`psiJ_lawMapPlus`), `P` the point of `Rfin` under `x`, `E = Σ_{i ≠ i0} a_i` (`plusE`).
Also: the center of a `K`-point `y` of `R1` restricted to `B_{c0}` is the finite place of `y|Rfin` (`isCenter_R1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.RR

universe u

section PlusJ

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

variable [IsAlgClosed K]

variable (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

/-- **The coordinate ring of the plus-curve**, `R2 = R1[1/h]`. -/
abbrev R2 : Type u := Localization.Away (plusH c0 a i0)

/-- **The plus-curve `Spec R2 → X0`** as `LawRing K F → R2`. -/
noncomputable def lawMapPlus : LawRing K F →ₐ[K] R2 c0 a i0 :=
  IsLocalization.Away.liftAlgHom (f := (awayι (K := K) (plusH c0 a i0)).comp (plusR c0 a i0)) (lawPre K F).u0
    (isUnit_plusH c0 a i0)

theorem lawMapPlus_comp : (lawMapPlus c0 a i0).comp (awayι (K := K) (lawPre K F).u0) =
    (awayι (K := K) (plusH c0 a i0)).comp (plusR c0 a i0) :=
  AlgHom.ext fun t => by
    rw [AlgHom.comp_apply, awayι_apply, lawMapPlus, IsLocalization.Away.liftAlgHom_apply,
      IsLocalization.Away.lift_eq]
    rfl

theorem comp_lawMapPlus (x : R2 c0 a i0 →ₐ[K] K) :
    (x.comp (lawMapPlus c0 a i0)).comp (awayι (K := K) (lawPre K F).u0) =
      symPt (Function.update a i0 ((x.comp (awayι (K := K) (plusH c0 a i0))).comp (inclR c0))) := by
  rw [AlgHom.comp_assoc, lawMapPlus_comp, ← AlgHom.comp_assoc]
  exact comp_plusMap _ _ _ _

/-- The point of `Rfin` under a `K`-point `x` of `R2`. -/
noncomputable abbrev ptR2 (x : R2 c0 a i0 →ₐ[K] K) : Rfin K F →ₐ[K] K :=
  (x.comp (awayι (K := K) (plusH c0 a i0))).comp (inclR c0)

open Classical in
theorem injective_update (x : R2 c0 a i0 →ₐ[K] K) :
    Function.Injective (Function.update a i0 (ptR2 c0 a i0 x)) := by
  have hc := card_lawPt (K := K) (F := F) (yR := x.comp (lawMapPlus c0 a i0))
  rw [comp_lawMapPlus, ptSet_symPt] at hc
  have h2 : (Finset.univ.image (Function.update a i0 (ptR2 c0 a i0 x))).card = (Finset.univ : Finset (Fin (genusFK K F))).card := by
    rw [hc, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  exact Finset.card_image_iff.1 h2 (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij

end PlusJ

end RamanujanPetersson.ThetaSquare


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

variable (c0 : K)

variable [IsAlgClosed K]

variable (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

/-- `Sym¹ B_{c0} ≅ B_{c0} → R1 → R2`. -/
noncomputable def symToR2 : SymRing K (Bc F c0) 1 →ₐ[K] R2 c0 a i0 :=
  (awayι (K := K) (plusH c0 a i0)).comp ((inclB c0).comp (sym1Equiv (k := K) (B := Bc F c0)).toAlgHom)

/-- **The plus-curve as a map to the curve**: `Spec R2 → cht {c0} ⊆ X1`. -/
noncomputable def plusX : specO K (R2 c0 a i0) ⟶ X1O K F :=
  Over.homMk (U := specO K (R2 c0 a i0)) (V := specO K (SymRing K (Bc F c0) 1))
    (Spec.map (CommRingCat.ofHom (symToR2 c0 a i0 : SymRing K (Bc F c0) 1 →+* R2 c0 a i0)))
    (SpecMap_sR (symToR2 c0 a i0)) ≫ ιO K F (op (idx0 c0))

theorem symToR2_diag1 (x : R2 c0 a i0 →ₐ[K] K) :
    (x.comp (symToR2 c0 a i0)).comp diag1 = (x.comp (awayι (K := K) (plusH c0 a i0))).comp (inclB c0) :=
  AlgHom.ext fun b => congrArg (fun z => x (awayι (K := K) (plusH c0 a i0) (inclB c0 z))) (undiag1_diag1 b)

end PlusX

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve4 =====
section

/-!
# Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))

* `exists_of_Zdiv_pos`: a place in the support of `Zdiv S` is a point of `S`;
* `exists_mem_X0`: if `ℓ(W0 - G + 2[v]) = 1` and that class contains the reduced divisor `Zdiv S`, then `v ∈ S`;
* `exists_R2pt`: a point `φ` of an `X0` point with `φ(x - c0) ≠ 0` is `ptR2 x` for a `K`-point `x` of a plus chart;
* `Zdiv_image_eq`, `eq_cE`: class bookkeeping (`e = cE · c_φ⁻¹`);
* **`Dc_eq_one`**: for `e` of class `[W0 - G] - (g-2)[P0]` and `q` with `1 ≤ G (kPl q)`, `D_e` is `1` at `q`
  (hypotheses: `ℓ(W0 - G + 2[kPl q]) = 1`, an `X0` point in that class, `f_e` avoids `Θ`).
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

section Curve4

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical

/-- A point `φ` of an `X0` point `yR` with `φ(x - c0) ≠ 0` is `ptR2 x` for a `K`-point `x` of a plus chart
`R2 c0 t i0`, where `t` enumerates the points of `yR` and `t i0 = φ`. -/
theorem exists_R2pt (c0 : K) (yR : LawRing K F →ₐ[K] K) {φ : Rfin K F →ₐ[K] K}
    (hφ : φ ∈ ptSet (yR.comp (awayι (K := K) (lawPre K F).u0))) (hxc : φ (xcR F c0) ≠ 0) :
    ∃ t : Fin (genusFK K F) → (Rfin K F →ₐ[K] K), ∃ i0 : Fin (genusFK K F), ∃ x : R2 c0 t i0 →ₐ[K] K,
      ptR2 c0 t i0 x = φ ∧ Finset.univ.image t = ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)) ∧
      Function.Injective t ∧ t i0 = φ := by
  obtain ⟨t, ht, hmem⟩ := exists_enum (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)))
    (card_lawPt (K := K) (F := F) yR)
  obtain ⟨i0, hi0⟩ := (hmem φ).1 hφ
  have him : Finset.univ.image t = ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)) := Finset.ext fun ψ => by
    rw [Finset.mem_image, hmem ψ]
    simp
  have hlt : Function.Injective (liftTuple (yR.comp (awayι (K := K) (lawPre K F).u0))) := by
    have hc := card_lawPt (K := K) (F := F) yR
    unfold ptSet at hc
    have h2 : (Finset.univ.image (liftTuple (yR.comp (awayι (K := K) (lawPre K F).u0)))).card =
        (Finset.univ : Finset (Fin (genusFK K F))).card := by
      rw [hc, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    exact Finset.card_image_iff.1 h2 (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij
  have hsym : symPt t = yR.comp (awayι (K := K) (lawPre K F).u0) := by
    rw [symPt_eq_of_image_eq ht hlt him, symPt_liftTuple]
  haveI : IsScalarTower K (Rfin K F) (R1 F c0) :=
    IsScalarTower.of_algebraMap_eq fun k => ((inclR c0).commutes k).symm
  obtain ⟨φ1, hφ1⟩ : ∃ φ1 : R1 F c0 →ₐ[K] K, φ1.comp (inclR c0) = φ :=
    ⟨IsLocalization.Away.liftAlgHom (xcR F c0) (f := φ) (isUnit_iff_ne_zero.2 hxc), AlgHom.ext fun w => by
      rw [AlgHom.comp_apply, IsLocalization.Away.liftAlgHom_apply, ← algebraMap_rfin_R1, IsLocalization.Away.lift_eq]
      rfl⟩
  have hu : IsUnit (φ1 (plusH c0 t i0)) := by
    have h := congrArg (fun z : SymRing K (Rfin K F) (genusFK K F) →ₐ[K] K => z (lawPre K F).u0)
      (comp_plusMap (inclR c0) t i0 φ1)
    simp only [AlgHom.comp_apply] at h
    rw [hφ1, ← hi0, Function.update_eq_self, hsym] at h
    unfold plusH plusR
    rw [h]
    exact isUnit_iff_ne_zero.2 (yR_u0_ne_zero yR)
  obtain ⟨x, hx⟩ : ∃ x : R2 c0 t i0 →ₐ[K] K, x.comp (awayι (K := K) (plusH c0 t i0)) = φ1 :=
    ⟨IsLocalization.Away.liftAlgHom (plusH c0 t i0) (f := φ1) hu, AlgHom.ext fun w => by
      rw [AlgHom.comp_apply, awayι_apply, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rfl⟩
  refine ⟨t, i0, x, ?_, him, ht, hi0⟩
  show (x.comp (awayι (K := K) (plusH c0 t i0))).comp (inclR c0) = φ
  rw [hx, hφ1]

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Geom

end Curve4

end RamanujanPetersson.ThetaSquare


end


