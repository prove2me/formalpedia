-- Prove2me | Definitions.hex_d1.hex_06.Def_RPLib_FX_Lisse2D_153
-- name    : RPLib_FX_Lisse2D_153
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:11:48.640133+00:00
-- url     : https://prove2.me/theorems/d106cfa4-03fa-5021-bdc1-4032a24eaa46
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 153
-- statement:
--   File 153 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaCube_GrB`: S4-ThetaCube, file GrB (D-C1, part 8): the Gram matrix on `J^3`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_0e.hex_d3.Def_RPLib_FX_Lisse2D_152

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 153

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaCube_GrB`: S4-ThetaCube, file GrB (D-C1, part 8): the Gram matrix on `J^3`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ThetaCube_GrB =====
section

/-!
# S4-ThetaCube, file GrB (D-C1, part 8): the Gram matrix on `J^3`
* `sum_blk_tauS`, `sum_blk_fiber`: block sums;
* `grJ d S m fR`: `Σ_{b ∈ S} q_b^# trJ d (f_l f_l') + Σ_i f_l(m_i) f_l'(m_i)` on `J^3`;
* **`ffMap_det_grJ`**: `Φ3^# det (grJ) = (det_k)^2` (`det M^2 = det (Mᵀ M)`).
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

section GrB

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **`Φ3^# det (grJ) = (det_k)^2`** (`#blk {b} = g` for `b ∈ S`, `[d] = [Θ] - g[P0]`, `f_l` regular at the `m_i`). -/
theorem ffMap_det_grJ (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3) [IsDominant (Phi3 P0 n β).left]
    (S : Finset (Fin 3)) (hS : ∀ b ∈ S, (blk n β {b}).card = genusFK K F) (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hd : ((Multiplicative.toAdd (jacPicEquiv K F d) : Pic0K K F) : PicK K F) =
      thetaK K F - (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1)) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (fR : Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r → Places.Rfin K F)
    (hm : ∀ i l, 0 ≤ (kPl (m i)).ord (incB K F (fR l))) :
    (ffMap (Phi3 P0 n β).left).hom (grJ K F d S m fR).det =
      detPP K F n (tauS n β S) m (fun l => incB K F (fR l)) ^ 2 := by
  set M : Matrix (Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r)
      (Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r) (PP K F n).left.functionField :=
    Matrix.of fun a l => fpull (zPP K F n (tauS n β S) m a) (phiX K F (incB K F (fR l)))
  have hc : ∀ i l, (ffMap (Phi3 P0 n β).left).hom
      (fpull (toUnit (Jac K F ⊗ (Jac K F ⊗ Jac K F)) ≫ m i).left (phiX K F (incB K F (fR l)))) =
        M (Sum.inr i) l := by
    intro i l
    rw [← fpull_eq_ffMap]
    have hreg := (regAt_fpull (Phi3 P0 n β).left (toUnit (Jac K F ⊗ (Jac K F ⊗ Jac K F)) ≫ m i).left
      ((regAt_iff _ _).mpr (exists_stalk_of_ord hg (m i) _ (hm i l)
        (toUnit_comp_apply (m i) ((Phi3 P0 n β).left (genericPoint (PP K F n).left)))))).2
    rw [hreg, ← Over.comp_left, ← Category.assoc,
      toUnit_unique (Phi3 P0 n β ≫ toUnit (Jac K F ⊗ (Jac K F ⊗ Jac K F))) (toUnit (PP K F n))]
    rfl
  have hk : ∀ k l l', fpull (prj K F n k).left (phiX K F (incB K F (fR l * fR l'))) =
      fpull (prj K F n k).left (phiX K F (incB K F (fR l))) *
        fpull (prj K F n k).left (phiX K F (incB K F (fR l'))) := by
    intro k l l'
    rw [fpull_eq_ffMap, fpull_eq_ffMap, fpull_eq_ffMap, map_mul, map_mul, map_mul]
  have hent : (ffMap (Phi3 P0 n β).left).hom.mapMatrix (grJ K F d S m fR) = M.transpose * M := by
    ext l l'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [grJ, Matrix.of_apply]
    rw [map_add, map_sum, map_sum, Matrix.mul_apply, Fintype.sum_sum_type]
    congr 1
    · have e1 : ∑ j, M.transpose l (Sum.inl j) * M (Sum.inl j) l' =
          ∑ k ∈ blk n β S, fpull (prj K F n k).left (phiX K F (incB K F (fR l * fR l'))) := by
        rw [sum_blk_tauS]
        exact Finset.sum_congr rfl fun j _ => (hk (tauS n β S j) l l').symm
      refine Eq.trans ?_ e1.symm
      rw [← sum_blk_fiber]
      exact Finset.sum_congr rfl fun b hb =>
        (ffMap_Phi3_fpull P0 n β b _).trans (trPP_blk P0 hg n β {b} (hS b hb) d hd _)
    · exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hc, hc, Matrix.transpose_apply]
  calc (ffMap (Phi3 P0 n β).left).hom (grJ K F d S m fR).det
      = (M.transpose * M).det := by rw [RingHom.map_det, hent]
    _ = M.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]

end GrB

end RamanujanPetersson.ThetaCube


end


