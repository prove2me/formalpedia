-- Prove2me | Definitions.hex_fb.hex_47.Def_RPLib_FX_Lisse2D_154
-- name    : RPLib_FX_Lisse2D_154
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:12:55.133992+00:00
-- url     : https://prove2.me/theorems/fb47b2e3-a8f6-5147-aba8-067755c0c0aa
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 154
-- statement:
--   File 154 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaCube_GrC`: S4-ThetaCube, file GrC (D-C1, part 9): the cube divisor is principal up to `2`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_d1.hex_06.Def_RPLib_FX_Lisse2D_153

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 154

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaCube_GrC`: S4-ThetaCube, file GrC (D-C1, part 9): the cube divisor is principal up to `2`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ThetaCube_GrC =====
section

/-!
# S4-ThetaCube, file GrC (D-C1, part 9): the cube divisor is principal up to `2`
* `eq_zero_of_pullback_surj`: pull-back along a dominant surjection from `X1^n` is injective on Weil divisors;
* `div_sq_eq`: `div (f ^ 2) = div f + div f`;
* **`cubePrincipal_gram`**: `h := Π_S det (grJ S) ^ (±1)` has `div h = 2 • cubeZ` (`Φ3^# h = Π_S det_k ^ (±2)`,
  `cube_PP`), so `CubePrincipal P0 x0`.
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

section GrC

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **The cube divisor is principal up to `2`** (Gram determinants; `#blk {b} = g`, `[d] = [Θ] - g[P0]`). -/
theorem cubePrincipal_gram (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3) [IsDominant (Phi3 P0 n β).left]
    (hsurj : Function.Surjective (Phi3 P0 n β).left) (hβ : ∀ b : Fin 3, (blk n β {b}).card = genusFK K F)
    (x0 d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hd : ((Multiplicative.toAdd (jacPicEquiv K F d) : Pic0K K F) : PicK K F) =
      thetaK K F - (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1)) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (fR : ∀ S : Finset (Fin 3), Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r → Places.Rfin K F)
    (hm : ∀ S i l, 0 ≤ (kPl (m i)).ord (incB K F (fR S l)))
    (hne : ∀ S, detPP K F n (tauS n β S) m (fun l => incB K F (fR S l)) ≠ 0)
    (hcube : JacDivisors.pullback (Phi3 P0 n β).left (cubeZ P0 x0) =
      dS n β m (fun S l => incB K F (fR S l)) {0, 1, 2} - dS n β m (fun S l => incB K F (fR S l)) {0, 1} -
        dS n β m (fun S l => incB K F (fR S l)) {0, 2} - dS n β m (fun S l => incB K F (fR S l)) {1, 2} +
        dS n β m (fun S l => incB K F (fR S l)) {0} + dS n β m (fun S l => incB K F (fR S l)) {1} +
        dS n β m (fun S l => incB K F (fR S l)) {2}) :
    CubePrincipal P0 x0 := by
  obtain ⟨G, hGd⟩ : ∃ G : Finset (Fin 3) → (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left.functionField,
      ∀ S, G S = (grJ K F d S m (fR S)).det := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : Finset (Fin 3) → (PP K F n).left.functionField,
      ∀ S, D S = detPP K F n (tauS n β S) m (fun l => incB K F (fR S l)) := ⟨_, fun _ => rfl⟩
  have hG : ∀ S, (ffMap (Phi3 P0 n β).left).hom (G S) = D S ^ 2 := fun S => by
    rw [hGd, hDd]
    exact ffMap_det_grJ P0 hg n β S (fun b _ => hβ b) d hd m (fR S) (hm S)
  have hD0 : ∀ S, D S ≠ 0 := fun S => by rw [hDd]; exact hne S
  have hD2 : ∀ S, D S ^ 2 ≠ 0 := fun S => pow_ne_zero 2 (hD0 S)
  have hG0 : ∀ S, G S ≠ 0 := fun S e => hD2 S (by rw [← hG S, e, map_zero])
  have hc' : JacDivisors.pullback (Phi3 P0 n β).left (cubeZ P0 x0) =
      JacDivisors.div _ (D {0, 1, 2}) - JacDivisors.div _ (D {0, 1}) - JacDivisors.div _ (D {0, 2}) -
        JacDivisors.div _ (D {1, 2}) + JacDivisors.div _ (D {0}) + JacDivisors.div _ (D {1}) +
        JacDivisors.div _ (D {2}) := by
    rw [hcube]
    simp only [dS, hDd]
  have hA : G {0, 1, 2} * G {0} * G {1} * G {2} ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hG0 _) (hG0 _)) (hG0 _)) (hG0 _)
  have hB : G {0, 1} * G {0, 2} * G {1, 2} ≠ 0 := mul_ne_zero (mul_ne_zero (hG0 _) (hG0 _)) (hG0 _)
  have hh : G {0, 1, 2} * G {0} * G {1} * G {2} * (G {0, 1} * G {0, 2} * G {1, 2})⁻¹ ≠ 0 :=
    mul_ne_zero hA (inv_ne_zero hB)
  have hfm : (ffMap (Phi3 P0 n β).left).hom
      (G {0, 1, 2} * G {0} * G {1} * G {2} * (G {0, 1} * G {0, 2} * G {1, 2})⁻¹) =
      D {0, 1, 2} ^ 2 * D {0} ^ 2 * D {1} ^ 2 * D {2} ^ 2 * (D {0, 1} ^ 2 * D {0, 2} ^ 2 * D {1, 2} ^ 2)⁻¹ := by
    simp only [map_mul, map_inv₀, hG]
  have hA' : D {0, 1, 2} ^ 2 * D {0} ^ 2 * D {1} ^ 2 * D {2} ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hD2 _) (hD2 _)) (hD2 _)) (hD2 _)
  have hB' : D {0, 1} ^ 2 * D {0, 2} ^ 2 * D {1, 2} ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (hD2 _) (hD2 _)) (hD2 _)
  have hsq : ∀ S, JacDivisors.div (PP K F n).left (D S ^ 2) =
      JacDivisors.div (PP K F n).left (D S) + JacDivisors.div (PP K F n).left (D S) := fun S => div_sq_eq (hD0 S)
  have hCZ := cubeZ_mem P0 x0
  have hE : JacDivisors.div _ (G {0, 1, 2} * G {0} * G {1} * G {2} * (G {0, 1} * G {0, 2} * G {1, 2})⁻¹) -
      (cubeZ P0 x0 + cubeZ P0 x0) ∈ weilDivisors (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left :=
    (weilDivisors _).sub_mem (div_mem_weilDivisors _) ((weilDivisors _).add_mem hCZ hCZ)
  have key : JacDivisors.pullback (Phi3 P0 n β).left
      (JacDivisors.div _ (G {0, 1, 2} * G {0} * G {1} * G {2} * (G {0, 1} * G {0, 2} * G {1, 2})⁻¹) -
        (cubeZ P0 x0 + cubeZ P0 x0)) = 0 := by
    rw [JacDivisors.pullback_sub _ (div_mem_weilDivisors _) ((weilDivisors _).add_mem hCZ hCZ),
      JacDivisors.pullback_add _ hCZ hCZ, JacDivisors.pullback_div _ hh, hfm, hc',
      JacDivisors.div_mul hA' (inv_ne_zero hB'), JacDivisors.div_inv hB',
      JacDivisors.div_mul (mul_ne_zero (mul_ne_zero (hD2 _) (hD2 _)) (hD2 _)) (hD2 _),
      JacDivisors.div_mul (mul_ne_zero (hD2 _) (hD2 _)) (hD2 _), JacDivisors.div_mul (hD2 _) (hD2 _),
      JacDivisors.div_mul (mul_ne_zero (hD2 _) (hD2 _)) (hD2 _), JacDivisors.div_mul (hD2 _) (hD2 _)]
    simp only [hsq]
    abel
  refine ⟨2, two_pos, _, hh, ?_⟩
  rw [two_nsmul]
  exact sub_eq_zero.mp (eq_zero_of_pullback_surj (Phi3 P0 n β).left hsurj hE key)

end GrC

end RamanujanPetersson.ThetaCube


end


