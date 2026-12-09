-- Prove2me | Definitions.hex_7c.hex_ff.Def_RPLib_FX_Lisse2D_151
-- name    : RPLib_FX_Lisse2D_151
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:05:29.114065+00:00
-- url     : https://prove2.me/theorems/7cffdaa2-87ea-5139-a05e-5ed0827ba883
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 151
-- statement:
--   File 151 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaCube_NZS`: S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
--   * `S4.Def_RP_ThetaCube_TrOpen`: S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
--   * `S4.Def_RP_ThetaCube_Asm2`: S4-ThetaCube, file Asm2 (D-B4, part 6c): the pull-back of the cube divisor along `Φ3` and the assembly
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_1a.hex_93.Def_RPLib_FX_Lisse2D_150

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 151

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaCube_NZS`: S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
* `S4.Def_RP_ThetaCube_TrOpen`: S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
* `S4.Def_RP_ThetaCube_Asm2`: S4-ThetaCube, file Asm2 (D-B4, part 6c): the pull-back of the cube divisor along `Φ3` and the assembly
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ThetaCube_NZS =====
section

/-!
# S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
* `detPP_ne_of_slice`: a nonzero slice forces `det_k ≠ 0`;
* `detPP_ne_zero_at`: off the bad set of a direction `i0`, the slice is nonzero (the two branches of `test_S`);
* `exists_not_mem_bad`: a `K`-point off the bad set (`J`acobson, `bad ≠ univ`);
* **`detPP_ne_zero`**: `det_k ≠ 0` for every block `S` (hypotheses of `cube_PP`, `n > 0`).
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

section NZS

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **`det_k ≠ 0` for every block `S`** (hypotheses of `cube_PP`, `0 < n`). -/
theorem detPP_ne_zero (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (n : ℕ)
    (hn : 0 < n) (β : Fin n → Fin 3) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (q0 : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)
    (hq0 : kPl q0 = P0) (hm0 : ∀ l, kPl (m l) ≠ P0) (hmm : ∀ l l', kPl (m l) = kPl (m l') → l = l')
    (hcK : ((Multiplicative.toAdd (jacPicEquiv K F cK) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hx0 : ((Multiplicative.toAdd (jacPicEquiv K F x0) : Pic0K K F) : PicK K F) =
      clsK K F (W0 + ∑ i, Finsupp.single (kPl (m i)) 1) -
        (2 * (genusFK K F : ℤ) + r - 2) • clsK K F (Finsupp.single P0 1))
    (hx0g : pt (Jac K F) x0 ∈ Ogood P0 cK c2)
    (hf : ∀ S : Finset (Fin 3), Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r → F)
    (hfH : ∀ S l, hf S l ∈ LFK K F (HS P0 n β S r)) (hli : ∀ S, LinearIndependent K (hf S))
    (S : Finset (Fin 3)) : detPP K F n (tauS n β S) m (hf S) ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_not_mem_bad P0 hg n β ⟨0, hn⟩ x0 cK c2 (Matrix.vecCons q0 m) hx0g
  exact detPP_ne_zero_at P0 hg hW n β ⟨0, hn⟩ x0 cK c2 m q0 hq0 hm0 hmm hcK hc2 hx0 hf hfH hli S p hp

end NZS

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

/-- **The block trace identity on `X1^n`** once the open `ψ_S⁻¹ VJ` is nonempty. -/
theorem trPP_open (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3))
    (hS : (blk n β S).card = genusFK K F) (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hd : ((Multiplicative.toAdd (jacPicEquiv K F d) : Pic0K K F) : PicK K F) =
      thetaK K F - (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1)) (f : Places.Rfin K F)
    (hne : ((psiS P0 n β S).left ⁻¹' VJ P0 d).Nonempty) :
    fpull (psiS P0 n β S).left (trJ d f) =
      ∑ k ∈ blk n β S, fpull (prj K F n k).left (phiX K F (incB K F f)) :=
  trPP hg P0 n β S d f ((isOpen_VJ P0 d).preimage (psiS P0 n β S).left.continuous) hne
    fun p hp => hH_of_mem P0 hg n β S hS d hd p hp

end TrOpen

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Asm2 =====
section

/-!
# S4-ThetaCube, file Asm2 (D-B4, part 6c): the pull-back of the cube divisor along `Φ3` and the assembly
* `cpull_PB`: `cpull` of `Φ3^* cubeZ` along any curve into `X1^n` is the signed sum of the seven `Θ` sides;
* **`cube_PP`**: `Φ3^* cubeZ` is the signed sum of the seven determinant divisors `dS` (by `eq_zero_of_lines`).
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

section Asm2

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **The cube relation on `X1^n`** (D-B4): `Φ3^* cubeZ` is the signed sum of the determinant divisors. -/
theorem cube_PP (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (n : ℕ)
    (β : Fin n → Fin 3) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (q0 : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)
    (hq0 : kPl q0 = P0) (hm0 : ∀ l, kPl (m l) ≠ P0) (hmm : ∀ l l', kPl (m l) = kPl (m l') → l = l')
    (hcK : ((Multiplicative.toAdd (jacPicEquiv K F cK) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hx0 : ((Multiplicative.toAdd (jacPicEquiv K F x0) : Pic0K K F) : PicK K F) =
      clsK K F (W0 + ∑ i, Finsupp.single (kPl (m i)) 1) -
        (2 * (genusFK K F : ℤ) + r - 2) • clsK K F (Finsupp.single P0 1))
    (hx0g : pt (Jac K F) x0 ∈ Ogood P0 cK c2)
    (hf : ∀ S : Finset (Fin 3), Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r → F)
    (hfH : ∀ S l, hf S l ∈ LFK K F (HS P0 n β S r)) (hli : ∀ S, LinearIndependent K (hf S))
    [IsDominant (Phi3 P0 n β).left] :
    JacDivisors.pullback (Phi3 P0 n β).left (cubeZ P0 x0) =
      dS n β m hf {0, 1, 2} - dS n β m hf {0, 1} - dS n β m hf {0, 2} - dS n β m hf {1, 2} +
        dS n β m hf {0} + dS n β m hf {1} + dS n β m hf {2} := by
  have hd : ∀ S, dS n β m hf S ∈ weilDivisors (PP K F n).left := fun S => div_mem_weilDivisors _
  have hd7 : dS n β m hf {0, 1, 2} - dS n β m hf {0, 1} - dS n β m hf {0, 2} - dS n β m hf {1, 2} +
      dS n β m hf {0} + dS n β m hf {1} + dS n β m hf {2} ∈ weilDivisors (PP K F n).left :=
    (weilDivisors _).add_mem ((weilDivisors _).add_mem ((weilDivisors _).add_mem ((weilDivisors _).sub_mem
      ((weilDivisors _).sub_mem ((weilDivisors _).sub_mem (hd _) (hd _)) (hd _)) (hd _)) (hd _)) (hd _)) (hd _)
  have hPB := JacDivisors.pullback_mem_weilDivisors (Phi3 P0 n β).left (cubeZ P0 x0)
  refine (sub_eq_zero.mp (eq_zero_of_lines ((weilDivisors _).sub_mem hd7 hPB)
    (fun i => bad P0 n β i x0 cK c2 (Matrix.vecCons q0 m)) (fun i => isClosed_bad P0 n β i x0 cK c2 _)
    (fun i => bad_ne_univ P0 n β i x0 cK c2 _ hg hx0g) (fun i => isSat_bad P0 n β i x0 cK c2 _)
    fun i p hp => ?_)).symm
  have t := fun S => test_S P0 hg hW n β i x0 cK c2 m q0 hq0 hm0 hmm hcK hc2 hx0 hf hfH hli S p hp
  obtain ⟨aPB, ePB⟩ := cpull_PB P0 hg n β x0 (line K F n i p) (t {0, 1, 2}).2.1 (t {0, 1}).2.1 (t {0, 2}).2.1
    (t {1, 2}).2.1 (t {0}).2.1 (t {1}).2.1 (t {2}).2.1
  have a7 := avoid_cube7 (line K F n i p).left (t {0, 1, 2}).1 (t {0, 1}).1 (t {0, 2}).1 (t {1, 2}).1
    (t {0}).1 (t {1}).1 (t {2}).1
  refine ⟨avoid_sub _ a7 aPB, ?_⟩
  rw [cpull_sub _ hd7 hPB a7 aPB, cpull_cube7 _ (hd {0, 1, 2}) (hd {0, 1}) (hd {0, 2}) (hd {1, 2}) (hd {0})
    (hd {1}) (hd {2}) (t {0, 1, 2}).1 (t {0, 1}).1 (t {0, 2}).1 (t {1, 2}).1 (t {0}).1 (t {1}).1 (t {2}).1, ePB]
  simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add, Pi.sub_apply,
    Pi.add_apply]
  rw [(t {0, 1, 2}).2.2, (t {0, 1}).2.2, (t {0, 2}).2.2, (t {1, 2}).2.2, (t {0}).2.2, (t {1}).2.2, (t {2}).2.2]
  have hc := congrArg (fun D : Places.Divisor K F => D (kPl (p ≫ prj K F n i))) (cancel_VS P0 n β i p m)
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at hc
  linarith

end Asm2

end RamanujanPetersson.ThetaCube


end


