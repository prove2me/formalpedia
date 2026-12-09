-- Prove2me | Definitions.hex_1a.hex_93.Def_RPLib_FX_Lisse2D_150
-- name    : RPLib_FX_Lisse2D_150
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:04:22.857645+00:00
-- url     : https://prove2.me/theorems/1a937a18-a187-5438-afd0-92e6c662d750
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 150
-- statement:
--   File 150 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_NZS`: S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
--   * `S4.Def_RP_ThetaCube_TrPP`: S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_f7.hex_70.Def_RPLib_FX_Lisse2D_149

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 150

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_NZS`: S4-ThetaCube, file NZS (D-C1, part 11): the determinants `det_k` are nonzero
* `S4.Def_RP_ThetaCube_TrPP`: S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
-/

set_option autoImplicit false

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

variable (n : ℕ) (β : Fin n → Fin 3) (i : Fin n) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {s : ℕ}
  (A : Fin s → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))

theorem isSat_bad : IsSat n i (bad P0 n β i x0 cK c2 A) :=
  isSat_iUnion _ (isSat_badC P0 n β i x0 cK c2 A)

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

/-- **The per-`S` line test with its correction**, off the bad set of direction `i0`. -/
theorem test_S (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (n : ℕ)
    (β : Fin n → Fin 3) (i0 : Fin n) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (q0 : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)
    (hq0 : kPl q0 = P0) (hm0 : ∀ l, kPl (m l) ≠ P0) (hmm : ∀ l l', kPl (m l) = kPl (m l') → l = l')
    (hcK : ((Multiplicative.toAdd (jacPicEquiv K F cK) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hx0 : ((Multiplicative.toAdd (jacPicEquiv K F x0) : Pic0K K F) : PicK K F) =
      clsK K F (W0 + ∑ i, Finsupp.single (kPl (m i)) 1) -
        (2 * (genusFK K F : ℤ) + r - 2) • clsK K F (Finsupp.single P0 1))
    (hf : ∀ S : Finset (Fin 3), Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r → F)
    (hfH : ∀ S l, hf S l ∈ LFK K F (HS P0 n β S r)) (hli : ∀ S, LinearIndependent K (hf S))
    (S : Finset (Fin 3)) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hp : p.left (IsLocalRing.closedPoint K) ∉ bad P0 n β i0 x0 cK c2 (Matrix.vecCons q0 m)) :
    Avoid (line K F n i0 p).left (dS n β m hf S) ∧
      Avoid ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0) ∧
      cpull (line K F n i0 p).left (dS n β m hf S) ((p ≫ prj K F n i0).left (IsLocalRing.closedPoint K)) =
        cpull ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0)
          ((p ≫ prj K F n i0).left (IsLocalRing.closedPoint K)) + VS P0 n β S i0 p m (kPl (p ≫ prj K F n i0)) := by
  obtain ⟨hO, hP0, hpm, hpp⟩ := facts_of_not_mem_bad P0 n β i0 x0 cK c2 m q0 hq0 p hp
  by_cases hS : β i0 ∈ S
  · obtain ⟨G, hG⟩ := isGoodFor_of_mem P0 hg hW hcK hc2 _ (hO S)
    have hτ0 := tauS_j0S n β S i0 hS
    have hj0 : ∀ j, tauS n β S j = i0 → j = j0S n β S i0 hS := fun j h => tauS_inj n β S (h.trans hτ0.symm)
    have hne : ∀ a : Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r, a ≠ Sum.inl (j0S n β S i0 hS) →
        ∀ j, a = Sum.inl j → tauS n β S j ≠ i0 := by
      rintro a ha j rfl h
      exact ha (by rw [hj0 j h])
    have hmem : i0 ∈ Finset.univ.filter (fun k => β k ∈ S) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
    have hH : clsK K F (HS P0 n β S r) = ((genusFK K F : ℤ) + r +
        ((Finset.univ.filter (fun k => β k ∈ S)).erase i0).card) • clsK K F (Finsupp.single P0 1) := by
      rw [HS, clsK_zsmul_c, Finset.card_erase_of_mem hmem, Nat.cast_pred (Finset.card_pos.mpr ⟨i0, hmem⟩)]
      module
    have hcls := cls_test P0 n β S i0 p x0 (tauS n β S) m (j0S n β S i0 hS) hτ0 (tauS_inj n β S)
      (tauS_iff n β S) hx0 hH hG
    obtain ⟨a1, a2, e⟩ := test_mem_gen P0 hg hW n β S i0 p x0 hS hG (tauS n β S) m (hf S) (j0S n β S i0 hS) hτ0
      hj0 (HS P0 n β S r) (hfH S) (fun a ha => H0_ptC P0 n β S (tauS n β S) m p i0 hP0 hm0 a (hne a ha))
      (fun a b ha hb e => inj_ptC n (tauS n β S) m p i0 (tauS_inj n β S) hpm hpp hmm a b (hne a ha) (hne b hb) e)
      (hli S) hcls
    refine ⟨a1, a2, e.trans ?_⟩
    rw [Zsl_eq n β S (tauS n β S) m p i0 (j0S n β S i0 hS) hτ0 (tauS_inj n β S) (tauS_iff n β S), VS, if_pos hS,
      Vp, YS, Finsupp.sub_apply]
    ring
  · have hW' : pt (Jac K F) ((p ≫ psiE P0 n β S i0) * x0) ∉ W P0 := (hO S).1.1
    have hτ : ∀ j, tauS n β S j ≠ i0 := fun j h => hS (by rw [← h]; exact tauS_mem n β S j)
    have hi0 : i0 ∉ Finset.univ.filter (fun k => β k ∈ S) := fun h => hS (Finset.mem_filter.mp h).2
    have hd : (HS P0 n β S r - Zall K F n (tauS n β S) m p).deg = (genusFK K F : ℤ) - 1 := by
      rw [PlacesK.Divisor.deg_sub, deg_Zall, HS, Finsupp.smul_single_one, deg_single']
      ring
    have he : ((Multiplicative.toAdd (jacPicEquiv K F ((p ≫ psiE P0 n β S i0) * x0)) : Pic0K K F) : PicK K F) =
        clsK K F (W0 - (HS P0 n β S r - Zall K F n (tauS n β S) m p)) -
          ((genusFK K F : ℤ) - 1) • clsK K F (Finsupp.single P0 1) := by
      rw [map_mul, jacPic_psiE, toAdd_mul, toAdd_ofAdd, AddSubgroup.coe_add, AddSubmonoidClass.coe_finsetSum, hx0,
        Finset.erase_eq_of_notMem hi0]
      simp only [coe_ajCls]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← clsK_sum,
        Zall_split n β S (tauS n β S) m p (tauS_inj n β S) (tauS_iff n β S), HS]
      simp only [clsK_sub, clsK_add, clsK_zsmul_c]
      module
    have hell := ell_zero_of_not_mem_W P0 hg hW _ hd he hW'
    obtain ⟨a1, a2, e⟩ := test_not_mem P0 hg n β S i0 p x0 hS hW' (tauS n β S) m (hf S) hτ (HS P0 n β S r) (hfH S)
      (fun a => H0_ptC P0 n β S (tauS n β S) m p i0 hP0 hm0 a (fun j _ => hτ j))
      (fun a b e => inj_ptC n (tauS n β S) m p i0 (tauS_inj n β S) hpm hpp hmm a b (fun j _ => hτ j)
        (fun j _ => hτ j) e) (hli S) hell
    refine ⟨a1, a2, e.trans ?_⟩
    rw [VS, if_neg hS, Finsupp.coe_zero, Pi.zero_apply, add_zero]

end Asm1

end RamanujanPetersson.ThetaCube


end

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

/-- **Off the bad set of `i0`, `det_k ≠ 0`** (the slice computations of `test_S`). -/
theorem detPP_ne_zero_at (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (n : ℕ)
    (β : Fin n → Fin 3) (i0 : Fin n) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (q0 : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)
    (hq0 : kPl q0 = P0) (hm0 : ∀ l, kPl (m l) ≠ P0) (hmm : ∀ l l', kPl (m l) = kPl (m l') → l = l')
    (hcK : ((Multiplicative.toAdd (jacPicEquiv K F cK) : Pic0K K F) : PicK K F) =
        clsK K F W0 - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F)
    (hx0 : ((Multiplicative.toAdd (jacPicEquiv K F x0) : Pic0K K F) : PicK K F) =
      clsK K F (W0 + ∑ i, Finsupp.single (kPl (m i)) 1) -
        (2 * (genusFK K F : ℤ) + r - 2) • clsK K F (Finsupp.single P0 1))
    (hf : ∀ S : Finset (Fin 3), Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r → F)
    (hfH : ∀ S l, hf S l ∈ LFK K F (HS P0 n β S r)) (hli : ∀ S, LinearIndependent K (hf S))
    (S : Finset (Fin 3)) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hp : p.left (IsLocalRing.closedPoint K) ∉ bad P0 n β i0 x0 cK c2 (Matrix.vecCons q0 m)) :
    detPP K F n (tauS n β S) m (hf S) ≠ 0 := by
  obtain ⟨hO, hP0, hpm, hpp⟩ := facts_of_not_mem_bad P0 n β i0 x0 cK c2 m q0 hq0 p hp
  by_cases hS : β i0 ∈ S
  · obtain ⟨G, hG⟩ := isGoodFor_of_mem P0 hg hW hcK hc2 _ (hO S)
    have hτ0 := tauS_j0S n β S i0 hS
    have hj0 : ∀ j, tauS n β S j = i0 → j = j0S n β S i0 hS := fun j h => tauS_inj n β S (h.trans hτ0.symm)
    have hne : ∀ a : Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r, a ≠ Sum.inl (j0S n β S i0 hS) →
        ∀ j, a = Sum.inl j → tauS n β S j ≠ i0 := by
      rintro a ha j rfl h
      exact ha (by rw [hj0 j h])
    have hmem : i0 ∈ Finset.univ.filter (fun k => β k ∈ S) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
    have hH : clsK K F (HS P0 n β S r) = ((genusFK K F : ℤ) + r +
        ((Finset.univ.filter (fun k => β k ∈ S)).erase i0).card) • clsK K F (Finsupp.single P0 1) := by
      rw [HS, clsK_zsmul_c, Finset.card_erase_of_mem hmem, Nat.cast_pred (Finset.card_pos.mpr ⟨i0, hmem⟩)]
      module
    have hcls := cls_test P0 n β S i0 p x0 (tauS n β S) m (j0S n β S i0 hS) hτ0 (tauS_inj n β S)
      (tauS_iff n β S) hx0 hH hG
    have hH0 : ∀ a, a ≠ Sum.inl (j0S n β S i0 hS) →
        HS P0 n β S r (kPl (ptC K F n (tauS n β S) m p a)) = 0 :=
      fun a ha => H0_ptC P0 n β S (tauS n β S) m p i0 hP0 hm0 a (hne a ha)
    have hsl := slice_ne_zero hg n (tauS n β S) m (hf S) i0 p (j0S n β S i0 hS) hτ0 hj0 (HS P0 n β S r) (hfH S)
      hH0 (fun a b ha hb e => inj_ptC n (tauS n β S) m p i0 (tauS_inj n β S) hpm hpp hmm a b (hne a ha)
        (hne b hb) e) (hli S) ((ellFK_of_clsK_eq hcls).symm.trans hG.ell).le
    obtain ⟨hτ, hm⟩ := reg_of_H n (tauS n β S) m (hf S) i0 p (j0S n β S i0 hS) hτ0 (HS P0 n β S r) (hfH S) hH0
    exact detPP_ne_of_slice hg n _ m _ i0 p hτ hm hsl
  · have hW' : pt (Jac K F) ((p ≫ psiE P0 n β S i0) * x0) ∉ W P0 := (hO S).1.1
    have hτ : ∀ j, tauS n β S j ≠ i0 := fun j h => hS (by rw [← h]; exact tauS_mem n β S j)
    have hi0 : i0 ∉ Finset.univ.filter (fun k => β k ∈ S) := fun h => hS (Finset.mem_filter.mp h).2
    have hd : (HS P0 n β S r - Zall K F n (tauS n β S) m p).deg = (genusFK K F : ℤ) - 1 := by
      rw [PlacesK.Divisor.deg_sub, deg_Zall, HS, Finsupp.smul_single_one, deg_single']
      ring
    have he : ((Multiplicative.toAdd (jacPicEquiv K F ((p ≫ psiE P0 n β S i0) * x0)) : Pic0K K F) : PicK K F) =
        clsK K F (W0 - (HS P0 n β S r - Zall K F n (tauS n β S) m p)) -
          ((genusFK K F : ℤ) - 1) • clsK K F (Finsupp.single P0 1) := by
      rw [map_mul, jacPic_psiE, toAdd_mul, toAdd_ofAdd, AddSubgroup.coe_add, AddSubmonoidClass.coe_finsetSum, hx0,
        Finset.erase_eq_of_notMem hi0]
      simp only [coe_ajCls]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← clsK_sum,
        Zall_split n β S (tauS n β S) m p (tauS_inj n β S) (tauS_iff n β S), HS]
      simp only [clsK_sub, clsK_add, clsK_zsmul_c]
      module
    have hell := ell_zero_of_not_mem_W P0 hg hW _ hd he hW'
    have hH0 : ∀ a, HS P0 n β S r (kPl (ptC K F n (tauS n β S) m p a)) = 0 :=
      fun a => H0_ptC P0 n β S (tauS n β S) m p i0 hP0 hm0 a (fun j _ => hτ j)
    have hsl := slice_ne_zero_const hg n (tauS n β S) m (hf S) i0 p hτ (HS P0 n β S r) (hfH S) hH0
      (fun a b e => inj_ptC n (tauS n β S) m p i0 (tauS_inj n β S) hpm hpp hmm a b (fun j _ => hτ j)
        (fun j _ => hτ j) e) (hli S) hell
    exact detPP_ne_of_slice hg n _ m _ i0 p (fun j _ l => ord_nonneg_of_mem_LFK (hfH S l) (hH0 (Sum.inl j)))
      (fun i l => ord_nonneg_of_mem_LFK (hfH S l) (hH0 (Sum.inr i))) hsl

end NZS

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_TrPP =====
section

/-!
# S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
* `blk n β S := {k | β k ∈ S}` (the coordinates multiplied in `psiS P0 n β S`);
* `trace_val`: at a `K`-point `yR` of the chart, `yR (tr f) = Σ_{ψ ∈ ptSet yR} ψ f`;
* `trPP_val`: at a `K`-point `p` of `X1^n` such that `p ≫ ψ_S` lies on the translated chart at `yR` and the block points
  `p ≫ pr_k` (`k ∈ blk`) are the distinct points of `yR`, both sides of the identity are regular with equal values;
* **`trPP`**: if this holds on a nonempty open, `ψ_S^* (trJ d f) = Σ_{k ∈ blk} pr_k^* (phiX f)` in `K(X1^n)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR RamanujanPetersson.JacLaw
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section TrPP

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical in
/-- **The block trace identity** `ψ_S^* (trJ d f) = Σ_{k ∈ blk} pr_k^* (phiX f)`, from its values at the `K`-points
of a nonempty open. -/
theorem trPP (hg : 0 < genusFK K F) (P0 : Place K F) (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3))
    (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (f : Places.Rfin K F) {V : Set (PP K F n).left} (hV : IsOpen V)
    (hne : V.Nonempty)
    (hH : ∀ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n, p.left (genericPoint _) ∈ V →
      ∃ yR : LawRing K F →ₐ[K] K,
        (p ≫ psiS P0 n β S).left = Spec.map (CommRingCat.ofHom (yR : LawRing K F →+* K)) ≫ tauX d ∧
        ∃ a' : Fin n → (Places.Rfin K F →ₐ[K] K),
          (∀ k ∈ blk n β S, kPl (p ≫ prj K F n k) = Sum.inl (ptP (a' k))) ∧ Set.InjOn a' (blk n β S) ∧
            (blk n β S).image a' = ptSet (yR.comp (awayι (K := K) (lawPre K F).u0))) :
    fpull (psiS P0 n β S).left (trJ d f) =
      ∑ k ∈ blk n β S, fpull (prj K F n k).left (phiX K F (incB K F f)) :=
  eq_of_kpt _ _ hV hne fun p hp => by
    obtain ⟨yR, hp', a', ha, hinj, him⟩ := hH p hp
    exact trPP_val hg P0 n β S d f p yR hp' a' ha hinj him

end TrPP

end RamanujanPetersson.ThetaCube


end


