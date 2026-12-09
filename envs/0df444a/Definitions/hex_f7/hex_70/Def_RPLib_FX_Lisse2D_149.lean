-- Prove2me | Definitions.hex_f7.hex_70.Def_RPLib_FX_Lisse2D_149
-- name    : RPLib_FX_Lisse2D_149
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:44:27.289521+00:00
-- url     : https://prove2.me/theorems/f770b9c9-1ed9-5e89-ba1f-0c3bfade6a7a
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 149
-- statement:
--   File 149 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
--   * `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
--   * `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_Gen`: S4-ThetaCube, file Gen (D-B4, part 6a): the line test at every point of the line
--   * `S4.Def_RP_ThetaCube_TrPP`: S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
--   * `S4.Def_RP_ThetaCube_Hook`: S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`
--   * `S4.Def_RP_JacFrob_Val3`: S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
--   * `S4.Def_RP_JacFrob_All`: S4-JacFrob, part All: `[a ≫ π_J] = σ_*[a]` for every `K`-point; `π_J` is the arithmetic Frobenius on `Pic(X-bar)`
--   * `S4.Def_RP_JacFrob_Tan`: S4-JacFrob, part Tan: **`dπ_J = 1`**
--   * `S4.Def_RP_JacFrob_Poly`: S4-JacFrob, part Poly: `ℤ[π] → End(J)` for `J = J_{F-bar}` and the kernel/degree bridge to `Pic⁰(X-bar)` (L23)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_ba.hex_4f.Def_RPLib_FX_Lisse2D_148

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 149

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
* `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
* `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_Gen`: S4-ThetaCube, file Gen (D-B4, part 6a): the line test at every point of the line
* `S4.Def_RP_ThetaCube_TrPP`: S4-ThetaCube, file TrPP (D-C1, part 4): the block trace identity on `X1^n`
* `S4.Def_RP_ThetaCube_Hook`: S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`
* `S4.Def_RP_JacFrob_Val3`: S4-JacFrob, part Val3: `π_J := π_J⁰ · (translation by cPt)` and `[a ≫ π_J] = σ_*[a]` over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_JacFrob_Hom`: S4-JacFrob, part Hom: `π_J` is a homomorphism of group objects
* `S4.Def_RP_JacFrob_All`: S4-JacFrob, part All: `[a ≫ π_J] = σ_*[a]` for every `K`-point; `π_J` is the arithmetic Frobenius on `Pic(X-bar)`
* `S4.Def_RP_JacFrob_Tan`: S4-JacFrob, part Tan: **`dπ_J = 1`**
* `S4.Def_RP_JacFrob_Poly`: S4-JacFrob, part Poly: `ℤ[π] → End(J)` for `J = J_{F-bar}` and the kernel/degree bridge to `Pic⁰(X-bar)` (L23)
-/

set_option autoImplicit false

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

variable (P0 : Place K F)

/-- **Interface to the geometry**: a principal positive multiple of `cubeZ P0 x0` on `J^3` gives the cube
relation numerically for `c φ := (φ ≫ τ_{x0})^* Θ` and all homomorphisms. -/
theorem cubeC_mem_numKer (hg : 0 < genusFK K F) (g : ℕ) (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g)
    (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hx0 : pt (Jac K F) x0 ∉ W P0)
    {n : ℕ} (hn : 0 < n) {h : (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left.functionField} (hh : h ≠ 0)
    (hZh : JacDivisors.div _ h = n • cubeZ P0 x0)
    (α β ga : Jac K F ⟶ Jac K F) [IsMonHom α] [IsMonHom β] [IsMonHom ga] :
    cubeC (fun φ => cpull (φ ≫ transl (Jac K F) x0).left (Theta P0)) α β ga ∈
      DegPoly.numKer (formTh K F g hdim) := by
  obtain ⟨hA, he⟩ := cpull_cubeZ_hom P0 hg x0 hx0 α β ga
  rw [← he]
  exact mem_numKer_of_cpull_div g hdim _ (cubeZ_mem P0 x0) hA hn hh hZh

end Theta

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

/-- **The slice with one variable row does not vanish** when `ℓ(H - Zsl) ≤ 1`. -/
theorem slice_ne_zero (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (j0 : Fin N) (hτ0 : τ j0 = i0) (hj0 : ∀ j, τ j = i0 → j = j0)
    (H : Places.Divisor K F) (hH : ∀ l, h l ∈ LFK K F H)
    (hH0 : ∀ a, a ≠ Sum.inl j0 → H (kPl (ptC K F n τ m p a)) = 0)
    (hinj : ∀ a b, a ≠ Sum.inl j0 → b ≠ Sum.inl j0 → kPl (ptC K F n τ m p a) = kPl (ptC K F n τ m p b) → a = b)
    (hli : LinearIndependent K h) (hell : ellFK K F (H - Zsl K F n τ m p j0) ≤ 1) :
    (Matrix.of (sliceRow K F n τ m i0 p h)).det ≠ 0 := by
  classical
  choose V hVs using fun (a : {a : Fin N ⊕ Fin r // a ≠ Sum.inl j0}) (l : Fin N ⊕ Fin r) =>
    Set.mem_range.mp (cval_mem (ptC K F n τ m p a.1) (phiX K F (h l)))
  have hrow : ∀ a : Fin N ⊕ Fin r, a ≠ Sum.inl j0 → ∀ j, a = Sum.inl j → τ j ≠ i0 := by
    rintro a ha j rfl e
    exact ha (by rw [hj0 j e])
  have hmem : ∀ c : Fin N ⊕ Fin r → K, Matrix.mulVec V c = 0 →
      ∑ l, c l • h l ∈ LFK K F (H - Zsl K F n τ m p j0) := by
    intro c hc
    refine comb_mem_LFK hg h H hH (Finset.univ.erase (Sum.inl j0)) (ptC K F n τ m p)
      (fun a ha => hH0 a (Finset.ne_of_mem_erase ha))
      (fun a ha b hb e => hinj a b (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb) e) c
      (fun a ha => ?_)
    have h2 := congrArg (algebraMap K F) (congrFun hc ⟨a, Finset.ne_of_mem_erase ha⟩)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero, hVs] at h2
    exact Eq.trans (Finset.sum_congr rfl fun l _ => mul_comm _ _) h2
  refine det_ne_zero_of_ker _ (Sum.inl j0) V (fun a l => ?_) ?_ ?_
  · rw [Matrix.of_apply, sliceRow_of_ne n τ m i0 p h (hrow a.1 a.2), hVs]
  · have e : (Matrix.of (sliceRow K F n τ m i0 p h)) (Sum.inl j0) = h := by
      funext l
      simp only [Matrix.of_apply, sliceRow, Sum.elim_inl, if_pos hτ0]
    rw [e]
    exact hli
  · haveI := finiteDimensional_LFK (K := K) (F := F) (H - Zsl K F n τ m p j0)
    let Φ : LinearMap.ker (Matrix.mulVecLin (V : Matrix {a : Fin N ⊕ Fin r // a ≠ Sum.inl j0} (Fin N ⊕ Fin r) K))
        →ₗ[K] LFK K F (H - Zsl K F n τ m p j0) :=
      { toFun := fun c => ⟨∑ l, c.1 l • h l, hmem c.1 c.2⟩
        map_add' := fun c d => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun a c => Subtype.ext (by simp [Finset.smul_sum, mul_smul]) }
    have hinjΦ : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hs : ∑ l, c.1 l • h l = 0 := congrArg Subtype.val hc
      exact Subtype.ext (funext fun l => Fintype.linearIndependent_iff.mp hli c.1 hs l)
    exact (LinearMap.finrank_le_finrank_of_injective hinjΦ).trans hell

/-- **The all-constant slice does not vanish** when `ℓ(H - Zall) = 0`. -/
theorem slice_ne_zero_const (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (hτ : ∀ j, τ j ≠ i0)
    (H : Places.Divisor K F) (hH : ∀ l, h l ∈ LFK K F H)
    (hH0 : ∀ a, H (kPl (ptC K F n τ m p a)) = 0)
    (hinj : ∀ a b, kPl (ptC K F n τ m p a) = kPl (ptC K F n τ m p b) → a = b)
    (hli : LinearIndependent K h) (hell : ellFK K F (H - Zall K F n τ m p) = 0) :
    (Matrix.of (sliceRow K F n τ m i0 p h)).det ≠ 0 := by
  classical
  choose V hVs using fun (a l : Fin N ⊕ Fin r) =>
    Set.mem_range.mp (cval_mem (ptC K F n τ m p a) (phiX K F (h l)))
  refine det_ne_zero_of_ker0 _ V (fun a l => ?_) (fun c hc => ?_)
  · rw [Matrix.of_apply, sliceRow_of_ne n τ m i0 p h (fun j _ => hτ j), hVs]
  · have hm : ∑ l, c l • h l ∈ LFK K F (H - Zall K F n τ m p) :=
      comb_mem_LFK hg h H hH Finset.univ (ptC K F n τ m p) (fun a _ => hH0 a)
        (fun a _ b _ e => hinj a b e) c (fun a _ => by
          have h2 := congrArg (algebraMap K F) (congrFun hc a)
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero, hVs] at h2
          exact Eq.trans (Finset.sum_congr rfl fun l _ => mul_comm _ _) h2)
    haveI := finiteDimensional_LFK (K := K) (F := F) (H - Zall K F n τ m p)
    have hbot : LFK K F (H - Zall K F n τ m p) = ⊥ := Submodule.finrank_eq_zero.mp hell
    rw [hbot, Submodule.mem_bot] at hm
    exact funext fun l => Fintype.linearIndependent_iff.mp hli c hm l

end NZ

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

/-- **The per-`S` line test, `β i0 ∉ S`**: both sides vanish at `z`. -/
theorem test_not_mem (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hS : β i0 ∉ S)
    (hW : pt (Jac K F) ((p ≫ psiE P0 n β S i0) * x0) ∉ W P0) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (hτ : ∀ j, τ j ≠ i0)
    (H : Places.Divisor K F) (hH : ∀ l, h l ∈ LFK K F H) (hH0 : ∀ a, H (kPl (ptC K F n τ m p a)) = 0)
    (hinj : ∀ a b, kPl (ptC K F n τ m p a) = kPl (ptC K F n τ m p b) → a = b)
    (hli : LinearIndependent K h) (hell : ellFK K F (H - Zall K F n τ m p) = 0) :
    Avoid (line K F n i0 p).left (JacDivisors.div (PP K F n).left (detPP K F n τ m h)) ∧
      Avoid ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0) ∧
      cpull (line K F n i0 p).left (JacDivisors.div (PP K F n).left (detPP K F n τ m h))
          ((p ≫ prj K F n i0).left (IsLocalRing.closedPoint K)) =
        cpull ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0)
          ((p ≫ prj K F n i0).left (IsLocalRing.closedPoint K)) := by
  have hne := slice_ne_zero_const hg n τ m h i0 p hτ H hH hH0 hinj hli hell
  obtain ⟨hA1, e1⟩ := cpull_detPP_kpt hg n τ m h i0 p
    (fun j _ l => ord_nonneg_of_mem_LFK (hH l) (hH0 (Sum.inl j)))
    (fun i l => ord_nonneg_of_mem_LFK (hH l) (hH0 (Sum.inr i))) hne
  obtain ⟨hA2, e2⟩ := cube_side_not_mem P0 hg n β S i0 p x0 hS hW
  refine ⟨hA1, hA2, ?_⟩
  rw [e1, e2, ord_slice_const n τ m h i0 p hτ hne]
  rfl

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

variable (n : ℕ) (β : Fin n → Fin 3) (i : Fin n) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {s : ℕ}
  (A : Fin s → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))

theorem isSat_badC (c : Finset (Fin 3) ⊕ (Fin n × Fin s) ⊕ (Fin n × Fin n)) :
    IsSat n i (badC P0 n β i x0 cK c2 A c) := by
  rcases c with S | ⟨k, l⟩ | ⟨k, k'⟩
  · exact isSat_preimage (constAlong_epsS P0 n β S i x0) _
  · rw [badC_mid]
    split_ifs with h
    · exact isSat_empty n i
    · exact isSat_preimage (constAlong_comp (constAlong_prj h) _) _
  · rw [badC_pair]
    split_ifs with h
    · exact isSat_empty n i
    · simp only [not_or] at h
      exact isSat_preimage (constAlong_mul (constAlong_comp (constAlong_prj h.1) _)
        (constAlong_inv (constAlong_comp (constAlong_prj h.2.1) _))) _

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

/-- **The per-`S` line test, `β i0 ∈ S`, at any point of the line**: both sides avoid and the determinant
side is the `Θ` side minus `H (p_{i0})` plus `Zsl (p_{i0})`. -/
theorem test_mem_gen (hg : 0 < genusFK K F) {W0 G : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (n : ℕ)
    (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hS : β i0 ∈ S)
    (hgood : IsGoodFor P0 W0 ((p ≫ psiE P0 n β S i0) * x0) G) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (j0 : Fin N) (hτ0 : τ j0 = i0)
    (hj0 : ∀ j, τ j = i0 → j = j0) (H : Places.Divisor K F) (hH : ∀ l, h l ∈ LFK K F H)
    (hH0 : ∀ a, a ≠ Sum.inl j0 → H (kPl (ptC K F n τ m p a)) = 0)
    (hinj : ∀ a b, a ≠ Sum.inl j0 → b ≠ Sum.inl j0 → kPl (ptC K F n τ m p a) = kPl (ptC K F n τ m p b) → a = b)
    (hli : LinearIndependent K h) (hcls : clsK K F G = clsK K F (H - Zsl K F n τ m p j0)) :
    Avoid (line K F n i0 p).left (JacDivisors.div (PP K F n).left (detPP K F n τ m h)) ∧
      Avoid ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0) ∧
      cpull (line K F n i0 p).left (JacDivisors.div (PP K F n).left (detPP K F n τ m h))
          ((p ≫ prj K F n i0).left (IsLocalRing.closedPoint K)) =
        cpull ((line K F n i0 p ≫ psiS P0 n β S) ≫ transl (Jac K F) x0).left (Theta P0)
          ((p ≫ prj K F n i0).left (IsLocalRing.closedPoint K)) - H (kPl (p ≫ prj K F n i0)) +
          Zsl K F n τ m p j0 (kPl (p ≫ prj K F n i0)) := by
  have hne := slice_ne_zero hg n τ m h i0 p j0 hτ0 hj0 H hH hH0 hinj hli
    ((ellFK_of_clsK_eq hcls).symm.trans hgood.ell).le
  obtain ⟨hτ, hm⟩ := reg_of_H n τ m h i0 p j0 hτ0 H hH hH0
  obtain ⟨hA1, e1⟩ := cpull_detPP_kpt hg n τ m h i0 p hτ hm hne
  obtain ⟨hA2, e2⟩ := cube_side_mem P0 hg hW n β S i0 p x0 hS hgood
  refine ⟨hA1, hA2, ?_⟩
  rw [e1, e2]
  exact ord_slice_gen hg n τ m h i0 p j0 hτ0 hj0 H hH hH0 hinj hne hgood.nonneg hgood.ell hcls _

end Gen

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
/-- **Pointwise form of the block trace identity.** -/
theorem trPP_val (hg : 0 < genusFK K F) (P0 : Place K F) (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3))
    (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (f : Places.Rfin K F) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (yR : LawRing K F →ₐ[K] K)
    (hp : (p ≫ psiS P0 n β S).left = Spec.map (CommRingCat.ofHom (yR : LawRing K F →+* K)) ≫ tauX d)
    (a' : Fin n → (Places.Rfin K F →ₐ[K] K))
    (ha : ∀ k ∈ blk n β S, kPl (p ≫ prj K F n k) = Sum.inl (ptP (a' k)))
    (hinj : Set.InjOn a' (blk n β S))
    (him : (blk n β S).image a' = ptSet (yR.comp (awayι (K := K) (lawPre K F).u0))) :
    RegAt (p.left (genericPoint _)) (fpull (psiS P0 n β S).left (trJ d f)) ∧
      RegAt (p.left (genericPoint _)) (∑ k ∈ blk n β S, fpull (prj K F n k).left (phiX K F (incB K F f))) ∧
      fpull p.left (fpull (psiS P0 n β S).left (trJ d f)) =
        fpull p.left (∑ k ∈ blk n β S, fpull (prj K F n k).left (phiX K F (incB K F f))) := by
  obtain ⟨hL1, hL2⟩ := trJ_val_of d yR f _ hp
  obtain ⟨hL3, hL4⟩ := regAt_fpull p.left (psiS P0 n β S).left hL1
  have hR : ∀ k ∈ blk n β S,
      RegAt (p.left (genericPoint _)) (fpull (prj K F n k).left (phiX K F (incB K F f))) ∧
        fpull p.left (fpull (prj K F n k).left (phiX K F (incB K F f))) = kff (a' k f) := fun k hk => by
    obtain ⟨h1, h2⟩ := fpull_phiX_incB hg (p ≫ prj K F n k) (a' k) (ha k hk) f
    obtain ⟨h3, h4⟩ := regAt_fpull p.left (prj K F n k).left h1
    exact ⟨h3, h4.trans h2⟩
  refine ⟨hL3, Subring.sum_mem _ fun k hk => (hR k hk).1, ?_⟩
  have hL : fpull p.left (fpull (psiS P0 n β S).left (trJ d f)) =
      kff (yR (awayι (K := K) (lawPre K F).u0 (traceS K f))) := hL4.trans hL2
  rw [hL, fpull_sum_of p.left _ _ fun k hk => (hR k hk).1, Finset.sum_congr rfl fun k hk => (hR k hk).2,
    show ∑ k ∈ blk n β S, kff (a' k f) = kff (∑ k ∈ blk n β S, a' k f) from (gff_sum _ _).symm]
  congr 1
  rw [trace_val, ← him, Finset.sum_image hinj]

end TrPP

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Hook =====
section

/-!
# S4-ThetaCube, file Hook (T8c): the `DegPoly` hypotheses for `D' = Θ_{x0} + [-1]^* Θ_{x0}`

For one translate `x0 ∉ W` and `c G := (polyEnd π G)^* D'` (`cD`):
* `hzero_D`, `hproj_D`, **`hD_D`** (`(D'^g) > 0` by multilinear expansion), `hsym_D` (exact);
* `CubePrincipal P0 x0`: a positive multiple of the cube divisor on `J^3` is principal;
* **`hcube_D`** and **`quad_D`** (the output of `DegPoly.quad_of_cube`), conditional on `CubePrincipal P0 x0`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Poly

end Poly

section Theta

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F) (hg : 0 < genusFK K F) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
  (hx0 : pt (Jac K F) x0 ∉ W P0) (g : ℕ) (hdim : ∀ x : (Jac K F).left, Order.height x ≤ g)
  (π : Jac K F ⟶ Jac K F) [IsMonHom π]

include hg hx0 in
theorem hproj_D (G : ℤ[X]) :
    formTh K F g hdim (fun _ => cD P0 x0 π G) =
      (degree (IsogDegB.polyEnd π G).left : ℤ) * formTh K F g hdim (fun _ => cD P0 x0 π 1) := by
  rw [formTh_apply, formTh_apply, cD, cD, iform_cD P0 hg x0 hx0, iform_cD P0 hg x0 hx0, polyEnd_one,
    Over.id_left, degree_id, Nat.cast_one, _root_.one_mul]

include hg hx0 in
theorem hD_D (hg' : ∃ x : (Jac K F).left, (g : ℕ∞) ≤ Order.height x) :
    formTh K F g hdim (fun _ => cD P0 x0 π 1) ≠ 0 := by
  rw [formTh_apply, cD, iform_cD P0 hg x0 hx0, polyEnd_one, Over.id_left, degree_id, Nat.cast_one,
    _root_.one_mul]
  exact (iform_DTh_pos P0 hg x0 hx0 g hdim hg').ne'

include hg hx0 in
theorem cube_cc (hZ : CubePrincipal P0 x0) (a b e : ℤ[X]) :
    cc P0 x0 π (a + b + e) - cc P0 x0 π (a + b) - cc P0 x0 π (a + e) - cc P0 x0 π (b + e) +
      cc P0 x0 π a + cc P0 x0 π b + cc P0 x0 π e ∈ DegPoly.numKer (formTh K F g hdim) := by
  obtain ⟨n, hn, h, hh, hZh⟩ := hZ
  have := cubeC_mem_numKer P0 hg g hdim x0 hx0 hn hh hZh (IsogDegB.polyEnd π a) (IsogDegB.polyEnd π b)
    (IsogDegB.polyEnd π e)
  simp only [cc, IsogDegB.polyEnd_add]
  exact this

include hg hx0 in
theorem hcube_D (hZ : CubePrincipal P0 x0) (a b e : ℤ[X]) :
    cD P0 x0 π (a + b + e) - cD P0 x0 π (a + b) - cD P0 x0 π (a + e) - cD P0 x0 π (b + e) +
      cD P0 x0 π a + cD P0 x0 π b + cD P0 x0 π e ∈ DegPoly.numKer (formTh K F g hdim) := by
  have h := add_mem (cube_cc P0 hg x0 hx0 g hdim π hZ a b e) (cube_cc P0 hg x0 hx0 g hdim π hZ (-a) (-b) (-e))
  simp only [cD_eq P0 hg x0 hx0, neg_add]
  convert h using 1
  abel

include hg hx0 in
/-- **The quadratic relation** (output of `DegPoly.quad_of_cube`) for `c G := (polyEnd π G)^* D'`. -/
theorem quad_D (hZ : CubePrincipal P0 x0) (a b : ℤ[X]) :
    ∃ e : AlgebraicCycle (Jac K F).left ℤ, ∀ n : ℤ,
      cD P0 x0 π (n * a + b) - (n ^ 2 • cD P0 x0 π a + n • e + cD P0 x0 π b) ∈
        DegPoly.numKer (formTh K F g hdim) :=
  DegPoly.quad_of_cube (formTh K F g hdim) (cD P0 x0 π) (hzero_D P0 hg x0 hx0 g hdim π)
    (hsym_D P0 hg x0 hx0 g hdim π) (hcube_D P0 hg x0 hx0 g hdim π hZ) a b

end Theta

end RamanujanPetersson.ThetaCube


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

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- **Values of `π_J`** on `K`-points over `D(u0) ∩ D(Φ u0)`: `[a ≫ π_J] = σ_*[a]`. -/
theorem jacPicEquiv_piJ (a : 𝟙_ (Over (Spec (.of (kbar Fq Ω)))) ⟶ Jac (kbar Fq Ω) (Fbar Fq F Ω))
    (z : BRing (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) →ₐ[kbar Fq Ω] kbar Fq Ω)
    (ha : a.left (IsLocalRing.closedPoint (kbar Fq Ω)) =
      jX0 (kbar Fq Ω) (Fbar Fq F Ω) (kpt (z.comp (IsScalarTower.toAlgHom (kbar Fq Ω)
        (LawRing (kbar Fq Ω) (Fbar Fq F Ω)) (BRing (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω)))))))) :
    ((Multiplicative.toAdd (jacPicEquiv _ _ (a ≫ piJ Fq F Ω hk)) : Pic0K _ _) : PicK _ _) =
      sigPic Fq F Ω hk ((Multiplicative.toAdd (jacPicEquiv _ _ a) : Pic0K _ _) : PicK _ _) := by
  rw [piJ, comp_mul_toUnit, cls_mul, jacPicEquiv_piJ0 Fq F Ω hk a z ha, cls_cPt, add_neg_cancel_right]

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

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- **`π_J` is a homomorphism of group objects.** -/
instance isMonHom_piJ : IsMonHom (piJ Fq F Ω hk) :=
  isMonHom_of_cls (piJ Fq F Ω hk) (sigPic Fq F Ω hk)
    (eJ (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω)))).opensRange
    (dense_eJ (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) (PhiS_u0_ne Fq F Ω hk)) fun a ha => by
    obtain ⟨z, hz⟩ := ptW (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) a ha
    exact jacPicEquiv_piJ Fq F Ω hk a z hz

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

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- **Values of `π_J` on all `K`-points**: `[a ≫ π_J] = σ_*[a]`. -/
theorem jacPicEquiv_piJ_all (a : 𝟙_ (Over (Spec (.of (kbar Fq Ω)))) ⟶ Jac (kbar Fq Ω) (Fbar Fq F Ω)) :
    ((Multiplicative.toAdd (jacPicEquiv _ _ (a ≫ piJ Fq F Ω hk)) : Pic0K _ _) : PicK _ _) =
      sigPic Fq F Ω hk ((Multiplicative.toAdd (jacPicEquiv _ _ a) : Pic0K _ _) : PicK _ _) :=
  cls_all (piJ Fq F Ω hk) (sigPic Fq F Ω hk)
    (eJ (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω)))).opensRange
    (dense_eJ (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) (PhiS_u0_ne Fq F Ω hk)) (fun b hb => by
      obtain ⟨z, hz⟩ := ptW (PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) b hb
      exact jacPicEquiv_piJ Fq F Ω hk b z hz) a

set_option synthInstance.maxHeartbeats 100000 in
/-- **`π_J` is the arithmetic Frobenius `π` on `Pic(X-bar)`** (review R4), through `Ψ : PicBar ≃+ PicK`. -/
theorem piBar_jacPicEquiv_piJ (a : 𝟙_ (Over (Spec (.of (kbar Fq Ω)))) ⟶ Jac (kbar Fq Ω) (Fbar Fq F Ω)) :
    (Psi Fq F Ω hk).symm ((Multiplicative.toAdd (jacPicEquiv _ _ (a ≫ piJ Fq F Ω hk)) : Pic0K _ _) : PicK _ _) =
      RamanujanPetersson.PicDescent.piBar Ω hk ((Psi Fq F Ω hk).symm ((Multiplicative.toAdd (jacPicEquiv _ _ a) : Pic0K _ _) : PicK _ _)) := by
  rw [jacPicEquiv_piJ_all, Psi_symm_sigPic]

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Tan =====
section

/-!
# S4-JacFrob, part Tan: **`dπ_J = 1`**

`Φ_S = symMap Φ_R` with `Φ_R b = (σ⁻¹ b)^q`, so every element of `Φ_S(S_g)` is a `q`-th power (`PhiS_pow_root`) and
every `K[ε]`-point of `D(Φ_S u0)` kills its `ε`-part (`snd_PhiS`, `q = 0` in `k-bar`). Hence `π_J` is constant on
tangent vectors: **`dφ_piJ : dφ π_J = 1`** (the hypothesis `hπ` of `IsogDegB.dφ_polyEnd`, `polyEnd_separable`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

end Gen

section Tan

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- **`dπ_J = 1`**: the `q`-Frobenius `π_J` of `J = J_{F-bar}` acts trivially on the tangent space at `0`. -/
theorem dφ_piJ : IsogDegB.dφ (piJ Fq F Ω hk) = 1 :=
  dφ_eq_one _ (PhiS_u0_ne Fq F Ω hk) (snd_PhiS Fq F Ω hk) (cPt Fq F Ω hk) (piJ Fq F Ω hk) rfl

end Tan

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_Poly =====
section

/-!
# S4-JacFrob, part Poly: `ℤ[π] → End(J)` for `J = J_{F-bar}` and the kernel/degree bridge to `Pic⁰(X-bar)` (L23)

* `piBar_mem_PicBar0`, **`piBar0 : Module.End ℤ (PicBar0 Ω hk)`** (the arithmetic Frobenius on `Pic⁰(X-bar)`);
* `Psi0Equiv_symm_piJ` (`π_J` acts on `J(k-bar) ≃ PicBar0` as `piBar0`);
* **`cls_polyEnd_piJ`** (`F(π_J)` acts as `aeval piBar0 F`), **`polyEnd_mul_piJ`**, `polyEnd_X_piJ` (the ring map `ℤ[π] → End(J)`);
* **`kerPtsEquiv_piJ`** (`Ker F(π_J)(k-bar) ≃ ker (aeval piBar0 F)`), **`degree_polyEnd_piJ`**
  (`deg F(π_J) = #ker (aeval piBar0 F)` for `p ∤ F(0)`: the `deg_eq_card_ker` field of `JacAlg.DegreeData`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- `π_J` acts on `J(k-bar) ≃ Pic⁰(X-bar)` as `piBar0` (review R4). -/
theorem Psi0Equiv_symm_piJ (a : 𝟙_ (Over (Spec (.of (kbar Fq Ω)))) ⟶ Jac (kbar Fq Ω) (Fbar Fq F Ω)) :
    (Psi0Equiv Fq F Ω hk).symm (Multiplicative.toAdd (jacPicEquiv _ _ (a ≫ piJ Fq F Ω hk))) =
      piBar0 Fq F Ω hk ((Psi0Equiv Fq F Ω hk).symm (Multiplicative.toAdd (jacPicEquiv _ _ a))) :=
  Subtype.ext (piBar_jacPicEquiv_piJ Fq F Ω hk a)

set_option synthInstance.maxHeartbeats 100000 in
/-- **The ring map `ℤ[π] → End(J)`**: `(PQ)(π_J) = Q(π_J) ≫ P(π_J)` (additivity: `IsogDegB.polyEnd_add`). -/
theorem polyEnd_mul_piJ (P Q : ℤ[X]) :
    IsogDegB.polyEnd (piJ Fq F Ω hk) (P * Q) =
      IsogDegB.polyEnd (piJ Fq F Ω hk) Q ≫ IsogDegB.polyEnd (piJ Fq F Ω hk) P :=
  polyEnd_mul_of_cls (piJ Fq F Ω hk) (Psi0Equiv Fq F Ω hk).symm (piBar0 Fq F Ω hk) (Psi0Equiv_symm_piJ Fq F Ω hk) P Q

set_option synthInstance.maxHeartbeats 100000 in
/-- **`Ker F(π_J)(k-bar) ≃ ker (F(π) on Pic⁰(X-bar))`.** -/
noncomputable def kerPtsEquiv_piJ (P : ℤ[X]) :
    IsogDegA.kerPts (Jac (kbar Fq Ω) (Fbar Fq F Ω)) (IsogDegB.polyEnd (piJ Fq F Ω hk) P) ≃
      LinearMap.ker (aeval (piBar0 Fq F Ω hk) P) :=
  kerPtsEquiv (piJ Fq F Ω hk) (Psi0Equiv Fq F Ω hk).symm (piBar0 Fq F Ω hk) (Psi0Equiv_symm_piJ Fq F Ω hk) P

set_option synthInstance.maxHeartbeats 100000 in
/-- **`deg F(π_J) = #ker (F(π) on Pic⁰(X-bar))` for `p ∤ F(0)`** (the `deg_eq_card_ker` field of `DegreeData`). -/
theorem degree_polyEnd_piJ (P : ℤ[X]) (hp : ¬ ((ringChar Fq : ℕ) : ℤ) ∣ P.coeff 0) :
    IsogDegA.degree (IsogDegB.polyEnd (piJ Fq F Ω hk) P).left =
      Nat.card (LinearMap.ker (aeval (piBar0 Fq F Ω hk) P)) := by
  have : CharP (kbar Fq Ω) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap Fq (kbar Fq Ω)).injective _
  exact degree_polyEnd_eq_card_ker (piJ Fq F Ω hk) (dφ_piJ Fq F Ω hk) (ringChar Fq) (Psi0Equiv Fq F Ω hk).symm
    (piBar0 Fq F Ω hk) (Psi0Equiv_symm_piJ Fq F Ω hk) P hp

end Spec

end RamanujanPetersson.JacFrob


end


