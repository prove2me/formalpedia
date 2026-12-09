-- Prove2me | Definitions.hex_77.hex_1b.Def_RPLib_FX_Lisse2D_142
-- name    : RPLib_FX_Lisse2D_142
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:12:24.091023+00:00
-- url     : https://prove2.me/theorems/771b952b-cb32-59b0-b1c4-393636778297
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 142
-- statement:
--   File 142 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
--   * `S4.Def_RP_JacComplete_Fam`: The Jacobian (unit S4-JacComplete), part `Fam`: **L21, families of divisors give maps to `J`**
--   * `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
--   * `S4.Def_RP_ThetaSquare_Riem`: Unit S4-ThetaSquare, file Riem: the `K`-points of `W_{g-1}` (Riemann's theorem, point form; Milne III.5.2)
--   * `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
--   * `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
--   * `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
--   * `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
--   * `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
--   * `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
--   * `S4.Def_RP_ThetaCube_Cst`: S4-ThetaCube, file Cst (D-C1, part 3): constants and values of `phiX f` at `K`-points
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_e4.hex_3a.Def_RPLib_FX_Lisse2D_141

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 142

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
* `S4.Def_RP_JacComplete_Fam`: The Jacobian (unit S4-JacComplete), part `Fam`: **L21, families of divisors give maps to `J`**
* `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
* `S4.Def_RP_ThetaSquare_Riem`: Unit S4-ThetaSquare, file Riem: the `K`-points of `W_{g-1}` (Riemann's theorem, point form; Milne III.5.2)
* `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
* `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
* `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
* `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
* `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
* `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_Pick`: S4-ThetaCube, file Pick (D-C3, part 1): a generic choice of the auxiliary points `m`
* `S4.Def_RP_ThetaCube_Cst`: S4-ThetaCube, file Cst (D-C1, part 3): constants and values of `phiX f` at `K`-points
-/

set_option autoImplicit false

-- ===== S4.Def_RP_JacComplete_Proper =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**

Route AJ (NOTES, session 6 decision): the Abel-Jacobi map `ajX1 P0 : X1 = Sym¹ X ⟶ J` (AJCo) gives
`Φ_n : X1^n ⟶ J`, `(Q_1, …, Q_n) ↦ Σ ([Q_i] - [P0])` (products in `Over (Spec K)`, hom-group law of `J`).
* `exists_inl`, `exists_plc`, `exists_chartPt`: every place of `F` is the center of a `K`-point of a chart of `X1`;
* `X1O`, `ιO`, `ajO P0 : X1O ⟶ J`, `exists_kX1`: every `ajK P0 Q` is the image of a `K`-point of `X1`;
* `PP n = X1^n` (`isProper_PP`), `PhiN P0 n : PP n ⟶ J`, `exists_pt`: the value `Σ ajCls P0 (t i)` is attained;
* `surjective_PhiN`: `Φ_g` is surjective (closed image, contains every closed point by `exists_eff_rep`, `J` Jacobson);
* **`isProper_Jac : IsProper (Jac K F).hom`** (`UniversallyClosed.of_comp_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Proper

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

instance universallyClosed_PhiN (n : ℕ) : UniversallyClosed (PhiN P0 n).left := by
  haveI : UniversallyClosed ((PhiN P0 n).left ≫ (Jac K F).hom) := by
    rw [Over.w (PhiN P0 n)]; infer_instance
  exact UniversallyClosed.of_comp_of_isSeparated (PhiN P0 n).left (Jac K F).hom

/-- **`Φ_g` is surjective.** -/
theorem surjective_PhiN : Function.Surjective (PhiN P0 (genusFK K F)).left := by
  haveI : JacobsonSpace (Jac K F).left := LocallyOfFiniteType.jacobsonSpace (Jac K F).hom
  have hcl : closedPoints (Jac K F).left ⊆ Set.range (PhiN P0 (genusFK K F)).left := by
    intro j hj
    let a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F :=
      Over.homMk (pointOfClosedPoint (Jac K F).hom j hj) (pointOfClosedPoint_comp _ _ _)
    obtain ⟨t, ht⟩ := exists_eff_rep P0 (Multiplicative.toAdd (jacPicEquiv K F a)).2
    obtain ⟨p, hp⟩ := exists_pt P0 (genusFK K F) t
    have hs : ((∑ i, ajCls K F P0 (t i) : Pic0K K F) : PicK K F) =
        ((Multiplicative.toAdd (jacPicEquiv K F a) : Pic0K K F) : PicK K F) := by
      rw [ht, AddSubmonoidClass.coe_finsetSum]
      show ∑ i, (clsK K F (Finsupp.single (t i) 1) - clsK K F (Finsupp.single P0 1)) = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, natCast_zsmul]
    have e : p ≫ PhiN P0 (genusFK K F) = a := by
      apply (jacPicEquiv K F).injective
      rw [hp, show (∑ i, ajCls K F P0 (t i)) = Multiplicative.toAdd (jacPicEquiv K F a) from Subtype.ext hs]
      rfl
    refine ⟨p.left (IsLocalRing.closedPoint K), ?_⟩
    have h2 : (p ≫ PhiN P0 (genusFK K F)).left (IsLocalRing.closedPoint K) = j := by
      rw [e]
      exact pointOfClosedPoint_apply (Jac K F).hom j hj _
    exact h2
  have h := closure_minimal hcl (PhiN P0 (genusFK K F)).left.isClosedMap.isClosed_range
  rw [closure_closedPoints] at h
  exact fun j => h (Set.mem_univ j)

variable (K F) in
/-- **L19: the Jacobian is proper over `K`.** -/
instance isProper_Jac : IsProper (Jac K F).hom := by
  obtain ⟨Q⟩ := PlacesK.nonempty_infPlace K F
  haveI hs : Surjective (PhiN (Sum.inr Q : Place K F) (genusFK K F)).left := ⟨surjective_PhiN _⟩
  haveI : UniversallyClosed ((PhiN (Sum.inr Q : Place K F) (genusFK K F)).left ≫ (Jac K F).hom) := by
    rw [Over.w (PhiN (Sum.inr Q : Place K F) (genusFK K F))]; infer_instance
  haveI := UniversallyClosed.of_comp_surjective (PhiN (Sum.inr Q : Place K F) (genusFK K F)).left (Jac K F).hom
  exact {}

end Proper

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_Fam =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Fam`: **L21, families of divisors give maps to `J`**

Milne III.6.1 for split families. Let `V` be smooth over `K` (`V`, `V ×_K V` integral), `U ⊆ V` a dense open and
`p q : U ⟶ X1^n` over `K`, i.e. `2n` sections of `X × U → U`; the family is `D = Σ Γ_{p_i} - Σ Γ_{q_i}` with fibres
`D_u = Σ [p_i(u)] - Σ [q_i(u)]` of degree `0`.
* `kPl x`: the place of `F` (closed point of `X`) of a `K`-point `x` of `X1`; `kPl_spec`: `x ≫ ajO P0 = ajK P0 (kPl x)`;
* `prj n i : X1^n ⟶ X1` (projections), `PhiN_val`: `Φ_n (x_1, …, x_n) = Σ ([kPl x_i] - [P0])`;
* `famDiv a b = Σ [a_i] - Σ [b_i]`, `famU P0 U p q : U ⟶ J` (`Φ_n ∘ p - Φ_n ∘ q`), `famU_val`;
* **`existsUnique_famJ`**: there is a unique `φ : V ⟶ J` over `K` with `φ(u) = [D_u]` (in `Pic⁰(X)`, via L20
  `jacPicEquiv`) for every `K`-point `u` of `U`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Fam

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The projections `X1^n ⟶ X1`. -/
noncomputable def prj : (n : ℕ) → Fin n → (PP K F n ⟶ X1O K F)
  | 0 => fun i => i.elim0
  | n + 1 => Fin.lastCases (snd (PP K F n) (X1O K F)) (fun j => fst (PP K F n) (X1O K F) ≫ prj n j)

/-- **Value of `Φ_n`** at a `K`-point: `Σ ([kPl x_i] - [P0])`. -/
theorem PhiN_val (P0 : Place K F) (n : ℕ) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) :
    jacPicEquiv K F (p ≫ PhiN P0 n) = Multiplicative.ofAdd (∑ i, ajCls K F P0 (kPl (p ≫ prj K F n i))) := by
  induction n with
  | zero =>
    show jacPicEquiv K F (p ≫ (1 : PP K F 0 ⟶ Jac K F)) = _
    rw [MonObj.comp_one, map_one, Finset.univ_eq_empty, Finset.sum_empty, ofAdd_zero]
  | succ n ih =>
    let p' : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n ⊗ X1O K F := p
    show jacPicEquiv K F (p' ≫ (fst (PP K F n) (X1O K F) ≫ PhiN P0 n * snd (PP K F n) (X1O K F) ≫ ajO P0)) =
      Multiplicative.ofAdd (∑ i : Fin (n + 1), ajCls K F P0 (kPl (p' ≫
        (Fin.lastCases (snd (PP K F n) (X1O K F)) (fun j => fst (PP K F n) (X1O K F) ≫ prj K F n j) i :
          PP K F n ⊗ X1O K F ⟶ X1O K F))))
    rw [MonObj.comp_mul, map_mul, ← Category.assoc p' (fst (PP K F n) (X1O K F)),
      ← Category.assoc p' (snd (PP K F n) (X1O K F)), ih, jacPicEquiv_ajO, Fin.sum_univ_castSucc, ofAdd_add]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Category.assoc]

end Fam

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

/-- **`W_{g-1} = Φ_{g-1}(X1^{g-1}) ⊆ J`** (Milne III.5.1, for the base point `P0`). -/
def W : Set (Jac K F).left := Set.range (PhiN P0 (n0 K F)).left

theorem isIrreducible_W : IsIrreducible (W P0) := by
  rw [W, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ (PP K F (n0 K F)).left).image _
    (PhiN P0 (n0 K F)).left.continuous.continuousOn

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

/-- A point of `W = Φ_n(X1^n)` that is closed is the image of a `K`-point of `X1^n`. -/
theorem exists_kpt_of_mem_range (n : ℕ) (x : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hx : x.left (IsLocalRing.closedPoint K) ∈ Set.range (PhiN P0 n).left) :
    ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n, p ≫ PhiN P0 n = x := by
  obtain ⟨y, hy⟩ := hx
  have hcl : IsClosed ({x.left (IsLocalRing.closedPoint K)} : Set (Jac K F).left) :=
    (pointEquivClosedPoint (Jac K F).hom ⟨x.left, Over.w x⟩).2
  haveI : JacobsonSpace (PP K F n).left := LocallyOfFiniteType.jacobsonSpace (PP K F n).hom
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    (Z := (PhiN P0 n).left ⁻¹' {x.left (IsLocalRing.closedPoint K)}) ⟨y, hy⟩
    (hcl.preimage (PhiN P0 n).left.continuous).isLocallyClosed
  let p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n :=
    Over.homMk (pointOfClosedPoint (PP K F n).hom z hzc) (pointOfClosedPoint_comp _ _ _)
  refine ⟨p, ?_⟩
  apply Over.OverMorphism.ext
  refine ext_of_apply_closedPoint_eq (Jac K F).hom (Over.w _) (Over.w _) ?_
  have h2 : (p ≫ PhiN P0 n).left (IsLocalRing.closedPoint K) = (PhiN P0 n).left z := by
    show (PhiN P0 n).left (pointOfClosedPoint (PP K F n).hom z hzc (IsLocalRing.closedPoint K)) = _
    exact congrArg (PhiN P0 n).left (pointOfClosedPoint_apply (PP K F n).hom z hzc _)
  rw [h2]
  exact hz

end Riem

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

/-- The underlying map of schemes of `f_e`. -/
noncomputable def feX (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : X1 K F ⟶ (Jac K F).left :=
  (fe P0 e).left

theorem feX_kpt (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :
    feX P0 e (q.left (IsLocalRing.closedPoint K)) = (q ≫ fe P0 e).left (IsLocalRing.closedPoint K) :=
  rfl

variable (c0 : K) (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

/-- The plus-curve chart `Spec R2 → X1` as a map of schemes. -/
noncomputable def ι2 : Spec (.of (R2 c0 a i0)) ⟶ X1 K F := (plusX c0 a i0).left

end Curve1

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

/-- **Every `K`-point of `X1` lies in a chart `{c0}`**, at a point centered at `kPl q`. -/
theorem exists_chart0 (hg : 0 < genusFK K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :
    ∃ c0 : K, ∃ ψ0 : SymRing K (Bc F c0) 1 →ₐ[K] K, IsCenter (kPl q) (ψ0.comp diag1) ∧
      q.left (IsLocalRing.closedPoint K) = colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (op (idx0 c0))
        (kpt (A := SymRing K (Bc F c0) 1) ψ0) := by
  have hx : IsClosed ({q.left (IsLocalRing.closedPoint K)} : Set (X1 K F)) :=
    JacChunk.isClosed_singleton_apply (𝟙 (Spec (.of K))) (toSpecK K (algebraMap K[X] F X) 1) q.left (Over.w q) _
      (JacChunk.isClosed_specPt _)
  obtain ⟨A, p, hp⟩ := cht_cov (K := K) (F := F) _ hx
  have hpc : IsClosed ({p} : Set (cht K F A)) := by
    haveI := isOpenImmersion_ιX1 (K := K) (F := F) A
    have hinj := (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A).isOpenEmbedding.injective
    have h := hx.preimage (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A).isOpenEmbedding.continuous
    have e2 : (⇑(colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A)) ⁻¹'
        {q.left (IsLocalRing.closedPoint K)} = {p} := by
      ext w
      simp only [Set.mem_preimage]
      rw [← hp]
      exact hinj.eq_iff
    exact (congrArg IsClosed e2).mp h
  obtain ⟨ψ, rfl⟩ := exists_kpt (K := K) (A := SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1) p hpc
  have hc0 : A.unop.2.choose ∈ A.unop.1 := A.unop.2.choose_spec
  let f : A ⟶ op (idx0 A.unop.2.choose) :=
    (homOfLE (Subtype.coe_le_coe.1 (Finset.singleton_subset_iff.2 hc0) : idx0 A.unop.2.choose ≤ A.unop)).op
  refine ⟨A.unop.2.choose, ψ.comp (chartMap (algebraMap K[X] F X) 1 (leOfHom f.unop)), ?_, ?_⟩
  · have key2 : (ψ.comp (chartMap (algebraMap K[X] F X) 1 (leOfHom f.unop))).comp diag1 =
        (ψ.comp diag1).comp (Subalgebra.inclusion (chartRing_mono _ (leOfHom f.unop))) := by
      rw [AlgHom.comp_assoc, chartMap, symMap_diag1, AlgHom.comp_assoc]
    rw [key2, kPl_chart hg q A ψ hp.symm]
    exact isCenter_restrict (leOfHom f.unop) _ (isCenter_plA A.unop (ψ.comp diag1))
  · have key : (symDiagram K (algebraMap K[X] F X) 1).map f
          (kpt (A := SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1) ψ) =
        kpt (A := SymRing K (Bc F A.unop.2.choose) 1)
          (ψ.comp (chartMap (algebraMap K[X] F X) 1 (leOfHom f.unop))) := by
      rw [symDiagram_map]
      exact SpecMap_kpt (A := SymRing K (Bc F A.unop.2.choose) 1)
        (B := SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1)
        (chartMap (algebraMap K[X] F X) 1 (leOfHom f.unop)) ψ
    rw [← hp, ← key, ← colimit.w (symDiagram K (algebraMap K[X] F X) 1) f]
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

theorem comp_mu1 (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) :
    lift e q ≫ mu1 P0 = q ≫ fe P0 e := by
  rw [mu1, MonObj.comp_mul, lift_snd_assoc, lift_fst, comp_fe]

/-- The bad pairs `(e, q)`: `AJ(q) e ∈ W` but `AJ(q)² e c_2 ∉ jX0 (X0)`. -/
def Bad : Set (Jac K F ⊗ X1O K F).left :=
  (mu1 P0).left ⁻¹' W P0 ∩ (mu2 P0 c2).left ⁻¹' (Set.range (jX0 K F))ᶜ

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

/-- A `K`-point of `X1^n` with prescribed coordinates. -/
theorem exists_pt_coord (hg : 0 < genusFK K F) (P0 : Place K F) :
    ∀ (n : ℕ) (t : Fin n → Place K F), ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n,
      ∀ i, kPl (p ≫ prj K F n i) = t i
  | 0, _ => ⟨𝟙 _, fun i => i.elim0⟩
  | n + 1, t => by
    obtain ⟨p, hp⟩ := exists_pt_coord hg P0 n (fun i => t (Fin.castSucc i))
    obtain ⟨q, hq⟩ := exists_kPl_eq hg P0 (t (Fin.last n))
    refine ⟨lift p q, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · show kPl (lift p q ≫ (Fin.lastCases (snd (PP K F n) (X1O K F))
        (fun j => fst (PP K F n) (X1O K F) ≫ prj K F n j) (Fin.last n) : PP K F n ⊗ X1O K F ⟶ X1O K F)) = _
      rw [Fin.lastCases_last, lift_snd, hq]
    · show kPl (lift p q ≫ (Fin.lastCases (snd (PP K F n) (X1O K F))
        (fun j => fst (PP K F n) (X1O K F) ≫ prj K F n j) (Fin.castSucc j) : PP K F n ⊗ X1O K F ⟶ X1O K F)) = _
      rw [Fin.lastCases_castSucc, lift_fst_assoc, hp]

variable (P0 : Place K F) in
/-- `e_M : X1^g ⟶ J`, `p ↦ c_3 Φ_g(p)⁻¹`. -/
noncomputable def eM (c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : PP K F (genusFK K F) ⟶ Jac K F :=
  toUnit (PP K F (genusFK K F)) ≫ c3 * (PhiN P0 (genusFK K F))⁻¹

theorem comp_eM (P0 : Place K F) (c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (genusFK K F)) :
    p ≫ eM P0 c3 = c3 * (p ≫ PhiN P0 (genusFK K F))⁻¹ := by
  rw [eM, MonObj.comp_mul, ← Category.assoc, toUnit_unique (p ≫ toUnit _) (𝟙 _), Category.id_comp,
    GrpObj.comp_inv]

/-- `e_M` is surjective on `K`-points. -/
theorem eM_surj (P0 : Place K F) (c3 x : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (genusFK K F), p ≫ eM P0 c3 = x := by
  obtain ⟨t, ht⟩ := exists_eff_rep P0
    (Multiplicative.toAdd (jacPicEquiv K F c3) - Multiplicative.toAdd (jacPicEquiv K F x)).2
  obtain ⟨p, hp⟩ := exists_pt P0 (genusFK K F) t
  have hs : (∑ i, ajCls K F P0 (t i) : Pic0K K F) =
      Multiplicative.toAdd (jacPicEquiv K F c3) - Multiplicative.toAdd (jacPicEquiv K F x) := by
    apply Subtype.ext
    rw [coe_sum_ajCls, clsK_sum, ← ht]
  refine ⟨p, (jacPicEquiv K F).injective ?_⟩
  rw [comp_eM, _root_.map_mul, map_inv, hp, hs]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  abel

end Curve8

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Ord =====
section

/-!
# S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders

* `val_chart_algebraMap`: on a singleton chart, the stalk valuation at `kpt ψ0` is `≤ 1` on the chart ring
  and `< 1` exactly on `ker ψ0`;
* `ord_chart_kpt`: `ord_{kpt ψ0} h = P.ord (psiA h)` for the center `P` of `ψ0`;
* **`ord_kpt`**: `ord_{q} g = (kPl q).ord (PsiX g)`; `ord_phiX_kpt`; `ord_genericPoint_X1 = 0`;
* `isClosed_of_coheight_X1`; **`eq_of_kpt_X1`**: Weil divisors on `X1` agree if they agree at `K`-points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.JacLaw RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Ord

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **D-B1 (dictionary on `X1`).** The order of a rational function at a `K`-point `q` of `X1` is the order
of the corresponding element of `F` at the place `kPl q`. -/
theorem ord_kpt (hg : 0 < genusFK K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (g : (X1 K F).functionField) :
    Scheme.ord g (q.left (IsLocalRing.closedPoint K)) = (kPl q).ord (PsiX K F g) := by
  obtain ⟨c, ψ0, hcen, hq⟩ := exists_chart0 hg q
  haveI := isOpenImmersion_ιX1 (K := K) (F := F) (Ac K c)
  haveI : IsLocallyNoetherian ((symDiagram K (algebraMap K[X] F X) 1).obj (Ac K c)) :=
    (inferInstance : IsLocallyNoetherian (cht K F (Ac K c)))
  haveI : IsIntegral (colimit (symDiagram K (algebraMap K[X] F X) 1)) :=
    (inferInstance : IsIntegral (X1 K F))
  haveI : IsLocallyNoetherian (colimit (symDiagram K (algebraMap K[X] F X) 1)) :=
    (inferInstance : IsLocallyNoetherian (X1 K F))
  have h1 := ord_ffMap_openImm (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (Ac K c)) g
    (kpt (A := SymRing K (Bc F c) 1) ψ0)
  have h2 := ord_chart_kpt c ψ0 hcen
    ((ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (Ac K c))).hom g)
  have h3 : PsiX K F g =
      psiA K F (Ac K c) ((ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (Ac K c))).hom g) := by
    rw [← PsiA_eq_PsiX (Ac K c)]
    rfl
  rw [hq, h3]
  exact h1.symm.trans h2

theorem ord_phiX_kpt (hg : 0 < genusFK K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (f : F) :
    Scheme.ord (phiX K F f) (q.left (IsLocalRing.closedPoint K)) = (kPl q).ord f := by
  rw [ord_kpt hg, PsiX_phiX]

theorem div_kpt (hg : 0 < genusFK K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (g : (X1 K F).functionField) :
    JacDivisors.div (X1 K F) g (q.left (IsLocalRing.closedPoint K)) = (kPl q).ord (PsiX K F g) :=
  ord_kpt hg q g

end Ord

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

/-- Nonnegative order at the place of `q` ⇒ regular at the point `q`. -/
theorem exists_stalk_of_ord (hg : 0 < genusFK K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (f : F)
    (hf : 0 ≤ (kPl q).ord f) {x : (X1O K F).left} (hx : x = q.left (IsLocalRing.closedPoint K)) :
    ∃ w : (X1O K F).left.presheaf.stalk x, algebraMap _ (X1O K F).left.functionField w = phiX K F f := by
  subst hx
  obtain ⟨w, hw⟩ := mem_range_algebraMap_stalk_of_ord_nonneg (q.left (IsLocalRing.closedPoint K))
    (phiX K F f) (fun z hz h1 => by
      by_cases hzq : z = q.left (IsLocalRing.closedPoint K)
      · subst hzq
        rw [ord_phiX_kpt hg]
        exact hf
      · exact absurd hz (not_specializes_of_coheight (coheight_kpt_X1 q) h1 hzq))
  exact ⟨w, hw⟩

end Slice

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

/-- `Y_S := Σ_{k ∈ block S, k ≠ i0} [p_k] + Σ [m_l]` (`= Zsl_S` when `β i0 ∈ S`). -/
noncomputable def YS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) {r : ℕ} (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) :
    Places.Divisor K F :=
  ∑ k ∈ (Finset.univ.filter (fun k => β k ∈ S)).erase i0, Finsupp.single (kPl (p ≫ prj K F n k)) (1 : ℤ) +
    ∑ i, Finsupp.single (kPl (m i)) (1 : ℤ)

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

/-- `x_M : X1^g ⟶ J`, `p ↦ c_3 Φ_g(p)`. -/
noncomputable def xM (c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : PP K F (genusFK K F) ⟶ Jac K F :=
  toUnit (PP K F (genusFK K F)) ≫ c3 * PhiN P0 (genusFK K F)

theorem comp_xM (c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (genusFK K F)) :
    p ≫ xM P0 c3 = c3 * (p ≫ PhiN P0 (genusFK K F)) := by
  rw [xM, MonObj.comp_mul, ← Category.assoc, toUnit_unique (p ≫ toUnit _) (𝟙 _), Category.id_comp]

end Pick

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Cst =====
section

/-!
# S4-ThetaCube, file Cst (D-C1, part 3): constants and values of `phiX f` at `K`-points
* `gff_eq_toStalk`, `gff_surjective` (on `Spec` of a field), `gff_sum`;
* `PsiX_stalkMap_val`, `PsiX_fpull_kff`: `PsiX` of the constant `c` pulled back to `X1` is `algebraMap K F c`;
* `fpull_phiX_val`: `phiX f` is regular at a `K`-point `q` with `0 ≤ ord f`, with value `kff c`, `cval q (phiX f) = c`;
* **`fpull_phiX_incB`**: at `q` with `kPl q = inl (ptP φ)`, `fpull q (phiX (incB r)) = kff (φ r)`.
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

section Gff

end Gff

section Cst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- Regularity and value of `phiX f` at a `K`-point `q` with `0 ≤ ord_q f`. -/
theorem fpull_phiX_val (hg : 0 < genusFK K F) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F) (f : F)
    (hf : 0 ≤ (kPl q).ord f) :
    RegAt (q.left (genericPoint _)) (phiX K F f) ∧
      ∃ c : K, fpull q.left (phiX K F f) = kff c ∧ cval K F q (phiX K F f) = algebraMap K F c := by
  obtain ⟨w, hw⟩ := exists_stalk_of_ord hg q f hf (x := q.left (genericPoint _))
    (congrArg (fun y => q.left y) (Subsingleton.elim (α := Spec (.of K)) _ _))
  obtain ⟨w', hw'⟩ := exists_stalk_of_ord hg q f hf
    (x := (toUnit (X1O K F) ≫ q).left (genericPoint (X1O K F).left)) (toUnit_comp_apply q _)
  obtain ⟨c, hc⟩ : ∃ c : K, kff c = fpull q.left (phiX K F f) := gff_surjective _
  refine ⟨(regAt_iff _ _).mpr ⟨w, hw⟩, c, hc.symm, ?_⟩
  obtain ⟨-, h2⟩ := regAt_fpull (toUnit (X1O K F)).left q.left ((regAt_iff _ _).mpr ⟨w', hw'⟩)
  have h3 : cval K F q (phiX K F f) = PsiX K F (fpull (toUnit (X1O K F)).left (kff c)) := by
    rw [hc]
    exact congrArg (PsiX K F) h2.symm
  rw [h3]
  exact PsiX_fpull_kff c

end Cst

end RamanujanPetersson.ThetaCube


end


