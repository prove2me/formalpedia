-- Prove2me | Definitions.hex_46.hex_97.Def_RPLib_FX_Lisse2D_092
-- name    : RPLib_FX_Lisse2D_092
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:08:55.512669+00:00
-- url     : https://prove2.me/theorems/469744fa-71c5-5d4c-91cb-b66af6780e39
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 092
-- statement:
--   File 092 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
--   * `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
--   * `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
--   * `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
--   * `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
--   * `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
--   * `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
--   * `S4.Def_RP_EtCompact_RelA1e`: S4-EtCompact, O9c assembly A7c (RelA1e): the boundary vertical `bdE`, `α₁` is surjective
--   * `S4.Def_RP_EtCompact_RelA1j`: S4-EtCompact, O9c assembly A7c' (RelA1j): `α₁` is injective
--   * `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
--   * `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_b3.hex_78.Def_RPLib_FX_Lisse2D_089
import Definitions.hex_87.hex_6f.Def_RPLib_FX_Lisse2D_090
import Definitions.hex_e1.hex_43.Def_RPLib_FX_Lisse2D_091

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 092

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
* `S4.Def_RP_JacLaw_RRk`: S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacComplete_PicMv`: The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_ThetaSquare_Def`: Unit S4-ThetaSquare, file Def: the theta divisor `Θ` of the Jacobian (L38, Milne III.5)
* `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
* `S4.Def_RP_ThetaSquare_PlusC`: Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`
* `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
* `S4.Def_RP_ThetaCube_Eff`: S4-ThetaCube, file Eff (D-B3, part 2): the residual divisor of a slice of `det_k`
* `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
* `S4.Def_RP_EtCompact_RelA1e`: S4-EtCompact, O9c assembly A7c (RelA1e): the boundary vertical `bdE`, `α₁` is surjective
* `S4.Def_RP_EtCompact_RelA1j`: S4-EtCompact, O9c assembly A7c' (RelA1j): `α₁` is injective
* `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
* `S4.Def_RP_Lefschetz_PDiv3`: S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_JacRRFam_I =====
section

/-!
# Riemann-Roch over an arbitrary field, part I: the classical statements for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (e.g. `K = k(V)`, non-perfect and infinite):
`L(D)`, `ℓ(D) = dim_K L(D)`, the genus, canonical divisors; Riemann-Roch
`ℓ(D) - ℓ(W - D) = deg D + ℓ(0) - g`; and when the full constant field is `K` (`constField K F = ⊥`,
e.g. a geometrically integral curve over `K`): `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section ConcreteK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem exists_isCanonicalFK : ∃ W : Places.Divisor K F, IsCanonicalFK K F W :=
  Data.exists_isCanonicalK ffDataK_axioms

/-- **Riemann-Roch** over any field `K`: `ℓ(D) - ℓ(W - D) = deg D + ℓ(0) - g`. -/
theorem riemannRochFK {W : Places.Divisor K F} (hW : IsCanonicalFK K F W) (D : Places.Divisor K F) :
    (ellFK K F D : ℤ) - ellFK K F (W - D) = D.deg + ellFK K F 0 - genusFK K F :=
  Data.riemannRochK ffDataK_axioms hW D

theorem riemann_inequalityFK (D : Places.Divisor K F) :
    D.deg + ellFK K F 0 - genusFK K F ≤ ellFK K F D :=
  Data.riemann_inequalityK ffDataK_axioms D

/-- `ℓ(D) = deg D + ℓ(0) - g` once `deg D > 2g - 2ℓ(0)` (any constant field). -/
theorem ellFK_eq_of_large_deg {D : Places.Divisor K F}
    (hD : 2 * (genusFK K F : ℤ) - 2 * ellFK K F 0 < D.deg) :
    (ellFK K F D : ℤ) = D.deg + ellFK K F 0 - genusFK K F :=
  Data.ell_eq_of_large_degDK ffDataK_axioms hD

/-! #### Full constant field `K` (`ℓ(0) = 1`), e.g. a geometrically integral curve over `K` -/

section FullConstantFieldK

end FullConstantFieldK

end ConcreteK

/-! ### The pole-divisor family and constant field extensions (port of S3 `RR_D` to any `K`) -/

section PoleFamilyK

end PoleFamilyK

section ConstantFieldExtensionK

end ConstantFieldExtensionK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacLaw_RRk =====
section

/-!
# S4-JacLaw, file O4c: the Riemann-Roch dictionary for the chart ring `B = Rfin K F`

* `IsInf H`: `H` vanishes at the finite places. `Linf H := L(H) ∩ B` as a `K`-subspace of `B`;
  `finrank_Linf` (`= ℓ(H)`, since `L(H) ⊆ B`), `finrank_Linf_eq` (`= deg H + 1 - g` for `deg H ≥ 2g - 1`).
* `mul_mem_Linf`, `poleDiv f = (-div f) ⊔ 0`, `mem_Linf_poleDiv`.
* `ExactPole s Pinf N`: `ord_P s = -N` at `Pinf` and `0` at the other infinite places. Then
  `s ∈ Linf (N • ptInf Pinf)`, `L(H) ∩ s B = s L(H - N Pinf)` (`mem_Linf_sub_of_mul`) and `dim_K B/(s) = N`
  (`finrank_quot_of_exactPole`, when `deg Pinf = 1`).
* `deg_eq_one`: over an algebraically closed `K` every place has degree one; `constField_eq_bot'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section RRk

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem isInf_poleDiv (b : Places.Rfin K F) : IsInf (poleDiv (K := K) (incB K F b)) := fun P => by
  have := ord_incB_nonneg P b
  simp only [poleDiv, Finsupp.sup_apply, Finsupp.neg_apply, PlacesK.div_apply, Places.Place.ord_inl,
    Finsupp.coe_zero, Pi.zero_apply]
  exact sup_eq_right.mpr (by omega)

theorem deg_poleDiv_nonneg (f : F) : 0 ≤ (poleDiv (K := K) f).deg :=
  deg_nonneg_of_nonneg le_sup_right

end RRk

section AlgClosed

end AlgClosed

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_SecB =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)

* `card_of_cnt_le_one`: converse of `div_of_card`: if all zeros of `s` are simple, `#Z = deg Hn`.
* `exactPoleH_of_nonpos`: no zeros at infinity gives `ExactPoleH s (poleDiv s)`.
* `ord_inr_prod`: `q(x) = ∏_{c ∈ Λ} (x - c)` has a pole of order `≥ #Λ` at every infinite place.
* `secOf g Λ := g · q_Λ(x)`; **`exists_secOf`**: for `g ≠ 0` with simple zeros, for all large generic `Λ`,
  `secOf g Λ` has exact poles, only simple zeros, and zero set `Z(g) ∪ {x ∈ Λ}`.
* **`exists_secP`**: through every closed point there is such a family of sections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecB

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem exactPoleH_of_nonpos {s : Rfin K F} (hs : ∀ Q : HeightOneSpectrum (Rinf K F), Places.ord Q (incB K F s) ≤ 0) :
    ExactPoleH s (poleDiv (K := K) (incB K F s)) := by
  intro P
  have := hs P
  simp only [poleDiv, Finsupp.sup_apply, Finsupp.neg_apply, PlacesK.div_apply, Places.Place.ord_inr,
    Finsupp.coe_zero, Pi.zero_apply]
  omega

end SecB

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacChunkB_Grp =====
section

/-!
# Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`

* `GO := Over.mk (sG H)`; `kval a := PtT (a (closed point))` for a `k`-point `a : 𝟙_ ⟶ GO`;
* `hom_ext_kpt`: maps `B ⟶ GO` out of a reduced `B` locally of finite type agree once they agree on `k`-points;
* `kval_mul`, `kval_inv`, `kval_one'`: the values of `μ`, `ginv`, `η` on `k`-points;
* `grpObj`: `GrpObj GO` with `one := η`, `mul := μ`, `inv := ginv`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

lemma oneO_mul : C.oneO ▷ C.GO ≫ C.mulO = (λ_ C.GO).hom := by
  refine C.hom_ext_kpt (by show IsReduced (pullback (𝟙 _) (sG C.H)); infer_instance)
    (by show LocallyOfFiniteType (pullback.fst (𝟙 _) (sG C.H) ≫ 𝟙 _); infer_instance) _ _ fun p => ?_
  have h1 := C.kval_mul (p ≫ C.oneO ▷ C.GO)
  have h2 := C.kval_one' (p ≫ fst _ _)
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd] at h1 h2
  rw [h1, h2, _root_.one_mul, leftUnitor_hom]

lemma mul_oneO : C.GO ◁ C.oneO ≫ C.mulO = (ρ_ C.GO).hom := by
  refine C.hom_ext_kpt (by show IsReduced (pullback (sG C.H) (𝟙 _)); infer_instance)
    (by show LocallyOfFiniteType (pullback.fst (sG C.H) (𝟙 _) ≫ sG C.H); infer_instance) _ _ fun p => ?_
  have h1 := C.kval_mul (p ≫ C.GO ◁ C.oneO)
  have h2 := C.kval_one' (p ≫ snd _ _)
  simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd] at h1 h2
  rw [h1, h2, _root_.mul_one, rightUnitor_hom]

lemma mulO_assoc : C.mulO ▷ C.GO ≫ C.mulO = (α_ C.GO C.GO C.GO).hom ≫ C.GO ◁ C.mulO ≫ C.mulO := by
  refine C.hom_ext_kpt
    (by show IsReduced (pullback (pullback.fst (sG C.H) (sG C.H) ≫ sG C.H) (sG C.H)); infer_instance)
    (by show LocallyOfFiniteType (pullback.fst (pullback.fst (sG C.H) (sG C.H) ≫ sG C.H) (sG C.H) ≫
      pullback.fst (sG C.H) (sG C.H) ≫ sG C.H); infer_instance) _ _ fun p => ?_
  have h1 := C.kval_mul (p ≫ C.mulO ▷ C.GO)
  have h2 := C.kval_mul (p ≫ fst _ _)
  have h3 := C.kval_mul (p ≫ (α_ C.GO C.GO C.GO).hom ≫ C.GO ◁ C.mulO)
  have h4 := C.kval_mul (p ≫ (α_ C.GO C.GO C.GO).hom ≫ snd _ _)
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst, whiskerLeft_snd,
    associator_hom_fst, associator_hom_snd_fst, associator_hom_snd_snd] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, _root_.mul_assoc]

lemma invO_left : lift C.invO (𝟙 C.GO) ≫ C.mulO = toUnit _ ≫ C.oneO := by
  refine C.hom_ext_kpt (by show IsReduced (G C.H); infer_instance)
    (by show LocallyOfFiniteType (sG C.H); infer_instance) _ _ fun p => ?_
  have h1 := C.kval_mul (p ≫ lift C.invO (𝟙 C.GO))
  have h2 := C.kval_one' (p ≫ toUnit _)
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
    Category.comp_id] at h1 h2
  rw [h1, h2, C.kval_inv, inv_mul_cancel]

lemma invO_right : lift (𝟙 C.GO) C.invO ≫ C.mulO = toUnit _ ≫ C.oneO := by
  refine C.hom_ext_kpt (by show IsReduced (G C.H); infer_instance)
    (by show LocallyOfFiniteType (sG C.H); infer_instance) _ _ fun p => ?_
  have h1 := C.kval_mul (p ≫ lift (𝟙 C.GO) C.invO)
  have h2 := C.kval_one' (p ≫ toUnit _)
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
    Category.comp_id] at h1 h2
  rw [h1, h2, C.kval_inv, mul_inv_cancel]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_PicMv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicMv` (L20: generators of `Pic⁰` by the moving lemma)

Over an algebraically closed `K`:
* `placeDeg_one`, `deg_single_one`, `eq_zero_of_nonneg_of_deg` (an effective divisor of degree `0` is `0`);
* `exists_move` (Riemann-Roch moving lemma): for a finite set `S` of places, `P ∈ S` and `Q0 ∉ S` there is `h ≠ 0` with
  `div h = E + P - (2g+1) Q0`, `E ≥ 0` vanishing on `S`;
* `pic0_le_of_gen`: a subgroup `R` of `Pic` containing `[v] - [Q0]` for all `v ∉ S` contains `Pic⁰`;
* `clsK_eq_zero_of_genus_zero`: for `g = 0` every degree-`0` class is trivial.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacLaw RamanujanPetersson.RR

section PicMv

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- For `g = 0` every class of degree `0` is trivial. -/
theorem clsK_eq_zero_of_genus_zero (hg : genusFK K F = 0) {D : Places.Divisor K F} (hD : D.deg = 0) :
    clsK K F D = 0 := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have hell : (ellFK K F D : ℤ) = 1 := by
    rw [ellFK_eq_of_deg hk (by rw [hD, hg]; norm_num), hD, hg]; norm_num
  have hpos : LFK K F D ≠ ⊥ := by
    intro hb
    have e := ellFK_def (K := K) (F := F) D
    rw [hb, finrank_bot] at e
    omega
  obtain ⟨h, hhD, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
  have hz : PlacesK.div h + D = 0 := eq_zero_of_nonneg_of_deg ((mem_LFK h0).1 hhD)
    (by rw [PlacesK.Divisor.deg_add, PlacesK.deg_div h0, hD, add_zero])
  have hD' : D = PlacesK.div h⁻¹ := by
    rw [divK_inv K h0, ← sub_eq_zero, sub_neg_eq_add, add_comm]
    exact hz
  exact (QuotientAddGroup.eq_zero_iff D).2 ⟨h⁻¹, inv_ne_zero h0, hD'.symm⟩

end PicMv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJConv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`

`F' = SynF K F c0` has coordinate `x' = 1/(x - c0)`. Every `w ∈ Rfin K F` has `x'^n w ∈ Rfin K F'`
(`exists_uc_pow_mul_chartRing`), so a `K`-point `e'` of `Rfin K F'` with `e'(x') ≠ 0` gives the `K`-point
`tpH e' : w ↦ e'(x'^n w)/e'(x')^n` of `Rfin K F` (`tp_eq`: independent of `n`), with the same place
(`synPlace_tpH`). `convSym`: a map `Sym^n(Rfin F') → R` with `N(x')` a unit becomes `Sym^n(Rfin F) → R`
(`liftPts`), with `divMap_Zdiv_convSym` for the divisors of its points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym

universe u

section AJConv

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

variable [IsAlgClosed K]

theorem not_inr_of_uc (R : Place K F) (hR : placeVal R (uc (algebraMap K[X] F X) c0) = 1)
    (Q : HeightOneSpectrum (Rinf K (SynF K F c0))) : synPlace c0 R ≠ Sum.inr Q := fun hRc => by
  have h1 := one_lt_placeVal_inr_x (K := K) (F := SynF K F c0) Q
  rw [← hRc, synAlg_X, placeVal_synPlace, hR] at h1
  exact lt_irrefl _ h1

section ConvSym

end ConvSym

end AJConv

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

instance isIntegral_X1 : IsIntegral (X1 K F) := by
  haveI := irreducibleSpace_X1 K F
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩

end Def

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Stab =====
section

/-!
# Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)

* `ell_add_single_le`: `ℓ(D + P) ≤ ℓ(D) + 1`;
* `card_le_ell`, `exists_ell_zero`, `exists_ell_one`: for `deg B = 0` and `ℓ(B) = 0` there is a `g`-set `C` of
  distinct points with `ℓ(B + Zdiv C) = 1` (greedy choice, as in `JacLaw_GenNS`, twisted by `B`);
* `exists_eq_of_ell_one`: if `ℓ(D) = 1`, the class of `D` contains exactly one effective divisor;
* **`mem_PrincK_of_stab`**: if `deg B = 0` and `Zdiv S + B` is equivalent to an effective divisor for every
  `(g-1)`-set `S`, then `B` is principal (each point `P` of `C` lies on the unique effective `D'' ~ B + Zdiv C`,
  so `D'' = Zdiv C`).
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

section Stab

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- If every `P ∈ S` raises `ℓ` above `ℓ(D) = 0`, then `ℓ(D + Zdiv S) ≥ #S`. -/
theorem card_le_ell (D : Places.Divisor K F) (hD : ellFK K F D = 0) (S : Finset (Rfin K F →ₐ[K] K))
    (hbad : ∀ φ ∈ S, 1 ≤ ellFK K F (D + Finsupp.single (Sum.inl (ptP φ)) 1)) :
    S.card ≤ ellFK K F (D + Zdiv S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert φ S hφ ih =>
    have ih' := ih fun ψ hψ => hbad ψ (Finset.mem_insert_of_mem hψ)
    have hle : D ≤ D + Zdiv S := le_add_of_nonneg_right (Zdiv_nonneg S)
    have hval : (D + Zdiv S) (Sum.inl (ptP φ)) = D (Sum.inl (ptP φ)) := by
      rw [Finsupp.add_apply, Zdiv_inl_ptP, if_neg hφ, add_zero]
    have key := ellFK_step (Sum.inl (ptP φ)) hle hval
    have hb := hbad φ (Finset.mem_insert_self φ S)
    rw [Finset.card_insert_of_notMem hφ, Zdiv_insert hφ, ← add_assoc]
    omega

end Stab

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_PlusC =====
section

/-!
# Unit S4-ThetaSquare, file PlusC: the ring `R1 = B_{c0}[1/x'] = Rfin[1/(x - c0)]`

The plus-curve is placed on `R1 c0 := B_{c0} ⊔ Rfin ⊆ F`, which is both the localization of the chart ring
`B_{c0}` at `x' = 1/(x - c0)` (`isLocalization_bc_R1`) and the localization of `Rfin` at `x - c0`
(`isLocalization_rfin_R1`); both inclusions are open immersions on spectra. Also `Sym¹ B ≃ B` (`sym1Equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete

universe u

section Sym1

end Sym1

section PlusC

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

theorem isOpenImmersion_bc_R1 :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Bc F c0) (R1 F c0)))) :=
  IsOpenImmersion.of_isLocalization (uc0 F c0)

end PlusC

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_FF =====
section

/-!
# S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`

* `ffMap_Spec_algebraMap`: `Spec f` acts on fractions through `f`; `isIso_ffMap_openImm`.
* `rhoA A : Sym¹ B_A → F`, `psiA A : K(cht A) → F` (fractions), `PsiA A := psiA A ∘ ι_A^*`;
* `PsiA_eq`: chart independence; `PsiX := PsiA {0}`, `PsiA_eq_PsiX`; `PsiX_surjective`;
* `phiX : F ≃+* K(X1)` (inverse of `PsiX`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section FFSpec

end FFSpec

section FFX1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance irreducibleSpace_X1c :
    IrreducibleSpace ((colimit (symDiagram K (algebraMap K[X] F X) 1) : Scheme.{u}) : Type u) :=
  irreducibleSpace_X1 K F

end FFX1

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

/-- **Uniqueness**: effective, linearly equivalent and `ℓ(G) = 1` ⇒ equal. -/
theorem eq_of_ell_one {G G' : Places.Divisor K F} (hG : 0 ≤ G) (hG' : 0 ≤ G') (hell : ellFK K F G = 1)
    (hcls : clsK K F G = clsK K F G') : G = G' := by
  obtain ⟨φ, hφ0, hφ⟩ := (mem_PrincK K F).mp ((clsK_eq_iff K F).mp hcls)
  have hd1 : (PlacesK.div (1 : F) : Places.Divisor K F) = 0 :=
    (PlacesK.div_eq_zero_iff (K := K) (F := F) one_ne_zero).mpr (one_mem _)
  have h1 : (1 : F) ∈ LFK K F G := by
    rw [mem_LFK one_ne_zero, hd1, zero_add]
    exact hG
  have hφL : φ ∈ LFK K F G := by
    rw [mem_LFK hφ0, hφ, show -G + G' + G = G' by abel]
    exact hG'
  have hfr : Module.finrank K (LFK K F G) = 1 := hell
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : LFK K F G)
    (fun e => one_ne_zero (congrArg Subtype.val e : (1 : F) = 0))).mp hfr ⟨φ, hφL⟩
  have e : c • (1 : F) = φ := congrArg Subtype.val hc
  rw [Algebra.smul_def, mul_one] at e
  have hd : (PlacesK.div φ : Places.Divisor K F) = 0 :=
    (PlacesK.div_eq_zero_iff (K := K) (F := F) hφ0).mpr (e ▸ IntermediateField.algebraMap_mem _ c)
  rw [hd] at hφ
  exact neg_add_eq_zero.mp hφ.symm

end Eff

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

/-- **`ℓ` is a class invariant.** -/
theorem ellFK_of_clsK_eq {D E : Places.Divisor K F} (h : clsK K F D = clsK K F E) :
    ellFK K F D = ellFK K F E := by
  obtain ⟨φ, hφ0, hφ⟩ := (mem_PrincK K F).mp ((clsK_eq_iff K F).mp h)
  have e : E = D + PlacesK.div φ := by rw [hφ]; abel
  rw [e, ellFK_add_div hφ0]

end NZ

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_EtCompact_RelA1e =====
section

/-!
# S4-EtCompact, O9c assembly A7c (RelA1e): the boundary vertical `bdE`, `α₁` is surjective

* `bdE`, `alpha1_eq`, `bdV`, `bdPre`, **`alpha1_surjective`**.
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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

theorem alpha1_eq (z : H Λ (bdQ j G) 0) (b : Bd j) :
    (alpha1 j K hG z : Bd j → stalk Λ G (genPt A)) b =
      (bdE j K hG b (h0Eval Λ (bdQ j G) b.1 z) : stalk Λ G (genPt A)) :=
  (stalkEquivInert'_val j b.1 (bd_closed j b) K G hG _).symm

set_option maxRecDepth 8000 in
theorem alpha1_surjective (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) :
    Function.Surjective (alpha1 j K hG) := by
  intro β
  refine ⟨(CurveHn.P1.h0BdEquiv j hη S hS G).symm (bdPre j K hG S hS β), Subtype.ext (funext fun b => ?_)⟩
  obtain ⟨x, hx⟩ := b
  have h1 := congrFun ((CurveHn.P1.h0BdEquiv j hη S hS G).apply_symm_apply (bdPre j K hG S hS β))
    ⟨x, (hS x).2 hx⟩
  exact (alpha1_eq j K hG _ ⟨x, hx⟩).trans
    ((congrArg (fun w => (bdE j K hG ⟨x, hx⟩ w : stalk Λ G (genPt A))) h1).trans
      (congrArg Subtype.val ((bdE j K hG ⟨x, hx⟩).apply_symm_apply _)))

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelA1j =====
section

/-!
# S4-EtCompact, O9c assembly A7c' (RelA1j): `α₁` is injective

* **`alpha1_injective`**.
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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

theorem alpha1_injective (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) :
    Function.Injective (alpha1 j K hG) := by
  intro z z' h
  apply (CurveHn.P1.h0BdEquiv j hη S hS G).injective
  funext s
  have hb := congrArg (fun β : CurveCoh.bdryInv (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) =>
    (β : Bd j → stalk Λ G (genPt A)) ⟨s.1, (hS s.1).1 s.2⟩) h
  simp only [alpha1_eq] at hb
  exact (bdE j K hG ⟨s.1, (hS s.1).1 s.2⟩).injective (Subtype.ext hb)

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_ChartE =====
section

/-!
# S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`

`K` is a function field over `𝔽_q` (S3-Places coordinates), `E ⊆ K_U` a finite subextension inside `K̄`,
`k' = Kc 𝔽_q E` its full constant field. CP4 for `E` lives on `K_U(E) = maxUnram (R_fin(k', E)) E` (inside `Ē`)
and `π₁(E) = Pi1 (R_fin(k', E)) E`; the base lives on `maxUnram (R_fin(𝔽_q, K)) K` (inside `K̄`).
* `uE : K_U(E) ≃+* K_U` with values `ι_E` (`uE_val`);
* `thetaE : π₁(E) →* π₁(U)` (= `pi1Congr ∘ theta ∘ pi1Kc`; equivariance `uE (σ y) = thetaE σ (uE y)` is part 2);
* the tower `O_∞ → R_∞(K) → K_U` and `IsIntegral R_∞(K) x ↔ IsIntegral O_∞ (x : K̄)` (`isIntegral_chartK_iff`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ChartE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

theorem uE_val (y : maxUnram (Rfin (Kc Fq E) E) E) :
    ((uE Fq K E hE y : maxUnram (Rfin Fq K) K) : AlgebraicClosure K) = ιE K E (y : AlgebraicClosure E) := rfl

/-! ### The chart of `K` over `∞` in terms of `O_∞(𝔽_q)` -/

end ChartE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv3 =====
section

/-!
# S4-Lefschetz, L6e (3): a finite extension `M ⊆ K̄` as a function field over its constant field `k'`

`Ω = K̄ = AlgebraicClosure K`; `F_n(M) = Fc k' M Ω n`.
* `eBase`: `integralClosure (Rfin Fq K) M ≃+* Rfin k' M` (same elements).
* `restrictScalars_Fc_eq`: `F_n(M) = M ⊔ constLevel K p (e' n)` in `Ω` (`#k' = p ^ e'`); `levEquiv`.
* `eLev`: `Rfin (L_n) (F_n(M)) ≃+* integralClosure (Rfin Fq K) (M ⊔ constLevel K p (e' n))` (same elements).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer

section Gen

end Gen

section MSetup

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The level field `F_n(M)` as `M ⊔ constLevel K p (e' n)` (identity on `K̄`). -/
def levEquiv {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) (hn : 0 < e' * n) :
    Fc (Kc Fq M) M (AlgebraicClosure K) n ≃+* (M ⊔ constLevel K p (e' * n) : IntermediateField K (AlgebraicClosure K)) :=
  ifEquiv _ _ fun x => by
    rw [← restrictScalars_Fc_eq Fq K M hqM hn, IntermediateField.mem_restrictScalars]

end MSetup

end

end Lefschetz
end RamanujanPetersson


end


