-- Prove2me | Definitions.hex_85.hex_13.Def_RPLib_FX_Lisse2D_128
-- name    : RPLib_FX_Lisse2D_128
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:08:52.412777+00:00
-- url     : https://prove2.me/theorems/85131f2e-54b9-5837-98ab-02ba0c454fa9
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 128
-- statement:
--   File 128 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacComplete_Def`: The Jacobian (unit S4-JacComplete), part `Def`
--   * `S4.Def_RP_JacComplete_Comm`: The Jacobian (unit S4-JacComplete), part `Comm` (L22, abstract half)
--   * `S4.Def_RP_JacComplete_CommJ`: The Jacobian (unit S4-JacComplete), part `CommJ` (L22: `J` is commutative)
--   * `S4.Def_RP_JacComplete_PicLaw`: The Jacobian (unit S4-JacComplete), part `PicLaw` (L20: the class map of Weil's law)
--   * `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
--   * `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
--   * `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
--   * `S4.Def_RP_ThetaSquare_Mult1`: Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)
--   * `S4.Def_RP_ThetaSquare_Mult2`: Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)
--   * `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
--   * `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
--   * `S4.Def_RP_JacFrob_MorR`: S4-JacFrob, part MorR: the ring map `rho φ : S_g[1/u0] → S_g[1/u0][1/φ u0]`
--   * `S4.Def_RP_JacFrob_Mor`: S4-JacFrob, part Mor: the morphism `J ⟶ J` induced by an endomorphism of `S_g`
--   * `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
--   * `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_89.hex_5c.Def_RPLib_FX_Lisse2D_124
import Definitions.hex_3c.hex_c2.Def_RPLib_FX_Lisse2D_125

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 128

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacComplete_Def`: The Jacobian (unit S4-JacComplete), part `Def`
* `S4.Def_RP_JacComplete_Comm`: The Jacobian (unit S4-JacComplete), part `Comm` (L22, abstract half)
* `S4.Def_RP_JacComplete_CommJ`: The Jacobian (unit S4-JacComplete), part `CommJ` (L22: `J` is commutative)
* `S4.Def_RP_JacComplete_PicLaw`: The Jacobian (unit S4-JacComplete), part `PicLaw` (L20: the class map of Weil's law)
* `S4.Def_RP_JacComplete_PicSurj`: The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)
* `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
* `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
* `S4.Def_RP_ThetaSquare_Mult1`: Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)
* `S4.Def_RP_ThetaSquare_Mult2`: Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)
* `S4.Def_RP_ThetaSquare_Curve7`: Unit S4-ThetaSquare, file Curve7: the open set of good points (T4c (D), openness)
* `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
* `S4.Def_RP_JacFrob_MorR`: S4-JacFrob, part MorR: the ring map `rho φ : S_g[1/u0] → S_g[1/u0][1/φ u0]`
* `S4.Def_RP_JacFrob_Mor`: S4-JacFrob, part Mor: the morphism `J ⟶ J` induced by an endomorphism of `S_g`
* `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
* `S4.Def_RP_JacFrob_TanG`: S4-JacFrob, part TanG: the differential of `mor φ` (generic)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_JacComplete_Def =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Def`

Weil's group chunk theorem (S4-JacChunkA/B) applied to Weil's birational group law (S4-JacLaw):
* `X0 K F = Spec S_g[1/u0]`, the dense open of `Sym^g X` carrying the chunk `lawChunk K F`;
* `Jac K F : Over (Spec K)`, a group object (`grpObj_Jac`), smooth, separated, reduced, irreducible, lft;
* `jX0 : X0 ⟶ J`, the open immersion with dense range, compatible with the law (`jX0_mu`);
* `kptEquiv : J(K) ≃* H`, the `K`-points of `J` with the group law of `GrpObj` are the group `H` of
  birational maps generated by the left translations of the chunk.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Def

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **The Jacobian** of `F/K`: the group scheme of Weil's group chunk theorem for Weil's law. -/
noncomputable abbrev Jac : Over (Spec (.of K)) := (lawChunk K F).GO

noncomputable instance grpObj_Jac : GrpObj (Jac K F) := (lawChunk K F).grpObj

instance smooth_Jac : Smooth (Jac K F).hom := (lawChunk K F).smooth_sG

instance isSeparated_Jac : IsSeparated (Jac K F).hom := (lawChunk K F).isSeparated_sG

instance isReduced_Jac : IsReduced (Jac K F).left := inferInstanceAs (IsReduced (G (lawChunk K F).H))

instance irreducibleSpace_Jac : IrreducibleSpace (Jac K F).left :=
  inferInstanceAs (IrreducibleSpace (G (lawChunk K F).H))

instance locallyOfFiniteType_Jac : LocallyOfFiniteType (Jac K F).hom :=
  inferInstanceAs (LocallyOfFiniteType (G (lawChunk K F).H ↘ Spec (.of K)))

/-- The chart `X0 ⟶ J`. -/
noncomputable def jX0 : X0 K F ⟶ (Jac K F).left := JacChunk.ι (lawChunk K F).H 1

instance isOpenImmersion_jX0 : IsOpenImmersion (jX0 K F) :=
  inferInstanceAs (IsOpenImmersion (JacChunk.ι (lawChunk K F).H 1))

lemma jX0_over : jX0 K F ≫ (Jac K F).hom = X0 K F ↘ Spec (.of K) := JacChunk.ι_sG _ 1

/-- The `K`-points of `J` (with the group structure of `GrpObj`) are the group `H` of the chunk. -/
noncomputable def kptEquiv : (𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≃* (lawChunk K F).H where
  toFun a := ⟨(lawChunk K F).kval a, (lawChunk K F).kval_mem a⟩
  invFun h := (lawChunk K F).kptH h
  left_inv a := (lawChunk K F).kpt_ext _ _ ((lawChunk K F).kval_kptH _)
  right_inv h := Subtype.ext ((lawChunk K F).kval_kptH h)
  map_mul' a b := Subtype.ext (by
    have e := (lawChunk K F).kval_mul (lift a b)
    rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] at e
    exact e)

lemma kptEquiv_apply (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    ((kptEquiv K F a : (lawChunk K F).H) : Bir K (X0 K F)) = (lawChunk K F).kval a := rfl

lemma kptEquiv_symm_apply (h : (lawChunk K F).H) : (kptEquiv K F).symm h = (lawChunk K F).kptH h := rfl

end Def

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_Comm =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Comm` (L22, abstract half)

`isCommMonObj_of_comm`: for any strict group chunk `C` on a geometrically reduced, integral, separated, lft `k`-scheme
(`k` algebraically closed), if the group `H` of the chunk is commutative then the group scheme `G C.H` is commutative.
`isCommMonObj_Jac_of_comm`: the same for `Jac K F`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Abstract

end Abstract

section Jac

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- L22 reduced to the commutativity of the chunk group: `Jac K F` is commutative if `H` is. -/
theorem isCommMonObj_Jac_of_comm (hc : ∀ a b : (lawChunk K F).H, a * b = b * a) : IsCommMonObj (Jac K F) :=
  isCommMonObj_of_comm (lawChunk K F) hc

end Jac

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_CommJ =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `CommJ` (L22: `J` is commutative)

`H_comm_lawChunk`: the chunk group `H` of Weil's law is commutative (the law is commutative at points,
`lawData_rel_comm`, so `λ_a = ρ_a`); **`isCommMonObj_Jac`**: the Jacobian `Jac K F` is a commutative group scheme.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JacComplete

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Jac

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **L22: the Jacobian is commutative.** -/
instance isCommMonObj_Jac : IsCommMonObj (Jac K F) := isCommMonObj_Jac_of_comm K F (H_comm_lawChunk K F)

end Jac

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicLaw =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicLaw` (L20: the class map of Weil's law)

* `psiJ K F : X0 → PicK`, additive (`chunkAdd_lawChunk`) and rigid (`chunkRigid_lawChunk`); `card_lawPt`, `deg_psiJ`;
* **`jacPic0 K F : H →* Multiplicative (Pic0K K F)`**, `jacPic0_injective`, `jacPic0_lamB`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section Jac

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem chunkAdd_lawChunk : ChunkAdd (lawChunk K F) (psiJ K F) :=
  chunkAdd_toStrict (lawPre K F).toAff (affAdd_toAff (lawPre K F) fun x => lawData_add (lawData K F) x)

theorem chunkRigid_lawChunk : ChunkRigid (lawChunk K F) (psiJ K F) :=
  chunkRigid_of_m (lawChunk K F) (rigid_toStrict (lawPre K F).toAff
    (affRigid_toAff (lawPre K F) fun x y e => lawData_rigid (lawData K F) x y e))

theorem deg_psiJ (p : X0 K F) (hp : IsClosed ({p} : Set (X0 K F))) :
    degPicK K F (psiJ K F p) = (genusFK K F : ℤ) -
      (ThetaD (lawData K F).Dm3 (lawData K F).Dm2 (lawData K F).c0 (lawData K F).c1).deg := by
  obtain ⟨yR, rfl⟩ := exists_kpt (K := K) p hp
  rw [psiJ, psiS_kpt, psiA, psiL, map_sub, degPicK_clsK, degPicK_clsK, deg_Zdiv, card_lawPt]

end Jac

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_PicSurj =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PicSurj` (L20: `jacPic0` is surjective)

* `phi1 : Sym¹ B → B` (identity on points), `ptSet_phi1`, `liftTuple_phi1`;
* `rangeJ K F`: the image of `jacPic0` in `Pic`; `psiJ_mem_rangeJ`; `psiJ_of_pt` (points `y` of `S_g` with `y u0 ≠ 0`);
* **`jacPic0_surjective`**: for `g ≥ 1` the points `Q + c` (`c` = all but one point of a fixed point of `X0`) give
  `[Q] - [q0] ∈ rangeJ` for all `Q` off the zeros of `f = padMap phi1 c u0`, and `pic0_le_of_gen` finishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory Limits AlgebraicGeometry
open RamanujanPetersson.JacChunk RamanujanPetersson.JacLaw

universe u

section One

end One

section Surj

variable (K : Type u) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type u) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical in
theorem psiJ_of_pt (y : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] K) (hy : y (lawPre K F).u0 ≠ 0) :
    ∃ a : X0 K F, IsClosed ({a} : Set (X0 K F)) ∧ (ptSet y).card = genusFK K F ∧
      psiJ K F a = clsK K F (Zdiv (ptSet y)) -
        clsK K F (ThetaD (lawData K F).Dm3 (lawData K F).Dm2 (lawData K F).c0 (lawData K F).c1) := by
  have hu : IsUnit (y (lawPre K F).u0) := isUnit_iff_ne_zero.2 hy
  obtain ⟨yR, e⟩ : ∃ yR : LawRing K F →ₐ[K] K, yR.comp (awayι (K := K) (lawPre K F).u0) = y :=
    ⟨IsLocalization.Away.liftAlgHom (lawPre K F).u0 hu, by
      refine AlgHom.ext fun t => ?_
      rw [AlgHom.comp_apply, awayι_apply, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rfl⟩
  refine ⟨kpt yR, isClosed_kpt yR, ?_, ?_⟩
  · rw [← e]; exact card_lawPt K F yR
  · rw [psiJ, psiS_kpt, psiA, e, psiL]

end Surj

end RamanujanPetersson.JacComplete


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

/-- `Spec R → X0 → J` for a `K`-algebra map `φ : LawRing K F → R`. -/
noncomputable def jMap {R : Type u} [CommRing R] [Algebra K R] (φ : LawRing K F →ₐ[K] R) :
    specO K R ⟶ Jac K F :=
  Over.homMk (Spec.map (CommRingCat.ofHom (φ : LawRing K F →+* R)) ≫ jX0 K F) (by
    rw [Category.assoc, jX0_over]
    exact SpecMap_sR φ)

theorem kval_jMap {R : Type u} [CommRing R] [Algebra K R] (φ : LawRing K F →ₐ[K] R) (x : R →ₐ[K] K) :
    (lawChunk K F).kval (kptO x ≫ jMap K F φ) =
      (lawChunk K F).lamB (kpt (x.comp φ)) (JacLaw.isClosed_kpt _) := by
  have e : (kptO x ≫ jMap K F φ).left (IsLocalRing.closedPoint K) =
      JacChunk.ι (lawChunk K F).H 1 (kpt (x.comp φ)) := by
    show jX0 K F (Spec.map (CommRingCat.ofHom (φ : LawRing K F →+* R))
      (Spec.map (CommRingCat.ofHom (x : R →+* K)) (IsLocalRing.closedPoint K))) = _
    rw [SpecMap_closedPoint, SpecMap_kpt]
    rfl
  show (lawChunk K F).PtT ((kptO x ≫ jMap K F φ).left (IsLocalRing.closedPoint K)) = _
  rw [e, (lawChunk K F).PtT_ι 1 _ (JacLaw.isClosed_kpt _), (lawChunk K F).lamT_eq _ (JacLaw.isClosed_kpt _),
    ]
  exact one_mul _

end JMap

section Piece

open Classical

end Piece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_ThetaX0 =====
section

/-!
# Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`

* `pullback_openImm`: the pull-back of a Weil divisor along an open immersion is its restriction;
* `tauX d`, an open immersion, dominant; `pullback_tauX_apply`: `τ_d^* Θ` is the indicator of `τ_d⁻¹ (zTheta)`;
* `exists_eta`: if `τ_d y ∈ W`, then `zTheta = τ_d η'` for some `η' ⤳ y`;
* `exists_sep`: finitely many `K`-points of `Rfin` off a finite set `S` are common zeros of an `s` that has no zero on `S`;
* `normS_mem_eta` (the upper-bound input of the plus-curve trick): if `φ(t) = 0` and some chart point `A` contains `φ`
  but no other zero of `t`, then `Nm(t)` vanishes at the point `η'` with `τ_{c_φ⁻¹} η' = zTheta`. Proof: a minimal prime
  `q ⊆ m_A` of `(Nm t)` has height `≤ 1` (Krull); every closed point of `V(Nm t)` contains a zero of `t`, so it lies on
  `τ⁻¹ W` (if that zero is `φ`, `mem_transl_W`) or on `V(Nm s)` (`s` vanishing at the other zeros, none on `A`); by
  Jacobson `q ∈ τ⁻¹ W`, and `coheight zTheta = 1` forces `τ q = zTheta`.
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

section General

open CategoryTheory AlgebraicGeometry

end General

section ThetaX0

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

instance isLocallyNoetherian_JacT : IsLocallyNoetherian (Jac K F).left :=
  LocallyOfFiniteType.isLocallyNoetherian (Jac K F).hom

instance isIntegral_JacT : IsIntegral (Jac K F).left := isIntegral_of_irreducibleSpace_of_isReduced _

instance ufd_JacT (y : (Jac K F).left) : UniqueFactorizationMonoid ((Jac K F).left.presheaf.stalk y) :=
  uniqueFactorizationMonoid_stalk_of_smooth (Jac K F).hom y

instance nonempty_X0T : Nonempty (X0 K F) :=
  ⟨((⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (LawRing K F)) : X0 K F)⟩

/-- The translated chart `τ_d = t_d ∘ jX0 : X0 → J`. -/
noncomputable def tauX (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : X0 K F ⟶ (Jac K F).left :=
  jX0 K F ≫ (transl (Jac K F) d).left

theorem tauX_apply (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (z : X0 K F) :
    tauX d z = (transl (Jac K F) d).left (jX0 K F z) := rfl

instance isOpenImmersion_tauX (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : IsOpenImmersion (tauX d) := by
  haveI := isIso_translL (Jac K F) d
  unfold tauX
  infer_instance

instance isDominant_tauX (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : IsDominant (tauX d) :=
  isDominant_openImm (tauX d)

/-- A `K`-point `e ∉ S` of `Rfin` is a zero of some `s` with no zero on `S` (prime avoidance). -/
theorem exists_sep_one (S : Finset (Rfin K F →ₐ[K] K)) (e : Rfin K F →ₐ[K] K) (he : e ∉ S) :
    ∃ s : Rfin K F, e s = 0 ∧ ∀ ψ ∈ S, ψ s ≠ 0 := by
  by_contra hne
  push Not at hne
  have hsub : ((RingHom.ker (e : Rfin K F →+* K) : Ideal (Rfin K F)) : Set (Rfin K F)) ⊆
      ⋃ ψ ∈ (↑S : Set (Rfin K F →ₐ[K] K)), ((RingHom.ker (ψ : Rfin K F →+* K) : Ideal (Rfin K F)) : Set (Rfin K F)) := by
    intro s hs
    obtain ⟨ψ, hψ, h0⟩ := hne s (RingHom.mem_ker.1 hs)
    exact Set.mem_biUnion (Finset.mem_coe.2 hψ) (RingHom.mem_ker.2 h0)
  obtain ⟨ψ, hψ, hle⟩ := (Ideal.subset_union_prime e e (fun ψ _ _ _ => RingHom.ker_isPrime _)).1 hsub
  apply he
  have heψ : e = ψ := by
    ext b
    have hb : b - algebraMap K (Rfin K F) (e b) ∈ RingHom.ker (e : Rfin K F →+* K) := by
      refine RingHom.mem_ker.2 ?_
      show e (b - algebraMap K (Rfin K F) (e b)) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have h2 : ψ (b - algebraMap K (Rfin K F) (e b)) = 0 := RingHom.mem_ker.1 (hle hb)
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h2
    exact h2.symm
  rw [heψ]
  exact hψ

/-- Finitely many `K`-points off `S` are common zeros of an `s` with no zero on `S`. -/
theorem exists_sep (S T : Finset (Rfin K F →ₐ[K] K)) (hST : Disjoint S T) :
    ∃ s : Rfin K F, (∀ e ∈ T, e s = 0) ∧ ∀ ψ ∈ S, ψ s ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun e he => absurd he (Finset.notMem_empty e), fun ψ _ => by rw [map_one]; exact one_ne_zero⟩
  | @insert e T heT ih =>
    obtain ⟨s1, h1, h1'⟩ := ih (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hST)
    obtain ⟨s2, h2, h2'⟩ := exists_sep_one S e (Finset.disjoint_right.1 hST (Finset.mem_insert_self _ _))
    refine ⟨s1 * s2, fun e' he' => ?_, fun ψ hψ => ?_⟩
    · rcases Finset.mem_insert.1 he' with rfl | he'
      · rw [map_mul, h2, mul_zero]
      · rw [map_mul, h1 e' he', zero_mul]
    · rw [map_mul]
      exact mul_ne_zero (h1' ψ hψ) (h2' ψ hψ)

end ThetaX0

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

/-- The stalks of the chart `X0` are factorial (stalks of `J` along the open immersion `jX0`). -/
instance ufd_X0T (y : X0 K F) : UniqueFactorizationMonoid ((X0 K F).presheaf.stalk y) :=
  (asIso ((jX0 K F).stalkMap y)).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid (ufd_JacT _)

end Chart

section R2

open CategoryTheory AlgebraicGeometry IsLocalRing Order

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

instance nonempty_top_X0 : Nonempty (⊤ : (X0 K F).Opens) :=
  ⟨⟨Classical.arbitrary (X0 K F), trivial⟩⟩

theorem mem_basicOpen_X0 (r : LawRing K F) (z : X0 K F) :
    z ∈ (X0 K F).basicOpen ((Scheme.ΓSpecIso (.of (LawRing K F))).inv.hom r) ↔
      r ∉ PrimeSpectrum.asIdeal (R := LawRing K F) z :=
  (SetLike.ext_iff.1 (basicOpen_eq_of_affine (R := CommRingCat.of (LawRing K F)) r) z).trans
    (PrimeSpectrum.mem_basicOpen r z)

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

theorem isOpen_range_jX0 : IsOpen (Set.range (jX0 K F)) := (jX0 K F).isOpenEmbedding.isOpen_range

end Curve7

end RamanujanPetersson.ThetaSquare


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

variable (K F) in
/-- `trX0 f = Σ_l f(P_l)` as a (global) function on the chart `X0`. -/
noncomputable def trX0 (f : Rfin K F) : (X0 K F).functionField :=
  gff (R := LawRing K F) (awayι (K := K) (lawPre K F).u0 (traceS K f))

end Trace

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_MorR =====
section

/-!
# S4-JacFrob, part MorR: the ring map `rho φ : S_g[1/u0] → S_g[1/u0][1/φ u0]`

Generic (JacComplete context): for a `K`-algebra map `φ : S_g → S_g`, `vA φ = φ u0` in `S_g[1/u0]`,
`BRing φ = S_g[1/u0][1/φ u0]`, `gB φ : S_g → BRing φ`, `rho φ` (`rho_algebraMap`), and `vA_ne` (`φ u0 ≠ 0 → vA φ ≠ 0`).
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

theorem vA_ne (hφ : φ (lawPre K F).u0 ≠ 0) : vA φ ≠ 0 := by
  intro h
  obtain ⟨⟨_, n, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (M := Submonoid.powers (lawPre K F).u0) (S := LawRing K F) _).1 h
  exact hφ ((mul_eq_zero.1 hm).resolve_left (pow_ne_zero n (lawPre_u0_ne K F)))

end Mor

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

/-- `D(φ u0) ⊆ X0`, as `Spec S_g[1/u0][1/φ u0] ⟶ X0`. -/
noncomputable def eB : Spec (.of (BRing φ)) ⟶ X0 K F :=
  Spec.map (CommRingCat.ofHom (algebraMap (LawRing K F) (BRing φ)))

instance isOpenImmersion_eB : IsOpenImmersion (eB φ) := by
  unfold eB; infer_instance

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

theorem kptEquiv_of_jX0 (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (x : X0 K F) (hx : IsClosed ({x} : Set (X0 K F)))
    (ha : a.left (IsLocalRing.closedPoint K) = jX0 K F x) :
    kptEquiv K F a = ⟨(lawChunk K F).lamB x hx, (lawChunk K F).lamB_mem_H x hx⟩ := by
  apply Subtype.ext
  rw [kptEquiv_apply]
  show (lawChunk K F).PtT (a.left (IsLocalRing.closedPoint K)) = _
  rw [ha, jX0, (lawChunk K F).PtT_ι 1 x hx, OneMemClass.coe_one, one_mul]
  exact (lawChunk K F).lamT_eq x hx

end Val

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

omit φ in
theorem kpt_w (y : LawRing K F →ₐ[K] K) :
    (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ jX0 K F) ≫ (Jac K F).hom = (𝟙_ (Over (Spec (.of K)))).hom := by
  have hid : CommRingCat.ofHom (algebraMap K (LawRing K F)) ≫ CommRingCat.ofHom y.toRingHom =
      𝟙 (CommRingCat.of K) := by
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    simp
  rw [Category.assoc, jX0_over, specOverSpec_over, ← Spec.map_comp, hid, Spec.map_id]
  all_goals rfl

end TanG

end RamanujanPetersson.JacFrob


end


