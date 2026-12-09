-- Prove2me | Definitions.hex_e9.hex_69.Def_RPLib_FX_Lisse2D_130
-- name    : RPLib_FX_Lisse2D_130
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:12:56.736259+00:00
-- url     : https://prove2.me/theorems/e9698c84-e38d-5466-8da8-1604983b8971
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 130
-- statement:
--   File 130 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacComplete_PicLaw`: The Jacobian (unit S4-JacComplete), part `PicLaw` (L20: the class map of Weil's law)
--   * `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
--   * `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
--   * `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
--   * `S4.Def_RP_JacComplete_AJGlue`: The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces
--   * `S4.Def_RP_ThetaSquare_Pts`: Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`
--   * `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
--   * `S4.Def_RP_ThetaSquare_Mult1`: Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)
--   * `S4.Def_RP_ThetaSquare_Mult2`: Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)
--   * `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
--   * `S4.Def_RP_ThetaCube_Sym`: S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`
--   * `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
--   * `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_cb.hex_fd.Def_RPLib_FX_Lisse2D_126
import Definitions.hex_d5.hex_65.Def_RPLib_FX_Lisse2D_127
import Definitions.hex_85.hex_13.Def_RPLib_FX_Lisse2D_128

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 130

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacComplete_PicLaw`: The Jacobian (unit S4-JacComplete), part `PicLaw` (L20: the class map of Weil's law)
* `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
* `S4.Def_RP_JacComplete_AJVal`: The Jacobian (unit S4-JacComplete), part `AJVal`: the Abel-Jacobi map on a piece and its values
* `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
* `S4.Def_RP_JacComplete_AJGlue`: The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces
* `S4.Def_RP_ThetaSquare_Pts`: Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`
* `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
* `S4.Def_RP_ThetaSquare_Mult1`: Unit S4-ThetaSquare, file Mult1: local algebra for the multiplicity-one count (F6a)
* `S4.Def_RP_ThetaSquare_Mult2`: Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)
* `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
* `S4.Def_RP_ThetaCube_Sym`: S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`
* `S4.Def_RP_ThetaCube_Tr`: S4-ThetaCube, file Tr (D-C1, part 2): trace functions on `J` and their values on the chart
* `S4.Def_RP_JacFrob_Val`: S4-JacFrob, part Val: values of `mor φ hφ` on the `K`-points of `J` coming from `D(φ u0)`
-/

set_option autoImplicit false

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

theorem Phi_mem_Pic0K (σ : (lawChunk K F).H) : Phi (psiJ K F) σ.1 ∈ Pic0K K F := by
  obtain ⟨x, y, hx, hy, h⟩ := exists_takes σ.1
  rw [Phi_spec (chunkAdd_lawChunk K F) (H_comm_lawChunk K F) σ.1 σ.2 hx hy h, mem_Pic0K, map_sub,
    deg_psiJ K F y hy, deg_psiJ K F x hx, sub_self]

/-- **The class map** `H → Pic⁰`, `σ ↦ [σ(D) - D]` (L20). -/
noncomputable def jacPic0 : (lawChunk K F).H →* Multiplicative (Pic0K K F) :=
  MonoidHom.mk' (fun σ => Multiplicative.ofAdd (⟨Phi (psiJ K F) σ.1, Phi_mem_Pic0K K F σ⟩ : Pic0K K F))
    fun σ τ => by
      rw [← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (Subtype.ext
        (Phi_mul (chunkAdd_lawChunk K F) (H_comm_lawChunk K F) σ.1 τ.1 σ.2 τ.2))

end Jac

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJPiece =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`

In `F' = SynF K F c0` (coordinate `x' = 1/(x - c0)`), the `ν`-piece `pieceMap D c : Sym^g(B') → B'[1/f]` of
`AJLoc` is localized at `N(x')` (`ConvR`), converted to `F`-coordinates by `convSym` (`convS`), and localized at
the image of `u0` (`LocR`). This gives **`lawMapP : LawRing K F → LocR`**, i.e. `Spec LocR → X0`, on the open
`Spec LocR ⊆ Spec B'` (`pieceIn`), with the class formula **`psiJ_lawMapP`**: `ψ(piece(Q)) = κ - [Θ] - [Q]`.
`exists_pieceIn`: a point `Q` of `B'` lies on the piece when `f`, `N(x')` and `u0` do not vanish there.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AwayPt

end AwayPt

section AJPiece

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K) {r : ℕ} (D : NuData K (SynF K F c0) (1 + r))
  (c : Fin r → (Rfin K (SynF K F c0) →ₐ[K] K))

/-- **The class function on the piece**: `ψ(piece(Q)) = κ - [Θ] - [Q]`. -/
theorem psiJ_lawMapP (x : LocR c0 D c →ₐ[K] K) :
    psiJ K F (kpt (x.comp (lawMapP c0 D c))) = kapP c0 D c -
      clsK K F (ThetaD (lawData K F).Dm3 (lawData K F).Dm2 (lawData K F).c0 (lawData K F).c1) -
      clsK K F (Finsupp.single ((synPlace c0).symm (Sum.inl (ptP (x.comp (pieceIn c0 D c))))) 1) := by
  have e : x.comp (pieceIn c0 D c) =
      ((x.comp (awayι (K := K) (convU c0 D c))).comp (awayι (K := K) (pieceN c0 D c))).comp (pieceι D c) := rfl
  rw [e, psiJ, psiS_kpt, psiA, comp_lawMapP, psiL, clsK_convS]
  abel

end AJPiece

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

/-- `[Θ]`. -/
noncomputable abbrev thetaK : PicK K F :=
  clsK K F (ThetaD (lawData K F).Dm3 (lawData K F).Dm2 (lawData K F).c0 (lawData K F).c1)

end JMap

section Piece

open Classical

end Piece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGen =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`

* `exists_pool`: arbitrarily large finite sets of points off the roots of `b(x)`.
* `PtY K F c0` (points of `B' = Rfin F'` off `x = ∞`), `tpY` (their `F`-points, injective).
* `goodY_ext`: nonspecial `b`-generic sets of such points extend off any finite set.
* `symPt_convPt_eq`: the converted point depends only on the support.
* **`exists_piece_through`**: every closed point `Q0` of `B'` lies on some piece `Spec LocR c0 D c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AJGen

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

set_option maxHeartbeats 1000000 in
/-- **AJGen: the pieces cover the chart**: every closed point `Q0` of `B'` lies on some piece. -/
theorem exists_piece_through (Q0 : Rfin K (SynF K F c0) →ₐ[K] K) :
    ∃ r : ℕ, ∃ D : NuData K (SynF K F c0) (1 + r), ∃ c : Fin r → (Rfin K (SynF K F c0) →ₐ[K] K),
      ∃ x : LocR c0 D c →ₐ[K] K, x.comp (pieceIn c0 D c) = Q0 := by
  obtain ⟨b, hb0, hsec⟩ := exists_secE Q0
  have hg : genusFK K (SynF K F c0) = genusFK K F := genusFK_eq (synEquiv K F c0)
  obtain ⟨a, ha, ⟨hNS1, hab⟩, hau⟩ := exists_goodTuple (F := F) c0 hb0
  obtain ⟨E, hE⟩ : ∃ E : Finset (Rfin K (SynF K F c0) →ₐ[K] K),
      E = (Finset.univ.image a).map (Function.Embedding.subtype _) := ⟨_, rfl⟩
  have hEc : E.card = genusFK K (SynF K F c0) := by
    rw [hE, Finset.card_map, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin, hg]
  have hEb : ∀ e ∈ E, b.eval (e (xB K (SynF K F c0))) ≠ 0 := by
    intro e he
    rw [hE] at he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
    exact hab e' he'
  have hEx : ∀ e ∈ E, e (xS K F c0) ≠ 0 := by
    intro e he
    rw [hE] at he
    obtain ⟨e', -, rfl⟩ := Finset.mem_map.1 he
    exact e'.2
  have hNS : IsNS K (SynF K F c0) E := const_of_ellFK_eq_one (Zdiv_nonneg E) (by rw [hE]; exact hNS1)
  obtain ⟨s, Z, hs0, hex, hZ, hZc, hQZ, hEZ, hQE, hmZ⟩ := hsec E hEb (2 * genusFK K (SynF K F c0))
  obtain ⟨r, D, c, -, hA, hrole⟩ := exists_nuE hs0 hex hZ hZc hQZ hEZ hQE hEc hNS hmZ
  have hpad : ptSet (padPt (phi1 (k := K) (B := Rfin K (SynF K F c0))) c rfl Q0) = Z \ E := by
    rw [ptSet_padPt1, hA]
  obtain ⟨hgood, hnu⟩ := hrole _ hpad
  refine ⟨r, D, c, exists_pieceIn c0 D c Q0 ?_ ?_ ?_⟩
  · rw [apply_pieceF]; exact hgood
  · intro z hz e he
    rw [ptSet_pieceMap, hz, hnu] at he
    exact hEx e he
  · intro y hy
    exact convU_ne_zero c0 D c y a ha (by rw [ptSet_convφ, hy, hnu, hE]) hau

end AJGen

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGlue =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGlue`: the cover of the chart `Spec B'` by the AJ pieces

`B' = Rfin (SynF K F c0)`.
* `locallyOfFiniteType_sR`; the piece index `PIdx K F c0` and the open immersions `pj c0 i : Spec LocR → Spec B'`.
* `pj_kpt` (closed points), `pj_cov` (the pieces cover the closed points), `pj_over`.
The glued map `ajChart` is in part `AJGlue2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
-- the instance diamonds on the nested localizations need nested synthPending (diagnostics, session 20)
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Glue

open Classical
open CategoryTheory AlgebraicGeometry

variable {K : Type u} [Field K]

variable [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

theorem pj_kpt (i : PIdx K F c0) (x : LocR c0 i.2.1 i.2.2 →ₐ[K] K) :
    pj c0 i (kpt (A := LocR c0 i.2.1 i.2.2) x) =
      kpt (A := Rfin K (SynF K F c0)) (x.comp (pieceIn c0 i.2.1 i.2.2)) :=
  SpecMap_kpt (A := Rfin K (SynF K F c0)) (B := LocR c0 i.2.1 i.2.2) (pieceIn c0 i.2.1 i.2.2) x

end Glue

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_ThetaSquare_Pts =====
section

/-!
# Unit S4-ThetaSquare, file Pts: chart points of `J` and translates of `W_{g-1}`

Input for `coheight (zTheta P0) ≤ 1` (file `Codim`, Krull on the chart `X0`):
* `kJ yR`: the `K`-point of `J` at the closed point `yR` of `X0`; `pt_kJ` (it is `jX0 (kpt yR)`) and `cls_kJ`
  (its class is `[Zdiv A] - [Θ]`, `A` the `g` points of `yR`); `deg_thetaK : deg [Θ] = g`;
* `exists_cJ`: the `K`-point `c_φ` with class `[φ] + (g-1)[P0] - [Θ]`;
* `mem_W_of_cls`: a class `[Zdiv S] - (g-1)[P0]` with `#S = g-1` lies on `W`;
* `mem_transl_W`: if `φ` is one of the points of `yR`, then `jX0 (kpt yR) - c_φ ∈ W`;
* `finite_zeros`: a nonzero `u ∈ Rfin` has finitely many zeros.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB

universe u

section Pts

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The `K`-point of `J` at the closed point `yR` of the chart `X0`. -/
noncomputable def kJ (yR : LawRing K F →ₐ[K] K) : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F :=
  kptO yR ≫ jMap K F (AlgHom.id K (LawRing K F))

theorem pt_kJ (yR : LawRing K F →ₐ[K] K) : (kJ yR).left (IsLocalRing.closedPoint K) = jX0 K F (kpt yR) := by
  show jX0 K F (Spec.map (CommRingCat.ofHom ((AlgHom.id K (LawRing K F)) : LawRing K F →+* LawRing K F))
    (Spec.map (CommRingCat.ofHom (yR : LawRing K F →+* K)) (IsLocalRing.closedPoint K))) = _
  rw [SpecMap_closedPoint, SpecMap_kpt, AlgHom.comp_id]

end Pts

end RamanujanPetersson.ThetaSquare


end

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

open Classical in
/-- **Class formula of the plus-curve**: `ψ(plus(x)) = [P] + [E] - [Θ]`. -/
theorem psiJ_lawMapPlus (x : R2 c0 a i0 →ₐ[K] K) :
    psiJ K F (kpt (x.comp (lawMapPlus c0 a i0))) =
      clsK K F (Finsupp.single (Sum.inl (ptP (ptR2 c0 a i0 x))) 1) + clsK K F (plusE a i0) - thetaK K F := by
  have hinj := injective_update c0 a i0 x
  have e : ∑ i ∈ Finset.univ.erase i0,
      Finsupp.single (Sum.inl (ptP (Function.update a i0 (ptR2 c0 a i0 x) i)) : Place K F) (1 : ℤ) = plusE a i0 :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [psiJ, psiS_kpt]
  change clsK K F (Zdiv (ptSet ((x.comp (lawMapPlus c0 a i0)).comp (awayι (K := K) (lawPre K F).u0)))) -
    thetaK K F = _
  rw [comp_lawMapPlus, ptSet_symPt, Zdiv, Finset.sum_image (fun i _ j _ h => hinj h),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), Function.update_self, clsK_add, e]

end PlusJ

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

end Chart

section R2

open CategoryTheory AlgebraicGeometry IsLocalRing Order

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K) (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

instance isNoetherianRing_R2 : IsNoetherianRing (R2 c0 a i0) := by
  haveI : IsNoetherianRing (R1 F c0) := Algebra.FiniteType.isNoetherianRing K _
  exact IsLocalization.isNoetherianRing (Submonoid.powers (plusH c0 a i0)) _ inferInstance

/-- `R2` is a localization of `Rfin`. -/
instance isLocalization_rfin_R2 : IsLocalization (IsLocalization.localizationLocalizationSubmodule
    (Submonoid.powers (xcR F c0)) (Submonoid.powers (plusH c0 a i0))) (R2 c0 a i0) :=
  IsLocalization.localization_localization_isLocalization _ _ _

theorem algebraMap_rfin_R2_apply (x : R2 c0 a i0 →ₐ[K] K) (b : Rfin K F) :
    x (algebraMap (Rfin K F) (R2 c0 a i0) b) = ptR2 c0 a i0 x b := by
  rw [IsScalarTower.algebraMap_apply (Rfin K F) (R1 F c0) (R2 c0 a i0)]
  rfl

/-- **The stalk of `Spec R2` at a `K`-point `x`** is a discrete valuation ring (it is `Rfin` localized at
`ptP (ptR2 x)`), and the germ of a uniformizer `t` generates its maximal ideal. -/
theorem dvr_stalk_R2 [IsDomain (R2 c0 a i0)] (x : R2 c0 a i0 →ₐ[K] K) :
    IsDiscreteValuationRing ((Spec (.of (R2 c0 a i0))).presheaf.stalk (kpt x)) ∧
    ∀ t : Rfin K F, ptR2 c0 a i0 x t = 0 → t ∉ (ptP (ptR2 c0 a i0 x)).asIdeal ^ 2 →
      Ideal.span {(Spec (.of (R2 c0 a i0))).presheaf.germ ⊤ (kpt x) trivial
        ((Scheme.ΓSpecIso (.of (R2 c0 a i0))).inv.hom (algebraMap (Rfin K F) (R2 c0 a i0) t))} =
        maximalIdeal ((Spec (.of (R2 c0 a i0))).presheaf.stalk (kpt x)) := by
  letI iR : Algebra (R2 c0 a i0) ((Spec (.of (R2 c0 a i0))).presheaf.stalk (kpt x)) :=
    StructureSheaf.stalkAlgebra _ (kpt x)
  haveI : (kpt x).asIdeal.IsPrime := (kpt x).isPrime
  haveI hR : IsLocalization.AtPrime ((Spec (.of (R2 c0 a i0))).presheaf.stalk (kpt x)) (kpt x).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ (kpt x)
  letI iF : Algebra (Rfin K F) ((Spec (.of (R2 c0 a i0))).presheaf.stalk (kpt x)) :=
    ((algebraMap (R2 c0 a i0) _).comp (algebraMap (Rfin K F) (R2 c0 a i0))).toAlgebra
  haveI : IsScalarTower (Rfin K F) (R2 c0 a i0) ((Spec (.of (R2 c0 a i0))).presheaf.stalk (kpt x)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hloc := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (M := IsLocalization.localizationLocalizationSubmodule (Submonoid.powers (xcR F c0))
      (Submonoid.powers (plusH c0 a i0)))
    (T := (Spec (.of (R2 c0 a i0))).presheaf.stalk (kpt x)) (p := (kpt x).asIdeal)
  have hcomap : (kpt x).asIdeal.comap (algebraMap (Rfin K F) (R2 c0 a i0)) = (ptP (ptR2 c0 a i0 x)).asIdeal := by
    ext b
    rw [Ideal.mem_comap, mem_ptP, ← algebraMap_rfin_R2_apply c0 a i0 x b]
    exact RingHom.mem_ker
  haveI := (ptP (ptR2 c0 a i0 x)).isPrime
  have hsub : (ptP (ptR2 c0 a i0 x)).asIdeal.primeCompl =
      ((kpt x).asIdeal.comap (algebraMap (Rfin K F) (R2 c0 a i0))).primeCompl := by
    ext b
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  haveI : IsLocalization.AtPrime ((Spec (.of (R2 c0 a i0))).presheaf.stalk (kpt x)) (ptP (ptR2 c0 a i0 x)).asIdeal := by
    show IsLocalization (ptP (ptR2 c0 a i0 x)).asIdeal.primeCompl _
    rw [hsub]
    exact hloc
  refine ⟨IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Rfin K F)
    (ptP (ptR2 c0 a i0 x)).ne_bot _, fun t ht ht2 => ?_⟩
  have hspan := span_eq_maximalIdeal_of_dedekind (O := (Spec (.of (R2 c0 a i0))).presheaf.stalk (kpt x))
    (mem_ptP.2 ht) ht2
  refine Eq.trans ?_ hspan
  congr 2

instance nonempty_top_R2 [IsDomain (R2 c0 a i0)] : Nonempty (⊤ : (Spec (.of (R2 c0 a i0))).Opens) :=
  ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (R2 c0 a i0)), trivial⟩⟩

/-- **`K`-points of the plus-curve have codimension one.** -/
theorem coheight_kpt_R2 [IsDomain (R2 c0 a i0)] (x : R2 c0 a i0 →ₐ[K] K) :
    coheight (kpt x : Spec (.of (R2 c0 a i0))) = 1 := by
  haveI := (dvr_stalk_R2 c0 a i0 x).1
  have h := ringKrullDim_stalk_eq_coheight (kpt x : Spec (.of (R2 c0 a i0)))
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h
  exact_mod_cast h.symm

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

/-- The plus-curve chart map `κ : Spec R2 → X0`. -/
noncomputable def kappa : Spec (.of (R2 c0 a i0)) ⟶ X0 K F :=
  Spec.map (CommRingCat.ofHom (lawMapPlus c0 a i0 : LawRing K F →+* R2 c0 a i0))

theorem jMap_transl (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    (jMap K F (lawMapPlus c0 a i0)).left ≫ (transl (Jac K F) d).left = kappa c0 a i0 ≫ tauX d := by
  rw [tauX, ← Category.assoc]
  rfl

theorem kappa_kpt (x : R2 c0 a i0 →ₐ[K] K) : kappa c0 a i0 (kpt x) = kpt (x.comp (lawMapPlus c0 a i0)) :=
  SpecMap_kpt (lawMapPlus c0 a i0) x

theorem mem_kappa_asIdeal (p : Spec (.of (R2 c0 a i0))) (r : LawRing K F) :
    r ∈ PrimeSpectrum.asIdeal (R := LawRing K F) (kappa c0 a i0 p) ↔
      lawMapPlus c0 a i0 r ∈ PrimeSpectrum.asIdeal (R := R2 c0 a i0) p := Iff.rfl

theorem appTop_kappa (r : LawRing K F) :
    (Scheme.ΓSpecIso (.of (R2 c0 a i0))).inv.hom (lawMapPlus c0 a i0 r) =
      (kappa c0 a i0).appTop.hom ((Scheme.ΓSpecIso (.of (LawRing K F))).inv.hom r) :=
  congrArg (fun f => f.hom r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (lawMapPlus c0 a i0 : LawRing K F →+* R2 c0 a i0)))

theorem kappa_generic_mem [IsDomain (R2 c0 a i0)] {r : LawRing K F} (hr : lawMapPlus c0 a i0 r ≠ 0) :
    kappa c0 a i0 (genericPoint (Spec (.of (R2 c0 a i0)))) ∈
      (X0 K F).basicOpen ((Scheme.ΓSpecIso (.of (LawRing K F))).inv.hom r) := by
  rw [mem_basicOpen_X0, mem_kappa_asIdeal, genericPoint_eq_bot_of_affine, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
  exact hr

/-- `κ` avoids the divisor of a global function of `X0` whose pull-back is nonzero. -/
theorem avoid_div_kappa [IsDomain (R2 c0 a i0)] {r : LawRing K F} (hr : lawMapPlus c0 a i0 r ≠ 0) :
    Avoid (kappa c0 a i0) (div (X0 K F) ((X0 K F).germToFunctionField ⊤
      ((Scheme.ΓSpecIso (.of (LawRing K F))).inv.hom r))) :=
  ⟨(X0 K F).basicOpen ((Scheme.ΓSpecIso (.of (LawRing K F))).inv.hom r), ((X0 K F).basicOpen _).isOpen,
    kappa_generic_mem c0 a i0 hr, fun _ hw => ord_germ_eq_zero _ hw⟩

theorem eq_of_mem_ptSet_plus (x : R2 c0 a i0 →ₐ[K] K) {t : Rfin K F}
    (hc : ∀ i ∈ Finset.univ.erase i0, a i t ≠ 0) :
    ∀ ψ ∈ ptSet ((x.comp (lawMapPlus c0 a i0)).comp (awayι (K := K) (lawPre K F).u0)), ψ t = 0 →
      ψ = ptR2 c0 a i0 x := by
  intro ψ hψ hψt
  rw [comp_lawMapPlus, ptSet_symPt] at hψ
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
  by_cases hi : i = i0
  · rw [hi, Function.update_self]
  · rw [Function.update_of_ne hi] at hψt
    exact absurd hψt (hc i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩))

end Mult2

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve6 =====
section

/-!
# Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)

* `ell_two_eq_one`: for `G ≥ 0` reduced of degree `g` with `ℓ(G) = 1`, `ℓ(W0 - G + 2[v]) = 1` for every place `v`;
* `exists_cK`, `exists_c2`: the constant `K`-points of classes `[W0] - (g-2)[P0] - [Θ]` and `g[P0] - [Θ]`;
* `exists_kJ`: a `K`-point of `J` whose closed point lies in `jX0 (X0)` is `kJ yR`;
* `avoid_of_not_mem`: `e ∉ W` makes `f_e` avoid `Θ`;
* **`isGoodFor_of`**: if `e ∉ W`, `c_K e⁻¹ ∈ jX0 (X0)`, and `AJ(q)² e c_2 ∈ jX0 (X0)` whenever `f_e (q) ∈ W`, then
  `e` is good for some `G` (`IsGoodFor P0 W0 e G`).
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

section Curve6

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- A `K`-point of `J` whose closed point lies in the chart `jX0 (X0)` is `kJ yR`. -/
theorem exists_kJ (x : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hx : x.left (IsLocalRing.closedPoint K) ∈ Set.range (jX0 K F)) :
    ∃ yR : LawRing K F →ₐ[K] K, kJ yR = x := by
  obtain ⟨z, hz⟩ := hx
  have hcl : IsClosed ({x.left (IsLocalRing.closedPoint K)} : Set (Jac K F).left) :=
    (pointEquivClosedPoint (Jac K F).hom ⟨x.left, Over.w x⟩).2
  have hpre : (jX0 K F) ⁻¹' {x.left (IsLocalRing.closedPoint K)} = {z} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← hz]
    exact (jX0 K F).isOpenEmbedding.injective.eq_iff
  have hz' : IsClosed ({z} : Set (X0 K F)) := by
    rw [← hpre]
    exact hcl.preimage (jX0 K F).continuous
  obtain ⟨yR, hy⟩ := JacLaw.exists_kpt (K := K) (A := LawRing K F) z hz'
  refine ⟨yR, ?_⟩
  apply Over.OverMorphism.ext
  refine ext_of_apply_closedPoint_eq (Jac K F).hom (Over.w _) (Over.w _) ?_
  rw [pt_kJ, hy]
  exact hz

end Curve6

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Sym =====
section

/-!
# S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`

* `algebraMap_generic`, **`cpull_eq_pullback`**: for a dominant map, `cpull` is `JacDivisors.pullback`;
* `negJ = (𝟙 J)⁻¹` (the inverse map), `comp_negJ : φ ≫ negJ = φ⁻¹`;
* `DTh P0 x0 := τ_{x0}^* Θ + (negJ ≫ τ_{x0})^* Θ`: Weil (`DTh_mem`), effective (`DTh_nonneg`);
* `avoid_DTh`: every homomorphism avoids `DTh P0 x0` when `x0 ∉ W`;
* **`cpull_DTh`**: `φ^* D' = (φ ≫ τ_{x0})^* Θ + (φ⁻¹ ≫ τ_{x0})^* Θ`;
* **`cpull_inv_DTh`**: `(φ⁻¹)^* D' = φ^* D'` (exact symmetry).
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

variable (K F) in
/-- The inverse map `[-1] : J ⟶ J`. -/
noncomputable def negJ : Jac K F ⟶ Jac K F := (𝟙 (Jac K F))⁻¹

lemma comp_negJ (φ : Jac K F ⟶ Jac K F) : φ ≫ negJ K F = φ⁻¹ := by
  rw [negJ, GrpObj.comp_inv, Category.comp_id]

lemma negJ_negJ : negJ K F ≫ negJ K F = 𝟙 _ := by
  rw [comp_negJ, negJ, inv_inv]

instance isDominant_negJ : IsDominant (negJ K F).left := by
  have : IsDominant ((negJ K F).left ≫ (negJ K F).left) := by
    rw [← Over.comp_left, negJ_negJ, Over.id_left]
    infer_instance
  exact IsDominant.of_comp (negJ K F).left _

instance isDominant_transl (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant (transl (Jac K F) x0).left := by
  have : IsDominant ((transl (Jac K F) x0⁻¹).left ≫ (transl (Jac K F) x0).left) := by
    rw [← Over.comp_left, transl_comp_transl, inv_mul_cancel, transl_one, Over.id_left]
    infer_instance
  exact IsDominant.of_comp (transl (Jac K F) x0⁻¹).left _

instance isDominant_negJ_transl (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) :
    IsDominant (negJ K F ≫ transl (Jac K F) x0).left := by
  rw [Over.comp_left]
  infer_instance

end Theta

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

theorem kJ_transl_left (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (yR : LawRing K F →ₐ[K] K) :
    (kJ yR ≫ transl (Jac K F) d).left = Spec.map (CommRingCat.ofHom (yR : LawRing K F →+* K)) ≫ tauX d := by
  change Spec.map (CommRingCat.ofHom (yR : LawRing K F →+* K)) ≫
    (Spec.map (CommRingCat.ofHom (RingHom.id (LawRing K F))) ≫ jX0 K F) ≫ (transl (Jac K F) d).left = _
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  rfl

end Trace

end RamanujanPetersson.ThetaCube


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

theorem left_comp_closedPoint (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (ψ : Jac K F ⟶ Jac K F) :
    (a ≫ ψ).left (IsLocalRing.closedPoint K) = ψ.left (a.left (IsLocalRing.closedPoint K)) := by
  rw [Over.comp_left]
  rfl

end Val

end RamanujanPetersson.JacFrob


end


