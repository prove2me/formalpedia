-- Prove2me | Definitions.hex_ff.hex_1c.Def_RPLib_FX_Lisse2D_101
-- name    : RPLib_FX_Lisse2D_101
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:18:06.509568+00:00
-- url     : https://prove2.me/theorems/ff1cee1d-9405-549a-bab7-f9f8f7f50669
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 101
-- statement:
--   File 101 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacLaw_GenCfg`: S4-JacLaw, file O9g (G5 GenCfg): the configuration
--   * `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--   * `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
--   * `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
--   * `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--   * `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
--   * `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
--   * `S4.Def_RP_Cone_ResAsm2`: S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart
--   * `S4.Def_RP_Cone_TwS3`: S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data
--   * `S4.Def_RP_Lefschetz_PDiv5`: S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_a5.Def_RPLib_FX_Lisse2D_097
import Definitions.hex_ac.hex_37.Def_RPLib_FX_Lisse2D_098
import Definitions.hex_f5.hex_e7.Def_RPLib_FX_Lisse2D_099

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 101

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacLaw_GenCfg`: S4-JacLaw, file O9g (G5 GenCfg): the configuration
* `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
* `S4.Def_RP_JacComplete_Proper`: The Jacobian (unit S4-JacComplete), part `Proper`: **L19, the Jacobian is proper**
* `S4.Def_RP_ThetaCube_FF`: S4-ThetaCube, file FF (D-B1, part 1): the function field of `X1` is `F`
* `S4.Def_RP_ThetaCube_Ord`: S4-ThetaCube, file Ord (D-B1, part 2): orders of vanishing on `X1` are the place orders
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
* `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
* `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
* `S4.Def_RP_Cone_ResAsm2`: S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart
* `S4.Def_RP_Cone_TwS3`: S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data
* `S4.Def_RP_Lefschetz_PDiv5`: S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels
-/

set_option autoImplicit false

-- ===== S4.Def_RP_JacLaw_GenCfg =====
section

/-!
# S4-JacLaw, file O9g (G5 GenCfg): the configuration

* `role_sub`, `role_card`, `role_sdiff`: finset bookkeeping for one role `X ∪ (Z \ U)` with `X ∪ W = U`.
* `RoleOn D A W`: `D` is good on every point with point set `A`, and `ν = W` there.
* `exists_role_of`: `exists_role` in the configuration shape.
* `exists_pool`: fibre sections over any finset of good points, and a pool of `≥ 5g - 1` good points.
* **`exists_cfg`**: a `LawData` with point tuples `ta`, `tb` and the six roles of the law at `(ta, tb)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Sets

end Sets

section GenCfg

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Fibre sections and a pool of good points.** -/
theorem exists_pool : ∃ a0 : K[X],
    (∀ U : Finset (Places.Rfin K F →ₐ[K] K), (∀ φ ∈ U, a0.eval (φ (xB K F)) ≠ 0) →
      ∃ s : Places.Rfin K F, ∃ Z : Finset (Places.Rfin K F →ₐ[K] K),
        s ≠ 0 ∧ ExactPoleH s (poleDiv (K := K) (incB K F s)) ∧
        (poleDiv (K := K) (incB K F s)).deg = (Z.card : ℤ) ∧ (∀ φ, φ ∈ Z ↔ φ s = 0) ∧ U ⊆ Z) ∧
    ∃ T : Finset (Places.Rfin K F →ₐ[K] K), 5 * genusFK K F ≤ T.card + 1 ∧
      ∀ φ ∈ T, a0.eval (φ (xB K F)) ≠ 0 := by
  obtain ⟨a0, ha0, hfib⟩ := exists_fib_data (K := K) (F := F)
  refine ⟨a0, fun U hU => ?_, ?_⟩
  · obtain ⟨s, Z, hs0, hs, hdeg, hZ, hZx, hZc⟩ := hfib (U.image fun φ => φ (xB K F)) (by
      intro c hc
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hc
      exact hU φ hφ)
    exact ⟨s, Z, hs0, hs, by rw [hdeg, hZc], hZ, fun φ hφ => (hZx φ).2 (Finset.mem_image_of_mem _ hφ)⟩
  · obtain ⟨Λ, hΛ, hΛc⟩ :=
      (finite_setOfPred_isRoot ha0).infinite_compl.exists_subset_card_eq (5 * genusFK K F)
    have hΛa : ∀ c ∈ Λ, a0.eval c ≠ 0 := fun c hc h => hΛ (Finset.mem_coe.2 hc) h
    obtain ⟨s, Z, -, -, -, -, hZx, hZc⟩ := hfib Λ hΛa
    have hn : 0 < finrank K[X] (Places.Rfin K F) :=
      (Module.finrank_pos_iff_of_free (R := K[X]) (M := Places.Rfin K F)).2 inferInstance
    refine ⟨Z, ?_, fun φ hφ => hΛa _ ((hZx φ).1 hφ)⟩
    rw [hZc, hΛc]
    exact Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ hn)

end GenCfg

end RamanujanPetersson.JacLaw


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

/-- **Large pools of points** off the roots of `b(x)`. -/
theorem exists_pool (b : K[X]) (hb : b ≠ 0) (m : ℕ) :
    ∃ T : Finset (Rfin K F →ₐ[K] K), m ≤ T.card ∧ ∀ φ ∈ T, b.eval (φ (xB K F)) ≠ 0 := by
  obtain ⟨a1, ha1, hfib⟩ := exists_fib_data (K := K) (F := F)
  have hab : a1 * b ≠ 0 := mul_ne_zero ha1 hb
  obtain ⟨Λ, hΛ, hΛc⟩ := (finite_setOfPred_isRoot hab).infinite_compl.exists_subset_card_eq m
  have hΛab : ∀ c ∈ Λ, (a1 * b).eval c ≠ 0 := fun c hc h => hΛ (Finset.mem_coe.2 hc) h
  obtain ⟨s, Z, -, -, -, -, hZx, hZc⟩ := hfib Λ fun c hc => by
    have h := hΛab c hc
    rw [eval_mul] at h
    exact left_ne_zero_of_mul h
  refine ⟨Z, ?_, fun φ hφ => ?_⟩
  · have hn : 0 < Module.finrank K[X] (Rfin K F) :=
      (Module.finrank_pos_iff_of_free (R := K[X]) (M := Rfin K F)).2 inferInstance
    rw [hZc, hΛc]
    exact Nat.le_mul_of_pos_right _ hn
  · have h := hΛab _ ((hZx φ).1 hφ)
    rw [eval_mul] at h
    exact right_ne_zero_of_mul h

variable (c0 : K)

theorem tpY_injective : Function.Injective (tpY (K := K) (F := F) c0) :=
  fun _ _ h => Subtype.ext (eq_of_tpH_eq c0 h)

/-- **Extension step** for good sets (`exists_add_nonspecial` on a pool). -/
theorem goodY_ext {b : K[X]} (hb : b ≠ 0) (C : Finset (PtY K F c0)) (hC : GoodY c0 b C)
    (hCc : C.card < genusFK K F) (Bad : Finset (PtY K F c0)) :
    ∃ q, q ∉ C ∧ q ∉ Bad ∧ GoodY c0 b (insert q C) := by
  obtain ⟨hC1, hCb⟩ := hC
  have hg : genusFK K (SynF K F c0) = genusFK K F := genusFK_eq (synEquiv K F c0)
  obtain ⟨T0, hT0c, hT0⟩ := exists_pool (F := SynF K F c0) (X * b) (mul_ne_zero X_ne_zero hb)
    (2 * genusFK K (SynF K F c0) + (Bad ∪ C).card)
  let ι := Function.Embedding.subtype (fun e : Rfin K (SynF K F c0) →ₐ[K] K => e (xS K F c0) ≠ 0)
  have hdis : Disjoint (C.map ι) (T0 \ (Bad ∪ C).map ι) := by
    rw [Finset.disjoint_left]
    intro φ hφ hφT
    exact (Finset.mem_sdiff.1 hφT).2 (Finset.map_subset_map.2 Finset.subset_union_right hφ)
  have hcard : 2 * genusFK K (SynF K F c0) ≤ (T0 \ (Bad ∪ C).map ι).card := by
    have h1 := Finset.le_card_sdiff ((Bad ∪ C).map ι) T0
    rw [Finset.card_map] at h1
    omega
  obtain ⟨P, hP, hP1⟩ := exists_add_nonspecial hdis hC1 (by rw [Finset.card_map, hg]; exact hCc) (by omega)
  obtain ⟨hPT, hPB⟩ := Finset.mem_sdiff.1 hP
  have hPe := hT0 P hPT
  rw [eval_mul, eval_X] at hPe
  let q : PtY K F c0 := ⟨P, left_ne_zero_of_mul hPe⟩
  have hqP : ι q = P := rfl
  refine ⟨q, fun h => hPB (Finset.mem_map.2 ⟨q, Finset.mem_union_right _ h, rfl⟩),
    fun h => hPB (Finset.mem_map.2 ⟨q, Finset.mem_union_left _ h, rfl⟩), ?_, ?_⟩
  · show ellFK K (SynF K F c0) (Zdiv ((insert q C).map ι)) = 1
    rw [Finset.map_insert, hqP]; exact hP1
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact right_ne_zero_of_mul hPe
    · exact hCb e he

/-- **The converted point depends only on its support.** -/
theorem symPt_convPt_eq {R : Type*} [CommRing R] [Algebra K R] {n' : ℕ}
    (φ' : SymRing K (Rfin K (SynF K F c0)) n' →ₐ[K] R) (hu : IsUnit (φ' (normS K (xS K F c0))))
    (hn : genusFK K F = n') (y : R →ₐ[K] K) (a : Fin (genusFK K F) → PtY K F c0) (ha : Function.Injective a)
    (hE : ptSet (y.comp φ') = (Finset.univ.image a).map (Function.Embedding.subtype _)) :
    symPt (convPt c0 φ' hu hn y) = symPt (tpY c0 ∘ a) := by
  subst hn
  have himg : Finset.univ.image (convPt c0 φ' hu rfl y) = Finset.univ.image (tpY c0 ∘ a) := by
    ext φ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      have hm : liftTuple (y.comp φ') i ∈ ptSet (y.comp φ') := (mem_ptSet _ _).2 ⟨_, rfl⟩
      rw [hE] at hm
      obtain ⟨e, he, hee⟩ := Finset.mem_map.1 hm
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 he
      exact ⟨l, tpH_congr c0 hee _ _⟩
    · rintro ⟨l, rfl⟩
      have hm : (a l).1 ∈ ptSet (y.comp φ') := by
        rw [hE]; exact Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      obtain ⟨i, hi⟩ := (mem_ptSet _ _).1 hm
      exact ⟨i, tpH_congr c0 hi _ _⟩
  have hinj2 : Function.Injective (tpY c0 ∘ a) := (tpY_injective c0).comp ha
  have hinj1 : Function.Injective (convPt c0 φ' hu rfl y) := by
    have h := Finset.card_image_of_injective Finset.univ hinj2
    rw [← himg] at h
    exact fun i1 i2 e => Finset.card_image_iff.1 h (Finset.mem_coe.2 (Finset.mem_univ i1))
      (Finset.mem_coe.2 (Finset.mem_univ i2)) e
  exact symPt_eq_of_image_eq hinj1 hinj2 himg

end AJGen

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJCo =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`

`X1 K F = SymX K x 1` (`x = algebraMap K[X] F X`): the charts `Spec Sym¹ B_A` glued (JacSymB).
* `diag1 : B →ₐ Sym¹ B` (the single tensor factor) and its naturality `symMap_diag1`;
* `isReduced_X1`; `plA A θ`, the center of a `K`-point `θ` of `B_A` (`isCenter_plA`, `plA_restrict`);
* `chartAJ P0 A : chart A ⟶ J` (`Rfin (SynF c) ≅ B_{c} ⊆ B_A → Sym¹ B_A`, then `ajChart P0 c`), value `chartAJ_kpt`;
* **`ajX1 P0 : X1 K F ⟶ J`** glued (`JacChunk.glueY`); `ajX1_over`, **`ajX1_apply`**: the value at the closed
  point `colimit.ι A (kpt ψ)` is `ajPt P0 (plA A (ψ.comp diag1))` (class `[Q] - [P0]`).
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

section Diag

end Diag

section AJ1

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem plA_eq_of_isCenter (A : ChartIdx K) {θ : chartRing (algebraMap K[X] F X) A.1 →ₐ[K] K} {R : Place K F}
    (hR : IsCenter R θ) : plA A θ = R :=
  isCenter_unique A.2.choose_spec (isCenter_plA A θ) hR

/-- The center does not depend on the chart. -/
theorem plA_restrict {A A' : ChartIdx K} (h : A.1 ⊆ A'.1) (θ : chartRing (algebraMap K[X] F X) A'.1 →ₐ[K] K) :
    plA A (θ.comp (Subalgebra.inclusion (chartRing_mono _ h))) = plA A' θ :=
  (plA_eq_of_isCenter A' (isCenter_extend h A.2.choose_spec θ (isCenter_plA A _))).symm

end AJ1

end RamanujanPetersson.JacComplete


end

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

/-- Every place is the center of a `K`-point of a chart `Spec Sym¹ B_A` of `X1`. -/
theorem exists_chartPt (Q : Place K F) : ∃ A : (ChartIdx K)ᵒᵖ,
    ∃ ψ : SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1 →ₐ[K] K, plA A.unop (ψ.comp diag1) = Q := by
  obtain ⟨c, θ, hθ⟩ := exists_plc Q
  refine ⟨op ⟨{c}, Finset.singleton_nonempty c⟩, symPt (fun _ => θ), ?_⟩
  have e : (symPt (k := K) (B := chartRing (algebraMap K[X] F X) {c}) (fun _ : Fin 1 => θ)).comp diag1 = θ :=
    AlgHom.ext fun b => by
      show ptOf (fun _ : Fin 1 => θ) (inc 0 b) = θ b
      exact DFunLike.congr_fun (ptOf_inc (fun _ : Fin 1 => θ) 0) b
  rw [e]
  exact plA_eq_of_isCenter _ (hθ ▸ isCenter_plc c θ)

end Proper

end RamanujanPetersson.JacComplete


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

instance isDomain_RA (A : (ChartIdx K)ᵒᵖ) : IsDomain (RA K F A) :=
  Function.Injective.isDomain (rhoA K F A) (Subtype.val_injective.comp (sym1Equiv (k := K)).injective)

noncomputable instance algebra_RA (A : (ChartIdx K)ᵒᵖ) : Algebra (RA K F A) (cht K F A).functionField :=
  @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (RA K F A) (isDomain_RA A)

instance isFractionRing_RA (A : (ChartIdx K)ᵒᵖ) : IsFractionRing (RA K F A) (cht K F A).functionField :=
  @AlgebraicGeometry.functionField_isFractionRing_of_affine (RA K F A) (isDomain_RA A)

theorem rhoA_apply (A : (ChartIdx K)ᵒᵖ) (r : SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1) :
    rhoA K F A r = ((undiag1 (k := K) r : chartRing (algebraMap K[X] F X) A.unop.1) : F) := rfl

theorem rhoA_injective (A : (ChartIdx K)ᵒᵖ) : Function.Injective (rhoA K F A) :=
  Subtype.val_injective.comp (sym1Equiv (k := K)).injective

theorem rhoA_diag1 (A : (ChartIdx K)ᵒᵖ) (y : chartRing (algebraMap K[X] F X) A.unop.1) :
    rhoA K F A (diag1 (k := K) y) = (y : F) := by
  rw [rhoA_apply, undiag1_diag1]

variable (K F) in
/-- Fractions of the chart `A` as elements of `F`. -/
noncomputable def psiA (A : (ChartIdx K)ᵒᵖ) : (cht K F A).functionField →+* F :=
  IsFractionRing.lift (A := RA K F A) (rhoA_injective A)

theorem psiA_algebraMap (A : (ChartIdx K)ᵒᵖ) (r : SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1) :
    psiA K F A (algebraMap (RA K F A) (cht K F A).functionField r) = rhoA K F A r :=
  IsFractionRing.lift_algebraMap _ r

variable (K F) in
/-- `K(X1) → F` through the chart `A`. -/
noncomputable def PsiA (A : (ChartIdx K)ᵒᵖ) : (X1 K F).functionField →+* F :=
  (psiA K F A).comp (ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A)).hom

theorem rhoA_chartMap {A A' : (ChartIdx K)ᵒᵖ} (h : A ⟶ A')
    (r : SymRing K (chartRing (algebraMap K[X] F X) A'.unop.1) 1) :
    rhoA K F A (chartMap (algebraMap K[X] F X) 1 (leOfHom h.unop) r) = rhoA K F A' r := by
  obtain ⟨b, rfl⟩ := (sym1Equiv (k := K) (B := chartRing (algebraMap K[X] F X) A'.unop.1)).symm.surjective r
  rw [sym1Equiv_symm_apply, chartMap, ← AlgHom.comp_apply, symMap_diag1, AlgHom.comp_apply, rhoA_diag1,
    rhoA_diag1, Subalgebra.coe_inclusion]

instance isDominant_symMap {A A' : (ChartIdx K)ᵒᵖ} (h : A ⟶ A') :
    IsDominant ((symDiagram K (algebraMap K[X] F X) 1).map h) := by
  haveI : Nonempty ((symDiagram K (algebraMap K[X] F X) 1).obj A) :=
    (inferInstance : IsIntegral (cht K F A)).nonempty
  exact isDominant_openImm _

theorem ffMap_congr {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y] {f g : X ⟶ Y} (e : f = g)
    [IsDominant f] [IsDominant g] : ffMap f = ffMap g := by
  subst e
  rfl

/-- **Chart independence.** -/
theorem PsiA_eq {A A' : (ChartIdx K)ᵒᵖ} (h : A ⟶ A') : PsiA K F A = PsiA K F A' := by
  have hw := colimit.w (symDiagram K (algebraMap K[X] F X) 1) h
  have hc : ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A) =
      ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A') ≫
        ffMap ((symDiagram K (algebraMap K[X] F X) 1).map h) :=
    (ffMap_congr hw.symm).trans (ffMap_comp _ _)
  have key : ((psiA K F A).comp (ffMap ((symDiagram K (algebraMap K[X] F X) 1).map h)).hom :
      (cht K F A').functionField →+* F) = psiA K F A' := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (RA K F A'))
      (RingHom.ext fun r => ?_)
    haveI : IsDominant (Spec.map (CommRingCat.ofHom
        (chartMap (algebraMap K[X] F X) 1 (leOfHom h.unop)).toRingHom)) :=
      isDominant_symMap (K := K) (F := F) h
    have e1 : (ffMap ((symDiagram K (algebraMap K[X] F X) 1).map h)).hom
        (algebraMap (RA K F A') (cht K F A').functionField r) =
        algebraMap (RA K F A) (cht K F A).functionField (chartMap (algebraMap K[X] F X) 1 (leOfHom h.unop) r) :=
      ffMap_Spec_algebraMap (CommRingCat.ofHom (chartMap (algebraMap K[X] F X) 1 (leOfHom h.unop)).toRingHom) r
    show psiA K F A ((ffMap ((symDiagram K (algebraMap K[X] F X) 1).map h)).hom
        (algebraMap (RA K F A') (cht K F A').functionField r)) =
      psiA K F A' (algebraMap (RA K F A') (cht K F A').functionField r)
    rw [e1, psiA_algebraMap, psiA_algebraMap]
    exact rhoA_chartMap h r
  ext g
  show psiA K F A ((ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A)).hom g) =
    psiA K F A' ((ffMap (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A')).hom g)
  rw [hc, CommRingCat.hom_comp]
  exact RingHom.congr_fun key _

variable (K) in
/-- The chart `{0}`. -/
noncomputable abbrev A0 : (ChartIdx K)ᵒᵖ := op ⟨{0}, Finset.singleton_nonempty 0⟩

variable (K F) in
/-- **`K(X1) → F`** (chart independent). -/
noncomputable def PsiX : (X1 K F).functionField →+* F := PsiA K F (A0 K)

open Classical in
theorem PsiA_eq_PsiX (A : (ChartIdx K)ᵒᵖ) : PsiA K F A = PsiX K F := by
  let B : (ChartIdx K)ᵒᵖ := op ⟨A.unop.1 ∪ {0}, A.unop.2.mono Finset.subset_union_left⟩
  have h1 : B ⟶ A := (homOfLE (show A.unop ≤ B.unop from Finset.subset_union_left)).op
  have h2 : B ⟶ A0 K := (homOfLE (show (A0 K).unop ≤ B.unop from Finset.subset_union_right)).op
  rw [← PsiA_eq h1, PsiA_eq h2, PsiX]

theorem isFractionRing_chartRing_single (c : K) : IsFractionRing (chartRing (algebraMap K[X] F X) {c}) F := by
  have hx := transcendental_xF K F
  have hK : K⟮uc (algebraMap K[X] F X) c⟯ = K⟮algebraMap K[X] F X⟯ := adjoin_uc_eq hx c
  have : FiniteDimensional K⟮uc (algebraMap K[X] F X) c⟯ F := hK ▸ inferInstance
  have key : ∀ P : Subalgebra K F, P = Algebra.adjoin K {uc (algebraMap K[X] F X) c} →
      IsFractionRing ((integralClosure P F).restrictScalars K) F := by
    intro P hP
    subst hP
    exact integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin K {uc (algebraMap K[X] F X) c})
      K⟮uc (algebraMap K[X] F X) c⟯ F
  exact key _ (polyA_singleton _ c)

theorem psiA_single_surjective (c : K) : Function.Surjective (psiA K F (op ⟨{c}, Finset.singleton_nonempty c⟩)) := by
  haveI := isFractionRing_chartRing_single (K := K) (F := F) c
  intro f
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := chartRing (algebraMap K[X] F X) {c}) f
  refine ⟨algebraMap (RA K F (op ⟨{c}, Finset.singleton_nonempty c⟩)) _ (diag1 (k := K) a) /
    algebraMap (RA K F (op ⟨{c}, Finset.singleton_nonempty c⟩)) _ (diag1 (k := K) b), ?_⟩
  rw [map_div₀, psiA_algebraMap, psiA_algebraMap, rhoA_diag1, rhoA_diag1]
  rfl

theorem PsiX_surjective : Function.Surjective (PsiX K F) := by
  intro f
  haveI := isOpenImmersion_ιX1 (K := K) (F := F) (A0 K)
  obtain ⟨y, rfl⟩ := psiA_single_surjective (K := K) (F := F) 0 f
  obtain ⟨g, rfl⟩ := surjective_ffMap_openImm (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) (A0 K)) y
  exact ⟨g, rfl⟩

variable (K F) in
/-- **`F ≃ K(X1)`.** -/
noncomputable def phiX : F ≃+* (X1 K F).functionField :=
  (RingEquiv.ofBijective (PsiX K F) ⟨(PsiX K F).injective, PsiX_surjective⟩).symm

@[simp] theorem PsiX_phiX (f : F) : PsiX K F (phiX K F f) = f :=
  (RingEquiv.ofBijective (PsiX K F) ⟨(PsiX K F).injective, PsiX_surjective⟩).apply_symm_apply f

@[simp] theorem phiX_PsiX (g : (X1 K F).functionField) : phiX K F (PsiX K F g) = g :=
  (RingEquiv.ofBijective (PsiX K F) ⟨(PsiX K F).injective, PsiX_surjective⟩).symm_apply_apply g

end FFX1

end RamanujanPetersson.ThetaCube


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

theorem val_chart_algebraMap (c : K) (ψ0 : SymRing K (chartRing (algebraMap K[X] F X) {c}) 1 →ₐ[K] K)
    [IsDiscreteValuationRing ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0))]
    (r : SymRing K (chartRing (algebraMap K[X] F X) {c}) 1) :
    (IsDiscreteValuationRing.maximalIdeal ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0))).valuation
        (cht K F (Ac K c)).functionField (algebraMap (RA K F (Ac K c)) _ r) ≤ 1 ∧
      ((IsDiscreteValuationRing.maximalIdeal ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0))).valuation
        (cht K F (Ac K c)).functionField (algebraMap (RA K F (Ac K c)) _ r) < 1 ↔ ψ0 r = 0) := by
  letI : Algebra (RA K F (Ac K c)) ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0)) :=
    StructureSheaf.stalkAlgebra (RA K F (Ac K c)) (kpt ψ0)
  haveI : (PrimeSpectrum.asIdeal (R := RA K F (Ac K c)) (kpt ψ0)).IsPrime :=
    PrimeSpectrum.isPrime (R := RA K F (Ac K c)) (kpt ψ0)
  haveI : IsLocalization.AtPrime ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0))
      (PrimeSpectrum.asIdeal (R := RA K F (Ac K c)) (kpt ψ0)) :=
    StructureSheaf.IsLocalization.to_stalk (RA K F (Ac K c)) (kpt ψ0)
  have hT : algebraMap (RA K F (Ac K c)) (cht K F (Ac K c)).functionField r =
      algebraMap ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0)) (cht K F (Ac K c)).functionField
        (algebraMap (RA K F (Ac K c)) ((cht K F (Ac K c)).presheaf.stalk (kpt ψ0)) r) :=
    (StructureSheaf.toStalk_stalkSpecializes_apply (R := RA K F (Ac K c))
      ((genericPoint_spec (cht K F (Ac K c))).specializes trivial) r).symm
  rw [hT, HeightOneSpectrum.valuation_of_algebraMap]
  refine ⟨HeightOneSpectrum.intValuation_le_one _ _, ?_⟩
  rw [HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _
    (PrimeSpectrum.asIdeal (R := RA K F (Ac K c)) (kpt ψ0)) r).trans RingHom.mem_ker

theorem rhoA_algebraMap (c : K) (a : K) :
    rhoA K F (Ac K c) (algebraMap K (SymRing K (chartRing (algebraMap K[X] F X) {c}) 1) a) =
      algebraMap K F a := by
  rw [rhoA_apply, AlgHom.commutes]
  rfl

end Ord

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_Lefschetz_ShapData =====
section

/-!
# S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover

Generic part (`ShapGen`): two pro-charts with boundary data `D` (of `V`) and `D'` (of `U`), an isomorphism
`f : proChart(V) ≃+* proChart(U)` equivariant along an injective `r : π₁(U) →* π₁(V)` with `r⁻¹(Γ) = Γ_U`, and
"stabiliser in `Γ` ⇒ inertia" on `V`. Then `gπ`, `gxT` (from `D.cover`), `gJ` satisfy the three Shapiro
hypotheses `InertiaLift`, `DCover`, `DDisj` of `CurveCoh_ShapiroCone` for `H = range r`.

Concrete part (`ShapE`): `V = K`, `U = E ⊆ K_U` over `k' = Kc 𝔽_q E`, `f = chartE.symm`, `r = thetaE`:
`thetaE_mem_pi1geo_iff`, `thetaE_injective`, `stab_mem_inertia_K`, the objects `bdPiE`, `bdxE`, `bdJE` and
`shap_inertiaLift`, `shap_dCover`, `shap_dDisj`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section ShapGen

end ShapGen

section ShapE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

set_option synthInstance.maxHeartbeats 400000 in
/-- The boundary point of `K` under the boundary point `t` of `E`. -/
def bdPiE : BdryS (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) (Rinf (Kc Fq E) E) →
    BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K) :=
  gπ (bdryInf Fq K) (bdryInf (Kc Fq E) E) (chartE Fq K E hE).symm (fun _ => Iff.rfl) (fun _ => Iff.rfl)

set_option synthInstance.maxHeartbeats 400000 in
/-- The representative `x_t ∈ Γ`: `chartQ (P_E t) = x_t • P_K (bdPiE t)`. -/
def bdxE : BdryS (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) (Rinf (Kc Fq E) E) →
    pi1geo (Rfin Fq K) K (Fintype.card Fq) :=
  gxT (bdryInf Fq K) (bdryInf (Kc Fq E) E) (chartE Fq K E hE).symm (fun _ => Iff.rfl) (fun _ => Iff.rfl)

end ShapE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CurveTr1 =====
section

/-!
# S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups

For a finite `E ⊆ K_U` (constant field `k' = Kc Fq E`), with `H = range thetaE ≤ π₁(U)`:

* `isOpen_range_theta`, `isOpen_range_thetaE`: `H` is open;
* `thE : π₁(E) ≃ₜ* H` (compact to Hausdorff), `eE : π₁^geo(E) ≃ₜ* Γ ∩ H` (its restriction);
* `intwE`, `intwIE`: `eE` intertwines the trivial coefficients and the boundary inertia (`bdJE`);
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section RangeOpen

end RangeOpen

section CurveTr

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

/-- **`π₁^geo(E) ≃ₜ* Γ ∩ range thetaE`**: the restriction of `thE`. -/
def eE : pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) ≃ₜ*
    geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range where
  toFun g := ⟨thE Fq K E hE g, Subgroup.mem_subgroupOf.2 ((thetaE_mem_pi1geo_iff Fq K E hE g).2 g.2)⟩
  invFun y := ⟨(thE Fq K E hE).symm y, (thetaE_mem_pi1geo_iff Fq K E hE _).1 (by
    rw [thE_symm_coe]
    exact Subgroup.mem_subgroupOf.1 y.2)⟩
  left_inv g := Subtype.ext ((thE Fq K E hE).symm_apply_apply (g : Pi1 (Rfin (Kc Fq E) E) E))
  right_inv y := Subtype.ext ((thE Fq K E hE).apply_symm_apply (y : (thetaE Fq K E hE).range))
  map_mul' a b := Subtype.ext (map_mul (thE Fq K E hE) (a : Pi1 (Rfin (Kc Fq E) E) E) b)
  continuous_toFun := continuous_induced_rng.2
    (show Continuous fun g : pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) =>
        thE Fq K E hE (g : Pi1 (Rfin (Kc Fq E) E) E) from
      (thE Fq K E hE).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2
    (show Continuous fun y : geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range =>
        (thE Fq K E hE).symm (y : (thetaE Fq K E hE).range) from
      (thE Fq K E hE).symm.continuous.comp continuous_subtype_val)

theorem eE_coe (g : pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E))) :
    ((eE Fq K E hE g : geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range) :
      (thetaE Fq K E hE).range) = thEq Fq K E hE g := rfl

end CurveTr

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CurveTr2 =====
section

/-!
# S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`

* `trace_cover_eq`: `Tr(F^m | H¹_c(E))` (true Frobenius data of `E`) equals the trace on `H¹_c(Γ ∩ H; Λ)`
  (`H = range thetaE`) with the Frobenius data `rangeElt`/`geoLift` of the Shapiro setting;
* **`trace_cover_sub`**: inside any ambient `G' = H·Γ`, `Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ))` with the true
  Frobenius data of `U` at `thetaE ψ` equals `Tr(F^m | H¹_c(E))` with the true data of `E` at `ψ`
  (stated with the trace definitions `trH1Sub` / `trH1E`).

Big intermediate statements are `private` and the headline is stated through `def`s: the olean export step
(`LibrarySuggestions` symbol frequencies) folds over the type of every public theorem, and on the unwrapped
statements of this file it ran for hours (session 16).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section BdryTr

end BdryTr

section CurveTr2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

theorem eE_eq_geoLift {T : Type} (h : T → pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E))) :
    (fun t => eE Fq K E hE (h t)) = geoLift (thetaE Fq K E hE) (thetaE_mem_pi1geo_iff Fq K E hE) h :=
  funext fun _ => Subtype.ext (Subtype.ext rfl)

end CurveTr2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResAsm2 =====
section

/-!
# S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart

Continues `Def_RP_Cone_ResAsm` (split for build time). With `τ t` the normalised generators of
`exists_norm_tau_fin` at the cover points `cosQA t`:

* `locGen_base`, `normAll_base`: the base-point data `σ s := τ (cosB s)`.
* `yconj_chi`: `χ (x_t σ x_t⁻¹) = χ (τ t)`; `yconj_exist`: existence at the conjugates.
* **`exists_resDat`**: under `PicDivX`, a `ResDat π π₁^geo I N (CosT π π₁^geo I)` (the input of `ResDat.toResHyp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

section Tau

variable {Gf : Type} [Group Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf) {S : Type}
  (P : S → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
  (hP : ∀ s, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (P s))
  (I : S → Subgroup (Pi1 (Places.Rfin Fq F) F)) (hI : ∀ s, I s = Inert (P s))
  (τ : ∀ t : CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I,
    Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t))

include hq he hP hI in
set_option maxHeartbeats 800000 in
/-- Existence at the conjugates `y t` (from `exists_kchar_of_sum_zero`). -/
theorem yconj_exist {N : ℕ} [NeZero N] (hNF : (N : F) ≠ 0)
    (hPic : PicDivX (Places.Rfin Fq F) F (Places.Rinf Fq F) p N)
    {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    (hζNg : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), σ ζN = ζN)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hcov : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q →
      ∃ s, ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), Q = g • P s)
    (hdis : ∀ s s', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), P s' = g • P s → s = s')
    [Fintype (CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I)] {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hn : ∀ t, NormAll p e hζN M (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)
      (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)) (τ t) k₀)
    (c : CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I → ZMod N) (hc : ∑ t, c t = 0) :
    ∃ χ : ↥(pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ π.ker) → ZMod N, IsLocallyConstant χ ∧
      (∀ a b, χ (a * b) = χ a + χ b) ∧ ∀ t, χ ⟨_, yconj_mem π _ I P τ hI (ile_S3 hq he P hP I hI) t⟩ = c t := by
  obtain ⟨χ, hχc, hχ, hχt⟩ := exists_kchar_of_sum_zero hq he (CP4a.exists_zeta_level he)
    (CP4a.isUnit_cast_Rfin hNF) hPic hζN hζNg hM hMU (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P)
    (cosQA_bdry π _ I P hP) (cosQA_cover π _ I P hπM hcov hI) (cosQA_disj_S3 hq he hMU π hπM P hP hdis I hI)
    (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ π.ker) (memΓH_S3 hMU hπM)
    (fun t => Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t))
    (jt_le π _ I P (fun _ hQ => inertia_le_geo_S3 hq he hQ) hP) τ hk₀
    (by
      intro k hk hdvd hLU hD hF t v hv α b hαb
      exact @hn t k hk hdvd hLU hD hF v hv α b hαb) c hc
  exact ⟨χ, hχc, hχ, fun t =>
    (yconj_chi hq he π P hP I hI τ hζN hζNg hM hMU hπM hk₀ hn χ hχc hχ t).trans (hχt t)⟩

end Tau

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwS3 =====
section

/-!
# S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data

* `twist_jt` (chart-generic): the local twist `χ (φ σ φ⁻¹) = q • χ σ` on `J = I(Q) ∩ ker π` for `φ • Q = Q`.
* `twist_loc_S3`: the same in the S3 chart for a Frobenius lift `φ` (`q = |𝔽_q|`), level data discharged.
* `tw_core`: for the normalised generators `τ` of `exists_norm_tau_fin`, `g⁻¹` a Frobenius lift with
  `P u = g⁻¹ • P s`: `χ (g⁻¹ τ_s g) = q • χ τ_u` (local twist if `u = s`, global normalisation otherwise).
* **`exists_resDat_tw`**: `exists_resDat` together with this twist clause.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Gen

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

section Tau

variable {Gf : Type} [Group Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf) {S : Type}
  (P : S → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
  (hP : ∀ s, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (P s))
  (I : S → Subgroup (Pi1 (Places.Rfin Fq F) F)) (hI : ∀ s, I s = Inert (P s))
  (τ : ∀ t : CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I,
    Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t))

include hq he hP hI in
set_option maxHeartbeats 1600000 in
/-- **Twist of the normalised generators**: if `g⁻¹` is a Frobenius lift with `P u = g⁻¹ • P s`, then
`χ (g⁻¹ τ_s g) = q • χ τ_u` for every locally constant homomorphism `χ : J_u → M` (`N M = 0`). -/
theorem tw_core [Finite Gf] {N : ℕ} [NeZero N] (hNF : (N : F) ≠ 0)
    (hPic : PicDivX (Places.Rfin Fq F) F (Places.Rinf Fq F) p N)
    {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N) (hζNc : IsConst (p ^ e) ζN)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hcov : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q →
      ∃ s, ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), Q = g • P s)
    (hdis : ∀ s s', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), P s' = g • P s → s = s')
    [Fintype (CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I)] {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hT : ∀ t, TauProp (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)
      (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)) N (τ t))
    (hn : ∀ t, NormAll p e hζN M (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)
      (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)) (τ t) k₀)
    (s u : S) (g : Pi1 (Places.Rfin Fq F) F)
    (hgF : IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq) g⁻¹) (hu : P u = g⁻¹ • P s)
    {Mo : Type*} [AddCommGroup Mo] (hMo : ∀ m : Mo, N • m = 0)
    (χ : Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u)) → Mo)
    (hχc : IsLocallyConstant χ) (hχ : ∀ a b, χ (a * b) = χ a + χ b)
    (hc : g⁻¹ * (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s) : Pi1 (Places.Rfin Fq F) F) * g ∈
      Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
        (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u))) :
    χ ⟨_, hc⟩ = Fintype.card Fq • χ (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u)) := by
  by_cases hus : u = s
  · subst hus
    exact tw_same hq he π P hP I τ hNF g hgF hu hMo χ hχc hχ hc
  classical
  have hζNg : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), σ ζN = ζN := by
    rw [hq]
    exact Kummer.zeta_fixed hζNc
  have hgF' : IsFrobLift (Places.Rfin Fq F) F (p ^ e) g⁻¹ := by
    rw [← hq]
    exact hgF
  have hx : g⁻¹ ζN = epow ζN ((p ^ e : ℕ) : ZMod N) := Kummer.frobLift_zeta hζN hζNc hgF'
  have hτ' : g⁻¹ * (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s) : Pi1 (Places.Rfin Fq F) F) *
      g⁻¹⁻¹ ∈ Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
        (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u)) := by
    rw [inv_inv]
    exact hc
  have h1 := normAll_conj_tw hq he hζN hM hMU (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s))
    (ile_S3 hq he P hP I hI s (tau_base_I π _ I P τ hI s)) ((hπM _).1 (tau_base_ker π _ I P τ s)) hx hτ'
    (normAll_base π P I τ hζN hn s)
  rw [← hu] at h1
  have h2 := normAll_base π P I τ hζN hn u
  have hJΓu := jt_le π _ I P (fun _ hQ => inertia_le_geo_S3 hq he hQ) hP
    (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u)
  obtain ⟨χ', hχ'c, hχ', hχ't⟩ := yconj_exist hq he π P hP I hI τ hNF hPic hζN hζNg hM hMU hπM hcov hdis hk₀ hn
    (Pi.single (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u) 1 -
      Pi.single (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s) 1)
    (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true, sub_self])
  have hne : cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u ≠
      cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s := fun h => hus (congrArg Sigma.fst h)
  have hχu : χ' ⟨τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u), hJΓu (τ _).2⟩ = 1 := by
    rw [← yconj_chi hq he π P hP I hI τ hζN hζNg hM hMU hπM hk₀ hn χ' hχ'c hχ'
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u), hχ't]
    simp [Pi.single_apply, hne]
  have h3 := chi_eq_of_normTw hq he hζN hM hMU _ (fun σ hσ => hζNg σ (Subgroup.mem_inf.1 hσ).1)
    (memΓH_S3 hMU hπM) (hP u) _ hJΓu _ (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u))
    hk₀ hk₀ h1 h2 χ' hχ'c hχ'
  rw [hχu, mul_one] at h3
  obtain ⟨θ, -, -, hθ1, -, hgen⟩ := hT (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u)
  have h4 : ∀ σ : Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u)),
      χ' ⟨σ, hJΓu σ.2⟩ = χ' ⟨τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u), hJΓu (τ _).2⟩ * θ σ :=
    hgen (fun σ => χ' ⟨σ, hJΓu σ.2⟩) (hχ'c.comp_continuous (continuous_subtype_val.subtype_mk _))
      (fun a b => hχ' ⟨a, hJΓu a.2⟩ ⟨b, hJΓu b.2⟩)
  have h5 := h4 ⟨_, hτ'⟩
  rw [hχu, one_mul] at h5
  have hθc : θ ⟨_, hτ'⟩ = ((p ^ e : ℕ) : ZMod N) := h5.symm.trans h3
  have e1 : (⟨_, hτ'⟩ : Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I u))) = ⟨_, hc⟩ := by
    apply Subtype.ext
    show g⁻¹ * (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s) : Pi1 (Places.Rfin Fq F) F) *
      g⁻¹⁻¹ = g⁻¹ * (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s) : Pi1 (Places.Rfin Fq F) F) * g
    rw [inv_inv]
  rw [← e1, eq_val_nsmul_of_gen hMo hθ1 (fun χ0 hc0 h0 => ⟨_, hgen χ0 hc0 h0⟩) χ hχc hχ ⟨_, hτ'⟩, hθc,
    ZMod.val_natCast, nsmul_mod_eq hMo, ← hq]

end Tau

include hq he in
set_option maxHeartbeats 1600000 in
/-- **Arithmetic residue data with the Frobenius twist**: `exists_resDat` together with
`χ (g⁻¹ σ_s g) = q • χ σ_u` whenever `g⁻¹` is a Frobenius lift with `P u = g⁻¹ • P s`. -/
theorem exists_resDat_tw {N : ℕ} [NeZero N] (hNF : (N : F) ≠ 0)
    (hPic : PicDivX (Places.Rfin Fq F) F (Places.Rinf Fq F) p N)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {Gf : Type} [Group Gf] [Finite Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : S → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
    (hP : ∀ s, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (P s))
    (hcov : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q →
      ∃ s, ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), Q = g • P s)
    (hdis : ∀ s s', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), P s' = g • P s → s = s')
    (I : S → Subgroup (Pi1 (Places.Rfin Fq F) F)) (hI : ∀ s, I s = Inert (P s))
    [Fintype (CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I)] :
    ∃ D : PerfectCx.ResDat π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I N
      (CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I),
      ∀ (s u : S) (g : Pi1 (Places.Rfin Fq F) F), IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq) g⁻¹ →
        P u = g⁻¹ • P s → ∀ (Mo : Type) [AddCommGroup Mo], (∀ m : Mo, N • m = 0) →
        ∀ χ : D.J u → Mo, IsLocallyConstant χ → (∀ a b, χ (a * b) = χ a + χ b) →
        ∀ hc : g⁻¹ * D.σ s * g ∈ D.J u,
          χ ⟨_, hc⟩ = Fintype.card Fq • χ ⟨D.σ u, (D.hJ u _).2 ⟨D.hσ u, D.hσπ u⟩⟩ := by
  obtain ⟨ζN, hζN, hζNc⟩ := Kummer.exists_zeta (Places.Rfin Fq F) F p he N hNF
  have hζNg : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), σ ζN = ζN := by
    rw [hq]
    exact Kummer.zeta_fixed hζNc
  obtain ⟨k₀, hk₀, τ, hT, hn, hs⟩ := exists_norm_tau_fin hq he hNF hζN hζNg hM hMU π hπM
    (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P) (cosQA_bdry π _ I P hP)
    (cosQA_cover π _ I P hπM hcov hI) (cosQA_disj_S3 hq he hMU π hπM P hP hdis I hI)
    (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ π.ker) (memΓH_S3 hMU hπM)
    (jt_le π _ I P (fun _ hQ => inertia_le_geo_S3 hq he hQ) hP)
  refine ⟨{
    σ := fun s => (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s) : Pi1 (Places.Rfin Fq F) F)
    hσ := fun s => Subgroup.mem_inf.2 ⟨ile_S3 hq he P hP I hI s (tau_base_I π _ I P τ hI s), tau_base_I π _ I P τ hI s⟩
    hσπ := tau_base_ker π _ I P τ
    J := fun s => Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s))
    hJ := jt_base_iff π _ I P hI (ile_S3 hq he P hP I hI)
    hloc := locGen_base π P I hI τ hT
    ΓH := pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ π.ker
    hΓH := fun g => Subgroup.mem_inf.trans (and_congr Iff.rfl MonoidHom.mem_ker)
    sh := Sigma.fst
    x := cosX π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I
    hx := fun t => cosX_mem t
    y := fun t => ⟨_, yconj_mem π _ I P τ hI (ile_S3 hq he P hP I hI) t⟩
    hy := fun t => rfl
    hrep := fun s q hq' => cos_rep s q hq'
    hR := fun χ hχc hχ => (Finset.sum_congr rfl fun t _ =>
      yconj_chi hq he π P hP I hI τ hζN hζNg hM hMU hπM hk₀ hn χ hχc hχ t).trans (hs χ hχc hχ)
    hE := yconj_exist hq he π P hP I hI τ hNF hPic hζN hζNg hM hMU hπM hcov hdis hk₀ hn
    s0 := Classical.arbitrary S }, fun s u g hgF hu Mo _ hMo χ hχc hχ hc => ?_⟩
  exact tw_core hq he π P hP I hI τ hNF hPic hζN hζNc hM hMU hπM hcov hdis hk₀ hT hn s u g hgF hu hMo χ hχc hχ hc

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv5 =====
section

/-!
# S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels

The `Rinf` side of `PDiv4` (generic-instance `IC`): `eBaseInfG : IC (Rinf Fq K) M ≃+* Rinf k' M`,
`eLevInfG : Rinf (L_n) (F_n(M)) ≃+* IC (Rinf Fq K) (M ⊔ constLevel)`, `underI_eq_contInf`; and the two transport
steps of `picDivX`: `dvd_fin_of` (finite places) and `dvd_inf_of` (places over `∞`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer CdOne

section PicX

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem mem_levInf_Ω {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n)
    (x : Fc (Kc Fq M) M (AlgebraicClosure K) n) :
    x ∈ integralClosure (Oinf (Lc (Kc Fq M) (AlgebraicClosure K) n)) (Fc (Kc Fq M) M (AlgebraicClosure K) n) ↔
      IsIntegral (Rinf Fq K) ((levEquiv Fq K M hqM n hn x : ↥(M ⊔ constLevel K p (e' * n))) : AlgebraicClosure K) := by
  show IsIntegral _ x ↔ _
  refine (isIntegral_iff_mem_Rinf (isConstExt_Fc (Kc Fq M) M (AlgebraicClosure K) (constField_eq_bot Fq M) n)
    x).symm.trans (Iff.trans ?_ (isIntegral_tower_Ω (Rinf Fq K) (Oinf Fq) _).symm)
  haveI : IsScalarTower (Rinf (Kc Fq M) M) (Fc (Kc Fq M) M (AlgebraicClosure K) n) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← isIntegral_algebraMap_iff (R := Rinf (Kc Fq M) M) (B := AlgebraicClosure K) Subtype.val_injective,
    IntermediateField.algebraMap_apply, coe_levEquiv]
  exact isIntegral_rinfKc_Ω_iff Fq K M _

end PicX

end

end Lefschetz
end RamanujanPetersson


end


