-- Prove2me | Definitions.hex_d3.hex_69.Def_RPLib_FX_Lisse2D_107
-- name    : RPLib_FX_Lisse2D_107
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:28:23.264342+00:00
-- url     : https://prove2.me/theorems/d3692dcc-47a2-5277-b116-d0ce5a9d457d
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 107
-- statement:
--   File 107 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
--   * `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
--   * `S4.Def_RP_EtCompact_RelIso3`: S4-EtCompact, O9c assembly A7h (RelIso3): `H¹_c(U, G) ≃ H1c`
--   * `S4.Def_RP_Lefschetz_H1Sub`: S4-Lefschetz, L3e2d2: `H¹_c` of the ambient `G'`-cone is finite free
--   * `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
--   * `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
--   * `S4.Def_RP_Lefschetz_PDiv5`: S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_4f.hex_ce.Def_RPLib_FX_Lisse2D_104
import Definitions.hex_7e.hex_33.Def_RPLib_FX_Lisse2D_105

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 107

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_E2`: S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius
* `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
* `S4.Def_RP_EtCompact_RelIso3`: S4-EtCompact, O9c assembly A7h (RelIso3): `H¹_c(U, G) ≃ H1c`
* `S4.Def_RP_Lefschetz_H1Sub`: S4-Lefschetz, L3e2d2: `H¹_c` of the ambient `G'`-cone is finite free
* `S4.Def_RP_PerfectCx`: S4-PD umbrella: the perfect complex and the cone in the S3 chart
* `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
* `S4.Def_RP_Lefschetz_PDiv5`: S4-Lefschetz, L6e (5): places over `∞` of `M` and of its constant levels
-/

set_option autoImplicit false

-- ===== S4.Def_RP_PicDescent_E2 =====
section

/-!
# S4-PicDescent, part E2: the levels `F_n ⊂ F_N` (`n ∣ N`) with conorm and Frobenius

Wrappers over parts D and E1 whose only instance binders are `NeZero` and `Fact (n ∣ N)`, so that part E3 can use
them at `n = N` without instance diamonds (never apply a generic part-D lemma to a pair with `n = N`):
* `contractNN`, `conormNN`, `conNN` (conorm on `Pic`), `conNN_trans`, `conNN_self`, `conNN_injective`, `degPic_conNN`;
* `frobN N`: the arithmetic Frobenius of `L_N / Fq` acting on `Pic(F_N)`; `frobN_conNN` (compatibility);
* `actPic_rel`: the Frobenius of `L_N / L_n` acts on `Pic(F_N)` as `(frobN N)^[n]`;
  `exists_conNN_eq` (descent from level `N` to level `n`), `frobN_iterate_conNN`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Generic

end Generic

section Levels

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable (hk : constField Fq F = ⊥)

/-! ### Inclusions `F_n → F_N` -/

/-! ### Wrappers -/

variable (Ω) in
/-- Contraction of places from level `N` to level `n` (`n ∣ N`). -/
noncomputable def contractNN (n N : ℕ) [NeZero n] [NeZero N] [Fact (n ∣ N)] :
    Place (Lc Fq Ω N) (Fc Fq F Ω N) → Place (Lc Fq Ω n) (Fc Fq F Ω n) :=
  contract (isConstExt_pair Fq F Ω hk (n := n) (N := N))

variable (Ω) in
/-- Conorm of divisors from level `n` to level `N` (`n ∣ N`). -/
noncomputable def conormNN (n N : ℕ) [NeZero n] [NeZero N] [Fact (n ∣ N)] :
    Divisor (Lc Fq Ω n) (Fc Fq F Ω n) →+ Divisor (Lc Fq Ω N) (Fc Fq F Ω N) :=
  conorm (isConstExt_pair Fq F Ω hk (n := n) (N := N))

variable (Ω) in
/-- **Conorm of classes** `Pic(F_n) → Pic(F_N)` (`n ∣ N`). -/
noncomputable def conNN (n N : ℕ) [NeZero n] [NeZero N] [Fact (n ∣ N)] :
    Pic (Lc Fq Ω n) (Fc Fq F Ω n) →+ Pic (Lc Fq Ω N) (Fc Fq F Ω N) :=
  conormPic (isConstExt_pair Fq F Ω hk (n := n) (N := N))

section Pair

variable {n N : ℕ} [NeZero n] [NeZero N] [Fact (n ∣ N)]

theorem isLeft_contractNN (P : Place (Lc Fq Ω N) (Fc Fq F Ω N)) :
    (contractNN Ω hk n N P).isLeft = P.isLeft :=
  isLeft_contract (isConstExt_pair Fq F Ω hk (n := n) (N := N)) P

theorem ord_contractNN (P : Place (Lc Fq Ω N) (Fc Fq F Ω N)) (f : Fc Fq F Ω n) :
    (contractNN Ω hk n N P).ord f = P.ord (algebraMap (Fc Fq F Ω n) (Fc Fq F Ω N) f) :=
  ord_contract (isConstExt_pair Fq F Ω hk (n := n) (N := N)) P f

theorem conormNN_apply (D : Divisor (Lc Fq Ω n) (Fc Fq F Ω n)) (P : Place (Lc Fq Ω N) (Fc Fq F Ω N)) :
    conormNN Ω hk n N D P = D (contractNN Ω hk n N P) :=
  conorm_apply (isConstExt_pair Fq F Ω hk (n := n) (N := N)) D P

theorem conNN_injective : Function.Injective (conNN Ω hk n N) :=
  conormPic_injective (isConstExt_pair Fq F Ω hk (n := n) (N := N)) (constField_Fc Fq F Ω hk n)

theorem degPic_conNN (x : Pic (Lc Fq Ω n) (Fc Fq F Ω n)) :
    degPic (Lc Fq Ω N) (Fc Fq F Ω N) (conNN Ω hk n N x) = degPic (Lc Fq Ω n) (Fc Fq F Ω n) x :=
  degPic_conormPic (isConstExt_pair Fq F Ω hk (n := n) (N := N)) x

end Pair

/-! ### Transitivity and the identity -/

/-! ### Frobenius compatibility -/

/-! ### The Frobenius of `L_N / L_n` and descent -/

section Rel

variable [IsAlgClosed Ω] {n N : ℕ} [NeZero n] [NeZero N] [Fact (n ∣ N)]

theorem gal_rel (f : Fc Fq F Ω N) :
    gal (isConstExt_pair Fq F Ω hk (n := n) (N := N)).linearIndependent
        (isConstExt_pair Fq F Ω hk (n := n) (N := N)).span (frobL (Lc Fq Ω n) (Lc Fq Ω N)) f =
      gal (isConstExt_Fc Fq F Ω hk N).linearIndependent (isConstExt_Fc Fq F Ω hk N).span
        (frobL Fq (Lc Fq Ω N) ^ n) f := by
  have hF : ∀ a : F, gal (isConstExt_pair Fq F Ω hk (n := n) (N := N)).linearIndependent
        (isConstExt_pair Fq F Ω hk (n := n) (N := N)).span (frobL (Lc Fq Ω n) (Lc Fq Ω N))
        (algebraMap F (Fc Fq F Ω N) a) =
      gal (isConstExt_Fc Fq F Ω hk N).linearIndependent (isConstExt_Fc Fq F Ω hk N).span
        (frobL Fq (Lc Fq Ω N) ^ n) (algebraMap F (Fc Fq F Ω N) a) := fun a => by
    rw [IsScalarTower.algebraMap_apply F (Fc Fq F Ω n) (Fc Fq F Ω N) a, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply F (Fc Fq F Ω n) (Fc Fq F Ω N) a, AlgEquiv.commutes]
  have hL : ∀ l : Lc Fq Ω N, gal (isConstExt_pair Fq F Ω hk (n := n) (N := N)).linearIndependent
        (isConstExt_pair Fq F Ω hk (n := n) (N := N)).span (frobL (Lc Fq Ω n) (Lc Fq Ω N))
        (algebraMap (Lc Fq Ω N) (Fc Fq F Ω N) l) =
      gal (isConstExt_Fc Fq F Ω hk N).linearIndependent (isConstExt_Fc Fq F Ω hk N).span
        (frobL Fq (Lc Fq Ω N) ^ n) (algebraMap (Lc Fq Ω N) (Fc Fq F Ω N) l) := fun l => by
    rw [gal_algebraMap_L, gal_algebraMap_L, frobL_LL_apply, frobL_pow_apply]
  have key := ringHom_ext_of_constExt (isConstExt_Fc Fq F Ω hk N)
    (φ := (gal (isConstExt_pair Fq F Ω hk (n := n) (N := N)).linearIndependent
        (isConstExt_pair Fq F Ω hk (n := n) (N := N)).span (frobL (Lc Fq Ω n) (Lc Fq Ω N)) :
          Fc Fq F Ω N →+* Fc Fq F Ω N))
    (ψ := (gal (isConstExt_Fc Fq F Ω hk N).linearIndependent (isConstExt_Fc Fq F Ω hk N).span
        (frobL Fq (Lc Fq Ω N) ^ n) : Fc Fq F Ω N →+* Fc Fq F Ω N)) hF hL
  exact RingHom.congr_fun key f

theorem plE_rel (P : Place (Lc Fq Ω N) (Fc Fq F Ω N)) :
    plE (isConstExt_pair Fq F Ω hk (n := n) (N := N)) (frobL (Lc Fq Ω n) (Lc Fq Ω N)) P =
      plE (isConstExt_Fc Fq F Ω hk N) (frobL Fq (Lc Fq Ω N) ^ n) P := by
  refine placeN_ext Ω N ?_ fun f => ?_
  · simp only [isLeft_plE]
  · rw [ord_plE, ord_plE, gal_rel hk f]

end Rel

end Levels

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacFrob_BrC =====
section

/-!
# S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`

* generic (a constant field extension `h`): `isIntegral_algFin/Inf h` (the ring pairs are integral),
  `coe_algFin/Inf h` (the pair maps are the field inclusion);
* `coe_incF`; `finR_pair`, `infR_pair` (`finR m ∘ (pair map) = finR i` for `lev i ∣ lev m`);
* **`isIntegral_finR j`, `isIntegral_infR j`**: `Rfin(F-bar)` (`Rinf(F-bar)`) is integral over the level ring;
* generic `asIdeal_contFin/Inf h` (the level contraction is `comap` of the pair map);
* `contFinB j`, `contInfB j` (`w ↦ w ∩ Rfin_j` via `HeightOneSpectrum.under`), `asIdeal_contFinB/InfB` (`= comap (finR j)`),
  `mem_contFinB`, `mem_contInfB`; `contB_inl/inr`, `contractNN_inl/inr`;
* **`contB j : Place (F-bar) → Place (F_{lev j})`**; `isLeft_contB`; **`contractNN_contB`** (compatible with the
  contractions between levels); **`exists_contB_eq`** (lying over); **`finite_contB`** (finite fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section PairInt

end PairInt

section Cont

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (hk : constField Fq F = ⊥)

theorem finR_pair {i m : ℕ} [Fact (lev i ∣ lev m)] (a : Rfin (Lc Fq Ω (lev i)) (Fc Fq F Ω (lev i))) :
    letI := algFin (isConstExt_pair Fq F Ω hk (n := lev i) (N := lev m))
    finR Fq F Ω m (algebraMap _ (Rfin (Lc Fq Ω (lev m)) (Fc Fq F Ω (lev m))) a) = finR Fq F Ω i a := by
  letI := algFin (isConstExt_pair Fq F Ω hk (n := lev i) (N := lev m))
  apply Subtype.ext
  rw [coe_finR, coe_finR]
  apply Subtype.ext
  rw [coe_incF, coe_incF, coe_algFin, coe_algebraMap_FF]

theorem infR_pair {i m : ℕ} [Fact (lev i ∣ lev m)] (a : Rinf (Lc Fq Ω (lev i)) (Fc Fq F Ω (lev i))) :
    letI := algInf (isConstExt_pair Fq F Ω hk (n := lev i) (N := lev m))
    infR Fq F Ω m (algebraMap _ (Rinf (Lc Fq Ω (lev m)) (Fc Fq F Ω (lev m))) a) = infR Fq F Ω i a := by
  letI := algInf (isConstExt_pair Fq F Ω hk (n := lev i) (N := lev m))
  apply Subtype.ext
  rw [coe_infR, coe_infR]
  apply Subtype.ext
  rw [coe_incF, coe_incF, coe_algInf, coe_algebraMap_FF]

include hk in
/-- **`Rfin(F-bar)` is integral over the level ring** `Rfin(F_{lev j})`. -/
theorem isIntegral_finR (j : ℕ) :
    letI := (finR Fq F Ω j).toAlgebra
    Algebra.IsIntegral (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) := by
  letI := (finR Fq F Ω j).toAlgebra
  refine ⟨fun z => ?_⟩
  obtain ⟨j1, y, rfl⟩ := exists_finR Fq F Ω z
  obtain ⟨m, hjm, hj1m⟩ : ∃ m, j ≤ m ∧ j1 ≤ m := ⟨max j j1, le_max_left _ _, le_max_right _ _⟩
  haveI : Fact (lev j ∣ lev m) := ⟨lev_dvd_lev hjm⟩
  haveI : Fact (lev j1 ∣ lev m) := ⟨lev_dvd_lev hj1m⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Rfin (Lc Fq Ω (lev m)) (Fc Fq F Ω (lev m)), finR Fq F Ω m y' = finR Fq F Ω j1 y :=
    ⟨_, finR_pair Fq F Ω hk (i := j1) (m := m) y⟩
  rw [← hy']
  letI := algFin (isConstExt_pair Fq F Ω hk (n := lev j) (N := lev m))
  haveI := isIntegral_algFin (isConstExt_pair Fq F Ω hk (n := lev j) (N := lev m))
  refine IsIntegral.map_of_comp_eq (RingHom.id _) (finR Fq F Ω m) (RingHom.ext fun a => ?_)
    (Algebra.IsIntegral.isIntegral y')
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply, RingHom.algebraMap_toAlgebra]
  exact (finR_pair Fq F Ω hk a).symm

include hk in
/-- **`Rinf(F-bar)` is integral over the level ring** `Rinf(F_{lev j})`. -/
theorem isIntegral_infR (j : ℕ) :
    letI := (infR Fq F Ω j).toAlgebra
    Algebra.IsIntegral (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) := by
  letI := (infR Fq F Ω j).toAlgebra
  refine ⟨fun z => ?_⟩
  obtain ⟨j1, y, rfl⟩ := exists_infR Fq F Ω z
  obtain ⟨m, hjm, hj1m⟩ : ∃ m, j ≤ m ∧ j1 ≤ m := ⟨max j j1, le_max_left _ _, le_max_right _ _⟩
  haveI : Fact (lev j ∣ lev m) := ⟨lev_dvd_lev hjm⟩
  haveI : Fact (lev j1 ∣ lev m) := ⟨lev_dvd_lev hj1m⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Rinf (Lc Fq Ω (lev m)) (Fc Fq F Ω (lev m)), infR Fq F Ω m y' = infR Fq F Ω j1 y :=
    ⟨_, infR_pair Fq F Ω hk (i := j1) (m := m) y⟩
  rw [← hy']
  letI := algInf (isConstExt_pair Fq F Ω hk (n := lev j) (N := lev m))
  haveI := isIntegral_algInf (isConstExt_pair Fq F Ω hk (n := lev j) (N := lev m))
  refine IsIntegral.map_of_comp_eq (RingHom.id _) (infR Fq F Ω m) (RingHom.ext fun a => ?_)
    (Algebra.IsIntegral.isIntegral y')
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply, RingHom.algebraMap_toAlgebra]
  exact (infR_pair Fq F Ω hk a).symm

theorem contractNN_inl {n N : ℕ} [NeZero n] [NeZero N] [Fact (n ∣ N)]
    (v : HeightOneSpectrum (Rfin (Lc Fq Ω N) (Fc Fq F Ω N))) :
    contractNN Ω hk n N (Sum.inl v) = Sum.inl (contFin (isConstExt_pair Fq F Ω hk (n := n) (N := N)) v) := rfl

theorem contractNN_inr {n N : ℕ} [NeZero n] [NeZero N] [Fact (n ∣ N)]
    (v : HeightOneSpectrum (Rinf (Lc Fq Ω N) (Fc Fq F Ω N))) :
    contractNN Ω hk n N (Sum.inr v) = Sum.inr (contInf (isConstExt_pair Fq F Ω hk (n := n) (N := N)) v) := rfl

end Cont

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_EtCompact_RelIso3 =====
section

/-!
# S4-EtCompact, O9c assembly A7h (RelIso3): `H¹_c(U, G) ≃ H1c`

* `phi_surjective`, `phi_bijective`, **`h1LshEquiv`**, **`h1cEquiv`**.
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

variable [IsNoetherianRing A]

/-- **Five lemma, surjectivity.** -/
theorem phi_surjective (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) :
    Function.Surjective (Phi j K hG) := by
  intro c
  obtain ⟨e, h1⟩ := exists_phi_sub j K hG hη c
  obtain ⟨β, hβ⟩ := (CurveCoh.exact_bdryToH1c_h1cToH1 (EssSurj.fibRep A K G hG) ⊤
    (fun b : Bd j => Inert.inertP1 K j b.1) (c - Phi j K hG e)).1 h1
  obtain ⟨z, hz⟩ := alpha1_surjective j K hG S hS hη (-(Ring.inverse (vS Λ j) • β))
  refine ⟨e + (bdδ j G 0 z : H Λ (bdSC j G).X₁ 1), ?_⟩
  rw [← PhiHom_apply, map_add, PhiHom_apply, PhiHom_apply, sq2_pre j K hG z β hz, hβ, add_sub_cancel]

theorem phi_bijective (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) :
    Function.Bijective (Phi j K hG) :=
  ⟨phi_injective j K hG S hS hη, phi_surjective j K hG S hS hη⟩

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_H1Sub =====
section

/-!
# S4-Lefschetz, L3e2d2: `H¹_c` of the ambient `G'`-cone is finite free

For `H = range thetaE ≤ G'` and `G' = H·Γ`: Shapiro inside `G'` (`shapiroH1cEquiv` with the `_sub` data), the ambient
transport (`h1cTr (intw_sub ..)`) and the chart (`h1cTr (intwE ..)`) give
`h1cSubEquiv : H¹_c(Γ ∩ G'; Ind_{H}^{G'} Λ) ≃ H¹_c(E, Λ)` (the linear equivalence behind `trace_cover_sub`), so
`free_h1cSub`: the left side is finite free over `ℤ/l^n` (`free_curveH1c` for `E` over its constant field).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section H1Sub

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
/-- Shapiro + ambient transport + chart: `H¹_c(Γ ∩ G'; Ind_H^{G'} Λ) ≃ H¹_c(E, Λ)` (`H = range thetaE`). -/
def h1cSubEquiv (N : ℕ) {G' : Subgroup (Pi1 (Rfin Fq K) K)}
    (hΓ : pi1geo (Rfin Fq K) K (Fintype.card Fq) ≤ G') (hH : (thetaE Fq K E hE).range ≤ G')
    (hcov' : ∀ x ∈ G', ∃ a ∈ (thetaE Fq K E hE).range, ∃ b ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), x = a * b)
    (R : CosetReps (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range) :
    H1c (pushRep ((thetaE Fq K E hE).range.subgroupOf G')
        ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
          (downH (thetaE Fq K E hE).range G')))
      (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) G') (fun s => ((bdryInf Fq K).inertia s).subgroupOf G')
      ≃ₗ[ZMod N]
    H1c (Representation.trivial (ZMod N) (Pi1 (Rfin (Kc Fq E) E) E) (ZMod N))
      (pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E))) (bdryInf (Kc Fq E) E).inertia :=
  ((shapiroH1cEquiv (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) G') ((thetaE Fq K E hE).range.subgroupOf G')
      ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
        (downH (thetaE Fq K E hE).range G'))
      (fun s => ((bdryInf Fq K).inertia s).subgroupOf G') _ _ _
      (inertiaLift_sub hΓ (shap_inertiaLift Fq K E hE))
      (dCover_sub hΓ hH (shap_dCover Fq K E hE hq he)) (dDisj_sub hΓ (shap_dDisj Fq K E hE)) (cosetReps_sub hΓ R)
      (hcov_sub hΓ hH hcov') (isOpen_sub (isOpen_range_thetaE Fq K E hE))).trans
    (h1cTr (intw_sub (pi1geo (Rfin Fq K) K (Fintype.card Fq))
        (Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)) hH)
      (intwI_sub (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdJE Fq K E hE) hH))).trans
    (h1cTr (intwE Fq K E hE N) (intwIE Fq K E hE)).symm

end H1Sub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx =====
section

/-!
# S4-PD umbrella: the perfect complex and the cone in the S3 chart

Items (1)-(3) are `Def_RP_Tsen`, `Def_RP_TameInertia`, `Def_RP_CdOne`; item (5) (the perfect `Λ[Γ]`-complex, mod `l^m`)
is `Def_RP_PerfectCx_RedPC` and its imports. This file closes item (4) in the S3 chart (`U = Spec Rfin`, boundary over `∞`):
* `h2Equiv_S3`: for `ρ = τ ∘ π` (`π` cut out by a finite unramified `M`), the cone's `H²` is `H²_c = V_Γ`, and the
  cone Frobenius of `φ⁻¹` (`φ` a Frobenius lift, true boundary permutation) is `q • ρ(φ⁻¹)` (`= V_Γ(-1)`).
* **`h2Equiv_lisse`**: the same for every lisse `ρ` (finite `V`, open kernel).
* `cone_h3_eq_zero`: the cone's `H³ = Π_s H²(Γ ⊓ I_s, -)` vanishes.
Explicit hypotheses: `PicDivU` (`cd_l ≤ 1`) and `PicDivX` (residue surjectivity), as in `CdOne` / `Cone_Exist`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh Kummer CP4a Residue
open scoped Pointwise Polynomial

attribute [local instance] GalCover.grp GalCover.fG

section Gen

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option maxHeartbeats 1600000 in
/-- **S4-PD (4): the cone's `H²` is `H²_c = V_Γ`, Frobenius `q • ρ(φ⁻¹)`, for every lisse `ρ`** (finite `V`, open
kernel; S3 chart, true boundary permutation of `φ⁻¹`). -/
theorem h2Equiv_lisse {l : ℕ} [Fact l.Prime] (hl : (l : F) ≠ 0) (n : ℕ)
    (hPicU : CdOne.PicDivU (Places.Rfin Fq F) F p l)
    (hPic : PicDivX (Places.Rfin Fq F) F (Places.Rinf Fq F) p (l ^ n))
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (D : BdryData (Places.Rfin Fq F) F (Fintype.card Fq) (Places.Rinf Fq F) S)
    (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q)
    {Λ : Type} [CommRing Λ] [Finite Λ] (hΛ : ((l ^ n : ℕ) : Λ) = 0)
    {V : Type} [AddCommGroup V] [Module Λ V] [Finite V] (ρ : Representation Λ (Pi1 (Places.Rfin Fq F) F) V)
    (hρ : IsOpen (ρ.ker : Set (Pi1 (Places.Rfin Fq F) F))) :
    ∃ E : H2K ρ (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia hρ ≃ₗ[Λ]
        H2c ρ (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)),
      ∀ φ : Pi1 (Places.Rfin Fq F) F, IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq) φ → ∀ x,
        E (frobH2K ρ (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) D.inertia φ⁻¹ (trueTau D φ⁻¹)
            (trueH D φ⁻¹) hρ (trueCompat D φ⁻¹) x) =
          frobH2c ρ (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) φ⁻¹ (Fintype.card Fq : Λ) (E x) := by
  obtain ⟨L, hL, hk⟩ := EtSheaves.TorSec.exists_resL_ker_le (Places.Rfin Fq F) F ρ.ker hρ
  obtain ⟨τ, rfl⟩ : ∃ τ : Representation Λ (coverOf (Places.Rfin Fq F) F L hL).G V,
      τ.comp (EtSheaves.TorSec.resL (Places.Rfin Fq F) F L hL) = ρ :=
    ⟨_, EtSheaves.TorSec.factorRep_comp L hL Λ ρ hk⟩
  letI : Fintype (coverOf (Places.Rfin Fq F) F L hL).G := Fintype.ofFinite _
  have key := h2Equiv_S3 hq he hl n hPicU hPic hL (EtSheaves.TorSec.le_maxUnram (Places.Rfin Fq F) F L hL)
    (EtSheaves.TorSec.resL (Places.Rfin Fq F) F L hL) (resL_eq_one_iff L hL)
    (EtSheaves.TorSec.isOpen_ker_resL (Places.Rfin Fq F) F L hL) D hDB hΛ τ
  exact key

end S3

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv4 =====
section

/-!
# S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds

`picDivU`: for `K` a function field over `𝔽_q` with full constant field and `l ∤ q`, `CdOne.PicDivU (Rfin Fq K) K p l`:
every divisor `D` on the finite places of a finite `M ⊆ K_U` becomes `l`-divisible up to `div a` at some constant level
`M ⊔ constLevel K p m`. Proof: view `M` as a function field over its constant field `k'` (`PDiv3`), apply
`exists_base_fin_div` (`Pic⁰(X̄_M)` is `l`-divisible, a degree-one place at infinity absorbs the degree) and transport
places and valuations along `eBase`, `eLev`, `levEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer CdOne

section GenA

end GenA

section PicU

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Algebra.IsSeparable K M]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

set_option maxHeartbeats 800000 in
/-- **The base place under a level place**: `underI` matches the contraction `F_n(M) / M`. -/
theorem underI_eq_contFin {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n]
    (hn : 0 < e' * n) [IsDedekindDomain (IC (Rfin Fq K) M)]
    [IsDedekindDomain (IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n)))]
    (w : HeightOneSpectrum (IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n)))) :
    underI (Rfin Fq K) (le_sup_left : M ≤ M ⊔ constLevel K p (e' * n)) w =
      HeightOneSpectrum.comap (eBaseG Fq K M : IC (Rfin Fq K) M →+* Rfin (Kc Fq M) M) (eBaseG Fq K M).surjective
        (contFin (isConstExt_Fc (Kc Fq M) M (AlgebraicClosure K) (constField_eq_bot Fq M) n)
          (HeightOneSpectrum.comap (eLevG Fq K M hqM n hn : Rfin (Lc (Kc Fq M) (AlgebraicClosure K) n)
            (Fc (Kc Fq M) M (AlgebraicClosure K) n) →+* IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n)))
            (eLevG Fq K M hqM n hn).surjective w)) := by
  letI := algFin (isConstExt_Fc (Kc Fq M) M (AlgebraicClosure K) (constField_eq_bot Fq M) n)
  apply HeightOneSpectrum.ext
  ext x
  have hx : RamanujanPetersson.incl (Rfin Fq K) K (le_sup_left : M ≤ M ⊔ constLevel K p (e' * n)) x =
      eLevG Fq K M hqM n hn (algebraMap (Rfin (Kc Fq M) M) (Rfin (Lc (Kc Fq M) (AlgebraicClosure K) n)
        (Fc (Kc Fq M) M (AlgebraicClosure K) n)) (eBaseG Fq K M x)) := by
    apply Subtype.ext
    apply Subtype.ext
    rw [RamanujanPetersson.incl_val, coe_eLevG, JacFrob.coe_algFin, coe_eBaseG]
    rfl
  show RamanujanPetersson.incl (Rfin Fq K) K _ x ∈ w.asIdeal ↔ eLevG Fq K M hqM n hn (algebraMap (Rfin (Kc Fq M) M)
    (Rfin (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n)) (eBaseG Fq K M x)) ∈ w.asIdeal
  rw [hx]

end PicU

section PicU2

end PicU2

end

end Lefschetz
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

set_option maxHeartbeats 800000 in
/-- **The base place at infinity under a level place**: `underI` matches the contraction `F_n(M) / M`. -/
theorem underI_eq_contInf {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n]
    (hn : 0 < e' * n) [IsDedekindDomain (IC (Rinf Fq K) M)]
    [IsDedekindDomain (IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n)))]
    (w : HeightOneSpectrum (IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n)))) :
    underI (Rinf Fq K) (le_sup_left : M ≤ M ⊔ constLevel K p (e' * n)) w =
      HeightOneSpectrum.comap (eBaseInfG Fq K M : IC (Rinf Fq K) M →+* Rinf (Kc Fq M) M) (eBaseInfG Fq K M).surjective
        (contInf (isConstExt_Fc (Kc Fq M) M (AlgebraicClosure K) (constField_eq_bot Fq M) n)
          (HeightOneSpectrum.comap (eLevInfG Fq K M hqM n hn : Rinf (Lc (Kc Fq M) (AlgebraicClosure K) n)
            (Fc (Kc Fq M) M (AlgebraicClosure K) n) →+* IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n)))
            (eLevInfG Fq K M hqM n hn).surjective w)) := by
  letI := algInf (isConstExt_Fc (Kc Fq M) M (AlgebraicClosure K) (constField_eq_bot Fq M) n)
  apply HeightOneSpectrum.ext
  ext x
  have hx : RamanujanPetersson.incl (Rinf Fq K) K (le_sup_left : M ≤ M ⊔ constLevel K p (e' * n)) x =
      eLevInfG Fq K M hqM n hn (algebraMap (Rinf (Kc Fq M) M) (Rinf (Lc (Kc Fq M) (AlgebraicClosure K) n)
        (Fc (Kc Fq M) M (AlgebraicClosure K) n)) (eBaseInfG Fq K M x)) := by
    apply Subtype.ext
    apply Subtype.ext
    rw [RamanujanPetersson.incl_val, coe_eLevInfG, JacFrob.coe_algInf, coe_eBaseInfG]
    rfl
  show RamanujanPetersson.incl (Rinf Fq K) K _ x ∈ w.asIdeal ↔ eLevInfG Fq K M hqM n hn (algebraMap
    (Rinf (Kc Fq M) M) (Rinf (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n))
    (eBaseInfG Fq K M x)) ∈ w.asIdeal
  rw [hx]

/-- Finite places: `N ∣ ord_v f` on `F_n(M)` gives `N ∣ v_y(f)` at the finite places of `M ⊔ constLevel`. -/
theorem dvd_fin_of {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n) (N : ℕ)
    (f : Fc (Kc Fq M) M (AlgebraicClosure K) n)
    (h : ∀ v : HeightOneSpectrum (Rfin (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n)),
      (N : ℤ) ∣ Places.ord v f)
    [IsDedekindDomain (IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n)))]
    [IsFractionRing (IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n))) ↥(M ⊔ constLevel K p (e' * n))]
    (y : HeightOneSpectrum (IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n)))) :
    (N : ℤ) ∣ WithZero.log (y.valuation ↥(M ⊔ constLevel K p (e' * n)) (levEquiv Fq K M hqM n hn f)) := by
  have h1 := h (HeightOneSpectrum.comap (eLevG Fq K M hqM n hn : Rfin (Lc (Kc Fq M) (AlgebraicClosure K) n)
    (Fc (Kc Fq M) M (AlgebraicClosure K) n) →+* IC (Rfin Fq K) (M ⊔ constLevel K p (e' * n)))
    (eLevG Fq K M hqM n hn).surjective y)
  rw [Places.ord, valuation_comap_equiv (eLevG Fq K M hqM n hn) (levEquiv Fq K M hqM n hn)
    (algebraMap_eLevG Fq K M hqM n hn) y f, dvd_neg] at h1
  exact h1

set_option maxHeartbeats 1600000 in
/-- Places over `∞`: `N ∣ D(v ∩ M) - ord_v f` on `F_n(M)` gives the boundary congruence of `PicDivX`. -/
theorem dvd_inf_of {e' : ℕ} (hqM : Fintype.card (Kc Fq M) = p ^ e') (n : ℕ) [NeZero n] (hn : 0 < e' * n) (N : ℕ)
    (f : Fc (Kc Fq M) M (AlgebraicClosure K) n) [IsDedekindDomain (IC (Rinf Fq K) M)]
    (D : HeightOneSpectrum (IC (Rinf Fq K) M) → ℤ)
    (h : ∀ v : HeightOneSpectrum (Rinf (Lc (Kc Fq M) (AlgebraicClosure K) n) (Fc (Kc Fq M) M (AlgebraicClosure K) n)),
      (N : ℤ) ∣ D (HeightOneSpectrum.comap (eBaseInfG Fq K M : IC (Rinf Fq K) M →+* Rinf (Kc Fq M) M)
        (eBaseInfG Fq K M).surjective (contInf (isConstExt_Fc (Kc Fq M) M (AlgebraicClosure K)
          (constField_eq_bot Fq M) n) v)) - Places.ord v f)
    [IsDedekindDomain (IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n)))]
    [IsFractionRing (IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n))) ↥(M ⊔ constLevel K p (e' * n))]
    (w : HeightOneSpectrum (IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n)))) :
    (N : ℤ) ∣ D (underI (Rinf Fq K) (le_sup_left : M ≤ M ⊔ constLevel K p (e' * n)) w) +
      WithZero.log (w.valuation ↥(M ⊔ constLevel K p (e' * n)) (levEquiv Fq K M hqM n hn f)) := by
  have h1 := h (HeightOneSpectrum.comap (eLevInfG Fq K M hqM n hn : Rinf (Lc (Kc Fq M) (AlgebraicClosure K) n)
    (Fc (Kc Fq M) M (AlgebraicClosure K) n) →+* IC (Rinf Fq K) (M ⊔ constLevel K p (e' * n)))
    (eLevInfG Fq K M hqM n hn).surjective w)
  rw [Places.ord, valuation_comap_equiv (eLevInfG Fq K M hqM n hn) (levEquiv Fq K M hqM n hn)
    (algebraMap_eLevInfG Fq K M hqM n hn) w f, sub_neg_eq_add] at h1
  rw [underI_eq_contInf Fq K M hqM n hn w]
  exact h1

end PicX

end

end Lefschetz
end RamanujanPetersson


end


