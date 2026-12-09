-- Prove2me | Definitions.hex_f2.hex_07.Def_RPLib_FX_Lisse2D_139
-- name    : RPLib_FX_Lisse2D_139
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:56:24.568306+00:00
-- url     : https://prove2.me/theorems/f207db0e-37a9-5090-8398-517ae9f8ecd0
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 139
-- statement:
--   File 139 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4a_Main`: S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)
--   * `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_c4.hex_18.Def_RPLib_FX_Lisse2D_138

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 139

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4a_Main`: S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)
* `S4.Def_RP_JacComplete_AJCo`: The Jacobian (unit S4-JacComplete), part `AJCo`: the Abel-Jacobi map on the curve `X1 = Sym¹ X`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CP4a_Main =====
section

/-!
# S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)

For a function field `F/𝔽_q` with full constant field (`hk`), its affine chart `U = Spec Rfin` (the complement of
the places over `∞` of `𝔽_q(x)`) and every prime `l ∤ q`, `n > 0`, ASSUMING the Core B statement `CoreBHyp hk l`:
* `lefschetz_point_count`: for EVERY lift `φ` of the arithmetic Frobenius to `π₁(U)` and every `m ≥ 1`,
  `Tr(F^m | H²_c(Ū, ℤ/l^n)) - Tr(F^m | H¹_c(Ū, ℤ/l^n)) = #U(𝔽_{q^m})` in `ℤ/l^n`, where
  `#U(𝔽_{q^m}) := #Hom_{𝔽_q}(Rfin, L)` for any finite `L/𝔽_q` of degree `m`, the cohomology is the S4-CurveCoh
  cohomology with the canonical boundary data over `∞` and `F` is geometric Frobenius (`φ⁻¹`).
* `cp4a_lefschetz`: the same with a Frobenius lift that exists (`exists_frobLift`), so the statement is not vacuous;
  `finite_bdryS` / `nonempty_bdryS`: the canonical boundary is a nonempty finite set.
No hypothesis other than Core B is left: the Frobenius lift, the roots of unity, the units `N` in the charts,
the boundary data and the inertia lifting are all constructed (parts f1-f4).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section Main

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hk hq he in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Lefschetz point count for `U`** (Core B as a hypothesis), for every Frobenius lift `φ`. -/
theorem lefschetz_point_count [Fintype (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    [DecidableEq (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    (l n : ℕ) [Fact l.Prime] (hn : 0 < n) {N : ℕ} [NeZero N] (hN : N = l ^ n) (hlq : ¬ l ∣ Fintype.card Fq)
    (hB : CoreBHyp hk l) (φ : Pi1 (Rfin Fq F) F) (hφ : IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ)
    (m : ℕ) (hm : 1 ≤ m) (L : Type) [Field L] [Algebra Fq L] [Finite L] (hL : Module.finrank Fq L = m) :
    LinearMap.trace (ZMod N) (curveH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N))
        (geomFrobH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) φ ^ m) -
      LinearMap.trace (ZMod N) (curveH1c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) (bdryInf Fq F))
        (frobH1c (triv F (maxUnram (Rfin Fq F) F) N) (pi1geo (Rfin Fq F) F (Fintype.card Fq))
          (bdryInf Fq F).inertia φ⁻¹ (trueTau (bdryInf Fq F) φ⁻¹) (trueH (bdryInf Fq F) φ⁻¹)
          (trueCompat (bdryInf Fq F) φ⁻¹) ^ m) =
      (Nat.card (Rfin Fq F →ₐ[Fq] L) : ZMod N) := by
  have hNF : (N : F) ≠ 0 := by
    rw [hN]
    exact cast_ne_zero_of_not_dvd hq he hlq n
  obtain ⟨ζ, hζ, hζΓ⟩ := exists_zeta_geo hq he hNF
  have := nonempty_bdryS (Fq := Fq) (F := F)
  exact lefschetz_count hk hq he (isUnit_cast_Rfin hNF) (isUnit_cast_Rinf hNF) hζ hζΓ (bdryInf Fq F)
    (bdryData_B _ _ _ _) (bdryLift) hNF (exists_zeta_level he) l n hn hN hlq hB φ hφ m hm L hL

end Main

end

end RamanujanPetersson.CP4a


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

variable (P0 : Place K F)

set_option maxHeartbeats 800000 in
/-- The chart maps agree at closed points with the same image in `X1`. -/
theorem chartAJ_comp (A A' : (ChartIdx K)ᵒᵖ) (p : cht K F A) (p' : cht K F A')
    (hp : IsClosed ({p} : Set (cht K F A))) (_ : IsClosed ({p'} : Set (cht K F A')))
    (e : colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A p =
      colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A' p') :
    chartAJ P0 A p = chartAJ P0 A' p' := by
  obtain ⟨A'', fi, fj, z, rfl, rfl⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (symDiagram K (algebraMap K[X] F X) 1)).1 e
  have hz : IsClosed ({z} : Set ((symDiagram K (algebraMap K[X] F X) 1).obj A'')) := by
    have hinj := ((symDiagram K (algebraMap K[X] F X) 1).map fi).isOpenEmbedding.injective
    have h := hp.preimage ((symDiagram K (algebraMap K[X] F X) 1).map fi).isOpenEmbedding.continuous
    have e2 : (⇑((symDiagram K (algebraMap K[X] F X) 1).map fi)) ⁻¹'
        {((symDiagram K (algebraMap K[X] F X) 1).map fi) z} = {z} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact hinj.eq_iff
    exact (congrArg IsClosed e2).mp h
  obtain ⟨ψ, rfl⟩ := exists_kpt (K := K) (A := SymRing K (chartRing (algebraMap K[X] F X) A''.unop.1) 1) z hz
  have key : ∀ {B0 : (ChartIdx K)ᵒᵖ} (f : A'' ⟶ B0),
      (symDiagram K (algebraMap K[X] F X) 1).map f
          (kpt (A := SymRing K (chartRing (algebraMap K[X] F X) A''.unop.1) 1) ψ) =
        kpt (A := SymRing K (chartRing (algebraMap K[X] F X) B0.unop.1) 1)
          (ψ.comp (chartMap (algebraMap K[X] F X) 1 (leOfHom f.unop))) := fun {B0} f => by
    rw [symDiagram_map]
    exact SpecMap_kpt (A := SymRing K (chartRing (algebraMap K[X] F X) B0.unop.1) 1)
      (B := SymRing K (chartRing (algebraMap K[X] F X) A''.unop.1) 1)
      (chartMap (algebraMap K[X] F X) 1 (leOfHom f.unop)) ψ
  have key2 : ∀ {B0 : (ChartIdx K)ᵒᵖ} (f : A'' ⟶ B0),
      (ψ.comp (chartMap (algebraMap K[X] F X) 1 (leOfHom f.unop))).comp diag1 =
        (ψ.comp diag1).comp (Subalgebra.inclusion (chartRing_mono _ (leOfHom f.unop))) := fun f => by
    rw [AlgHom.comp_assoc, chartMap, symMap_diag1, AlgHom.comp_assoc]
  rw [key fi, key fj, chartAJ_kpt, chartAJ_kpt, key2 fi, key2 fj, plA_restrict (leOfHom fi.unop),
    plA_restrict (leOfHom fj.unop)]

/-- **The Abel-Jacobi map on the curve** `X1 = Sym¹ X` (base point `P0`), glued from the charts. -/
noncomputable def ajX1 : X1 K F ⟶ (Jac K F).left :=
  JacChunk.glueY (toSpecK K (algebraMap K[X] F X) 1) (Jac K F).hom (cht K F)
    (colimit.ι (symDiagram K (algebraMap K[X] F X) 1)) (chartAJ P0) cht_cov (chartAJ_over P0)
    (chartAJ_comp P0)

theorem ajX1_over : ajX1 P0 ≫ (Jac K F).hom = toSpecK K (algebraMap K[X] F X) 1 :=
  JacChunk.glueY_over _ _ _ _ _ _ _ _

/-- **Value of the AJ map** at the closed point `colimit.ι A (kpt ψ)` of `X1`: the point of class `[Q] - [P0]`,
`Q = plA A (ψ.comp diag1)`. -/
theorem ajX1_apply (A : (ChartIdx K)ᵒᵖ) (ψ : SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1 →ₐ[K] K) :
    ajX1 P0 (colimit.ι (symDiagram K (algebraMap K[X] F X) 1) A
        (kpt (A := SymRing K (chartRing (algebraMap K[X] F X) A.unop.1) 1) ψ)) =
      ajPt K F P0 (plA A.unop (ψ.comp diag1)) :=
  (JacChunk.glueY_apply _ _ _ _ _ _ _ _ A _).trans (chartAJ_kpt P0 A ψ)

end AJ1

end RamanujanPetersson.JacComplete


end


