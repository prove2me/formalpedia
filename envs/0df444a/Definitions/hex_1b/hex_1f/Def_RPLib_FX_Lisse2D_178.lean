-- Prove2me | Definitions.hex_1b.hex_1f.Def_RPLib_FX_Lisse2D_178
-- name    : RPLib_FX_Lisse2D_178
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:33:37.691367+00:00
-- url     : https://prove2.me/theorems/1b1f9f72-65e3-5bc0-955f-9b081cbbcd18
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 178
-- statement:
--   File 178 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_LLin`: S4-EtOrth, part 19 (COUNT, C8-C9): **LPSI-LIN**
--   * `S4.Def_RP_EtOrth_FreeE`: S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_38.hex_91.Def_RPLib_FX_Lisse2D_177

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 178

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtOrth_LLin`: S4-EtOrth, part 19 (COUNT, C8-C9): **LPSI-LIN**
* `S4.Def_RP_EtOrth_FreeE`: S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtOrth_LLin =====
section

/-!
# S4-EtOrth, part 19 (COUNT, C8-C9): **LPSI-LIN**

For `K` algebraically closed and algebraic over `𝔽_q` and `Λ` a finite ring killed by `l^m` (`l ≠ char K`):
**`lpsiLin`** `H^q_c(A¹_K, L_ψ(a + T·b)) = 0` for `b ≠ 0`, `q ≤ 1` (the hypothesis `LpsiLin` of FOV-REL and FOV-LINE).
`q = 0` is S4-EtPD2-A; `q = 1` goes through `h1cLpsiEquiv` (étale ↔ `π₁`), `lpsi_trace` to the finite field
`F = 𝔽_q(a, b)` (**`subsingleton_lpsi_lin`**), `subsingleton_h1c_kX` (`k[X]` ↔ `R_fin`) and the `π₁`-model vanishing
`subsingleton_h1c_lpsi_one` (**`subsingleton_h1c_kX_one`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPD2A

section One

end One

section Field

end Field

section Main

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- **LPSI-LIN** (COUNT for `N = 1`): `H^q_c(A¹_K, L_ψ(a + T·b)) = 0` for `b ≠ 0`, `q ≤ 1`. -/
theorem lpsiLin (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) :
    LpsiLin K Λ ψ := by
  intro a b hb q hq
  haveI : Nonempty (EtCompact.RelDat.Bd (chartA1 K)) := ⟨⟨P1.infPt K, P1.infPt_not_mem_range K⟩⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
  · exact P1.subsingleton_hc_zero_lisse (chartA1 K) (isLisse_Lpsi Fq Λ ψ _ _ _)
  · have hS : ∀ y, y ∈ ({P1.infPt K} : Finset (P1 K)) ↔ y ∉ Set.range (chartA1 K) := fun y => by
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact P1.infPt_not_mem_range K
      · intro h
        by_contra h'
        exact h ((P1.mem_range_chartA1_iff K y).2 h')
    haveI := subsingleton_lpsi_lin Fq K (FractionRing K[X]) a b hb l hl m hΛ ψ
    exact (h1cLpsiEquiv (chartA1 K) (FractionRing K[X]) Fq Λ ψ (C a + X * C b) {P1.infPt K} hS
      (P1.genPt_mem_range K)).toEquiv.subsingleton

end Main

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_FreeE =====
section

/-!
# S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`

For `K` algebraically closed and algebraic over `𝔽_q`, `f ∈ K[T]` of degree `N ≥ 1` with `p ∤ N`, and `Λ` a finite
local ring with principal maximal ideal, killed by `l^n` (`l ≠ p`), with `ψ a - 1` a unit for some `a`:
**`lpsiCount`**. `H⁰_c` is S4-EtPD2-A; `H¹_c` goes through `h1cLpsiEquiv` (étale ↔ `π₁`), `lpsi_trace` to the finite
field `F = 𝔽_q(coefficients of f)` (**`basis_lpsi_K`**), `lpsi_phiG`/`h1cA1` (`k[X]` ↔ `R_fin`) and the `π₁`-model
freeness `basis_h1c_asRepW` (**`basis_h1c_kX`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtPD2A

section AS

end AS

section One

end One

section Field

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (FK : Type) [Field FK] [Algebra K[X] FK] [IsFractionRing K[X] FK] [Algebra Fq FK]
  [IsScalarTower Fq K[X] FK]

/-- `H¹_c(π₁(A¹_K), L_ψ(f))` is free of rank `N - 1` for `f ∈ K[X]` of degree `N ≥ 1`, `p ∤ N`, through the finite
field `𝔽_q(coefficients of f)`. -/
theorem basis_lpsi_K (f : K[X]) (h1 : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree) (l : ℕ)
    [Fact l.Prime] (hl : (l : K) ≠ 0) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ] (n : ℕ)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1)) (lam : Λ)
    (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam}) :
    Nonempty (Module.Basis (Fin (f.natDegree - 1)) Λ (H1c (lpsi Fq K[X] FK ψ f) (⊤ : Subgroup (Pi1 K[X] FK))
      (fun b : EtCompact.RelDat.Bd (chartA1 K) => inertP1 FK (chartA1 K) b.1))) := by
  classical
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  haveI : CharP K (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq K).injective _
  let F := IntermediateField.adjoin Fq (f.coeffs : Set K)
  haveI : FiniteDimensional Fq F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : Finite F := Module.finite_of_finite Fq
  letI : Fintype F := Fintype.ofFinite F
  haveI : CharP F (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq F).injective _
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := Fq) F
  letI : Algebra F FK := ((algebraMap K[X] FK).comp (algebraMap F K[X])).toAlgebra
  haveI : IsScalarTower F K[X] FK := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Fq F FK := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply Fq K[X] FK]
    show _ = algebraMap K[X] FK (algebraMap F K[X] (algebraMap Fq F x))
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, IsScalarTower.algebraMap_apply Fq F K x]
  have hlq : ¬ l ∣ Fintype.card F := by
    obtain ⟨n, hp, hq⟩ := FiniteField.card F (ringChar Fq)
    rw [hq]
    intro hd
    have hlp := (Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).1 ((Fact.out : l.Prime).dvd_of_dvd_pow hd)
    apply hl
    rw [hlp]
    exact CharP.cast_eq_zero K _
  obtain ⟨f0, hf0⟩ : ∃ f0 : F[X], f0.map (algebraMap F K) = f := by
    refine (Polynomial.mem_lifts f).1 ((Polynomial.lifts_iff_coeff_lifts f).2 fun i => ?_)
    by_cases hi : f.coeff i = 0
    · exact ⟨0, by rw [map_zero, hi]⟩
    · exact ⟨⟨f.coeff i, IntermediateField.subset_adjoin Fq _ (Polynomial.coeff_mem_coeffs hi)⟩, rfl⟩
  have hdeg : f0.natDegree = f.natDegree := by
    rw [← hf0, Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective f0]
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨a', ha'⟩ := Algebra.trace_surjective Fq F a
  rw [lpsi_trace Fq F K[X] FK ψ]
  have key := basis_h1c_kX (ringChar Fq) F K FK f0 hdeg h1 hpN l hlq n hΛ (traceChar Fq F ψ)
    ⟨a', by rw [traceChar_apply, ha']; exact ha⟩ lam hlam
  rwa [hf0] at key

end Field

section Main

end Main

end RamanujanPetersson.EtOrth

end

end


