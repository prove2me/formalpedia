-- Prove2me | Definitions.hex_38.hex_91.Def_RPLib_FX_Lisse2D_177
-- name    : RPLib_FX_Lisse2D_177
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:32:22.253534+00:00
-- url     : https://prove2.me/theorems/3891de0e-3573-5218-9b51-9085cd3009fc
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 177
-- statement:
--   File 177 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_LLin`: S4-EtOrth, part 19 (COUNT, C8-C9): **LPSI-LIN**
--   * `S4.Def_RP_EtOrth_FreeE`: S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_34.hex_a0.Def_RPLib_FX_Lisse2D_176

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 177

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

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (FK : Type) [Field FK] [Algebra K[X] FK] [IsFractionRing K[X] FK] [Algebra Fq FK]
  [IsScalarTower Fq K[X] FK]

/-- `H¹_c(π₁(A¹_K), L_ψ(a + T·b)) = 0` for `b ≠ 0`, through the finite field `𝔽_q(a, b)`. -/
theorem subsingleton_lpsi_lin (a b : K) (hb : b ≠ 0) (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) {Λ : Type}
    [CommRing Λ] [Finite Λ] (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (ψ : AddChar Fq Λ) :
    Subsingleton (H1c (lpsi Fq K[X] FK ψ (C a + X * C b)) (⊤ : Subgroup (Pi1 K[X] FK))
      (fun b : EtCompact.RelDat.Bd (chartA1 K) => inertP1 FK (chartA1 K) b.1)) := by
  classical
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  haveI : CharP K (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq K).injective _
  let F := IntermediateField.adjoin Fq ({a, b} : Set K)
  haveI : FiniteDimensional Fq F := IntermediateField.finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral a) (Algebra.IsIntegral.isIntegral b)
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
  let a' : F := ⟨a, IntermediateField.subset_adjoin Fq _ (by simp)⟩
  let b' : F := ⟨b, IntermediateField.subset_adjoin Fq _ (by simp)⟩
  have hb' : b' ≠ 0 := fun h => hb (congrArg Subtype.val h)
  have hfa : C a + X * C b = (C a' + X * C b').map (algebraMap F K) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    rfl
  have hdeg : (C a' + X * C b').natDegree = 1 := by
    rw [add_comm, natDegree_add_C, mul_comm, natDegree_C_mul_X _ hb']
  rw [lpsi_trace Fq F K[X] FK ψ, hfa]
  exact subsingleton_h1c_kX_one (ringChar Fq) F K FK (C a' + X * C b') hdeg l hlq m hΛ (traceChar Fq F ψ)

end Field

section Main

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

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

include p in
/-- `H¹_c(π₁(A¹_k), L_ψ(f₀))` is free of rank `N - 1` for `f₀ ∈ 𝔽_q[X]` of degree `N ≥ 1`, `p ∤ N`. -/
theorem basis_h1c_kX (f0 : Fq[X]) {N : ℕ} (hdeg : f0.natDegree = N) (h1 : 1 ≤ N) (hpN : ¬ p ∣ N) (l : ℕ)
    [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ] (n : ℕ)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1)) (lam : Λ)
    (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam}) :
    Nonempty (Module.Basis (Fin (N - 1)) Λ (H1c (lpsi Fq k[X] FK ψ (f0.map (algebraMap Fq k)))
      (⊤ : Subgroup (Pi1 k[X] FK)) (fun b : EtCompact.RelDat.Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1))) := by
  classical
  obtain ⟨e, -, hq⟩ := FiniteField.card Fq p
  haveI : CharP (RatFunc Fq) p := charP_RF Fq p
  haveI hfin := finite_bdryS (Fq := Fq) (F := RatFunc Fq) hq e.pos
  letI := @Fintype.ofFinite _ hfin
  have hf : algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (algebraMap Fq[X] (Rfin Fq (RatFunc Fq)) f0) =
      algebraMap Fq[X] (RatFunc Fq) f0 :=
    (IsScalarTower.algebraMap_apply Fq[X] (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f0).symm
  have hdeg' : (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
      (algebraMap Fq[X] (Rfin Fq (RatFunc Fq)) f0)).intDegree = N := by
    rw [hf, RatFunc.intDegree_polynomial, hdeg]
  have hc : Nat.Coprime N (Fintype.card Fq) := by
    rw [hq]
    exact Nat.Coprime.pow_right _ (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hpN).symm
  have h := isASGen Fq _ hdeg' h1 hc
  have hgeo := geo_top p Fq k FK f0 _ hf h
  obtain ⟨B⟩ := basis_h1c_asRepW Fq _ hq e.pos h hgeo l hlq n hΛ ψ hψ lam hlam (Module.Basis.singleton Unit Λ)
  rw [lpsi_phiG p Fq k FK f0 _ hf ψ, lpsi_eq_asRepL Fq _ h ψ, asRepL_eq_asRepW]
  exact ⟨(B.reindex (finCongr (by simp))).map (h1cA1 p Fq k FK _).symm⟩

end One

section Field

end Field

section Main

end Main

end RamanujanPetersson.EtOrth

end

end


