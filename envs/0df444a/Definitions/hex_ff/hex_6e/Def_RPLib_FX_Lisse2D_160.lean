-- Prove2me | Definitions.hex_ff.hex_6e.Def_RPLib_FX_Lisse2D_160
-- name    : RPLib_FX_Lisse2D_160
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:22:25.69068+00:00
-- url     : https://prove2.me/theorems/ff6e213a-bec4-5bfc-8a4d-f588d706480c
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 160
-- statement:
--   File 160 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4`: S4-CP4: the unconditional Lefschetz point count (Core B discharged)
--   * `S4.Def_RP_Lefschetz_H1Les`: S4-Lefschetz, L3e2d1: `H¹_c` with constant coefficients is finite free
--   * `S4.Def_RP_Lefschetz_PDiv1`: S4-Lefschetz, L6e (1): a degree-zero divisor is `l^n`-divisible modulo principal divisors at a finite level
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_e8.hex_0e.Def_RPLib_FX_Lisse2D_159

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 160

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4`: S4-CP4: the unconditional Lefschetz point count (Core B discharged)
* `S4.Def_RP_Lefschetz_H1Les`: S4-Lefschetz, L3e2d1: `H¹_c` with constant coefficients is finite free
* `S4.Def_RP_Lefschetz_PDiv1`: S4-Lefschetz, L6e (1): a degree-zero divisor is `l^n`-divisible modulo principal divisors at a finite level
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CP4 =====
section

/-!
# S4-CP4: the unconditional Lefschetz point count (Core B discharged)

The CP4 checkpoint. S4-CP4a proved the constant-coefficient Lefschetz trace formula for the affine chart
`U = Spec Rfin` of every function field `F/𝔽_q` with full constant field (a smooth geometrically connected curve)
ASSUMING Core B (`CP4a.CoreBHyp hk l`); S4-CoreB proved that hypothesis (`CoreB.coreBHyp_proved`). Here the two are
combined, so no hypothesis is left:
* `lefschetz_point_count`: for every Frobenius lift `φ` to `π₁(U)` and every `m ≥ 1`,
  `Tr(F^m | H²_c(Ū, ℤ/lⁿ)) - Tr(F^m | H¹_c(Ū, ℤ/lⁿ)) = #U(𝔽_{q^m})` in `ℤ/lⁿ` (`F` = geometric Frobenius `φ⁻¹`);
* `cp4_lefschetz`: the same, with a Frobenius lift that exists;
* `cp4_hyp`, `cp4_hyp_Fp`: the genus 2 curve `y² = x⁵ + 1` over `𝔽_q` (`2, 5 ≠ 0`) and over `𝔽_p` (`p ≠ 2, 5`),
  with `#U(𝔽_{q^m}) = #{(u, v) ∈ L² | v² = u⁵ + 1}`, `[L : 𝔽_q] = m`, and no curve-specific counting.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover CP4a CP4a.Hyp2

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
/-- **Lefschetz point count for `U`** (unconditional), for every Frobenius lift `φ`. -/
theorem lefschetz_point_count [Fintype (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    [DecidableEq (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    (l n : ℕ) [Fact l.Prime] (hn : 0 < n) {N : ℕ} [NeZero N] (hN : N = l ^ n) (hlq : ¬ l ∣ Fintype.card Fq)
    (φ : Pi1 (Rfin Fq F) F) (hφ : IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ)
    (m : ℕ) (hm : 1 ≤ m) (L : Type) [Field L] [Algebra Fq L] [Finite L] (hL : Module.finrank Fq L = m) :
    LinearMap.trace (ZMod N) (curveH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N))
        (geomFrobH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) φ ^ m) -
      LinearMap.trace (ZMod N) (curveH1c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) (bdryInf Fq F))
        (frobH1c (triv F (maxUnram (Rfin Fq F) F) N) (pi1geo (Rfin Fq F) F (Fintype.card Fq))
          (bdryInf Fq F).inertia φ⁻¹ (trueTau (bdryInf Fq F) φ⁻¹) (trueH (bdryInf Fq F) φ⁻¹)
          (trueCompat (bdryInf Fq F) φ⁻¹) ^ m) =
      (Nat.card (Rfin Fq F →ₐ[Fq] L) : ZMod N) :=
  CP4a.lefschetz_point_count hk hq he l n hn hN hlq (CoreB.coreBHyp_proved hk l hlq) φ hφ m hm L hL

end Main

section Hyp

end Hyp

end

end RamanujanPetersson.CP4


end

-- ===== S4.Def_RP_Lefschetz_H1Les =====
section

/-!
# S4-Lefschetz, L3e2d1: `H¹_c` with constant coefficients is finite free

* `free_finite_of_les`: in an exact `0 → H₀ → B → C → P → 0` with `B` finite, `B / H₀` free and `P` finite free,
  `C` is finite free (`C ≅ B / H₀ × P`: the sequence splits since `P` is projective).
* `free_H1c_triv`: `H¹_c(Γ, {I_s}; Λ)` is finite free when `H¹_par` is (`0 → H⁰ → ⊕_s Λ → H¹_c → H¹_par → 0`).
* `free_curveH1c`: for a curve `U/𝔽_q` with full constant field, `H¹_c(Ū, ℤ/l^n)` is finite free (CP4a's
  `free_curveH1par` with Core B discharged by `CoreB.coreBHyp_proved`, as in `CP4.lefschetz_point_count`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover CP4a

section Les

end Les

section Pair

end Pair

section Curve

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hk hq he in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`H¹_c(Ū, ℤ/l^n)` is finite free** (unconditional: Core B from `CoreB.coreBHyp_proved`). -/
theorem free_curveH1c [Fintype (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    [DecidableEq (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    (l n : ℕ) [Fact l.Prime] {N : ℕ} [NeZero N] (hN : N = l ^ n) (hlq : ¬ l ∣ Fintype.card Fq) :
    Module.Free (ZMod N) (H1c (Representation.trivial (ZMod N) (Pi1 (Rfin Fq F) F) (ZMod N))
        (pi1geo (Rfin Fq F) F (Fintype.card Fq)) (bdryInf Fq F).inertia) ∧
      Module.Finite (ZMod N) (H1c (Representation.trivial (ZMod N) (Pi1 (Rfin Fq F) F) (ZMod N))
        (pi1geo (Rfin Fq F) F (Fintype.card Fq)) (bdryInf Fq F).inertia) := by
  have hNF : (N : F) ≠ 0 := by
    rw [hN]
    exact cast_ne_zero_of_not_dvd hq he hlq n
  obtain ⟨ζ, hζ, hζΓ⟩ := exists_zeta_geo hq he hNF
  have := nonempty_bdryS (Fq := Fq) (F := F)
  exact free_H1c_triv (pi1geo (Rfin Fq F) F (Fintype.card Fq)) (bdryInf Fq F).inertia
    (free_curveH1par hk hq he (isUnit_cast_Rfin hNF) (isUnit_cast_Rinf hNF) hζ hζΓ (bdryInf Fq F)
      (bdryData_B _ _ _ _) bdryLift hNF l n hN hlq (CoreB.coreBHyp_proved hk l hlq))

end Curve

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv1 =====
section

/-!
# S4-Lefschetz, L6e (1): a degree-zero divisor is `l^n`-divisible modulo principal divisors at a finite level

* `exists_div_level`: for `D` of degree `0` on `F_m = F · 𝔽_{q^m}` and `l ∤ q`, at some level `(j+1)!` (`m ≤ j`) the
  conorm of `D` is `l^n • z + div f` (`Pic⁰(X̄)` is `l^n`-divisible, `CupDuality.pic0Bar_divisible`, and the direct
  limit `Pic(X̄)` is reached at a finite level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places ZetaSB

section PicLevel

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

include hk in
/-- **A degree-zero divisor is `l^n`-divisible modulo principal divisors** at a finite level `(j+1)!` (`m ≤ j`). -/
theorem exists_div_level (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (n : ℕ) (m : ℕ) [NeZero m]
    (D : Divisor (Lc Fq Ω m) (Fc Fq F Ω m)) (hD : Divisor.deg D = 0) :
    ∃ j : ℕ, ∃ hj : m ≤ j,
      haveI : Fact (m ∣ lev j) := ⟨dvd_lev (NeZero.pos m) hj⟩
      ∃ z : Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)), ∃ f : Fc Fq F Ω (lev j), f ≠ 0 ∧
        conormNN Ω hk m (lev j) D = l ^ n • z + (Places.div f : Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) := by
  have hx0 : toBar Ω hk m (QuotientAddGroup.mk D) ∈ PicBar0 Ω hk := by
    rw [mem_PicBar0, degBar_toBar, degPic_mk]
    exact hD
  obtain ⟨z', -, hz'⟩ := CupDuality.pic0Bar_divisible Fq F Ω hk l hlq n _ hx0
  obtain ⟨j1, y, hy⟩ := Kummer.exists_lev_toBar hk z'
  have hmJ : m ≤ m + lev j1 := Nat.le_add_right _ _
  have hj1J : lev j1 ≤ m + lev j1 := Nat.le_add_left _ _
  haveI : Fact (m ∣ lev (m + lev j1)) := ⟨dvd_lev (NeZero.pos m) hmJ⟩
  haveI : Fact (lev j1 ∣ lev (m + lev j1)) := ⟨dvd_lev (NeZero.pos _) hj1J⟩
  rw [toBar_eq hk m hmJ, ← hy, toBar_eq hk (lev j1) hj1J, ← map_nsmul] at hz'
  have hP := ofBar_injective hk (m + lev j1) hz'
  obtain ⟨zd, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [conNN_mk, conNN_mk, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hP
  obtain ⟨f, hf, hdiv⟩ := (mem_princ _ _).1 hP
  refine ⟨m + lev j1, hmJ, conormNN Ω hk (lev j1) (lev (m + lev j1)) zd, f, hf, ?_⟩
  rw [hdiv]
  abel

end PicLevel

end

end Lefschetz
end RamanujanPetersson


end


