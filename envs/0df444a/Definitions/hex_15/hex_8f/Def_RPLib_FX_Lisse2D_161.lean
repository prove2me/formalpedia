-- Prove2me | Definitions.hex_15.hex_8f.Def_RPLib_FX_Lisse2D_161
-- name    : RPLib_FX_Lisse2D_161
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:26:32.739833+00:00
-- url     : https://prove2.me/theorems/158fb5cf-e2f6-5ebe-b430-8010941c366b
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 161
-- statement:
--   File 161 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_H1Sub`: S4-Lefschetz, L3e2d2: `H¹_c` of the ambient `G'`-cone is finite free
--   * `S4.Def_RP_Lefschetz_PDiv1b`: S4-Lefschetz, L6e (1b): any divisor is `l^n`-divisible modulo principal divisors at the finite places
--   * `S4.Def_RP_Lefschetz_PDiv1c`: S4-Lefschetz, L6e (1c): divisibility of base divisors at a finite constant level
--   * `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_2e.hex_f0.Def_RPLib_FX_Lisse2D_185

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 161

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_H1Sub`: S4-Lefschetz, L3e2d2: `H¹_c` of the ambient `G'`-cone is finite free
* `S4.Def_RP_Lefschetz_PDiv1b`: S4-Lefschetz, L6e (1b): any divisor is `l^n`-divisible modulo principal divisors at the finite places
* `S4.Def_RP_Lefschetz_PDiv1c`: S4-Lefschetz, L6e (1c): divisibility of base divisors at a finite constant level
* `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
-/

set_option autoImplicit false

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
set_option maxHeartbeats 1000000 in
/-- **`H¹_c(Γ ∩ G'; Ind_H^{G'} ℤ/l^n)` is finite free** (`H = range thetaE`, `G' = H·Γ`). -/
theorem free_h1cSub (l n : ℕ) [Fact l.Prime] {N : ℕ} [NeZero N] (hN : N = l ^ n) (hlq : ¬ l ∣ Fintype.card Fq)
    {G' : Subgroup (Pi1 (Rfin Fq K) K)}
    (hΓ : pi1geo (Rfin Fq K) K (Fintype.card Fq) ≤ G') (hH : (thetaE Fq K E hE).range ≤ G')
    (hcov' : ∀ x ∈ G', ∃ a ∈ (thetaE Fq K E hE).range, ∃ b ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), x = a * b)
    (R : CosetReps (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range) :
    Module.Free (ZMod N) (H1c (pushRep ((thetaE Fq K E hE).range.subgroupOf G')
        ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
          (downH (thetaE Fq K E hE).range G')))
      (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) G') (fun s => ((bdryInf Fq K).inertia s).subgroupOf G')) ∧
    Module.Finite (ZMod N) (H1c (pushRep ((thetaE Fq K E hE).range.subgroupOf G')
        ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
          (downH (thetaE Fq K E hE).range G')))
      (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) G') (fun s => ((bdryInf Fq K).inertia s).subgroupOf G')) := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hc := card_Kc Fq E p
  obtain ⟨e', he', hqE⟩ := hc
  have := finite_bdryS (Fq := Kc Fq E) (F := E) hqE he'
  let := Fintype.ofFinite (BdryS (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) (Rinf (Kc Fq E) E))
  let : DecidableEq (BdryS (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) (Rinf (Kc Fq E) E)) :=
    Classical.decEq _
  have hF := free_curveH1c (Fq := Kc Fq E) (F := E) (constField_eq_bot Fq E) hqE he' l n hN (hlq_Kc Fq K E l hlq)
  obtain ⟨_, _⟩ := hF
  let eq := h1cSubEquiv Fq K E hE hq he N hΓ hH hcov' R
  exact ⟨Module.Free.of_equiv eq.symm, Module.Finite.equiv eq.symm⟩

end H1Sub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv1b =====
section

/-!
# S4-Lefschetz, L6e (1b): any divisor is `l^n`-divisible modulo principal divisors at the finite places

* `exists_fin_div_level`: for any divisor `D` on `F_m` and `l ∤ q`, at some level `(j+1)!` (`m ≤ j`) the conorm of
  `D` agrees with `l^n • z + div f` at every finite place. A degree-one place at infinity (at a large level,
  `JacFrob.degOne`) absorbs the degree of `D`, and `exists_div_level` handles the degree-zero remainder.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places ZetaSB

section PicFin

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

include hk in
/-- **Any divisor is `l^n`-divisible modulo principal divisors at the finite places** of a finite level. -/
theorem exists_fin_div_level (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (n : ℕ) (m : ℕ) [NeZero m]
    (D : Divisor (Lc Fq Ω m) (Fc Fq F Ω m)) :
    ∃ j : ℕ, ∃ hj : m ≤ j,
      haveI : Fact (m ∣ lev j) := ⟨dvd_lev (NeZero.pos m) hj⟩
      ∃ z : Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)), ∃ f : Fc Fq F Ω (lev j), f ≠ 0 ∧
        ∀ v : IsDedekindDomain.HeightOneSpectrum (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))),
          conormNN Ω hk m (lev j) D (Sum.inl v) =
            (l ^ n • z + (Places.div f : Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)))) (Sum.inl v) := by
  obtain ⟨M0, Q, hQr, hQdeg⟩ := exists_inf_degOne Fq F Ω hk
  have hmJ : m ≤ m + M0 := Nat.le_add_right _ _
  have hM0J : M0 ≤ m + M0 := Nat.le_add_left _ _
  haveI : Fact (m ∣ lev (m + M0)) := ⟨dvd_lev (NeZero.pos m) hmJ⟩
  haveI : Fact (lev M0 ∣ lev (m + M0)) := ⟨lev_dvd hM0J⟩
  have hWdeg : Divisor.deg (conormNN Ω hk (lev M0) (lev (m + M0)) (Finsupp.single Q 1)) = 1 := by
    have h1 := deg_conorm (isConstExt_pair Fq F Ω hk (n := lev M0) (N := lev (m + M0))) (Finsupp.single Q 1)
    refine h1.trans ?_
    rw [Divisor.deg_single, hQdeg]
    norm_num
  have hWinl : ∀ c : IsDedekindDomain.HeightOneSpectrum (Rfin (Lc Fq Ω (lev (m + M0))) (Fc Fq F Ω (lev (m + M0)))),
      conormNN Ω hk (lev M0) (lev (m + M0)) (Finsupp.single Q 1) (Sum.inl c) = 0 := by
    intro c
    classical
    rw [conormNN_apply, Finsupp.single_apply, if_neg]
    intro hc
    have h1 : (contractNN Ω hk (lev M0) (lev (m + M0)) (Sum.inl c)).isLeft = true := by
      rw [isLeft_contractNN]
      rfl
    rw [← hc, hQr] at h1
    exact Bool.false_ne_true h1
  have hD2 : Divisor.deg (conormNN Ω hk m (lev (m + M0)) D -
      Divisor.deg (conormNN Ω hk m (lev (m + M0)) D) •
        conormNN Ω hk (lev M0) (lev (m + M0)) (Finsupp.single Q 1)) = 0 := by
    rw [Divisor.deg_sub, ZetaSB.deg_zsmul, hWdeg, mul_one, sub_self]
  obtain ⟨j, hj, z, f, hf, heq⟩ := exists_div_level Fq F Ω hk l hlq n (lev (m + M0)) _ hD2
  have hmj : m ≤ j :=
    le_trans hmJ (le_trans (le_trans (Nat.le_succ _) (Nat.self_le_factorial _)) hj)
  have : Fact (m ∣ lev j) := ⟨dvd_lev (NeZero.pos m) hmj⟩
  refine ⟨j, hmj, z, f, hf, fun v => ?_⟩
  have : Fact (lev (m + M0) ∣ lev j) := ⟨dvd_lev (NeZero.pos _) hj⟩
  have hc := JacFrob.contractNN_inl Fq F Ω hk (n := lev (m + M0)) (N := lev j) v
  rw [← heq, conormNN_apply, conormNN_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
    hc, hWinl, smul_zero, sub_zero, ← hc, conormNN_apply, contractNN_trans]

end PicFin

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv1c =====
section

/-!
# S4-Lefschetz, L6e (1c): divisibility of base divisors at a finite constant level

For a divisor `D` on the base `F` (constant field `Fq`, `hk`) and `l ∤ q`, at some level `(j+1)!`:
* `exists_base_fin_div`: `D ∘ contract = l^n • z + div f` at every finite place of `F_{(j+1)!}`;
* `exists_base_div0`: if `deg D = 0`, `D ∘ contract = l^n • z + div f` at every place.
Here `contract` is the contraction of the constant field extension `F_N / F` (`isConstExt_Fc`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places ZetaSB

section PicBase

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)

variable [IsAlgClosed Ω]

include hk in
/-- **A degree-zero base divisor is `l^n`-divisible modulo principal divisors** at a finite level. -/
theorem exists_base_div0 (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (n : ℕ) (D : Divisor Fq F)
    (hD : Divisor.deg D = 0) :
    ∃ j : ℕ, ∃ z : Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)), ∃ f : Fc Fq F Ω (lev j), f ≠ 0 ∧
      ∀ P : Place (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)),
        D (contract (isConstExt_Fc Fq F Ω hk (lev j)) P) =
          (l ^ n • z + (Places.div f : Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)))) P := by
  have hD1 : Divisor.deg (conorm (isConstExt_Fc Fq F Ω hk 1) D) = 0 := by
    rw [deg_conorm, hD]
  obtain ⟨j, hj, z, f, hf, h⟩ := exists_div_level Fq F Ω hk l hlq n 1 _ hD1
  have : Fact (1 ∣ lev j) := ⟨one_dvd _⟩
  refine ⟨j, z, f, hf, fun P => ?_⟩
  rw [← h, conormNN_apply, conorm_apply, contract_Fc_trans]

end PicBase

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ZFin2 =====
section

/-!
# S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)

* `finite_homLC_of_gen`: locally constant homomorphisms `J → ℤ/N` determined by their value at `τ` form a finite set.
* `finite_Z1_triv_of_eq`, `finite_homLC_of_Z1`: `Z¹(Δ, Λ)` (trivial action) and `Hom_lc(Δ, Λ)` are the same set.
* `finite_Z1_geo`: for a curve `U/𝔽_q` with full constant field, `Z¹(π₁^geo, ℤ/l^n)` is finite: `H¹_c` is finite
  (`free_curveH1c`) and each inertia group has a tame generator (`exists_norm_tau_fin` with `π = 1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places CurveCoh Kummer GalCover CP4a Residue PerfectCx

section Gen

end Gen

section Base

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hk hq he in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`Z¹(π₁^geo, ℤ/l^n)` is finite** for a curve with full constant field. -/
theorem finite_Z1_geo [Fintype (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    [DecidableEq (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    (l n : ℕ) [Fact l.Prime] {N : ℕ} [NeZero N] (hN : N = l ^ n) (hlq : ¬ l ∣ Fintype.card Fq) :
    Finite (Z1 (Representation.trivial (ZMod N) (Pi1 (Rfin Fq F) F) (ZMod N))
      (pi1geo (Rfin Fq F) F (Fintype.card Fq))) := by
  have hNF : (N : F) ≠ 0 := by
    rw [hN]
    exact cast_ne_zero_of_not_dvd hq he hlq n
  obtain ⟨_, hfin⟩ := free_curveH1c hk hq he l n hN hlq
  have hH := Module.finite_of_finite (ZMod N) (M := H1c (Representation.trivial (ZMod N) (Pi1 (Rfin Fq F) F)
    (ZMod N)) (pi1geo (Rfin Fq F) F (Fintype.card Fq)) (bdryInf Fq F).inertia)
  exact finite_Z1_triv _ _ hH (finite_Z1_triv_inertia hq he hNF)

end Base

end

end Lefschetz
end RamanujanPetersson


end


