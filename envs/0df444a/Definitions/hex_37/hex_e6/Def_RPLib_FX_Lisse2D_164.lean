-- Prove2me | Definitions.hex_37.hex_e6.Def_RPLib_FX_Lisse2D_164
-- name    : RPLib_FX_Lisse2D_164
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:35:00.604552+00:00
-- url     : https://prove2.me/theorems/37e65a0b-177d-58ea-b155-68b1c9905190
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 164
-- statement:
--   File 164 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_ZFin3`: S4-Lefschetz, L6z (3): `Z¹(π₁^geo, Λ[Gf])` and `Z¹(π₁^geo ∩ I_s, Λ[Gf])` are finite
--   * `S4.Def_RP_GOS_B_Lev`: S4-GOS-B, part Lev: the perfect complex over `ℤ/l^n` for the true boundary data
--   * `S4.Def_RP_GOS_C_LEV`: S4-GOS-C, part LEV: Brauer's formula for the true boundary data at level `ℤ/l^n`
--   * `S4.Def_RP_EtOrth_GosFin`: S4-EtOrth, part 16 (COUNT, C6): `H¹_c(τ ∘ π)` is finite over `𝔽_l`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fa.hex_30.Def_RPLib_FX_Lisse2D_163

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 164

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_ZFin3`: S4-Lefschetz, L6z (3): `Z¹(π₁^geo, Λ[Gf])` and `Z¹(π₁^geo ∩ I_s, Λ[Gf])` are finite
* `S4.Def_RP_GOS_B_Lev`: S4-GOS-B, part Lev: the perfect complex over `ℤ/l^n` for the true boundary data
* `S4.Def_RP_GOS_C_LEV`: S4-GOS-C, part LEV: Brauer's formula for the true boundary data at level `ℤ/l^n`
* `S4.Def_RP_EtOrth_GosFin`: S4-EtOrth, part 16 (COUNT, C6): `H¹_c(τ ∘ π)` is finite over `𝔽_l`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_ZFin3 =====
section

/-!
# S4-Lefschetz, L6z (3): `Z¹(π₁^geo, Λ[Gf])` and `Z¹(π₁^geo ∩ I_s, Λ[Gf])` are finite

For `π : π₁(U) → Gf` cut out by a finite unramified `M` (`ker π = Gal(K_U/M)`), `Λ = ℤ/l^n`:
* `finite_homLC_cover`: `Hom_lc(π₁^geo ∩ range thetaE, Λ)` is finite: pull back along `thetaE` to `π₁^geo` of the
  cover `E` over its constant field (`finite_homLC_geo` there).
* `finite_Z1_regRep_geo`: `Z¹(π₁^geo, Λ[Gf])` is finite (`finite_Z1_regRep` with `K = π₁^geo ∩ ker π`).
* `finite_Z1_regRep_inertia`: `Z¹(π₁^geo ∩ I_s, Λ[Gf])` is finite (`finite_Z1_regRep` with the normalised tame
  generators of `exists_norm_tau_fin` at the cover points `cosQA`; no `PicDiv` needed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a Residue PerfectCx

section Cover

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- **`Z¹(π₁^geo, ℤ/l^n[Gf])` is finite** for `π` cut out by a finite unramified `M`. -/
theorem finite_Z1_regRep_geo (l n : ℕ) [Fact l.Prime] {N : ℕ} [NeZero N] (hN : N = l ^ n)
    (hlq : ¬ l ∣ Fintype.card Fq)
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup) :
    Module.Finite (ZMod N) (Z1 (regRep (ZMod N) π) (pi1geo (Rfin Fq K) K (Fintype.card Fq))) := by
  haveI : FiniteDimensional K Mf := hM.1
  haveI : IsGalois K Mf := hM.2.1
  have hE : Mf ≤ maxUnram Fq[X] K := fun x hx => by
    rw [← maxUnram_rfin Fq K]
    exact hMU hx
  have hKk : ∀ g, g ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ π.ker ↔
      g ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq) ∧ g ∈ (thetaE Fq K Mf hE).range := fun g => by
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, hπM g, mem_range_thetaE_iff_fix Fq K Mf hE g]
    refine and_congr Iff.rfl ?_
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h y hy => h y ((IntermediateField.mem_restrict _ _).2 hy),
      fun h y hy => h y ((IntermediateField.mem_restrict _ _).1 hy)⟩
  have hfin := finite_homLC_cover Fq K hq he Mf hE l n hN hlq _ hKk
  have := finite_Z1_regRep π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
    (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ π.ker)
    (fun g => Subgroup.mem_inf.trans (and_congr Iff.rfl MonoidHom.mem_ker)) hfin
  exact Module.Finite.of_finite

end Cover

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Lev =====
section

/-!
# S4-GOS-B, part Lev: the perfect complex over `ℤ/l^n` for the true boundary data

* **`pc_lev`**: for `l ∤ q` and `n > 0`, every term of `PC (ℤ/l^n)` is free and finite and every `ρPC i` is
  projective (`pc_free_finite`, `isProj_ρPC_of_sylow` with the `H²`-vanishing inputs of `LCnt`).
* **`finrank_lev`**: the rank of `PC₀ × (PC₁ × PC₂)` over `ℤ/l^n` equals the one over `ℤ/l` (`finrank_pc3_red`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Lev

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- Free, finite and projective terms of `PC (ℤ/l^n)` for the true boundary data. -/
theorem pc_lev (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K))) :
    ((∀ i, Module.Free (ZMod (l ^ n))
      (PC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)) ∧
     ∀ i, Module.Finite (ZMod (l ^ n))
      (PC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)) ∧
    ∀ i, IsProj (ρPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i) := by
  classical
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : IsLocalRing (ZMod (l ^ n)) := isLocalRing_zmod_pow l n hl hn
  haveI : CharP (IsLocalRing.ResidueField (ZMod (l ^ n))) l := charP_residue_zmod l n hn
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  haveI := finite_Z1_regRep_geo Fq K hq he l n rfl hlq hM hMU π hπM
  haveI := fun s => finite_Z1_regRep_inertia Fq K hq he l n rfl hlq hM hMU π hπM s
  have hΛ : ((l ^ n : ℕ) : ZMod (l ^ n)) = 0 := ZMod.natCast_self _
  have hall := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU
    (ZMod (l ^ n)) n
  have hallI : ∀ s, H2All (ZMod (l ^ n)) (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l n :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s (ZMod (l ^ n)) n
  obtain ⟨P⟩ : Nonempty (Sylow l Gf) := inferInstance
  letI : Fintype (P : Subgroup Gf) := Fintype.ofFinite _
  exact ⟨pc_free_finite π _ _ (zmod_maximalIdeal_eq l n hn) (zmod_l_pow_eq_zero l n)
      (fun _ h => zmod_l_pow_ne_zero l n h) hΛ hall hallI hπ,
    isProj_ρPC_of_sylow π _ _ (zmod_maximalIdeal_eq l n hn) (zmod_l_pow_eq_zero l n)
      (fun _ h => zmod_l_pow_ne_zero l n h) hΛ hall hallI hπ (P : Subgroup Gf) P.isPGroup' P.not_dvd_index⟩

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- The rank of `PC₀ × (PC₁ × PC₂)` over `ℤ/l^n` is the one over `ℤ/l`. -/
theorem finrank_lev (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K))) :
    Module.finrank (ZMod (l ^ n))
      (PC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 0 ×
        (PC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 1 ×
          PC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 2)) =
    Module.finrank (ZMod (l ^ 1))
      (PC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 0 ×
        (PC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 1 ×
          PC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 2)) := by
  classical
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : Fact (1 < l ^ n) := ⟨Nat.one_lt_pow hn.ne' hl.one_lt⟩
  haveI : Fact (1 < l ^ 1) := ⟨by rw [pow_one]; exact hl.one_lt⟩
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  have hΛ : ((l ^ n : ℕ) : ZMod (l ^ n)) = 0 := ZMod.natCast_self _
  have hall := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU
    (ZMod (l ^ n)) n
  have hallI : ∀ s, H2All (ZMod (l ^ n)) (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l n :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s (ZMod (l ^ n)) n
  obtain ⟨⟨f1, f2⟩, -⟩ := pc_lev Fq K hq he l n hn hlq hM hMU π hπM hπ
  obtain ⟨⟨f3, f4⟩, -⟩ := pc_lev Fq K hq he l 1 one_pos hlq hM hMU π hπM hπ
  letI : Algebra (ZMod (l ^ n)) (ZMod (l ^ 1)) := ZMod.algebra' (ZMod (l ^ 1)) (l ^ 1) (pow_dvd_pow l hn)
  have hsurj : Function.Surjective (algebraMap (ZMod (l ^ n)) (ZMod (l ^ 1))) := ZMod.ringHom_surjective _
  have ht : algebraMap (ZMod (l ^ n)) (ZMod (l ^ 1)) (l : ZMod (l ^ n)) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
  have hk : ∀ r, algebraMap (ZMod (l ^ n)) (ZMod (l ^ 1)) r = 0 → ∃ s, r = (l : ZMod (l ^ n)) * s := by
    intro r hr
    rw [← ZMod.natCast_zmod_val r, map_natCast, ZMod.natCast_eq_zero_iff, pow_one] at hr
    obtain ⟨t, ht⟩ := hr
    exact ⟨t, by rw [← ZMod.natCast_zmod_val r, ht, Nat.cast_mul]⟩
  exact (finrank_pc3_red π _ _ hsurj ht hk hΛ hall hallI hπ).symm

end Lev

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_C_LEV =====
section

/-!
# S4-GOS-C, part LEV: Brauer's formula for the true boundary data at level `ℤ/l^n`

**`brauer_lev`**: for `l ∤ q`, `n > 0` and a representation `τ` of the cover group `Gf` on a finite `ℤ/l`-module `M`,
there is `β : Gf → ℤ/l^n` with `Σ_{h ∈ H} β h = |H| dim (M|_H)_H` for every `l'`-subgroup `H`, and
`|Gf| · χ(τ) = Σ_g chiPC_{ℤ/l^n}(g) β(g)`, where `χ(τ) = Σ_i (-1)^i dim (PC_{ℤ/l} i ⊗ M)_{Gf}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- **Brauer's formula at level `ℤ/l^n`** for the true boundary data. -/
theorem brauer_lev (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
    {M : Type} [AddCommGroup M] [Module (ZMod (l ^ 1)) M] [Module.Finite (ZMod (l ^ 1)) M]
    (τ : Representation (ZMod (l ^ 1)) Gf M) :
    ∃ β : Gf → ZMod (l ^ n),
      (∀ (H : Subgroup Gf) [Fintype H], ¬ l ∣ Fintype.card H → ∑ h : H, β h =
        (Fintype.card H : ZMod (l ^ n)) *
          (Module.finrank (ZMod (l ^ 1)) (Coinvariants (τ.comp H.subtype)) : ZMod (l ^ n))) ∧
      (Fintype.card Gf : ZMod (l ^ n)) * ((∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i *
        (Module.finrank (ZMod (l ^ 1)) (Coinvariants ((ρPC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq K) K
          (Fintype.card Fq)) (bdryInf Fq K).inertia i).tprod τ)) : ℤ) : ℤ) : ZMod (l ^ n)) =
      ∑ g, chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia g * β g := by
  classical
  have hl : l.Prime := Fact.out
  haveI : Fact (l ^ 1).Prime := ⟨by rw [pow_one]; exact hl⟩
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : IsLocalRing (ZMod (l ^ n)) := isLocalRing_zmod_pow l n hl hn
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  have hΛ : ((l ^ n : ℕ) : ZMod (l ^ n)) = 0 := ZMod.natCast_self _
  have hall := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU
    (ZMod (l ^ n)) n
  have hallI : ∀ s, H2All (ZMod (l ^ n)) (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l n :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s (ZMod (l ^ n)) n
  obtain ⟨⟨f1, f2⟩, -⟩ := pc_lev Fq K hq he l n hn hlq hM hMU π hπM hπ
  obtain ⟨⟨f3, f4⟩, hp1⟩ := pc_lev Fq K hq he l 1 one_pos hlq hM hMU π hπM hπ
  letI : Algebra (ZMod (l ^ n)) (ZMod (l ^ 1)) := ZMod.algebra' (ZMod (l ^ 1)) (l ^ 1) (pow_dvd_pow l hn)
  have hsurj : Function.Surjective (algebraMap (ZMod (l ^ n)) (ZMod (l ^ 1))) := ZMod.ringHom_surjective _
  have ht : algebraMap (ZMod (l ^ n)) (ZMod (l ^ 1)) (l : ZMod (l ^ n)) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
  have hk : ∀ r, algebraMap (ZMod (l ^ n)) (ZMod (l ^ 1)) r = 0 → ∃ s, r = (l : ZMod (l ^ n)) * s := by
    intro r hr
    rw [← ZMod.natCast_zmod_val r, map_natCast, ZMod.natCast_eq_zero_iff, pow_one] at hr
    obtain ⟨t, ht⟩ := hr
    exact ⟨t, by rw [← ZMod.natCast_zmod_val r, ht, Nat.cast_mul]⟩
  letI : Module (ZMod (l ^ n)) M := Module.compHom M (algebraMap (ZMod (l ^ n)) (ZMod (l ^ 1)))
  haveI : IsScalarTower (ZMod (l ^ n)) (ZMod (l ^ 1)) M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hl' : ∀ m : ℕ, ¬ l ∣ m → IsUnit (m : ZMod (l ^ 1)) := fun m hm => by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff, pow_one]
    exact hm
  have hϖN : (l : ZMod (l ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨β, hβ⟩ := exists_beta (l : ZMod (l ^ n)) hsurj hk hϖN hl' τ
  exact ⟨β, fun H _ hH => sum_beta_subgroup _ hsurj ht hk hϖN hl' τ hβ H hH,
    brauer_PC π _ _ hsurj ht hk hϖN hl hΛ hl' hall hallI hπ hp1 τ hβ⟩

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtOrth_GosFin =====
section

/-!
# S4-EtOrth, part 16 (COUNT, C6): `H¹_c(τ ∘ π)` is finite over `𝔽_l`

For a finite unramified cover (`π : π₁ → G_f`) of `U = Spec R_fin` over `𝔽_q` and a finite `𝔽_l`-representation `τ`
of `G_f` (`l ∤ q`), **`finite_h1c_gos`**: `H¹_c(τ ∘ π)` (geometric group, inertia at `∞`) is a finite `𝔽_l`-module,
through the perfect complex of S4-GOS-B (`pc_lev`, `pcIso1`) and `hc1Equiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz GOS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
/-- **C6**: `H¹_c(τ ∘ π)` is finite over `ℤ/l`. -/
theorem finite_h1c_gos (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
    {M : Type} [AddCommGroup M] [Module (ZMod (l ^ 1)) M] [Module.Finite (ZMod (l ^ 1)) M]
    (τ : Representation (ZMod (l ^ 1)) Gf M) :
    Module.Finite (ZMod (l ^ 1))
      (H1c (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia) := by
  classical
  have hl : l.Prime := Fact.out
  haveI : Fact (l ^ 1).Prime := ⟨by rw [pow_one]; exact hl⟩
  haveI : Finite M := Module.finite_of_finite (ZMod (l ^ 1))
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  have hΛ : ((l ^ 1 : ℕ) : ZMod (l ^ 1)) = 0 := ZMod.natCast_self _
  have hall := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU
    (ZMod (l ^ 1)) 1
  obtain ⟨⟨-, hfin⟩, -⟩ := pc_lev Fq K hq he l 1 one_pos hlq hM hMU π hπM hπ
  haveI : Module.Finite (ZMod (l ^ 1)) (Coinvariants ((ρPC (ZMod (l ^ 1)) π
      (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 1).tprod τ)) := by
    haveI := hfin 1
    exact Module.Finite.quotient (ZMod (l ^ 1)) (Coinvariants.ker _)
  have hρ := isOpen_comp_ker π τ hπ
  have e1 := pcIso1 π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia τ hΛ hall hπ
  haveI : Module.Finite (ZMod (l ^ 1)) (Z1 (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq)) ×
    (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K) → M)) := Module.Finite.equiv e1
  exact Module.Finite.equiv
    (hc1Equiv (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia hρ)

end RamanujanPetersson.EtOrth

end

end


