-- Prove2me | Definitions.hex_b1.hex_c1.Def_RPLib_FX_Lisse2D_167
-- name    : RPLib_FX_Lisse2D_167
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:40:58.990956+00:00
-- url     : https://prove2.me/theorems/b1c155c2-0b99-58db-bc04-594beeca4738
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 167
-- statement:
--   File 167 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_LCnt`: S4-Lefschetz, L7f3: the Lefschetz numbers of the Frobenius on the perfect complex are point counts
--   * `S4.Def_RP_GOS_B_Cnt`: S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts
--   * `S4.Def_RP_GOS_B_Lift`: S4-GOS-B, part Lift: an `l`-independent integer lift of the character of the perfect complex
--   * `S4.Def_RP_GOS_B_Ass`: S4-GOS-B, part Ass: the character of the perfect complex is `Φ`, given the subgroup sums (O6) and `hfin`
--   * `S4.Def_RP_GOS_B_Pos`: S4-GOS-B, part Pos: subgroup sums of the character from an integer recurrence of the counts (O6a)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_37.hex_e6.Def_RPLib_FX_Lisse2D_164
import Definitions.hex_84.hex_7d.Def_RPLib_FX_Lisse2D_165

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 167

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_LCnt`: S4-Lefschetz, L7f3: the Lefschetz numbers of the Frobenius on the perfect complex are point counts
* `S4.Def_RP_GOS_B_Cnt`: S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts
* `S4.Def_RP_GOS_B_Lift`: S4-GOS-B, part Lift: an `l`-independent integer lift of the character of the perfect complex
* `S4.Def_RP_GOS_B_Ass`: S4-GOS-B, part Ass: the character of the perfect complex is `Φ`, given the subgroup sums (O6) and `hfin`
* `S4.Def_RP_GOS_B_Pos`: S4-GOS-B, part Pos: subgroup sums of the character from an integer recurrence of the counts (O6a)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_LCnt =====
section

/-!
# S4-Lefschetz, L7f3: the Lefschetz numbers of the Frobenius on the perfect complex are point counts

* **`lefschetz_count_main`**: for a function field `K/𝔽_q` with full constant field, `l ∤ q` and a finite quotient
  `π : π₁ → Gf` cut out by a finite unramified `M`, the Lefschetz number of `F^m` on the perfect complex over `ℤ/l^n`
  at the class of `γ` is the number of `𝔽_{q^m}`-points `u` of `U` with `π(F_u) ~ γ` (`ptCount`). This is the
  coefficient-free content of `lefschetz_main` (same hypotheses, no `τ`), used to transfer the trace formula to
  coefficient rings free over `ℤ/l^n` (`O/l^n`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue

section Count

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **Lefschetz numbers of `F^m` are twisted point counts** (over `ℤ/l^n`, unconditional). -/
theorem lefschetz_count_main (l n k : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] [Fintype (ConjClasses Gf)] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
    [Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π)]
    [∀ s, Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s).map π)]
    [∀ i, Module.Free (ZMod (l ^ n))
      (PC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)]
    [∀ i, Module.Finite (ZMod (l ^ n))
      (PC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)]
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    (hkv : (Fintype.card Gf).factorization l ≤ k)
    {m : ℕ} (hm : 0 < m) {r : ℕ} (hmr : m * Fintype.card Gf ∣ r) (hQ : 1 < p ^ (e * r))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω) (hFr : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m))
    (ιS : kStar (Rfin Fq K) K hq r →+* Ω) (S : Finset (Rfin Fq K →+* Ω))
    (hS : ∀ u, u ∈ S ↔ (u.comp (algebraMap Fq (Rfin Fq K)) = ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq r)) ∧
      Fr.comp u = u))
    (Fu : (Rfin Fq K →+* Ω) → Pi1 (Rfin Fq K) K)
    (hFu : ∀ u ∈ S, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω,
      w.comp (algebraMap (Rfin Fq K) _) = u ∧ (∀ b, w (Fu u • b) = Fr (w b)) ∧
        ∀ x, w (incStar (Rfin Fq K) K hq r hQ x) = ιS x) (γ : Gf) :
    lefschetz (ρPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia) 2
      (fun i => frobPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
        (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) i ^ m)
      (ConjClasses.mk γ) = (ptCount S (fun u => π (Fu u)) γ : ZMod (l ^ n)) := by
  classical
  have hl : l.Prime := Fact.out
  have hnk : 0 < n + k := by omega
  haveI : NeZero (l ^ (n + k)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : IsLocalRing (ZMod (l ^ (n + k))) := isLocalRing_zmod_pow l (n + k) hl hnk
  haveI : CharP (IsLocalRing.ResidueField (ZMod (l ^ (n + k)))) l := charP_residue_zmod l (n + k) hnk
  haveI := nonempty_bdryS (Fq := Fq) (F := K)
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  have hPic := picDivX Fq K l hlq (n + k)
  haveI := finite_Z1_regRep_geo Fq K hq he l (n + k) rfl hlq hM hMU π hπM
  haveI := fun s => finite_Z1_regRep_inertia Fq K hq he l (n + k) rfl hlq hM hMU π hπM s
  have hΛk : ((l ^ (n + k) : ℕ) : ZMod (l ^ (n + k))) = 0 := ZMod.natCast_self _
  obtain ⟨Hr, hTW⟩ := exists_resHyp_tw hq he hl0 (n + k) hPic hM hMU π hπM hπ (bdryInf Fq K)
    (bdryData_B _ _ _ _) hΛk
  have hall := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU
    (ZMod (l ^ (n + k))) (n + k)
  have hallI : ∀ s, H2All (ZMod (l ^ (n + k))) (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l (n + k) :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s (ZMod (l ^ (n + k))) (n + k)
  obtain ⟨P⟩ : Nonempty (Sylow l Gf) := inferInstance
  letI : Fintype (P : Subgroup Gf) := Fintype.ofFinite _
  have hρ := isProj_ρPC_of_sylow π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    (zmod_maximalIdeal_eq l (n + k) hnk) (zmod_l_pow_eq_zero l (n + k)) (fun _ h => zmod_l_pow_ne_zero l (n + k) h)
    hΛk hall hallI hπ (P : Subgroup Gf) P.isPGroup' P.not_dvd_index
  have hPCk := pc_free_finite π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    (zmod_maximalIdeal_eq l (n + k) hnk) (zmod_l_pow_eq_zero l (n + k)) (fun _ h => zmod_l_pow_ne_zero l (n + k) h)
    hΛk hall hallI hπ
  haveI := hPCk.1
  haveI := hPCk.2
  exact lefschetz_pow_eq_count π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
    (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) hl n k hall hallI hπ
    hkv hρ m (fun γ => ptCount S (fun u => π (Fu u)) γ) γ
    (euler_eq_count Fq K hq he l (n + k) hnk rfl hlq π hπ Hr hφ (hTW φ hφ) γ hm hmr hQ Fr hFr ιS S hS Fu hFu)

end Count

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Cnt =====
section

/-!
# S4-GOS-B, part Cnt: the twisted Frobenius traces of the perfect complex are `l`-independent point counts

* `exists_ptData_alg`: the point data of `exists_ptData` for `Ω = K̄`, `Fr = z ↦ z ^ (q ^ m)`, `ιS` the inclusion.
* **`ptSeq`**: `ptSeq g m = |C(g)| · #{u ∈ U(𝔽_{q^m}) : π(F_u) ~ g}` (an integer, `0` at `m = 0`), independent of `l`.
* **`pcSeq_eq_ptSeq`**: for `l ∤ q`, `n > 0`, `m > 0`: `pcSeq (ℤ/l^n) … g m = ptSeq g m`
  (`lefschetz_trace_inv_comp` + `lefschetz_count_main`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Cnt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **Twisted Frobenius traces are point counts**: `pcSeq (ℤ/l^n) … g m = ptSeq g m` for `m > 0`. -/
theorem pcSeq_eq_ptSeq (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ} (hm : 0 < m) (g : Gf) :
    pcSeq (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
      (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g m =
      (ptSeq Fq K hq he hφ π g m : ZMod (l ^ n)) := by
  classical
  obtain ⟨⟨f1, f2⟩, hρ⟩ := pc_lev Fq K hq he l n hn hlq hM hMU π hπM hπ
  haveI := f1
  haveI := f2
  have hr : 0 < m * Fintype.card Gf := Nat.mul_pos hm (Fintype.card_pos (α := Gf))
  obtain ⟨hS, hFu⟩ := (exists_ptData_alg Fq K hq he hφ hm hr).choose_spec.choose_spec
  have h1 := lefschetz_trace_inv_comp hρ
    (φ := fun i => frobPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
      (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) i ^ m)
    (fun i => isEquivariant_pow (frobPC_equiv _ _ _ _ _ _ _ i) m) 2 g
  have h2 := lefschetz_count_main Fq K hq he l n ((Fintype.card Gf).factorization l) hn hlq hM hMU π hπM hπ hφ
    le_rfl hm (dvd_refl _) (hQ_of hr he) _ (frob_alg Fq K hq m) (ιK Fq K hq _) _ hS _ hFu g
  refine Eq.trans h1 ?_
  rw [h2, ptSeq, dif_pos hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]

end Cnt

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_Lift =====
section

/-!
# S4-GOS-B, part Lift: an `l`-independent integer lift of the character of the perfect complex

`chiPC Λ … g = Σ_{i<3} (-1)^i Tr(ρPC_i g)`.
* `pcSeq_zero`: `pcSeq … g 0 = chiPC … g⁻¹`.
* `exists_rec_ptSeq`: the counts `ptSeq g` satisfy a nonzero integer recurrence from position `1` (Hankel argument
  `exists_rec_of_mod_pow` at one prime `l₀ ∤ q`, orders fixed by `finrank_lev`, recurrences by `pcSeq_rec`).
* `exists_mul_chi_eq`: `a · chi^{l,n}(g⁻¹) = u` with `a ≠ 0`, `u` integers independent of `l ∤ q`, `n > 0`
  (periodicity `pcSeq_periodic` + `mul_zero_eq_of_periodic`).
* **`exists_int_lift`**: `∃ b₀ ≠ 0, ∃ r : Gf → ℤ, ∀ l ∤ q prime, n > 0, g: r g = b₀ · chi^{l,n}(g)` in `ℤ/l^n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Chi

end Chi

section Lift

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
  [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
  {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
  (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
  {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
  (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
  (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
  {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)

include hM hπM hπ in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- The counts satisfy a nonzero integer linear recurrence from position `1`. -/
theorem exists_rec_ptSeq (l0 : ℕ) [Fact l0.Prime] (hlq0 : ¬ l0 ∣ Fintype.card Fq) (g : Gf) :
    ∃ D : ℕ, ∃ μ : Fin (D + 1) → ℤ, μ ≠ 0 ∧
      ∀ k, 1 ≤ k → ∑ j : Fin (D + 1), μ j * ptSeq Fq K hq he hφ π g (k + j) = 0 := by
  classical
  have hl : l0.Prime := Fact.out
  obtain ⟨D, hD⟩ : ∃ D, Module.finrank (ZMod (l0 ^ 1))
      (PC (ZMod (l0 ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 0 ×
        (PC (ZMod (l0 ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 1 ×
          PC (ZMod (l0 ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia 2)) = D :=
    ⟨_, rfl⟩
  have hrec : ∀ n, 0 < n → ∃ c : Fin D → ZMod (l0 ^ n), ∀ k,
      pcSeq (ZMod (l0 ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
        (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g (k + D) =
      ∑ j, c j * pcSeq (ZMod (l0 ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
        (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g (k + j) := by
    intro n hn
    obtain ⟨⟨f1, f2⟩, -⟩ := pc_lev Fq K hq he l0 n hn hlq0 hM hMU π hπM hπ
    haveI := f1
    haveI := f2
    haveI : Fact (1 < l0 ^ n) := ⟨Nat.one_lt_pow hn.ne' hl.one_lt⟩
    have hDn := finrank_lev Fq K hq he l0 n hn hlq0 hM hMU π hπM hπ
    obtain ⟨c, hc⟩ := pcSeq_rec (Λ := ZMod (l0 ^ n)) π _ _ φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹)
      (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g
    revert c hc
    rw [hDn, hD]
    exact fun c hc => ⟨c, hc⟩
  have hrec' : ∀ n : ℕ, ∃ c : Fin D → ZMod (l0 ^ n), ∀ k,
      ((ptSeq Fq K hq he hφ π g (k + D + 1) : ℤ) : ZMod (l0 ^ n)) =
        ∑ j, c j * ((ptSeq Fq K hq he hφ π g (k + j + 1) : ℤ) : ZMod (l0 ^ n)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · haveI : Subsingleton (ZMod (l0 ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero l0)
      exact ⟨0, fun k => Subsingleton.elim _ _⟩
    · obtain ⟨c, hc⟩ := hrec n hn
      refine ⟨c, fun k => ?_⟩
      have e1 : ∀ m, 0 < m → pcSeq (ZMod (l0 ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
          (bdryInf Fq K).inertia φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹)
          (trueCompat (bdryInf Fq K) φ⁻¹) g m = (ptSeq Fq K hq he hφ π g m : ZMod (l0 ^ n)) :=
        fun m hm => pcSeq_eq_ptSeq Fq K hq he l0 n hn hlq0 hM hMU π hπM hπ hφ hm g
      have h1 := hc (k + 1)
      rw [e1 _ (by omega)] at h1
      rw [Nat.add_right_comm k D 1, h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e1 _ (by omega), Nat.add_right_comm k 1 (j : ℕ)]
  obtain ⟨μ, hμ0, hμ⟩ := exists_rec_of_mod_pow (s := fun k => ptSeq Fq K hq he hφ π g (k + 1)) (l := l0)
    (D := D) hl.two_le hrec'
  refine ⟨D, μ, hμ0, fun k hk => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hμ k')
  rw [Nat.add_right_comm k' 1 (j : ℕ)]

include hq he hM hπM hπ hφ in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- `a · chi^{l,n}(g⁻¹) = u` for integers `a ≠ 0`, `u` independent of `l ∤ q` and `n > 0`. -/
theorem exists_mul_chi_eq (g : Gf) :
    ∃ a u : ℤ, a ≠ 0 ∧ ∀ (l n : ℕ) [Fact l.Prime], 0 < n → ¬ l ∣ Fintype.card Fq →
      (a : ZMod (l ^ n)) * chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
        (bdryInf Fq K).inertia g⁻¹ = (u : ZMod (l ^ n)) := by
  classical
  obtain ⟨l0, hl0q, hl0⟩ := Nat.exists_infinite_primes (Fintype.card Fq + 1)
  haveI : Fact l0.Prime := ⟨hl0⟩
  have hlq0 : ¬ l0 ∣ Fintype.card Fq := fun hd => by
    have := Nat.le_of_dvd Fintype.card_pos hd
    omega
  obtain ⟨D, μ, hμ0, hμ⟩ := exists_rec_ptSeq Fq K hq he hM hMU π hπM hπ hφ l0 hlq0 g
  have hne : (Finset.univ.filter fun j => μ j ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hμ0
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have he0 : ∀ j, j < (Finset.univ.filter fun j => μ j ≠ 0).min' hne → μ j = 0 := fun j hj => by
    by_contra h
    exact absurd (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hj)
  have hμe : μ ((Finset.univ.filter fun j => μ j ≠ 0).min' hne) ≠ 0 :=
    (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  refine ⟨_, -∑ j, if (Finset.univ.filter fun j => μ j ≠ 0).min' hne < j then
    μ j * ptSeq Fq K hq he hφ π g (j - (Finset.univ.filter fun j => μ j ≠ 0).min' hne) else 0, hμe, ?_⟩
  intro l n _ hn hlq
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨⟨f1, f2⟩, -⟩ := pc_lev Fq K hq he l n hn hlq hM hMU π hπM hπ
  haveI := f1
  haveI := f2
  obtain ⟨T, hT, hTp⟩ := pcSeq_periodic (Λ := ZMod (l ^ n)) π _ _ φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹)
    (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹)
    (fun i => (frobPC_bijective_true (Λ := ZMod (l ^ n)) π (bdryInf Fq K) φ⁻¹ i).1)
  have hres := mul_zero_eq_of_periodic (R := ZMod (l ^ n)) μ _ he0 (s := ptSeq Fq K hq he hφ π g) hμ
    (x := fun m => pcSeq (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
      (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g m) hT
    (fun m => hTp g m) (fun m hm => pcSeq_eq_ptSeq Fq K hq he l n hn hlq hM hMU π hπM hπ hφ hm g)
  rw [← pcSeq_zero (Λ := ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
    (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g]
  refine hres.trans ?_
  simp only [Int.cast_neg, Int.cast_sum, Int.cast_ite, Int.cast_zero]

end Lift

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_Ass =====
section

/-!
# S4-GOS-B, part Ass: the character of the perfect complex is `Φ`, given the subgroup sums (O6) and `hfin`

* `exists_int_chi_two`: `chi^{l,n}(g)` and `chi^{l,n'}(g)` are casts of one integer (a common period of `pcSeq`).
* `chiPC_pow_prime_one`: `chi^{l,1}(g^l) = chi^{l,1}(g)` (`chi_pow_prime` over `ℤ/l`).
* `chiPC_eq_of_lift`: `r g = b₀ P` and `r ≡ b₀ chi^{l,n}` for all `n` give `chi^{l,n}(g) = P` (level shift by `v_l(b₀)`).
* **`chiPC_eq_Phi_of`**: for a Galois `G`-cover `L/𝔽_q(t)` with trivial finite inertia, `ι : G →* Gf`, and the cyclic
  subgroup sums `∑_{h ∈ ⟨τ⟩} chi^{l,1}(ι h) = |⟨τ⟩| χ_c(L^⟨τ⟩)` for all large `l`:
  `chi^{l,n}(ι σ) = Φ(σ)` in `ℤ/l^n` for every prime `l ∤ q` and `n > 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Ass

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
  [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
  {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
  (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
  {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
  (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
  (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
  {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)

include hq he hM hπM hπ hφ in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- `chi^{l,n}(g)` and `chi^{l,n'}(g)` are the casts of one integer. -/
theorem exists_int_chi_two (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {n n' : ℕ} (hn : 0 < n)
    (hn' : 0 < n') (g : Gf) :
    ∃ z : ℤ, chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia g =
        (z : ZMod (l ^ n)) ∧
      chiPC (ZMod (l ^ n')) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia g =
        (z : ZMod (l ^ n')) := by
  classical
  have hl : l.Prime := Fact.out
  have per : ∀ k, 0 < k → ∃ T, 0 < T ∧ ∀ m j,
      pcSeq (ZMod (l ^ k)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
        (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g⁻¹ (m + j * T) =
      pcSeq (ZMod (l ^ k)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
        (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g⁻¹ m := by
    intro k hk
    haveI : NeZero (l ^ k) := ⟨pow_ne_zero _ hl.ne_zero⟩
    obtain ⟨⟨f1, f2⟩, -⟩ := pc_lev Fq K hq he l k hk hlq hM hMU π hπM hπ
    haveI := f1
    haveI := f2
    obtain ⟨T, hT, hTp⟩ := pcSeq_periodic (Λ := ZMod (l ^ k)) π _ _ φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹)
      (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹)
      (fun i => (frobPC_bijective_true (Λ := ZMod (l ^ k)) π (bdryInf Fq K) φ⁻¹ i).1)
    refine ⟨T, hT, fun m j => ?_⟩
    induction j with
    | zero => rw [zero_mul, add_zero]
    | succ j ih => rw [Nat.succ_mul, ← add_assoc, hTp, ih]
  obtain ⟨T, hT, hTp⟩ := per n hn
  obtain ⟨T', hT', hTp'⟩ := per n' hn'
  have e0 := pcSeq_zero (Λ := ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
    (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g⁻¹
  have e0' := pcSeq_zero (Λ := ZMod (l ^ n')) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
    (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) g⁻¹
  rw [inv_inv] at e0 e0'
  refine ⟨ptSeq Fq K hq he hφ π g⁻¹ (T' * T), ?_, ?_⟩
  · rw [← e0, ← hTp 0 T', zero_add,
      pcSeq_eq_ptSeq Fq K hq he l n hn hlq hM hMU π hπM hπ hφ (Nat.mul_pos hT' hT) g⁻¹]
  · rw [← e0', ← hTp' 0 T, zero_add, mul_comm T T',
      pcSeq_eq_ptSeq Fq K hq he l n' hn' hlq hM hMU π hπM hπ hφ (Nat.mul_pos hT' hT) g⁻¹]

end Ass

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_Pos =====
section

/-!
# S4-GOS-B, part Pos: subgroup sums of the character from an integer recurrence of the counts (O6a)

* `neg_sum_ite_pos`: `-Σ_{j>0} B_j (c E_j) = B_0 (c E_0)` when `Σ_j B_j E_j = 0`.
* `isUnit_intCast_of_not_dvd`: `l ∤ b ⇒ b` is a unit in `ℤ/l^n`.
* **`sum_chiPC_eq_of_rec`**: for a subgroup `H' ≤ Gf`, if `Σ_{h ∈ H'} ptSeq h m = |H'| ê m` for `m > 0` and an integer
  recurrence `Σ_j b_j ê (k + j) = 0` (all `k`) has `l ∤ b_0`, then `Σ_{h ∈ H'} chi^{l,n}(h) = |H'| ê 0` in `ℤ/l^n`
  (periodicity + `mul_zero_eq_of_periodic` at index `0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section Pos

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
  [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
  {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
  (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
  {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
  (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
  (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
  {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)

include hq he hM hπM hπ hφ in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **Subgroup sums of the character** from an integer recurrence of the point counts with `l ∤ b₀`. -/
theorem sum_chiPC_eq_of_rec (H' : Subgroup Gf) [Fintype H'] (ê : ℕ → ℤ)
    (hN : ∀ m, 0 < m → ∑ h : H', ptSeq Fq K hq he hφ π (h : Gf) m = (Nat.card H' : ℤ) * ê m)
    {D : ℕ} (b : Fin (D + 1) → ℤ) (hb : ∀ k, ∑ j : Fin (D + 1), b j * ê (k + j) = 0)
    (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq) (hbl : ¬ (l : ℤ) ∣ b 0) :
    ∑ h : H', chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia (h : Gf) =
      (((Nat.card H' : ℤ) * ê 0 : ℤ) : ZMod (l ^ n)) := by
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨⟨f1, f2⟩, -⟩ := pc_lev Fq K hq he l n hn hlq hM hMU π hπM hπ
  haveI := f1
  haveI := f2
  obtain ⟨T, hT, hTp⟩ := pcSeq_periodic (Λ := ZMod (l ^ n)) π _ _ φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹)
    (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹)
    (fun i => (frobPC_bijective_true (Λ := ZMod (l ^ n)) π (bdryInf Fq K) φ⁻¹ i).1)
  set c : ℤ := (Nat.card H' : ℤ) with hc
  have hμ : ∀ k, 1 ≤ k → ∑ j : Fin (D + 1), b j * (c * ê (k + j)) = 0 := fun k _ => by
    rw [← mul_zero c, ← hb k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have key := mul_zero_eq_of_periodic (R := ZMod (l ^ n)) b 0 (fun j hj => absurd hj (Fin.not_lt_zero j))
    (s := fun m => c * ê m) hμ
    (x := fun m => ∑ h : H', pcSeq (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
      (bdryInf Fq K).inertia φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹)
      (trueCompat (bdryInf Fq K) φ⁻¹) (h : Gf) m) hT
    (fun m => Finset.sum_congr rfl fun h _ => hTp (h : Gf) m)
    (fun m hm => by
      simp only [pcSeq_eq_ptSeq Fq K hq he l n hn hlq hM hMU π hπM hπ hφ (by omega : 0 < m)]
      rw [← Int.cast_sum, hN m (by omega)])
  have h0 := congrArg (Int.cast : ℤ → ZMod (l ^ n)) (hb 0)
  push_cast at h0
  simp only [zero_add] at h0
  have hR := neg_sum_ite_pos (fun j => (b j : ZMod (l ^ n))) (fun j => (ê j : ZMod (l ^ n))) (c : ZMod (l ^ n)) h0
  have hx0 : (∑ h : H', pcSeq (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
      (bdryInf Fq K).inertia φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹)
      (trueCompat (bdryInf Fq K) φ⁻¹) (h : Gf) 0) =
      ∑ h : H', chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia (h : Gf) := by
    simp only [pcSeq_zero]
    exact Fintype.sum_equiv (Equiv.inv H') _ _ (fun h => by simp)
  have key2 : (b 0 : ZMod (l ^ n)) * ∑ h : H', chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
      (bdryInf Fq K).inertia (h : Gf) = (b 0 : ZMod (l ^ n)) * (((c * ê 0 : ℤ)) : ZMod (l ^ n)) := by
    rw [← hx0]
    refine key.trans ?_
    push_cast
    simp only [Fin.val_zero, Nat.sub_zero]
    exact hR
  exact (isUnit_intCast_of_not_dvd hl n hbl).mul_left_cancel key2

end Pos

end

end RamanujanPetersson.GOS


end


