-- Prove2me | Definitions.hex_8e.hex_da.Def_RPLib_FX_Lisse2D_168
-- name    : RPLib_FX_Lisse2D_168
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:43:16.738999+00:00
-- url     : https://prove2.me/theorems/8edaddcb-9819-500d-abad-c7169fcebf38
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 168
-- statement:
--   File 168 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GOS_B_Lift`: S4-GOS-B, part Lift: an `l`-independent integer lift of the character of the perfect complex
--   * `S4.Def_RP_GOS_B_Ass`: S4-GOS-B, part Ass: the character of the perfect complex is `Φ`, given the subgroup sums (O6) and `hfin`
--   * `S4.Def_RP_GOS_B_HH2`: S4-GOS-B, part HH2: the character of the perfect complex on the concrete cover (O6 + O8, umbrella)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_9f.hex_94.Def_RPLib_FX_Lisse2D_096
import Definitions.hex_b1.hex_c1.Def_RPLib_FX_Lisse2D_167

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 168

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_GOS_B_Lift`: S4-GOS-B, part Lift: an `l`-independent integer lift of the character of the perfect complex
* `S4.Def_RP_GOS_B_Ass`: S4-GOS-B, part Ass: the character of the perfect complex is `Φ`, given the subgroup sums (O6) and `hfin`
* `S4.Def_RP_GOS_B_HH2`: S4-GOS-B, part HH2: the character of the perfect complex on the concrete cover (O6 + O8, umbrella)
-/

set_option autoImplicit false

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

include hq he hM hπM hπ hφ in
/-- **`l`-independent integer lift**: `r g = b₀ · chi^{l,n}(g)` in `ℤ/l^n` for all primes `l ∤ q`, `n > 0`. -/
theorem exists_int_lift :
    ∃ b0 : ℤ, b0 ≠ 0 ∧ ∃ r : Gf → ℤ, ∀ (l n : ℕ) [Fact l.Prime], 0 < n → ¬ l ∣ Fintype.card Fq → ∀ g : Gf,
      (r g : ZMod (l ^ n)) = b0 * chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
        (bdryInf Fq K).inertia g := by
  classical
  choose a u ha hau using exists_mul_chi_eq Fq K hq he hM hMU π hπM hπ hφ
  refine ⟨∏ g, a g, Finset.prod_ne_zero_iff.2 fun g _ => ha g,
    fun g => (∏ g' ∈ Finset.univ.erase g⁻¹, a g') * u g⁻¹, ?_⟩
  intro l n _ hn hlq g
  have h := hau g⁻¹ l n hn hlq
  rw [inv_inv] at h
  rw [← Finset.prod_erase_mul Finset.univ a (Finset.mem_univ g⁻¹)]
  push_cast
  rw [← h, mul_assoc]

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
/-- Level shift: `r g = b₀ P` and `r ≡ b₀ chi^{l,n}` for all `n > 0` give `chi^{l,n}(g) = P`. -/
theorem chiPC_eq_of_lift (b0 : ℤ) (hb0 : b0 ≠ 0) (r : Gf → ℤ)
    (hr : ∀ (l n : ℕ) [Fact l.Prime], 0 < n → ¬ l ∣ Fintype.card Fq → ∀ g : Gf,
      (r g : ZMod (l ^ n)) = b0 * chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
        (bdryInf Fq K).inertia g)
    (g : Gf) (P : ℤ) (hrP : r g = b0 * P) (l n : ℕ) [Fact l.Prime] (hn : 0 < n)
    (hlq : ¬ l ∣ Fintype.card Fq) :
    chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia g =
      (P : ZMod (l ^ n)) := by
  have hl : l.Prime := Fact.out
  obtain ⟨v, b', hb', hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hb0) l hl.ne_one
  obtain ⟨z, hz, hz'⟩ := exists_int_chi_two Fq K hq he hM hMU π hπM hπ hφ l hlq hn (Nat.add_pos_left hn v) g
  have h1 := hr l (n + v) (Nat.add_pos_left hn v) hlq g
  rw [hrP, hz', ← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub, Int.natCast_dvd,
    Int.natAbs_mul, hb, pow_add, mul_comm (l ^ n) (l ^ v), mul_assoc] at h1
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hl.pos v) h1
  have hc : Nat.Coprime (l ^ n) b' := Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hl).2 hb')
  have h3 := hc.dvd_of_dvd_mul_left h2
  rw [hz, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd, ← Int.natAbs_neg, neg_sub]
  exact h3

end Ass

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_HH2 =====
section

/-!
# S4-GOS-B, part HH2: the character of the perfect complex on the concrete cover (O6 + O8, umbrella)

`K = RatFunc 𝔽_q`, `M_f ∈ unramSet` with `π : π_1(U) → Gf` surjective with kernel `π_1(M_f)`, `ι = iotaG`.
* `sum_chiPC_zpowers`: for `τ ∈ Gal(M_f/K)` and primes `l > q`:
  `Σ_{h ∈ ⟨τ⟩} chi^{l,1}(ι h) = |⟨τ⟩| χ_c(M_f^{⟨τ⟩})` (subgroup sums of `ptSeq` = `|H|` weil counts + the Weil
  recurrence with `l ∤ b₀`).
* **`chiPC_eq_Phi`**: `chi^{l,n}(ι σ) = Φ(σ)` in `ℤ/l^n` for every `l ∤ q`, `n > 0`, `σ ∈ Gal(M_f/K)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section HH2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
  [DecidableEq (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
  {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf]
  [IsGalois (RatFunc Fq) Mf] (hM : Mf ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  (hMU : Mf ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) →* Gf)
  (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
  (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)))) (hπs : Function.Surjective π)
  {φ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)}
  (hφ : IsFrobLift (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) φ)

open Classical in
include hq he hM hπ hπs hφ in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Cyclic subgroup sums of the character** on the concrete cover, for primes `l > q`. -/
theorem sum_chiPC_zpowers (τ : Mf ≃ₐ[RatFunc Fq] Mf) (l : ℕ) [Fact l.Prime] (hl : Fintype.card Fq < l) :
    ∑ h : Subgroup.zpowers τ, chiPC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
        (bdryInf Fq (RatFunc Fq)).inertia (iotaG Fq hMU π hπM h) =
      (((Nat.card (Subgroup.zpowers τ) : ℤ) *
        chiC Fq (fixF Fq Mf (Mf ≃ₐ[RatFunc Fq] Mf) (Subgroup.zpowers τ)) : ℤ) : ZMod (l ^ 1)) := by
  have hlq : ¬ l ∣ Fintype.card Fq := fun hd => absurd (Nat.le_of_dvd Fintype.card_pos hd) (not_le.2 hl)
  obtain ⟨D, b, hb, hb0⟩ := exists_weil_rec Fq (fixF Fq Mf (Mf ≃ₐ[RatFunc Fq] Mf) (Subgroup.zpowers τ))
  have key := sum_chiPC_eq_of_rec Fq (RatFunc Fq) hq he hM hMU π hπM hπ hφ
    ((Subgroup.zpowers τ).map (iotaG Fq hMU π hπM))
    (weilSeq Fq (fixF Fq Mf (Mf ≃ₐ[RatFunc Fq] Mf) (Subgroup.zpowers τ)))
    (fun m hm => sum_ptSeq_map Fq hq he hM.2.2 hMU π hπM hπs hφ (Subgroup.zpowers τ) hm) b hb l 1 one_pos hlq
    (hb0 l Fact.out hlq)
  rw [weilSeq_zero, Nat.card_congr ((Subgroup.zpowers τ).equivMapOfInjective _
    (iotaG_injective Fq hMU π hπM)).toEquiv.symm] at key
  rw [← key]
  exact Fintype.sum_equiv ((Subgroup.zpowers τ).equivMapOfInjective _ (iotaG_injective Fq hMU π hπM)).toEquiv _ _
    fun h => rfl

end HH2

end

end RamanujanPetersson.GOS


end


