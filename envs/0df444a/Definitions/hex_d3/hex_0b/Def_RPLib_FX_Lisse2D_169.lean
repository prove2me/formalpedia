-- Prove2me | Definitions.hex_d3.hex_0b.Def_RPLib_FX_Lisse2D_169
-- name    : RPLib_FX_Lisse2D_169
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:48:21.518402+00:00
-- url     : https://prove2.me/theorems/d30b9874-e274-5a3d-944d-b7383b364483
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 169
-- statement:
--   File 169 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GOS_B_Ass`: S4-GOS-B, part Ass: the character of the perfect complex is `Φ`, given the subgroup sums (O6) and `hfin`
--   * `S4.Def_RP_GOS_B_HH2`: S4-GOS-B, part HH2: the character of the perfect complex on the concrete cover (O6 + O8, umbrella)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_8e.hex_da.Def_RPLib_FX_Lisse2D_168

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 169

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_GOS_B_Ass`: S4-GOS-B, part Ass: the character of the perfect complex is `Φ`, given the subgroup sums (O6) and `hfin`
* `S4.Def_RP_GOS_B_HH2`: S4-GOS-B, part HH2: the character of the perfect complex on the concrete cover (O6 + O8, umbrella)
-/

set_option autoImplicit false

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

open Classical in
include hq he hM hπM hπ hφ in
set_option maxHeartbeats 1000000 in
/-- **The character of the perfect complex is `Φ`** (given the cyclic subgroup sums and `hfin`). -/
theorem chiPC_eq_Phi_of (L : Type) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
    [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
    [Algebra.IsSeparable (RatFunc Fq) L] (G : Type) [Group G] [Fintype G] [MulSemiringAction G L]
    [IsGaloisGroup G (RatFunc Fq) L]
    (hfin : letI := actRfin Fq (RatFunc Fq) L G;
      ∀ Q : IsDedekindDomain.HeightOneSpectrum (Places.Rfin Fq L), Q.asIdeal.inertia G = ⊥)
    (ι : G →* Gf) (N1 : ℕ)
    (hH2 : ∀ τ : G, ∀ (l : ℕ) [Fact l.Prime], N1 < l →
      ∑ h : Subgroup.zpowers τ, chiPC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
        (bdryInf Fq K).inertia (ι h) =
      (((Nat.card (Subgroup.zpowers τ) : ℤ) * chiC Fq (fixF Fq L G (Subgroup.zpowers τ)) : ℤ) : ZMod (l ^ 1)))
    (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq) (σ : G) :
    chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia (ι σ) =
      (Phi Fq (RatFunc Fq) L G σ : ZMod (l ^ n)) := by
  obtain ⟨b0, hb0, r, hr⟩ := exists_int_lift Fq K hq he hM hMU π hπM hπ hφ
  have hnd : ∀ l' : ℕ, l'.Prime → Fintype.card Fq < l' → ¬ l' ∣ Fintype.card Fq := fun l' _ hl' hd => by
    have := Nat.le_of_dvd Fintype.card_pos hd
    omega
  have h1 : ∀ σ : G, ∀ l' : ℕ, l'.Prime → Fintype.card Fq < l' →
      ((r (ι (σ ^ l')) : ZMod l') = (r (ι σ) : ZMod l')) := by
    intro σ l' hl' hql'
    haveI : Fact l'.Prime := ⟨hl'⟩
    have hlq' := hnd l' hl' hql'
    obtain ⟨⟨f1, f2⟩, -⟩ := pc_lev Fq K hq he l' 1 one_pos hlq' hM hMU π hπM hπ
    haveI := f1
    haveI := f2
    have e1 := hr l' 1 one_pos hlq' (ι (σ ^ l'))
    have e2 := hr l' 1 one_pos hlq' (ι σ)
    rw [map_pow, chiPC_pow_prime_one Fq K π l' (ι σ), ← e2, ZMod.intCast_eq_intCast_iff_dvd_sub, pow_one] at e1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, map_pow]
    exact e1
  have h2 : ∀ τ : G, ∑ h : Subgroup.zpowers τ, r (ι h) =
      b0 * ((Nat.card (Subgroup.zpowers τ) : ℤ) * chiC Fq (fixF Fq L G (Subgroup.zpowers τ))) := by
    intro τ
    rw [← sub_eq_zero]
    apply eq_zero_of_large_prime_dvd
    intro B
    obtain ⟨p', hp'B, hp'⟩ := Nat.exists_infinite_primes (B + N1 + Fintype.card Fq + 1)
    haveI : Fact p'.Prime := ⟨hp'⟩
    refine ⟨p', by omega, hp', ?_⟩
    have hlq' := hnd p' hp' (by omega)
    have key : ((∑ h : Subgroup.zpowers τ, r (ι h) -
        b0 * ((Nat.card (Subgroup.zpowers τ) : ℤ) * chiC Fq (fixF Fq L G (Subgroup.zpowers τ))) : ℤ) :
          ZMod (p' ^ 1)) = 0 := by
      simp only [Int.cast_sub, Int.cast_sum, hr p' 1 one_pos hlq', ← Finset.mul_sum, hH2 τ p' (by omega),
        Int.cast_mul, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one] at key
    exact key
  have hP := eq_mul_Phi_of_congr Fq L G hfin b0 (fun σ => r (ι σ)) (Fintype.card Fq) h1 (by convert h2)
  exact chiPC_eq_of_lift Fq K hq he hM hMU π hπM hπ hφ b0 hb0 r hr (ι σ) _ (hP σ) l n hn hlq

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
/-- **The character of the perfect complex is `Φ`** on the Galois group of the concrete cover `M_f / 𝔽_q(X)`. -/
theorem chiPC_eq_Phi (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq)
    (σ : Mf ≃ₐ[RatFunc Fq] Mf) :
    chiPC (ZMod (l ^ n)) π (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
        (bdryInf Fq (RatFunc Fq)).inertia (iotaG Fq hMU π hπM σ) =
      (Phi Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf) σ : ZMod (l ^ n)) :=
  chiPC_eq_Phi_of Fq (RatFunc Fq) hq he hM hMU π hπM hπ hφ Mf (Mf ≃ₐ[RatFunc Fq] Mf)
    (hfin_of_unram Fq Mf hM.2.2) (iotaG Fq hMU π hπM) (Fintype.card Fq)
    (fun τ l _ hl => sum_chiPC_zpowers Fq hq he hM hMU π hπM hπ hπs hφ τ l hl) l n hn hlq σ

end HH2

end

end RamanujanPetersson.GOS


end


