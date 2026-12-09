-- Prove2me | Definitions.hex_84.hex_7d.Def_RPLib_FX_Lisse2D_165
-- name    : RPLib_FX_Lisse2D_165
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:39:31.598193+00:00
-- url     : https://prove2.me/theorems/847de61f-10ce-518b-babc-0a6396ca5725
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 165
-- statement:
--   File 165 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fa.hex_30.Def_RPLib_FX_Lisse2D_163

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 165

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_PtSum`: S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_PtSum =====
section

/-!
# S4-Lefschetz, L5c5: the alternating trace of `γ⁻¹ ∘ F^m` is `|Z(γ)|` times a point count

* `ptCount S f γ`: the number of `u ∈ S` with `f u` conjugate to `γ`;
* group counting: `card_conj_fiber`, `card_conj_fiber_zero`, `sum_card_conj_eq`, `card_coset_conj`,
  `sum_fixed_blk_card`;
* `pi_mem_geo_of_fix`: an element of `π₁` fixing a primitive `(q^N0 - 1)`-th root of unity (`|Gf| ∣ N0`) maps into
  `π(π₁^geo)`;
* `euler_eq_count`: `Σ_i (-1)^i Tr(ρPC γ⁻¹ ∘ frobPC^m | PC^i) = |Z(γ)| · #{u ∈ S | π(F_u) ~ γ}` (the `hcount`
  hypothesis of `lefschetz_pow_eq_count`), `S` the `F_{q^m}`-points of `U` and `F_u` normalized Frobenius elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation

section Count

end Count

section Main

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- **L5c5: the twisted count (`hcount` of `lefschetz_pow_eq_count`).** The alternating trace of `γ⁻¹ ∘ F^m` on the
perfect complex is `|Z(γ)| · #{u ∈ S | π(F_u) ~ γ}`, for `S` the `Fr`-fixed points `u : R_fin → Ω` normalized by `ιS`
on `𝔽_q` (`Fr = (·)^(q^m)`) and normalized Frobenius elements `F_u`. -/
def euler_eq_count (l n : ℕ) [Fact l.Prime] (hn : 0 < n) {N : ℕ} [NeZero N] (hN : N = l ^ n)
    (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
    [Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π)]
    [∀ s, Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s).map π)]
    [∀ i, Module.Free (ZMod N) (PC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)]
    [∀ i, Module.Finite (ZMod N) (PC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)]
    (Hr : ResHyp (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia)
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    (hTW : ∀ s (e : Z1 (regRep (ZMod N) π) (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓
        (bdryInf Fq K).inertia (trueTau (bdryInf Fq K) φ⁻¹ s))),
      (e : ↥(pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia (trueTau (bdryInf Fq K) φ⁻¹ s)) →
          MonoidAlgebra (ZMod N) Gf)
        (conjSub (φ⁻¹ * (trueH (bdryInf Fq K) φ⁻¹ s : Pi1 (Rfin Fq K) K))
          (bdry_mem _ _ _ _ _ (trueCompat (bdryInf Fq K) φ⁻¹) s) (Hr.sg s)) =
        (Fintype.card Fq : ZMod N) •
          (e : ↥(pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia (trueTau (bdryInf Fq K) φ⁻¹ s)) →
            MonoidAlgebra (ZMod N) Gf) (Hr.sg (trueTau (bdryInf Fq K) φ⁻¹ s)))
    (γ : Gf) {m : ℕ} (hm : 0 < m) {r : ℕ} (hmr : m * Fintype.card Gf ∣ r) (hQ : 1 < p ^ (e * r))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω) (hFr : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m))
    (ιS : kStar (Rfin Fq K) K hq r →+* Ω) (S : Finset (Rfin Fq K →+* Ω))
    (hS : ∀ u, u ∈ S ↔ (u.comp (algebraMap Fq (Rfin Fq K)) = ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq r)) ∧
      Fr.comp u = u))
    (Fu : (Rfin Fq K →+* Ω) → Pi1 (Rfin Fq K) K)
    (hFu : ∀ u ∈ S, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω,
      w.comp (algebraMap (Rfin Fq K) _) = u ∧ (∀ b, w (Fu u • b) = Fr (w b)) ∧
        ∀ x, w (incStar (Rfin Fq K) K hq r hQ x) = ιS x) :
    ∑ i ∈ Finset.range (2 + 1), (-1 : ZMod N) ^ i *
        LinearMap.trace (ZMod N) _
          (ρPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i γ⁻¹ ∘ₗ
            frobPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
              (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) i ^ m) =
      (Nat.card {z : Gf // z⁻¹ * γ * z = γ} : ZMod N) * (ptCount S (fun u => π (Fu u)) γ : ZMod N) := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hN0 : 0 < m * Fintype.card Gf := Nat.mul_pos hm Fintype.card_pos
  have hQ1 : 1 ≤ Fintype.card Fq ^ (m * Fintype.card Gf) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨ζ, hζ⟩ := exists_zeta_level (Fq := Fq) (F := K) he (m * Fintype.card Gf) hN0
  rw [← hq] at hζ
  have hcst : IsConst (Fintype.card Fq) ζ := ⟨m * Fintype.card Gf, hN0, prim_pow_fix hQ1 hζ⟩
  have hζn : ζ ∈ kStar (Rfin Fq K) K hq r := by
    rw [mem_kStar]
    obtain ⟨t, ht⟩ := hmr
    rw [ht, pow_mul]
    exact pow_pow_fix (prim_pow_fix hQ1 hζ) t
  have hdeg : ∀ u ∈ S, π (φ⁻¹ ^ m) * π (Fu u) ∈ (pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π := by
    intro u hu
    obtain ⟨w, -, hwF, hwι⟩ := hFu u hu
    have hFζ : (Fu u) ζ = ζ ^ (Fintype.card Fq ^ m) :=
      frob_apply_kStar Fq hq hQ Fr hFr ιS w (Fu u) hwF hwι ζ hζn
    have hy : (φ⁻¹ ^ m * Fu u) ζ = ζ := by
      rw [AlgEquiv.mul_apply, hFζ, ← frob_pow_apply hφ hcst m, ← AlgEquiv.mul_apply, inv_pow, inv_mul_cancel,
        AlgEquiv.one_apply]
    rw [← map_mul]
    exact pi_mem_geo_of_fix Fq K hφ π hπ hN0 (dvd_mul_left _ _) hζ _ hy
  obtain ⟨cnt, hcnt, hsum⟩ := euler_eq_sum_cover Fq K hq he l n hn hN hlq π hπ Hr hφ hTW γ hm
  refine hsum.trans ?_
  have hω : ∀ ω ∈ Finset.univ.filter (fun ω => blkShift ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π)
      (π (φ⁻¹ ^ m)) γ (map_mem_normalizer π (φ⁻¹ ^ m)) ω = ω),
      cnt ω = ∑ u ∈ S, Nat.card {b : Gf // blk ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) b = ω ∧
        b⁻¹ * π (Fu u) * b = γ} := by
    intro ω hωf
    have hfix := (Finset.mem_filter.1 hωf).2
    obtain ⟨a, c0, E, hE, hfd, hsep, σ, hblkA, hc0, hπg, hcard, -, -, ⟨Nζ, hNZ, ζ', hζ', hNζ, hrange⟩, hc⟩ :=
      hcnt ω hfix
    subst hNζ
    subst hblkA
    rw [hc]
    refine (card_rfin_eq_sum Fq hq E hE π hπ hφ hc0 hm hζ' hrange hcard hmr hQ hπg Fr hFr ιS S hS Fu
      hFu).trans (Finset.sum_congr rfl fun u _ => ?_)
    exact card_coset_conj _ a (π (Fu u)) γ
  have hnat : ∑ ω ∈ Finset.univ.filter (fun ω => blkShift ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π)
      (π (φ⁻¹ ^ m)) γ (map_mem_normalizer π (φ⁻¹ ^ m)) ω = ω), cnt ω =
        Nat.card {z : Gf // z⁻¹ * γ * z = γ} * ptCount S (fun u => π (Fu u)) γ := by
    rw [Finset.sum_congr rfl hω, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun u hu => ?_).trans (sum_card_conj_eq S (fun u => π (Fu u)) γ)
    exact sum_fixed_blk_card _ (π (φ⁻¹ ^ m)) γ (π (Fu u)) (map_mem_normalizer π (φ⁻¹ ^ m)) (hdeg u hu)
  rw [← Nat.cast_mul, ← hnat, Nat.cast_sum]

end Main

end

end Lefschetz
end RamanujanPetersson


end


