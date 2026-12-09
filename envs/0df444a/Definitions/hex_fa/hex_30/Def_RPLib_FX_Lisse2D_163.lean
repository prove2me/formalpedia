-- Prove2me | Definitions.hex_fa.hex_30.Def_RPLib_FX_Lisse2D_163
-- name    : RPLib_FX_Lisse2D_163
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:31:18.973683+00:00
-- url     : https://prove2.me/theorems/fa30b590-30ad-5372-a0e7-09aebebf0e23
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 163
-- statement:
--   File 163 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_BlockClose`: S4-Lefschetz, L3f3b: the alternating trace of `γ⁻¹ ∘ F^m` as a sum of block counts
--   * `S4.Def_RP_Lefschetz_ZFin3`: S4-Lefschetz, L6z (3): `Z¹(π₁^geo, Λ[Gf])` and `Z¹(π₁^geo ∩ I_s, Λ[Gf])` are finite
--   * `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
--   * `S4.Def_RP_EtOrth_CntA`: S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_40.hex_fe.Def_RPLib_FX_Lisse2D_162

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 163

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_BlockClose`: S4-Lefschetz, L3f3b: the alternating trace of `γ⁻¹ ∘ F^m` as a sum of block counts
* `S4.Def_RP_Lefschetz_ZFin3`: S4-Lefschetz, L6z (3): `Z¹(π₁^geo, Λ[Gf])` and `Z¹(π₁^geo ∩ I_s, Λ[Gf])` are finite
* `S4.Def_RP_Lefschetz_PDiv4`: S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds
* `S4.Def_RP_EtOrth_CntA`: S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_BlockClose =====
section

/-!
# S4-Lefschetz, L3f3b: the alternating trace of `γ⁻¹ ∘ F^m` as a sum of block counts

`exists_blockCover'`: `exists_blockCover` together with the description `range thetaE = blkH π g ζ hζ` of the
block cover (needed for the point count, L5).

`euler_eq_sum_cover`: `Σ_i (-1)^i Tr(ρPC γ⁻¹ ∘ frobPC^m | PC^i) = Σ_{ω fixed} cnt ω`, where for every block `ω` fixed
by `ω ↦ π(φ⁻¹^m) ω γ`, `cnt ω = #(R_E →ₐ[k'_E] k'_E)` for a block cover `E` of `ω` (all its data exposed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation

section BlockClose

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- **L3 closure**: the alternating trace of `γ⁻¹ ∘ F^m` on the perfect complex is the sum, over the blocks `ω`
fixed by `ω ↦ π(φ⁻¹^m) ω γ`, of `cnt ω = #(R_E →ₐ[k'_E] k'_E)` for a block cover `E` of `ω`. -/
def euler_eq_sum_cover (l n : ℕ) [Fact l.Prime] (hn : 0 < n) {N : ℕ} [NeZero N] (hN : N = l ^ n)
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
    (γ : Gf) {m : ℕ} (hm : 0 < m) :
    ∃ cnt : Blk ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) → ℕ,
      (∀ ω, blkShift ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) (π (φ⁻¹ ^ m)) γ
          (map_mem_normalizer π (φ⁻¹ ^ m)) ω = ω →
        ∃ (a : Gf) (c0 : Pi1 (Rfin Fq K) K) (E : IntermediateField K (AlgebraicClosure K))
          (hE : E ≤ maxUnram Fq[X] K) (_ : FiniteDimensional K E) (_ : Algebra.IsSeparable K E)
          (σ : Pi1 (Rfin (Kc Fq E) E) E),
          blk ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) a = ω ∧
          c0 ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq) ∧ π (c0⁻¹ * φ⁻¹ ^ m) = a * γ⁻¹ * a⁻¹ ∧
          Fintype.card (Kc Fq E) = Fintype.card Fq ^ m ∧ thetaE Fq K E hE σ = (c0⁻¹ * φ⁻¹ ^ m)⁻¹ ∧
          IsFrobLift (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) σ ∧
          (∃ (Nζ : ℕ) (_ : NeZero Nζ) (ζ : maxUnram (Rfin Fq K) K) (hζ : IsPrimitiveRoot ζ Nζ),
            Nζ = (Fintype.card Fq ^ m) ^ Fintype.card Gf - 1 ∧
            ∀ τ, τ ∈ (thetaE Fq K E hE).range ↔ τ ∈ blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ) ∧
          cnt ω = Nat.card (Rfin (Kc Fq E) E →ₐ[Kc Fq E] Kc Fq E)) ∧
      ∑ i ∈ Finset.range (2 + 1), (-1 : ZMod N) ^ i *
          LinearMap.trace (ZMod N) _
            (ρPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i γ⁻¹ ∘ₗ
              frobPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
                (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) i ^ m) =
        ∑ ω ∈ Finset.univ.filter (fun ω => blkShift ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π)
            (π (φ⁻¹ ^ m)) γ (map_mem_normalizer π (φ⁻¹ ^ m)) ω = ω), (cnt ω : ZMod N) := by
  have key : ∀ ω, blkShift ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) (π (φ⁻¹ ^ m)) γ
      (map_mem_normalizer π (φ⁻¹ ^ m)) ω = ω →
    ∃ c : ℕ, (∃ (a : Gf) (c0 : Pi1 (Rfin Fq K) K) (E : IntermediateField K (AlgebraicClosure K))
          (hE : E ≤ maxUnram Fq[X] K) (_ : FiniteDimensional K E) (_ : Algebra.IsSeparable K E)
          (σ : Pi1 (Rfin (Kc Fq E) E) E),
          blk ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) a = ω ∧
          c0 ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq) ∧ π (c0⁻¹ * φ⁻¹ ^ m) = a * γ⁻¹ * a⁻¹ ∧
          Fintype.card (Kc Fq E) = Fintype.card Fq ^ m ∧ thetaE Fq K E hE σ = (c0⁻¹ * φ⁻¹ ^ m)⁻¹ ∧
          IsFrobLift (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) σ ∧
          (∃ (Nζ : ℕ) (_ : NeZero Nζ) (ζ : maxUnram (Rfin Fq K) K) (hζ : IsPrimitiveRoot ζ Nζ),
            Nζ = (Fintype.card Fq ^ m) ^ Fintype.card Gf - 1 ∧
            ∀ τ, τ ∈ (thetaE Fq K E hE).range ↔ τ ∈ blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ) ∧
          c = Nat.card (Rfin (Kc Fq E) E →ₐ[Kc Fq E] Kc Fq E)) ∧
      ∑ i ∈ Finset.range (2 + 1), (-1 : ZMod N) ^ i *
        LinearMap.trace (ZMod N) _
          (PB (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia ω i *
            (ρPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i γ⁻¹ ∘ₗ
              frobPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
                (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) i ^ m)) =
        (c : ZMod N) := by
    intro ω hω
    have hsurj := blk_surjective ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) ω
    obtain ⟨a, rfl⟩ := hsurj
    have hfix := (blkShift_fixed_iff ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) (π (φ⁻¹ ^ m)) γ
      (map_mem_normalizer π (φ⁻¹ ^ m)) a).1 hω
    have h0 := exists_block_c0 π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) hfix
    obtain ⟨c0, hc0, -, hπg⟩ := h0
    have h1 := exists_blockCover' Fq K hq he hφ π hπ hm hc0
    obtain ⟨E, hE, hfd, hsep, σ, hcard, hσ, hσF, hHΓ, hζ⟩ := h1
    have hb := block_count Fq K hq he l n hn hN hlq π hπ Hr hTW γ a m E hE σ hcard hc0 hσ hσF hHΓ hπg
    exact ⟨_, ⟨a, c0, E, hE, hfd, hsep, σ, rfl, hc0, hπg, hcard, hσ, hσF, hζ, rfl⟩, hb⟩
  let cnt : Blk ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) → ℕ := fun ω =>
    if hω : blkShift ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) (π (φ⁻¹ ^ m)) γ
      (map_mem_normalizer π (φ⁻¹ ^ m)) ω = ω then (key ω hω).choose else 0
  have hc : ∀ ω (hω : blkShift ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) (π (φ⁻¹ ^ m)) γ
      (map_mem_normalizer π (φ⁻¹ ^ m)) ω = ω), cnt ω = (key ω hω).choose := fun ω hω => dif_pos hω
  have hEu := euler_eq_sum_fixed (Λ := ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
      (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) γ m
  refine ⟨cnt, fun ω hω => ?_, hEu.trans (Finset.sum_congr rfl fun ω hω => ?_)⟩
  · have hs := (key ω hω).choose_spec.1
    rw [hc ω hω]
    exact hs
  · have hω' := (Finset.mem_filter.1 hω).2
    exact (key ω hω').choose_spec.2.trans (congrArg Nat.cast (hc ω hω').symm)

end BlockClose

end

end Lefschetz
end RamanujanPetersson


end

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
/-- `Hom_lc(π₁^geo ∩ range thetaE, ℤ/l^n)` is finite (pull back to the cover `E` over its constant field). -/
theorem finite_homLC_cover (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Algebra.IsSeparable K E] (hE : E ≤ maxUnram Fq[X] K)
    (l n : ℕ) [Fact l.Prime] {N : ℕ} [NeZero N] (hN : N = l ^ n) (hlq : ¬ l ∣ Fintype.card Fq)
    (Kk : Subgroup (Pi1 (Rfin Fq K) K))
    (hKk : ∀ g, g ∈ Kk ↔ g ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq) ∧ g ∈ (thetaE Fq K E hE).range) :
    Finite (HomLC Kk (ZMod N)) := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  obtain ⟨e', he', hqE⟩ := card_Kc Fq E p
  have := finite_bdryS (Fq := Kc Fq E) (F := E) hqE he'
  let := Fintype.ofFinite (BdryS (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) (Rinf (Kc Fq E) E))
  let : DecidableEq (BdryS (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) (Rinf (Kc Fq E) E)) :=
    Classical.decEq _
  have hF := finite_homLC_geo (Fq := Kc Fq E) (F := E) (constField_eq_bot Fq E) hqE he' l n hN
    (hlq_Kc Fq K E l hlq)
  have hmem : ∀ σ : pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)), thetaE Fq K E hE σ ∈ Kk := fun σ =>
    (hKk _).2 ⟨(thetaE_mem_pi1geo_iff Fq K E hE σ).2 σ.2, MonoidHom.mem_range.2 ⟨σ, rfl⟩⟩
  let ι : pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) → Kk := fun σ => ⟨thetaE Fq K E hE σ, hmem σ⟩
  have hιc : Continuous ι := ((thetaE_continuous Fq K E hE).comp continuous_subtype_val).subtype_mk _
  have hιm : ∀ a b, ι (a * b) = ι a * ι b := fun a b =>
    Subtype.ext (map_mul (thetaE Fq K E hE) (a : Pi1 (Rfin (Kc Fq E) E) E) (b : Pi1 (Rfin (Kc Fq E) E) E))
  have hιs : Function.Surjective ι := by
    intro g
    obtain ⟨hg1, hg2⟩ := (hKk g).1 g.2
    obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.1 hg2
    have hσg : σ ∈ pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) := by
      rw [← thetaE_mem_pi1geo_iff Fq K E hE σ, hσ]
      exact hg1
    exact ⟨⟨σ, hσg⟩, Subtype.ext hσ⟩
  refine Finite.of_injective (fun f : HomLC Kk (ZMod N) =>
    (⟨f.1 ∘ ι, f.2.1.comp_continuous hιc, fun a b => by
      show f.1 (ι (a * b)) = f.1 (ι a) + f.1 (ι b)
      rw [hιm]
      exact f.2.2 _ _⟩ : HomLC (pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E))) (ZMod N)))
    fun f1 f2 h => ?_
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨σ, rfl⟩ := hιs g
  exact congrFun (congrArg Subtype.val h) σ

end Cover

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv4 =====
section

/-!
# S4-Lefschetz, L6e (4): the divisibility hypothesis `PicDivU` holds

`picDivU`: for `K` a function field over `𝔽_q` with full constant field and `l ∤ q`, `CdOne.PicDivU (Rfin Fq K) K p l`:
every divisor `D` on the finite places of a finite `M ⊆ K_U` becomes `l`-divisible up to `div a` at some constant level
`M ⊔ constLevel K p m`. Proof: view `M` as a function field over its constant field `k'` (`PDiv3`), apply
`exists_base_fin_div` (`Pic⁰(X̄_M)` is `l`-divisible, a degree-one place at infinity absorbs the degree) and transport
places and valuations along `eBase`, `eLev`, `levEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer CdOne

section GenA

end GenA

section PicU

end PicU

section PicU2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

set_option maxHeartbeats 1600000 in
/-- **`PicDivU` holds** for a function field with full constant field and `l ∤ q`. -/
theorem picDivU (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) : PicDivU (Rfin Fq K) K p l := by
  intro M hMfin hMU _ _ D hD
  haveI : Algebra.IsSeparable K M := isSeparable_of_le_maxUnram (Rfin Fq K) K M hMU
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  obtain ⟨e', he', hqM⟩ := card_Kc Fq M p
  classical
  have hτ : Function.Injective (fun u : HeightOneSpectrum (Rfin (Kc Fq M) M) =>
      HeightOneSpectrum.comap (eBaseG Fq K M : IC (Rfin Fq K) M →+* Rfin (Kc Fq M) M)
        (eBaseG Fq K M).surjective u) := by
    intro u1 u2 h12
    apply HeightOneSpectrum.ext
    exact Ideal.comap_injective_of_surjective _ (eBaseG Fq K M).surjective (congrArg HeightOneSpectrum.asIdeal h12)
  let D0 : HeightOneSpectrum (Rfin (Kc Fq M) M) →₀ ℤ := Finsupp.ofSupportFinite
    (fun u => D (HeightOneSpectrum.comap (eBaseG Fq K M : IC (Rfin Fq K) M →+* Rfin (Kc Fq M) M)
      (eBaseG Fq K M).surjective u)) (hD.preimage hτ.injOn)
  have hD0 : ∀ u, D0 u = D (HeightOneSpectrum.comap (eBaseG Fq K M : IC (Rfin Fq K) M →+*
      Rfin (Kc Fq M) M) (eBaseG Fq K M).surjective u) := fun u => rfl
  obtain ⟨j, z, f, hf, hdiv⟩ := exists_base_fin_div (Kc Fq M) M (AlgebraicClosure K) (constField_eq_bot Fq M) l
    (hlq_Kc Fq K M l hlq) 1 (Finsupp.sumElim D0 0)
  have hn : 0 < e' * lev j := Nat.mul_pos he' (NeZero.pos _)
  refine ⟨e' * lev j, hn, levEquiv Fq K M hqM (lev j) hn f, fun h0 => hf ((levEquiv Fq K M hqM (lev j) hn).injective
    (h0.trans (map_zero _).symm)), fun w => ?_⟩
  have h1 := hdiv (HeightOneSpectrum.comap (eLevG Fq K M hqM (lev j) hn : Rfin (Lc (Kc Fq M) (AlgebraicClosure K) (lev j))
    (Fc (Kc Fq M) M (AlgebraicClosure K) (lev j)) →+* IC (Rfin Fq K) (M ⊔ constLevel K p (e' * lev j)))
    (eLevG Fq K M hqM (lev j) hn).surjective w)
  have hval := valuation_comap_equiv (eLevG Fq K M hqM (lev j) hn) (levEquiv Fq K M hqM (lev j) hn)
    (algebraMap_eLevG Fq K M hqM (lev j) hn) w f
  rw [PicDescent.contract, Sum.map_inl, Finsupp.sumElim_inl, hD0, Finsupp.add_apply, Finsupp.smul_apply, div_apply,
    Place.ord_inl, Places.ord, hval] at h1
  rw [underI_eq_contFin Fq K M hqM (lev j) hn w, h1]
  rw [neg_add_cancel_right, nsmul_eq_mul, pow_one]
  exact Dvd.intro _ rfl

end PicU2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtOrth_CntA =====
section

/-!
# S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module

For the Artin-Schreier cover of `f` with `π₁^geo ↠ Gal(M_f/K)` and `ψ : 𝔽_q → Λ` with `ψ a - 1` a unit:
**`asRepW`** (`g ↦ ψ(val g)` acting by scalars on a `Λ`-module `W`), **`subsingleton_h2c_asRepW`** (`H²_c = 0`),
**`cx1_surjective_asRepW`** (the cone differential is onto: `H2K ≅ H²_c = 0` by `h2Equiv_lisse`) and
**`card_h1c_asRepW_l`** (`|H¹_c| = |W|^(N-1)` for `W` killed by `l`, from `finrank_h1c_as`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a PerfectCx

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- The cone differential `d¹` of the scalar AS character is onto (`H2K ≅ H²_c = 0`). -/
theorem cx1_surjective_asRepW {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e)
    (he : 0 < e)
    [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    [DecidableEq (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))]
    {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N)
    (hgeo : (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq f) = ⊤)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) {Λ : Type} [CommRing Λ] [Finite Λ] (n : ℕ)
    (hΛ : ((l ^ n : ℕ) : Λ) = 0) (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1))
    (W : Type) [AddCommGroup W] [Module Λ W] [Finite W] :
    Function.Surjective (cx1 ((asRepW Fq f h ψ W).comp (asPi Fq f))
      (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdryInf Fq (RatFunc Fq)).inertia
      (isOpen_ker_asRepW Fq f h ψ W)) := by
  have hl0 : (l : RatFunc Fq) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := RatFunc Fq) hq he hlq 1
    rwa [pow_one] at h1
  haveI : Nonempty (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    nonempty_bdry (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl)
  obtain ⟨E, -⟩ := h2Equiv_lisse hq he hl0 n (picDivU Fq (RatFunc Fq) l hlq) (picDivX Fq (RatFunc Fq) l hlq n)
    (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl) hΛ ((asRepW Fq f h ψ W).comp (asPi Fq f))
    (isOpen_ker_asRepW Fq f h ψ W)
  haveI := subsingleton_h2c_asRepW Fq f h hgeo ψ hψ W
  exact cx1_surjective_of_h2K _ E.toEquiv.subsingleton

end AS

end RamanujanPetersson.EtOrth

end

end


