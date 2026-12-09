-- Prove2me | Definitions.hex_40.hex_fe.Def_RPLib_FX_Lisse2D_162
-- name    : RPLib_FX_Lisse2D_162
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:29:35.473181+00:00
-- url     : https://prove2.me/theorems/40fe44bc-f541-5be0-8b6d-a420c6d032db
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 162
-- statement:
--   File 162 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_BlockPt2`: S4-Lefschetz, L3f2b (part 2): `block_count`
--   * `S4.Def_RP_Lefschetz_PDiv1c`: S4-Lefschetz, L6e (1c): divisibility of base divisors at a finite constant level
--   * `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
--   * `S4.Def_RP_Lefschetz_PDiv6`: S4-Lefschetz, L6e (6): the divisibility hypothesis `PicDivX` holds
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_2f.hex_83.Def_RPLib_FX_Lisse2D_102
import Definitions.hex_15.hex_8f.Def_RPLib_FX_Lisse2D_161

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 162

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_BlockPt2`: S4-Lefschetz, L3f2b (part 2): `block_count`
* `S4.Def_RP_Lefschetz_PDiv1c`: S4-Lefschetz, L6e (1c): divisibility of base divisors at a finite constant level
* `S4.Def_RP_Lefschetz_ZFin2`: S4-Lefschetz, L6z (2): `Z¹(π₁^geo, ℤ/N)` is finite (full constant field)
* `S4.Def_RP_Lefschetz_PDiv6`: S4-Lefschetz, L6e (6): the divisibility hypothesis `PicDivX` holds
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_BlockPt2 =====
section

/-!
# S4-Lefschetz, L3f2b (part 2): `block_count`

For a block `[a]` fixed by `π(φ⁻¹^m) · γ` with block cover `E` (data of `exists_blockCover`):
`Σ_i (-1)^i Tr(P_[a] ∘ ρPC γ⁻¹ ∘ frobPC^m | PC^i) = #(R_E →ₐ[k'_E] k'_E)`, from `block_euler`, `trace_block_H1`
(part 1) and `lefschetz_cover` at `m = 1`, `L = k'_E`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation
open scoped Pointwise

section BlockPt2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- **One fixed block counts the points of its cover**: `Σ_i (-1)^i Tr(P_[a] ρPC γ⁻¹ frobPC^m | PC^i) =
#(R_E →ₐ[k'_E] k'_E)` for the block cover `E` (data as produced by `exists_blockCover`). -/
def block_count (l n : ℕ) [Fact l.Prime] (hn : 0 < n) {N : ℕ} [NeZero N] (hN : N = l ^ n)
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
    {φ : Pi1 (Rfin Fq K) K}
    (hTW : ∀ s (e : Z1 (regRep (ZMod N) π) (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓
        (bdryInf Fq K).inertia (trueTau (bdryInf Fq K) φ⁻¹ s))),
      (e : ↥(pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia (trueTau (bdryInf Fq K) φ⁻¹ s)) →
          MonoidAlgebra (ZMod N) Gf)
        (conjSub (φ⁻¹ * (trueH (bdryInf Fq K) φ⁻¹ s : Pi1 (Rfin Fq K) K))
          (bdry_mem _ _ _ _ _ (trueCompat (bdryInf Fq K) φ⁻¹) s) (Hr.sg s)) =
        (Fintype.card Fq : ZMod N) •
          (e : ↥(pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia (trueTau (bdryInf Fq K) φ⁻¹ s)) →
            MonoidAlgebra (ZMod N) Gf) (Hr.sg (trueTau (bdryInf Fq K) φ⁻¹ s)))
    (γ a : Gf) (m : ℕ)
    (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram Fq[X] K) [FiniteDimensional K E]
    [Algebra.IsSeparable K E] (σ : Pi1 (Rfin (Kc Fq E) E) E)
    (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m)
    {c0 : Pi1 (Rfin Fq K) K} (hc0 : c0 ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq))
    (hσ : thetaE Fq K E hE σ = (c0⁻¹ * φ⁻¹ ^ m)⁻¹)
    (hσF : IsFrobLift (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) σ)
    (hHΓ : ∀ x ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), x ∈ (thetaE Fq K E hE).range ↔ π x = 1)
    (hπg : π (c0⁻¹ * φ⁻¹ ^ m) = a * γ⁻¹ * a⁻¹) :
    ∑ i ∈ Finset.range (2 + 1), (-1 : ZMod N) ^ i *
        LinearMap.trace (ZMod N) _
          (PB (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
              (blk ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) a) i *
            (ρPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i γ⁻¹ ∘ₗ
              frobPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
                (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) i ^ m)) =
      (Nat.card (Rfin (Kc Fq E) E →ₐ[Kc Fq E] Kc Fq E) : ZMod N) := by
  have hlp : l.Prime := Fact.out
  have : IsLocalRing (ZMod N) := by rw [hN]; exact isLocalRing_zmod_pow l n hlp hn
  have : Nonempty (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K)) := nonempty_bdryS (Fq := Fq) (F := K)
  -- the ambient `G' = H ⊔ Γ`, `H = range thetaE`
  have hHo : IsOpen ((thetaE Fq K E hE).range : Set (Pi1 (Rfin Fq K) K)) := isOpen_range_thetaE Fq K E hE
  have hG'o : IsOpen (((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq) :
      Subgroup (Pi1 (Rfin Fq K) K)) : Set (Pi1 (Rfin Fq K) K)) :=
    Subgroup.isOpen_mono le_sup_left hHo
  have : CompactSpace ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq) :
      Subgroup (Pi1 (Rfin Fq K) K)) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hG'o).isCompact
  have hΓ : pi1geo (Rfin Fq K) K (Fintype.card Fq) ≤
      (thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq) := le_sup_right
  have hH : (thetaE Fq K E hE).range ≤
      (thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq) := le_sup_left
  have hcov' : ∀ x ∈ (thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq),
      ∃ a ∈ (thetaE Fq K E hE).range, ∃ b ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), x = a * b :=
    hcov'_of_le_sup le_rfl
  have hcov : ∀ y ∈ (thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq),
      ∃ c ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), y * c⁻¹ ∈ (thetaE Fq K E hE).range := by
    intro y hy
    obtain ⟨a', ha', b, hb, hab⟩ := hcov' y hy
    exact ⟨b, hb, by rw [hab, mul_inv_cancel_right]; exact ha'⟩
  have hR := exists_cosetReps_E Fq K E hE
  obtain ⟨R⟩ := hR
  have hfree := free_h1cSub Fq K E hE hq he l n hN hlq hΓ hH hcov' R
  have : Module.Free (ZMod N) (H1c (σB ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
        (downH (thetaE Fq K E hE).range ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq)))))
      ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).subgroupOf
        ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq)))
      (fun s => ((bdryInf Fq K).inertia s).subgroupOf
        ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq)))) := hfree.1
  have : Module.Finite (ZMod N) (H1c (σB ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
        (downH (thetaE Fq K E hE).range ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq)))))
      ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).subgroupOf
        ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq)))
      (fun s => ((bdryInf Fq K).inertia s).subgroupOf
        ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq)))) := hfree.2
  have hσB := isOpen_ker_coind_triv (((thetaE Fq K E hE).range).subgroupOf
      ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq)))
    ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
      (downH (thetaE Fq K E hE).range ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq))))
    (fun _ => rfl) (isOpen_sub hHo)
  -- the block factorisation `φ⁻¹^m = c0 g`, `g = thetaE σ⁻¹ ∈ H`
  have hgH : c0⁻¹ * φ⁻¹ ^ m ∈ (thetaE Fq K E hE).range := ⟨σ⁻¹, by rw [map_inv, hσ, inv_inv]⟩
  have hψ : φ⁻¹ ^ m = c0 * (c0⁻¹ * φ⁻¹ ^ m) := by group
  have hmem : φ⁻¹ ^ m ∈ (thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq) := by
    rw [hψ]
    exact Subgroup.mul_mem _ (hΓ hc0) (hH hgH)
  have hI' := bdryCompat_sub hΓ ⟨φ⁻¹ ^ m, hmem⟩ _ _
    (bdryCompat_pow (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
      (trueCompat (bdryInf Fq K) φ⁻¹) m)
  have hEu := block_euler π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
      (downH (thetaE Fq K E hE).range ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq))))
    hπ hσB hΓ hHΓ hcov (fun _ => rfl) a Hr γ φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹)
    (trueCompat (bdryInf Fq K) φ⁻¹) (Fintype.card Fq : ZMod N) (trueTw_hD π (bdryInf Fq K) φ⁻¹)
    (trueTw_ht (bdryInf Fq K) φ⁻¹) hTW m hmem hI' hc0 hgH hψ hπg
  have hH1 := trace_block_H1 Fq K hq he N E hE hΓ hH hmem σ hc0 hσ hI'
  -- `lefschetz_cover` at `m = 1`, `L = k'_E`, and its `H²` term
  have hcv := lefschetz_cover Fq K E hE hq he l n hn hN hlq hΓ hH hcov' σ hσF 1 le_rfl (Kc Fq E)
    (Module.finrank_self _)
  have h2' := trace_frobH2c_ind ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
      (downH (thetaE Fq K E hE).range ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq))))
      (fun _ => rfl) (cosetReps_sub hΓ R) (hcov_sub hΓ hH hcov')
      ((upH hH (rangeElt (thetaE Fq K E hE) σ⁻¹) : ((thetaE Fq K E hE).range).subgroupOf
        ((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq))) :
          ↥((thetaE Fq K E hE).range ⊔ pi1geo (Rfin Fq K) K (Fintype.card Fq)))
      (Fintype.card (Kc Fq E) : ZMod N) 1
  -- (flat edition, P1) elaborate `trace_frobH2c_ind` without the expected type and match it to `trH2Sub` with
  -- reducible transparency: the default-transparency check of the same statement took ~70 s of instance unfolding.
  have h2 : trH2Sub Fq K E hE N hH σ⁻¹ (Fintype.card (Kc Fq E) : ZMod N) 1 =
      (Fintype.card (Kc Fq E) : ZMod N) ^ 1 := by
    unfold trH2Sub
    with_reducible exact h2'
  have hc' : (Fintype.card (Kc Fq E) : ZMod N) ^ 1 = (Fintype.card Fq : ZMod N) ^ m := by
    rw [pow_one, hcard, Nat.cast_pow]
  exact hEu.trans (sub_eq_of_tr hH1 hcv h2 hc')

end BlockPt2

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
/-- **Any base divisor is `l^n`-divisible modulo principal divisors at the finite places** of a finite level. -/
theorem exists_base_fin_div (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (n : ℕ) (D : Divisor Fq F) :
    ∃ j : ℕ, ∃ z : Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)), ∃ f : Fc Fq F Ω (lev j), f ≠ 0 ∧
      ∀ v : IsDedekindDomain.HeightOneSpectrum (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))),
        D (contract (isConstExt_Fc Fq F Ω hk (lev j)) (Sum.inl v)) =
          (l ^ n • z + (Places.div f : Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)))) (Sum.inl v) := by
  obtain ⟨j, hj, z, f, hf, h⟩ := exists_fin_div_level Fq F Ω hk l hlq n 1 (conorm (isConstExt_Fc Fq F Ω hk 1) D)
  have : Fact (1 ∣ lev j) := ⟨one_dvd _⟩
  refine ⟨j, z, f, hf, fun v => ?_⟩
  rw [← h v, conormNN_apply, conorm_apply, contract_Fc_trans]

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
/-- `Hom_lc(π₁^geo, ℤ/l^n)` is finite for a curve with full constant field. -/
theorem finite_homLC_geo [Fintype (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    [DecidableEq (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F))]
    (l n : ℕ) [Fact l.Prime] {N : ℕ} [NeZero N] (hN : N = l ^ n) (hlq : ¬ l ∣ Fintype.card Fq) :
    Finite (HomLC (pi1geo (Rfin Fq F) F (Fintype.card Fq)) (ZMod N)) :=
  finite_homLC_of_Z1 _ (finite_Z1_geo hk hq he l n hN hlq)

end Base

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PDiv6 =====
section

/-!
# S4-Lefschetz, L6e (6): the divisibility hypothesis `PicDivX` holds

`picDivX`: for `K` a function field over `𝔽_q` with full constant field and `l ∤ q`,
`Residue.PicDivX (Rfin Fq K) K (Rinf Fq K) p (l ^ m)` for every `m`: a degree-`0` divisor `D` on the places over `∞`
of a finite `M ⊆ K_U` (all of one residue size) becomes `l^m`-divisible up to `div a` at some constant level, with
`l^m ∣ v(a)` at every finite place. Proof (`exists_D0`): the places over `∞` of `M` all have the same degree `d`, so
`D` extended by `0` is a degree-`0` divisor on `M / k'`; apply `exists_base_div0` (`Pic⁰(X̄_M)` is `l^m`-divisible)
and transport with `dvd_fin_of`, `dvd_inf_of` (PDiv5).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open PicDescent Places Kummer CdOne

section PicX1

end PicX1

section PicX2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **`PicDivX` holds** at every level `l ^ m`, for a function field with full constant field and `l ∤ q`. -/
theorem picDivX (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (m : ℕ) :
    Residue.PicDivX (Rfin Fq K) K (Rinf Fq K) p (l ^ m) := by
  intro M hMfin hMU _ _ r hr D hD hD0
  haveI : Algebra.IsSeparable K M := isSeparable_of_le_maxUnram (Rfin Fq K) K M hMU
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  obtain ⟨e', he', hqM⟩ := card_Kc Fq M p
  obtain ⟨D0, hD0', hdeg1⟩ := exists_D0 Fq K M hr D hD hD0
  obtain ⟨j, z, f, hf, hdiv⟩ := exists_base_div0 (Kc Fq M) M (AlgebraicClosure K) (constField_eq_bot Fq M) l
    (hlq_Kc Fq K M l hlq) m (Finsupp.sumElim 0 D0) hdeg1
  have hn : 0 < e' * lev j := Nat.mul_pos he' (NeZero.pos _)
  refine ⟨e' * lev j, hn, levEquiv Fq K M hqM (lev j) hn f, fun h0 => hf ((levEquiv Fq K M hqM (lev j) hn).injective
    (h0.trans (map_zero _).symm)), fun y => dvd_fin_of Fq K M hqM (lev j) hn (l ^ m) f (fun v => ?_) y,
    fun w => dvd_inf_of Fq K M hqM (lev j) hn (l ^ m) f D (fun v => ?_) w⟩
  · have h1 := hdiv (Sum.inl v)
    rw [PicDescent.contract, Sum.map_inl, Finsupp.sumElim_inl, Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply,
      Finsupp.smul_apply, div_apply, Place.ord_inl, eq_comm, add_eq_zero_iff_eq_neg] at h1
    rw [← dvd_neg, ← h1, nsmul_eq_mul]
    exact Dvd.intro _ rfl
  · have h1 := hdiv (Sum.inr v)
    rw [PicDescent.contract, Sum.map_inr, Finsupp.sumElim_inr, hD0', Finsupp.add_apply, Finsupp.smul_apply,
      div_apply, Place.ord_inr] at h1
    rw [h1, add_sub_cancel_right, nsmul_eq_mul]
    exact Dvd.intro _ rfl

end PicX2

end

end Lefschetz
end RamanujanPetersson


end


