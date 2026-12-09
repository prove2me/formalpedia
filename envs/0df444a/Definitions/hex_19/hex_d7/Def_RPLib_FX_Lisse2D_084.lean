-- Prove2me | Definitions.hex_19.hex_d7.Def_RPLib_FX_Lisse2D_084
-- name    : RPLib_FX_Lisse2D_084
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:54:47.645909+00:00
-- url     : https://prove2.me/theorems/19d719c7-6124-56a0-8abc-51b30da1b446
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 084
-- statement:
--   File 084 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_Cone_ResSum`: S4-PD (4), E4B part 4: the residue theorem at a level
--   * `S4.Def_RP_Cone_ResGlob`: S4-PD (4), E4B part 5c: the global residue theorem
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_RinfKc`: S4-Lefschetz L4b part 2: the rings `R_fin`, `R_∞` do not see the constant field
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_GOS_B_PlKc`: S4-GOS-B, part PlKc: a function field over `𝔽_q` and over its full constant field `k_E` (O6d glue)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_bc.hex_91.Def_RPLib_FX_Lisse2D_080
import Definitions.hex_65.hex_08.Def_RPLib_FX_Lisse2D_081

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 084

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_Cone_ResSum`: S4-PD (4), E4B part 4: the residue theorem at a level
* `S4.Def_RP_Cone_ResGlob`: S4-PD (4), E4B part 5c: the global residue theorem
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_RinfKc`: S4-Lefschetz L4b part 2: the rings `R_fin`, `R_∞` do not see the constant field
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_GOS_B_PlKc`: S4-GOS-B, part PlKc: a function field over `𝔽_q` and over its full constant field `k_E` (O6d glue)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_UnrTower =====
section

/-!
# S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure

`IsUnramifiedSub A K L` asks that the inertia groups of `Gal(L/K)` on the integral closure of `A` in `L` vanish.
If `R → S → K` is a tower with `S` integral over `R`, the integral closures of `R` and `S` in `L` are the same
subring of `L` (as `Gal(L/K)`-rings), so `unramSet S K = unramSet R K` and `maxUnram S K = maxUnram R K`.
Applications: `maxUnram (Rfin 𝔽_q F) F = maxUnram 𝔽_q[X] F`, and for a covering function field `E` with full
constant field `k'` (L4a) `maxUnram (Rfin k' E) E = maxUnram 𝔽_q[X] E` (`k'[X]` is integral over `𝔽_q[X]`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism -/

section InertiaTransport

end InertiaTransport

/-! ### Integral towers `R → S → K` give the same `K_U` -/

section Tower

end Tower

/-! ### Applications: `Rfin`, and `k'[X]` over `𝔽_q[X]` -/

section Apps

variable (Fq : Type) [Field Fq] [Fintype Fq]

variable [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

theorem algPolyPoly_apply (p : Fq[X]) :
    @algebraMap Fq[X] (Kc Fq E)[X] _ _ (algPolyPoly Fq E) p = p.map (algebraMap Fq (Kc Fq E)) := rfl

theorem isScalarTower_polyPoly :
    @IsScalarTower Fq[X] (Kc Fq E)[X] E (algPolyPoly Fq E).toSMul _ _ := by
  letI := algPolyPoly Fq E
  refine IsScalarTower.of_algebraMap_eq fun p => ?_
  rw [algPolyPoly_apply, algebraMap_polyKc, algebraMap_poly_eq_aeval, aeval_map_algebraMap]

theorem isScalarTower_Fq_polyPoly :
    @IsScalarTower Fq Fq[X] (Kc Fq E)[X] _ (algPolyPoly Fq E).toSMul _ := by
  letI := algPolyPoly Fq E
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  rw [algPolyPoly_apply, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, Polynomial.map_C]
  rfl

theorem isIntegral_polyPoly :
    @Algebra.IsIntegral Fq[X] (Kc Fq E)[X] _ _ (algPolyPoly Fq E) := by
  letI := algPolyPoly Fq E
  have := isScalarTower_Fq_polyPoly Fq E
  refine ⟨fun q => ?_⟩
  induction q using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    refine IsIntegral.mul ?_ (IsIntegral.pow ?_ n)
    · have hc : IsIntegral Fq (algebraMap (Kc Fq E) (Kc Fq E)[X] c) :=
        (Algebra.IsIntegral.isIntegral (R := Fq) c).algebraMap
      rw [Polynomial.algebraMap_eq] at hc
      exact hc.tower_top
    · have hX : (X : (Kc Fq E)[X]) = algebraMap Fq[X] (Kc Fq E)[X] X := by
        rw [algPolyPoly_apply, Polynomial.map_X]
      rw [hX]
      exact isIntegral_algebraMap

/-- `K_U` of `E` over its full constant field equals `K_U` over `𝔽_q[X]`. -/
theorem maxUnram_rfin_Kc :
    maxUnram (FunctionField.ringOfIntegers (Kc Fq E) E) E = maxUnram Fq[X] E := by
  letI := algPolyPoly Fq E
  have := isScalarTower_polyPoly Fq E
  have := isIntegral_polyPoly Fq E
  have : Algebra.IsIntegral (Kc Fq E)[X] (FunctionField.ringOfIntegers (Kc Fq E) E) :=
    integralClosure.AlgebraIsIntegral
  rw [maxUnram_eq_tower (Kc Fq E)[X] (FunctionField.ringOfIntegers (Kc Fq E) E) E]
  exact maxUnram_eq_tower Fq[X] (Kc Fq E)[X] E

end Apps

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResSum =====
section

/-!
# S4-PD (4), E4B part 4: the residue theorem at a level

* `comap_inclU_ne_bot`, `exists_bdry_comap_eq` (any chart): boundary primes of the pro-chart restrict to nonzero
  primes of `B_L`, and every nonzero prime of `B_L` is such a restriction (lying over).
* `eq_of_comap_eq_reps`, `exists_rep_comap_eq` (any chart): for representatives `Q t` of the
  `π₁^geo ∩ Gal(K_U/L)`-orbits of boundary primes, `t ↦ Q t ∩ B_L` is injective (when `L ⊇ K(𝔽_{p^k})` and
  `y ^ (p^k) ≡ y` at the boundary of `L`) and onto the nonzero primes of `B_L`.
* `dvd_sum_reps` (S3 chart, `R0 = O_∞`): if every boundary residue field of `L` has `q^m` elements and
  `L ⊇ F(𝔽_{q^m})`, then for `α ∈ K_U` with `α ^ N = b ∈ L`, `N ∣ Σ_t v_t(b)` over the representatives.
* `sum_reps_eq_zero`: the same for any `χ` with `χ(τ_t) = v_t(b) mod N` (normalised tame generators).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section Chart

end Chart

section Level

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Places.Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc in
/-- **Residue theorem for normalised tame generators**: under the hypotheses of `dvd_sum_reps`, any `χ` with
`χ(τ_t) = v_t(b) mod N` at every representative satisfies `Σ_t χ(τ_t) = 0`. -/
theorem sum_reps_eq_zero {L : IntermediateField F (AlgebraicClosure F)} (hLU : L ≤ maxUnram (Places.Rfin Fq F) F)
    (hL : L ∈ unramSet (Places.Rfin Fq F) F) [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [IsDedekindDomain (integralClosure (Places.Rfin Fq F) L)]
    [IsFractionRing (integralClosure (Places.Rfin Fq F) L) L]
    [IsDedekindDomain (integralClosure (Places.Rinf Fq F) L)]
    [IsFractionRing (integralClosure (Places.Rinf Fq F) L) L]
    {m : ℕ} (hm : 0 < m) (hC : constLevel F p (e * m) ≤ L)
    (hdi : ∀ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) L),
      Nat.card (integralClosure (Places.Rinf Fq F) L ⧸ w.asIdeal) = Fintype.card Fq ^ m)
    {T : Type} [Fintype T] (Qt : T → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
    (hQt : ∀ t, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (Qt t))
    (hcover : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q → ∃ t,
      ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
        g ∈ (IntermediateField.restrict hLU).fixingSubgroup ∧ Q = g • Qt t)
    (hdisj : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hLU).fixingSubgroup → Qt t' = g • Qt t → t = t')
    (v : T → HeightOneSpectrum (integralClosure (Places.Rinf Fq F) L))
    (hv : ∀ t, (v t).asIdeal = (Qt t).comap (inclU (Places.Rinf Fq F) hLU))
    {N : ℕ} {α : AlgebraicClosure F} (hαU : α ∈ maxUnram (Places.Rfin Fq F) F) {b : L} (hb : b ≠ 0)
    (hα : α ^ N = (b : AlgebraicClosure F)) (c : T → ZMod N)
    (hc : ∀ t, c t = ((WithZero.log ((v t).valuation L b) : ℤ) : ZMod N)) :
    ∑ t, c t = 0 := by
  have h := dvd_sum_reps hq he hζc hLU hL hm hC hdi Qt hQt hcover hdisj v hv hαU hb hα
  simp_rw [hc]
  rw [← Int.cast_sum]
  exact (CharP.intCast_eq_zero_iff (ZMod N) N _).2 h

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResGlob =====
section

/-!
# S4-PD (4), E4B part 5c: the global residue theorem

S3 setting (`F / 𝔽_q`, chart `(Rfin, F, Rinf)`), a finite level `M ≤ K_U` and representatives `Q t` of the
`Γ_H := π₁^geo ∩ Gal(K_U/M)`-orbits of boundary primes; `J t` is the inertia of `Q t` fixing `M`.

* `exists_tau_sum_eq_zero`: from one normalised generator per constant level (`htau`) there are `k₀ > 0` and
  generators `τ t ∈ J t`, normalised at every level `M ⊔ K(𝔽_{p^(e k)})` with `k₀ ∣ k`, such that
  `Σ_t χ(τ t) = 0` for EVERY locally constant additive `χ : Γ_H → ℤ/N` (global residue theorem).
* `htau_norm` (any chart): the level-wise hypothesis `htau` from `exists_norm_tau`.
* `exists_norm_tau_sum`: the same with the tame generators of `exists_norm_tau` and their characters `θ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

section Chart

end Chart

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Places.Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Global residue theorem** (S3 chart): generators `τ t` of the inertia groups `J t`, normalised at all constant
levels `M ⊔ K(𝔽_{p^(e k)})` (`k₀ ∣ k`), with `Σ_t χ(τ t) = 0` for every locally constant hom `χ : Γ_H → ℤ/N`. -/
theorem exists_tau_sum_eq_zero {N : ℕ} [NeZero N] (hN : IsUnit (N : Places.Rinf Fq F))
    {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    (hζNg : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq), σ ζN = ζN)
    {M : IntermediateField F (AlgebraicClosure F)} (hM : M ∈ unramSet (Places.Rfin Fq F) F)
    (hMU : M ≤ maxUnram (Places.Rfin Fq F) F)
    {T : Type} [Fintype T] (Qt : T → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
    (hQt : ∀ t, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (Qt t))
    (hcover : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q → ∃ t,
      ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
        g ∈ (IntermediateField.restrict hMU).fixingSubgroup ∧ Q = g • Qt t)
    (hdisj : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hMU).fixingSubgroup → Qt t' = g • Qt t → t = t')
    (Γ : Subgroup (Pi1 (Places.Rfin Fq F) F))
    (hΓ : ∀ σ, σ ∈ Γ ↔ σ ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ∧
      σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (J : T → Subgroup (Pi1 (Places.Rfin Fq F) F)) (hJΓ : ∀ t, J t ≤ Γ)
    (hJ : ∀ t, ∀ σ ∈ J t, σ ∈ (Qt t).inertia (Pi1 (Places.Rfin Fq F) F) ∧
      ∀ y : maxUnram (Places.Rfin Fq F) F, (y : AlgebraicClosure F) ∈ M → σ y = y)
    (P : ∀ t, J t → Prop)
    (htau : ∀ k, 0 < k → ∀ (hLU : M ⊔ constLevel F p (e * k) ≤ maxUnram (Places.Rfin Fq F) F)
      [IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))]
      [IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))
        ↥(M ⊔ constLevel F p (e * k))]
      (t : T) (v : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))),
      v.asIdeal = (Qt t).comap (inclU (Places.Rinf Fq F) hLU) →
      ∃ τ : J t, P t τ ∧ ∀ (α : (maxUnram (Places.Rfin Fq F) F)ˣ) (b : ↥(M ⊔ constLevel F p (e * k))),
        (α : maxUnram (Places.Rfin Fq F) F) ^ N = IntermediateField.inclusion hLU b →
        kchar hζN (Γ := J t) α τ =
          ((WithZero.log (v.valuation ↥(M ⊔ constLevel F p (e * k)) b) : ℤ) : ZMod N)) :
    ∃ k₀, 0 < k₀ ∧ ∃ τ : ∀ t, J t, (∀ t, P t (τ t)) ∧
      (∀ k, 0 < k → k₀ ∣ k → ∀ (hLU : M ⊔ constLevel F p (e * k) ≤ maxUnram (Places.Rfin Fq F) F)
        [IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))]
        [IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))
          ↥(M ⊔ constLevel F p (e * k))]
        (t : T) (v : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))),
        v.asIdeal = (Qt t).comap (inclU (Places.Rinf Fq F) hLU) →
        ∀ (α : (maxUnram (Places.Rfin Fq F) F)ˣ) (b : ↥(M ⊔ constLevel F p (e * k))),
          (α : maxUnram (Places.Rfin Fq F) F) ^ N = IntermediateField.inclusion hLU b →
          kchar hζN (Γ := J t) α (τ t) =
            ((WithZero.log (v.valuation ↥(M ⊔ constLevel F p (e * k)) b) : ℤ) : ZMod N)) ∧
      ∀ χ : Γ → ZMod N, IsLocallyConstant χ → (∀ σ σ', χ (σ * σ') = χ σ + χ σ') →
        ∑ t, χ ⟨τ t, hJΓ t (τ t).2⟩ = 0 := by
  have := hasFiniteQuotients_of_finiteQuot (S := Places.Rinf Fq F)
  obtain ⟨k₀, hk₀, τ, hP, hnorm⟩ := exists_stable_tau he hN hζN hM Qt hQt J hJ P htau
  refine ⟨k₀, hk₀, τ, hP, hnorm, fun χ hχc hχ => ?_⟩
  -- the character is Kummer, with radicand in a constant level
  have hζΓ : ∀ σ ∈ Γ, σ ζN = ζN := fun σ hσ => hζNg σ ((hΓ σ).1 hσ).1
  obtain ⟨α, hαr, hαχ⟩ := exists_kchar_eq hζN hζΓ χ hχc hχ
  have hfixx : ∀ σ ∈ pi1geo (Places.Rfin Fq F) F (p ^ e),
      σ ∈ (IntermediateField.restrict hMU).fixingSubgroup →
      σ ((α : maxUnram (Places.Rfin Fq F) F) ^ N) = (α : maxUnram (Places.Rfin Fq F) F) ^ N := by
    intro σ hσg hσM
    exact (mem_rad _ _ α).1 hαr σ ((hΓ σ).2 ⟨by rw [hq]; exact hσg, hσM⟩)
  obtain ⟨k1, hk1, hx1⟩ := exists_sup_constLevel_of_fixed he hMU hfixx
  -- one level `L = M ⊔ K(𝔽_{p^(e m)})` with `k₀ ∣ m`, `k1 ∣ m` and exact boundary residue degrees
  have hFDM : FiniteDimensional F M := hM.1
  have : IsGalois F M := hM.2.1
  obtain ⟨m0, hm0, hpow⟩ := exists_bdry_pow Fq M
  obtain ⟨m, hm_def⟩ : ∃ m, m = m0 * (k₀ * k1) := ⟨_, rfl⟩
  have hm : 0 < m := hm_def ▸ Nat.mul_pos hm0 (Nat.mul_pos hk₀ hk1)
  have hdvd0 : k₀ ∣ m := ⟨m0 * k1, by rw [hm_def]; ring⟩
  have hdvd1 : k1 ∣ m := ⟨m0 * k₀, by rw [hm_def]; ring⟩
  have hLM : M ⊔ constLevel F p (e * m) ∈ unramSet (Places.Rfin Fq F) F :=
    sup_mem_unramSet (Places.Rfin Fq F) F hM (constLevel_mem_unramSet (Places.Rfin Fq F) (Nat.mul_pos he hm))
  have hLU : M ⊔ constLevel F p (e * m) ≤ maxUnram (Places.Rfin Fq F) F := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hLM
  have hCU : constLevel F p (e * m) ≤ maxUnram (Places.Rfin Fq F) F := le_sup_right.trans hLU
  have hFDL : FiniteDimensional F ↥(M ⊔ constLevel F p (e * m)) := hLM.1
  have : IsGalois F ↥(M ⊔ constLevel F p (e * m)) := hLM.2.1
  have hDedI : IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))) :=
    integralClosure.isDedekindDomain (A := Places.Rinf Fq F) (K := F) (L := ↥(M ⊔ constLevel F p (e * m)))
  have hFracI : IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m)))
      ↥(M ⊔ constLevel F p (e * m)) :=
    integralClosure.isFractionRing_of_finite_extension (A := Places.Rinf Fq F) F _
  have hDedF : IsDedekindDomain (integralClosure (Places.Rfin Fq F) ↥(M ⊔ constLevel F p (e * m))) :=
    integralClosure.isDedekindDomain (A := Places.Rfin Fq F) (K := F) (L := ↥(M ⊔ constLevel F p (e * m)))
  have hFracF : IsFractionRing (integralClosure (Places.Rfin Fq F) ↥(M ⊔ constLevel F p (e * m)))
      ↥(M ⊔ constLevel F p (e * m)) :=
    integralClosure.isFractionRing_of_finite_extension (A := Places.Rfin Fq F) F _
  have hres : ∀ w : Ideal (integralClosure (Places.Rinf Fq F) M), w.IsPrime → w ≠ ⊥ →
      ∀ y : integralClosure (Places.Rinf Fq F) M, y ^ (Fintype.card Fq ^ m) - y ∈ w := by
    intro w hw hw0 y
    rw [hm_def]
    exact hpow w hw hw0 _ y
  have hdi : ∀ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))),
      Nat.card (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m)) ⧸ w.asIdeal) =
        Fintype.card Fq ^ m :=
    fun w => card_bdry_sup hq he hζc hMU hm hres hCU w
  -- the orbit representatives for `Γ_H` are representatives for `π₁^geo ∩ Gal(K_U/L)`
  have hgC : ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hCU).fixingSubgroup := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact fixed_of_mem_constLevel he (Nat.mul_pos he hm) ((IntermediateField.mem_restrict hCU _).1 hy) g
      (by rw [← hq]; exact hg)
  have hcoverL : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q → ∃ t,
      ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
        g ∈ (IntermediateField.restrict hLU).fixingSubgroup ∧ Q = g • Qt t := by
    intro Q hQ
    obtain ⟨t, g, hg, hgM, hQg⟩ := hcover Q hQ
    exact ⟨t, g, hg, mem_fix_sup hMU hCU hgM (hgC g hg), hQg⟩
  have hdisjL : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hLU).fixingSubgroup → Qt t' = g • Qt t → t = t' :=
    fun t t' g hg hgL h => hdisj t t' g hg (mem_fix_of_le hMU (le_sup_left.trans (le_fixF hLU hgL))) h
  -- the radicand as an element of `L`
  have hxL : (((α : maxUnram (Places.Rfin Fq F) F) ^ N : maxUnram (Places.Rfin Fq F) F) :
      AlgebraicClosure F) ∈ M ⊔ constLevel F p (e * m) :=
    sup_le_sup_left (constLevel_le_of_dvd (Nat.mul_pos he hm) (Nat.mul_dvd_mul_left e hdvd1)) M hx1
  let b : ↥(M ⊔ constLevel F p (e * m)) := ⟨_, hxL⟩
  have hαb : ((α : maxUnram (Places.Rfin Fq F) F) : AlgebraicClosure F) ^ N = (b : AlgebraicClosure F) :=
    (map_pow (maxUnram (Places.Rfin Fq F) F).val _ N).symm
  have hb : b ≠ 0 := by
    intro h
    have h2 : ((b : ↥(M ⊔ constLevel F p (e * m))) : AlgebraicClosure F) = 0 := by simp [h]
    rw [← hαb] at h2
    have h3 : ((α : maxUnram (Places.Rfin Fq F) F) : AlgebraicClosure F) = 0 :=
      (pow_eq_zero_iff (NeZero.ne N)).1 h2
    exact Units.ne_zero α (by exact_mod_cast h3)
  -- the places under the representatives, built along the S3 instance path (`bdryPlace` uses the generic one)
  let v : T → HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * m))) := fun t =>
    ⟨(Qt t).comap (inclU (Places.Rinf Fq F) hLU), Ideal.IsPrime.comap _ (hK := (hQt t).1),
      comap_inclU_ne_bot hLU (hQt t)⟩
  refine sum_reps_eq_zero hq he hζc hLU hLM hm le_sup_right hdi Qt hQt hcoverL hdisjL
    v (fun t => rfl) (α : maxUnram (Places.Rfin Fq F) F).2 hb hαb
    (fun t => χ ⟨τ t, hJΓ t (τ t).2⟩) ?_
  intro t
  rw [← hαχ ⟨τ t, hJΓ t (τ t).2⟩]
  exact @hnorm m hm hdvd0 hLU hDedI hFracI t (v t) rfl α b (Subtype.ext rfl)

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

end Pow

/-! ### `theta` -/

section Theta

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

end Congr

/-! ### The full constant field -/

section KcPi1

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

/-- `π₁` of `E` over its full constant field `k'` is `π₁` over `𝔽_q[X]`. -/
def pi1Kc : Pi1 (Rfin (Kc Fq E) E) E ≃ₜ* Pi1 Fq[X] E := pi1Congr (maxUnram_rfin_Kc Fq E)

/-- `π₁^geo` at level `#k'` over `k'` is `π₁^geo` at level `q` over `𝔽_q[X]`. -/
theorem pi1Kc_mem_pi1geo_iff (σ : Pi1 (Rfin (Kc Fq E) E) E) :
    pi1Kc Fq E σ ∈ pi1geo Fq[X] E (Fintype.card Fq) ↔
      σ ∈ pi1geo (Rfin (Kc Fq E) E) E (Fintype.card (Kc Fq E)) := by
  rw [card_Kc_eq_pow Fq E, pi1geo_pow (Rfin (Kc Fq E) E) E (Fintype.card Fq) (finrank_Kc_pos Fq E)]
  exact pi1Congr_mem_pi1geo_iff (maxUnram_rfin_Kc Fq E) (Fintype.card Fq) σ

theorem pi1Kc_isFrobLift_iff (q : ℕ) (σ : Pi1 (Rfin (Kc Fq E) E) E) :
    IsFrobLift Fq[X] E q (pi1Kc Fq E σ) ↔ IsFrobLift (Rfin (Kc Fq E) E) E q σ :=
  pi1Congr_isFrobLift_iff (maxUnram_rfin_Kc Fq E) q σ

end KcPi1

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_RinfKc =====
section

/-!
# S4-Lefschetz L4b part 2: the rings `R_fin`, `R_∞` do not see the constant field

For a function field `E` over `𝔽_q` (S3-Places coordinates) with full constant field `k' = Kc 𝔽_q E`:
* `O_∞(𝔽_q) → O_∞(k')` is an integral ring extension (`algOinfOinf`, `isIntegral_Oinf_Oinf`), compatible with every
  `𝔽_q(X) → k'(X) → L` tower;
* hence `IsIntegral O_∞(k') x ↔ IsIntegral O_∞(𝔽_q) x` and `R_∞(k', E) = R_∞(𝔽_q, E)` as subrings of `E`
  (`rinfKcEquiv`, values `rfl`);
* likewise `IsIntegral k'[X] x ↔ IsIntegral 𝔽_q[X] x` and `R_fin(k', E) = R_fin(𝔽_q, E)` (`rfinKcEquiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped nonZeroDivisors

namespace RamanujanPetersson
namespace Lefschetz

open Places CurveCoh GalCover CP4a

noncomputable section

section RinfKc

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

/-- Integrality over `k'[X]` does not see the constant field either. -/
theorem isIntegral_polyKc_iff (x : E) : IsIntegral (Kc Fq E)[X] x ↔ IsIntegral Fq[X] x := by
  let _ := algPolyPoly Fq E
  have := isScalarTower_polyPoly Fq E
  have := isIntegral_polyPoly Fq E
  exact ⟨fun h => isIntegral_trans x h, fun h => h.tower_top⟩

/-- **`R_fin(k', E) = R_fin(𝔽_q, E)`** (same subring of `E`). -/
def rfinKcEquiv : Rfin (Kc Fq E) E ≃+* Rfin Fq E where
  toFun x := ⟨x.1, (isIntegral_polyKc_iff Fq E x.1).1 x.2⟩
  invFun x := ⟨x.1, (isIntegral_polyKc_iff Fq E x.1).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem rfinKcEquiv_val (x : Rfin (Kc Fq E) E) : ((rfinKcEquiv Fq E x : Rfin Fq E) : E) = (x : E) := rfl

theorem rfinKcEquiv_symm_val (x : Rfin Fq E) :
    (((rfinKcEquiv Fq E).symm x : Rfin (Kc Fq E) E) : E) = (x : E) := rfl

end RinfKc

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ValGen

end ValGen

section EqVal

end EqVal

section CongrVal

end CongrVal

section ChartGen

end ChartGen

section ChartE2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- Step 2 of `thetaE_val`: the inner `pi1CongrEquiv`. -/
theorem thetaE_val_i (σ : Pi1 (Rfin (Kc Fq E) E) E) (w : maxUnram Fq[X] E) :
    ((pi1CongrEquiv (maxUnram_rfin_Kc Fq E) σ w : maxUnram Fq[X] E) : AlgebraicClosure E) =
      ((σ ((IntermediateField.equivOfEq (maxUnram_rfin_Kc Fq E)).symm w) : maxUnram (Rfin (Kc Fq E) E) E) :
        AlgebraicClosure E) :=
  pi1CongrEquiv_val (maxUnram_rfin_Kc Fq E) σ w

/-! ### The chart of `E` over `∞` -/

theorem isIntegral_rinfKc_iff (y : maxUnram (Rfin (Kc Fq E) E) E) :
    IsIntegral (Rinf (Kc Fq E) E) y ↔ IsIntegral (Rinf Fq E) y := by
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq (S := maxUnram (Rfin (Kc Fq E) E) E) (U := maxUnram (Rfin (Kc Fq E) E) E)
      (rinfKcEquiv Fq E).toRingHom (RingHom.id _) (RingHom.ext fun r => Subtype.ext (by
        simp only [RingHom.comp_apply, RingHom.id_apply, algebraMap_rinf_val, algebraMap_rinfKc_val,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, rinfKcEquiv_val])) h
  · intro h
    exact IsIntegral.map_of_comp_eq (S := maxUnram (Rfin (Kc Fq E) E) E) (U := maxUnram (Rfin (Kc Fq E) E) E)
      (rinfKcEquiv Fq E).symm.toRingHom (RingHom.id _) (RingHom.ext fun r => Subtype.ext (by
        simp only [RingHom.comp_apply, RingHom.id_apply, algebraMap_rinf_val, algebraMap_rinfKc_val,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, rinfKcEquiv_symm_val])) h

/-- An element of `K_U(E)` lies in the chart over `∞` iff it is integral over `O_∞(𝔽_q)` in `Ē`. -/
theorem isIntegral_chartE_iff (y : maxUnram (Rfin (Kc Fq E) E) E) :
    IsIntegral (Rinf (Kc Fq E) E) y ↔ IsIntegral (Oinf Fq) (y : AlgebraicClosure E) := by
  have : Algebra.IsIntegral (Oinf Fq) (Rinf Fq E) := ⟨fun r => integralClosure.isIntegral r⟩
  rw [isIntegral_rinfKc_iff, IntermediateField.coe_isIntegral_iff]
  exact ⟨fun h => isIntegral_trans y h, fun h => h.tower_top⟩

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_PlKc =====
section

/-!
# S4-GOS-B, part PlKc: a function field over `𝔽_q` and over its full constant field `k_E` (O6d glue)

`d := [k_E : 𝔽_q]`.
* `plKc`: places over `k_E` ≃ places over `𝔽_q` (`R_fin`, `R_∞` do not see the constant field);
  `ffv_plKc` (same valuations), `deg_plKc` (`deg_{𝔽_q} = d · deg_{k_E}`);
* **`genusF_Kc`**: `g(E/𝔽_q) = d · g(E/k_E)`;
* **`numPoints_Kc`**: `N_m(E/𝔽_q) = [d ∣ m] d N_{m/d}(E/k_E)` (as `dil d`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places Lefschetz RR

section PlKc

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (E : Type) [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

/-- Places of `E` over `k_E` ≃ places over `𝔽_q`. -/
def plKc : Place (Kc Fq E) E ≃ Place Fq E :=
  Equiv.sumCongr (HeightOneSpectrum.equivOfRingEquiv (rfinKcEquiv Fq E))
    (HeightOneSpectrum.equivOfRingEquiv (rinfKcEquiv Fq E))

theorem ffv_plKc (P : Place (Kc Fq E) E) : ffv Fq E (plKc Fq E P) = ffv (Kc Fq E) E P := by
  rcases P with P | P
  · refine Valuation.ext fun x => ?_
    exact valuation_comap_equiv (rfinKcEquiv Fq E).symm (RingEquiv.refl E)
      (fun b => rfinKcEquiv_symm_val Fq E b) P x
  · refine Valuation.ext fun x => ?_
    exact valuation_comap_equiv (rinfKcEquiv Fq E).symm (RingEquiv.refl E)
      (fun b => rinfKcEquiv_symm_val Fq E b) P x

set_option synthInstance.maxHeartbeats 400000 in
theorem deg_plKc (P : Place (Kc Fq E) E) :
    (plKc Fq E P).deg = Module.finrank Fq (Kc Fq E) * P.deg := by
  rcases P with P | P
  · exact deg_equivOfRingEquiv (rfinKcEquiv Fq E) P
  · exact deg_equivOfRingEquiv (rinfKcEquiv Fq E) P

end PlKc

end

end RamanujanPetersson.GOS


end


