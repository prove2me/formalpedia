-- Prove2me | Definitions.hex_3e.hex_3e.Def_RPLib_FX_Lisse2D_086
-- name    : RPLib_FX_Lisse2D_086
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:01:14.08788+00:00
-- url     : https://prove2.me/theorems/3e3ee4ae-6cd5-5980-b33f-6ca232fcb3db
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 086
-- statement:
--   File 086 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
--   * `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
--   * `S4.Def_RP_JacLaw_GenWit`: S4-JacLaw, file O9h (G5 GenWit): a witness point for the law data
--   * `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
--   * `S4.Def_RP_JacFrob_Tan`: S4-JacFrob, part Tan: **`dπ_J = 1`**
--   * `S4.Def_RP_Cone_ResGlob`: S4-PD (4), E4B part 5c: the global residue theorem
--   * `S4.Def_RP_EtCompact_RelA1m`: S4-EtCompact, O9c assembly A6c0 (RelA1m): `α₁` lands in `⊕ M^{I_b}`
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtOrth_AsGeoT`: S4-EtOrth, part 14 (COUNT, C5): `π₁^geo` surjects onto `Gal(M_f/K)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_d5.hex_7b.Def_RPLib_FX_Lisse2D_082
import Definitions.hex_00.hex_d2.Def_RPLib_FX_Lisse2D_083
import Definitions.hex_19.hex_d7.Def_RPLib_FX_Lisse2D_084

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 086

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
* `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
* `S4.Def_RP_JacLaw_GenWit`: S4-JacLaw, file O9h (G5 GenWit): a witness point for the law data
* `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
* `S4.Def_RP_JacFrob_Tan`: S4-JacFrob, part Tan: **`dπ_J = 1`**
* `S4.Def_RP_Cone_ResGlob`: S4-PD (4), E4B part 5c: the global residue theorem
* `S4.Def_RP_EtCompact_RelA1m`: S4-EtCompact, O9c assembly A6c0 (RelA1m): `α₁` lands in `⊕ M^{I_b}`
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtOrth_AsGeoT`: S4-EtOrth, part 14 (COUNT, C5): `π₁^geo` surjects onto `Gal(M_f/K)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CP4a_BdryInf =====
section

/-!
# S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`

For the chart `Rinf` at infinity of a function field `F/𝔽_q`, with `𝔽_{q^m} ⊆ K_U` for all `m` (`hζc`):
* `good_inf`: residue rings of boundary primes are finite of `q`-power order.
* `card_fix_inf`: `#{s | τ^m s = s} = #Hom_{𝔽_q}(Rinf, 𝔽_{q^m})` for the true boundary permutation `τ` of `φ⁻¹`.
* `numPoints_eq_add_fix`: `N_m = #U(𝔽_{q^m}) + #{s | τ^m s = s}`, `#U(L) := #Hom_{𝔽_q}(Rfin, L)`, `[L : 𝔽_q] = m`.
* `lefschetz_count`: `Tr(F^m | H²_c) - Tr(F^m | H¹_c) = #U(𝔽_{q^m})` in `ℤ/l^n` (Core B as a hypothesis).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section BdryInf

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable {N : ℕ} [NeZero N] {S : Type} (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc hDB in
/-- **`N_m = #U(L) + #{s | τ^m s = s}`** with `#U(L) := #Hom_{𝔽_q}(Rfin, L)` for any finite `L`, `[L : 𝔽_q] = m`. -/
theorem numPoints_eq_add_fix {φ : Pi1 (Rfin Fq F) F} (hφ : IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ)
    [Fintype S] [DecidableEq S] (m : ℕ) (hm : 0 < m) (L : Type) [Field L] [Algebra Fq L] [Finite L]
    (hL : Module.finrank Fq L = m) :
    numPoints Fq F m = Nat.card (Rfin Fq F →ₐ[Fq] L) +
      (Finset.univ.filter fun s => (trueTau D φ⁻¹)^[m] s = s).card := by
  obtain ⟨z, hz⟩ := exists_prim_level hq hζc m hm
  have hfin := finrank_levelField hm hz
  have hc := card_levelField hm hz
  have : Finite (levelField Fq (maxUnram (Rfin Fq F) F) m) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ Fintype.card_ne_zero)
  rw [card_fix_inf hq he D hDB hζc hφ m hm,
    card_algHom_Rfin_congr L (levelField Fq (maxUnram (Rfin Fq F) F) m) (hL.trans hfin.symm)]
  have h := numPoints_eq_card_algHom Fq F (levelField Fq (maxUnram (Rfin Fq F) F) m)
  rw [hfin] at h
  exact h

end BdryInf

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacLaw_Inst =====
section

/-!
# S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`

* `nestK v : T[1/w][1/v] → T[1/(w·num v)]` (`numA v`), `nestK_base`; `nestC f`, `tgtW f` read `v` off the type of `f`.
* `TT K S := S ⊗[K] S` with `iLg`, `iRg`: every `S`-instance through `CommRing S` (the path of `PreChunk K S`;
  a tensor product elaborated directly at `S_g` takes Subalgebra instances and its defeq checks time out).
* `LawData`: `mOutL rOutL lOutL`, `mU rU lU`, `ωm μm ωr ρr ωl lal`, bases `mB rB lB`.
  Base lemmas are in `Def_RP_JacLaw_InstBase`, the point relations in `Def_RP_JacLaw_InstL`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Nest

end Nest

section NestC

end NestC

section TT

end TT

section Inst

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- `S_g ⊗ S_g`. -/
abbrev T0 : Type u := TT K (SymRing K (Places.Rfin K F) (genusFK K F))

variable (K F) in
/-- `S_g → S_g ⊗ S_g`, first factor. -/
noncomputable abbrev iL : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T0 K F := iLg K _

variable (K F) in
/-- `S_g → S_g ⊗ S_g`, second factor. -/
noncomputable abbrev iR : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] T0 K F := iRg K _

namespace LawData

end LawData

end Inst

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_GenWit =====
section

/-!
# S4-JacLaw, file O9h (G5 GenWit): a witness point for the law data

* `wit_mu_gen`: the point set of `m(a,b)` at a point of the `mOut` target, from the two `m`-roles (any `T`).
* `pair_iL`, `pair_iR`; `wit_m`, `wit_mu`, `wit_r`, `wit_l`: the four steps at `T0 = S_g ⊗ S_g`.
* **`exists_lawData_wit`**: `∃ L : LawData K F, ∃ x, x (phiS L.μm L.ωr) ≠ 0 ∧ x (psiS L.μm L.ωl) ≠ 0`
  (the hypothesis `hw` of `LawData.toPre` / `LawData.chunk`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section GenWit

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

section Gen

end Gen

theorem pair_iL (y y' : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] K) : (pair y y').comp (iL K F) = y :=
  pair_incL y y'

theorem pair_iR (y y' : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] K) : (pair y y').comp (iR K F) = y' :=
  pair_incR y y'

end GenWit

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_ThetaSquare_PlusJ =====
section

/-!
# Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula

For `g` points `a_i` of `Rfin` and a slot `i0`, `plusR = plusMap inclR a i0 : Sym^g Rfin → R1`; with `h = plusR(u0)`
and `R2 = R1[1/h]` it induces **`lawMapPlus : LawRing → R2`**, whose `K`-points have class
`[P] + [E] - [Θ]` (`psiJ_lawMapPlus`), `P` the point of `Rfin` under `x`, `E = Σ_{i ≠ i0} a_i` (`plusE`).
Also: the center of a `K`-point `y` of `R1` restricted to `B_{c0}` is the finite place of `y|Rfin` (`isCenter_R1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.RR

universe u

section PlusJ

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

variable [IsAlgClosed K]

/-- **Centers on `R1`**: the center of `y|B_{c0}` is the finite place of `y|Rfin`. -/
theorem isCenter_R1 (y : R1 F c0 →ₐ[K] K) :
    IsCenter (Sum.inl (ptP (y.comp (inclR c0))) : Place K F) (y.comp (inclB c0)) := by
  have hxc : (ptP (y.comp (inclR c0))).valuation F (algebraMap (Rfin K F) F (xcR F c0)) = 1 := by
    refine le_antisymm (HeightOneSpectrum.valuation_le_one (K := F) (ptP (y.comp (inclR c0))) _) (not_lt.1 fun hlt => ?_)
    rw [HeightOneSpectrum.valuation_lt_one_iff_mem (K := F), mem_ptP] at hlt
    exact inclR_xcR_ne c0 y hlt
  have key : ∀ b : Bc F c0, ∃ n : ℕ, ∃ w : Rfin K F, placeVal (Sum.inl (ptP (y.comp (inclR c0))) : Place K F) (b : F) =
      (ptP (y.comp (inclR c0))).valuation F (algebraMap (Rfin K F) F w) ∧ (y.comp (inclR c0) w = 0 ↔ y.comp (inclB c0) b = 0) := by
    intro b
    obtain ⟨n, w, hw⟩ := exists_sub_pow_mul_rfin c0 b.2
    refine ⟨n, w, ?_, ?_⟩
    · rw [placeVal_inl]
      change _ = (ptP (y.comp (inclR c0))).valuation F (w : F)
      rw [hw, map_mul, map_pow, ← coe_xcR]
      change _ = (ptP (y.comp (inclR c0))).valuation F (algebraMap (Rfin K F) F (xcR F c0)) ^ n * _
      rw [hxc, one_pow, one_mul]
    · have e : inclR c0 w = inclR c0 (xcR F c0) ^ n * inclB c0 b := by
        apply Subtype.ext
        push_cast
        rw [coe_inclR, coe_inclR, coe_inclB, hw, coe_xcR]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, e, map_mul, map_pow, mul_eq_zero,
        or_iff_right (pow_ne_zero n (inclR_xcR_ne c0 y))]
  refine ⟨fun b => ?_, fun b => ?_⟩
  · obtain ⟨n, w, h1, -⟩ := key b
    rw [h1]
    exact HeightOneSpectrum.valuation_le_one (K := F) (ptP (y.comp (inclR c0))) _
  · obtain ⟨n, w, h1, h2⟩ := key b
    rw [h1, HeightOneSpectrum.valuation_lt_one_iff_mem (K := F), mem_ptP, h2]

end PlusJ

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_JacFrob_Tan =====
section

/-!
# S4-JacFrob, part Tan: **`dπ_J = 1`**

`Φ_S = symMap Φ_R` with `Φ_R b = (σ⁻¹ b)^q`, so every element of `Φ_S(S_g)` is a `q`-th power (`PhiS_pow_root`) and
every `K[ε]`-point of `D(Φ_S u0)` kills its `ε`-part (`snd_PhiS`, `q = 0` in `k-bar`). Hence `π_J` is constant on
tangent vectors: **`dφ_piJ : dφ π_J = 1`** (the hypothesis `hπ` of `IsogDegB.dφ_polyEnd`, `polyEnd_separable`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Gen

end Gen

section Tan

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- Every element of `Φ_S(S_g)` is a `q`-th power. -/
theorem PhiS_pow_root (n : ℕ) [Fact (ringChar Fq).Prime] [CharP (kbar Fq Ω) (ringChar Fq)]
    (hq : Fintype.card Fq = ringChar Fq ^ n)
    (s : SymRing (kbar Fq Ω) (Places.Rfin (kbar Fq Ω) (Fbar Fq F Ω)) (genusFK (kbar Fq Ω) (Fbar Fq F Ω))) :
    ∃ y, PhiS Fq F Ω hk (genusFK (kbar Fq Ω) (Fbar Fq F Ω)) s = y ^ ringChar Fq ^ n :=
  symMap_pow_root (ringChar Fq) n (PhiR Fq F Ω hk)
    (fun b => ⟨(sigRfin Fq F Ω hk).symm b, by rw [PhiR_eq_pow, hq]⟩) s

end Tan

end RamanujanPetersson.JacFrob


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
/-- **Global residue theorem with tame generators**: the generators `τ t` of `exists_norm_tau` (with their
characters `θ t`) can be chosen with `Σ_t χ(τ t) = 0` for every locally constant hom `χ : Γ_H → ℤ/N`. -/
theorem exists_norm_tau_sum {N : ℕ} [NeZero N] (hN : IsUnit (N : Places.Rinf Fq F))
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
    (hJ : ∀ t σ, σ ∈ J t ↔ σ ∈ (Qt t).inertia (Pi1 (Places.Rfin Fq F) F) ∧
      ∀ y : maxUnram (Places.Rfin Fq F) F, (y : AlgebraicClosure F) ∈ M → σ y = y)
    (d : T → ℕ) (hd0 : ∀ t, 0 < d t)
    (hNA : ∀ t, IsUnit ((N * d t : ℕ) : Places.Rfin Fq F))
    (hNR : ∀ t, IsUnit ((N * d t : ℕ) : Places.Rinf Fq F))
    (ζ : T → maxUnram (Places.Rfin Fq F) F) (hζ : ∀ t, IsPrimitiveRoot (ζ t) (N * d t))
    (hζI : ∀ t, ∀ σ ∈ (Qt t).inertia (Pi1 (Places.Rfin Fq F) F), σ (ζ t) = ζ t)
    (x : T → HeightOneSpectrum (Places.Rinf Fq F))
    (hx : ∀ t, (x t).asIdeal =
      (Qt t).comap (algebraMap (Places.Rinf Fq F) (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))))
    (a : T → Places.Rfin Fq F)
    (ha : ∀ t, 1 < (x t).valuation F (algebraMap (Places.Rfin Fq F) F (a t)))
    (kk : T → ℕ)
    (hd : ∀ t, ∀ σ ∈ (Qt t).inertia (Pi1 (Places.Rfin Fq F) F), σ ^ (p ^ kk t * d t) ∈ J t) :
    ∃ k₀, 0 < k₀ ∧ ∃ τ : ∀ t, J t,
      (∀ t, TauProp (Qt t) (J t) N (τ t)) ∧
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
  exact exists_tau_sum_eq_zero hq he hζc hN hζN hζNg hM hMU Qt hQt hcover hdisj Γ hΓ J hJΓ
    (fun t σ hσ => (hJ t σ).1 hσ)
    (fun t τ => TauProp (Qt t) (J t) N τ)
    (htau_norm he hζN (fun σ hσ => hζNg σ (by rw [hq]; exact hσ)) hM hMU Qt hQt J hJ d hd0 hNA hNR ζ hζ hζI
      x hx a ha kk hd)

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelA1m =====
section

/-!
# S4-EtCompact, O9c assembly A6c0 (RelA1m): `α₁` lands in `⊕ M^{I_b}`

* `alpha1_mem`: `(sp_b (bdStkIso (z_b 1)))_b ∈ bdryInv`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- `(sp_b (bdStkIso (z_b 1)))_b ∈ ⊕_b M^{I_b}`. -/
theorem alpha1_mem (z : H Λ (bdQ j G) 0) :
    (fun b : Bd j => (spHom' j b.1 (bd_closed j b) G).hom ((bdStkIso j G b.1 b.2).hom.hom (h0Eval Λ (bdQ j G) b.1 z))) ∈
      CurveCoh.bdryInv (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  fun b g hg => by
    beta_reduce
    rw [← stalkEquivInert'_val j b.1 (bd_closed j b) K G hG]
    exact (stalkEquivInert' j b.1 (bd_closed j b) K G hG _).2 g hg

end RamanujanPetersson.EtCompact.RelDat

end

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
  (hE : E ≤ maxUnram Fq[X] K)

/-- Step 4 of `thetaE_val`: `theta` at the inner element. -/
theorem thetaE_val_t (σ : Pi1 (Rfin (Kc Fq E) E) E) (x : maxUnram (Rfin Fq K) K) :
    ((theta Fq[X] K E hE (pi1CongrEquiv (maxUnram_rfin_Kc Fq E) σ)
        ((IntermediateField.equivOfEq (maxUnram_rfin Fq K).symm).symm x) : maxUnram Fq[X] K) :
          AlgebraicClosure K) =
      ιE K E ((pi1CongrEquiv (maxUnram_rfin_Kc Fq E) σ ((jE Fq[X] K E hE).symm
        (eExt hE ((IntermediateField.equivOfEq (maxUnram_rfin Fq K).symm).symm x))) : maxUnram Fq[X] E) :
          AlgebraicClosure E) :=
  theta_val Fq[X] K E hE _ _

/-! ### The chart of `E` over `∞` -/

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem exists_gamInf (s : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :
    ∃ γ : pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq),
      primeA1 p Fq k FK = ((γ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)))⁻¹ • (bdryInf Fq (RatFunc Fq)).P s := by
  obtain ⟨s0, g, hg, h⟩ := (bdryInf Fq (RatFunc Fq)).cover _ (isBdryPrime_primeA1 p Fq k FK)
  obtain rfl : s0 = s := (bdryS_subsingleton_A1 p Fq).elim _ _
  exact ⟨⟨g, hg⟩⁻¹, by rw [Subgroup.coe_inv, inv_inv]; exact h⟩

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtOrth_AsGeoT =====
section

/-!
# S4-EtOrth, part 14 (COUNT, C5): `π₁^geo` surjects onto `Gal(M_f/K)`

Along `rA1 = phiG : π₁(k[X]) → π₁^geo(R_fin)` (`k` algebraically closed, algebraic over `𝔽_q`) the Artin-Schreier
value is preserved: **`asVal_rA1`** `asVal_R(f)(rA1 σ) = asVal_{k[X]}(f)(σ)`. With part 12 (`asVal_surjective`) this
gives **`geo_top`**: `π₁^geo(R_fin).map (asPi f) = ⊤` for `deg f = N ≥ 1`, `(N, q) = 1`, and **`geo_top'`** (with
`k = 𝔽̄_q`, no `k` in the statement), the hypothesis `hgeo` of `finrank_h1c_as`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section T

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] [Algebra Fq FK] [IsScalarTower Fq k[X] FK]

/-- **The AS value along `rA1`**. -/
theorem asVal_rA1 (f0 : Fq[X]) (fR : Rfin Fq (RatFunc Fq))
    (hf : algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) fR = algebraMap Fq[X] (RatFunc Fq) f0) (σ : Pi1 k[X] FK) :
    asVal Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) fR (rA1 p Fq k FK σ) =
      asVal Fq k[X] FK (f0.map (algebraMap Fq k)) σ := by
  set y := asRootU Fq k[X] FK (f0.map (algebraMap Fq k))
  have hy : y ^ Fintype.card Fq = y - algebraMap k[X] (maxUnram k[X] FK) (f0.map (algebraMap Fq k)) := by
    apply Subtype.ext
    push_cast
    rw [coe_asRootU, root_pow_card Fq k[X] FK (asRoot_mem Fq k[X] FK _)]
    rfl
  have hx : ((iotaR p Fq k FK y : MF Fq) : AlgebraicClosure (RatFunc Fq)) ∈
      (asPoly Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) fR).rootSet (AlgebraicClosure (RatFunc Fq)) := by
    apply mem_rootSet_of_pow_card
    have h1 := congrArg (fun z => ((iotaR p Fq k FK z : MF Fq) : AlgebraicClosure (RatFunc Fq))) hy
    simp only [map_pow, map_sub] at h1
    push_cast at h1
    rw [h1, iotaR_f, ← hf]
    congr 1
  apply (algebraMap Fq (AlgebraicClosure (RatFunc Fq))).injective
  rw [asVal_eq_of_root Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) fR (rA1 p Fq k FK σ) hx, ← hrA1, smul_asRootU,
    map_add]
  push_cast
  rw [iotaR_cU]
  ring

end T

end RamanujanPetersson.EtOrth

end

end


