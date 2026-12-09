-- Prove2me | Definitions.hex_4b.hex_2e.Def_RPLib_FX_Lisse2D_059
-- name    : RPLib_FX_Lisse2D_059
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:23:18.212502+00:00
-- url     : https://prove2.me/theorems/4b2e987e-7045-5fa7-a288-12a396c3bae8
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 059
-- statement:
--   File 059 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
--   * `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
--   * `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacLaw_Exact`: S4-JacLaw, file O6a: exact poles from hyperplane conditions
--   * `S4.Def_RP_JacLaw_Add`: S4-JacLaw, file O7: addition `Sym^d × Sym^e → Sym^(d+e)`
--   * `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
--   * `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
--   * `S4.Def_RP_JacComplete_AJGreedy`: The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`
--   * `S4.Def_RP_JacDivisors_G`: S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
--   * `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
--   * `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
--   * `S4.Def_RP_IntersectC_NonDom`: S4-IntersectC, file NonDom: the projection formula (L35, O6)
--   * `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
--   * `S4.Def_RP_JacSymB_Ker2`: S4-JacSymB, file E1: functions vanishing to high order along the fibre lie in `M^2`
--   * `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
--   * `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_ConeEuler`: S4-Lefschetz, L3e2a: Euler characteristic of the cone Frobenius
--   * `S4.Def_RP_Lefschetz_BlockLef`: S4-Lefschetz, L3f1: the Euler characteristic of one fixed block
--   * `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
--   * `S4.Def_RP_Cone_ResAsm2`: S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart
--   * `S4.Def_RP_Lefschetz_ResK`: S4-Lefschetz, L3 (i): the residue hypothesis of the total cone, with its Frobenius twist
--   * `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
--   * `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
--   * `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
--   * `S4.Def_RP_EtOrth_AsDat`: S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`
--   * `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
--   * `S4.Def_RP_GOS_B_Bij`: S4-GOS-B, part Bij: the Frobenius of the perfect complex is bijective
--   * `S4.Def_RP_EtOrth_AsVan`: S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model
--   * `S4.Def_RP_EtOrth_CntA`: S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module
--   * `S4.Def_RP_EtOrth_FreeE`: S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_3b.hex_1e.Def_RPLib_FX_Lisse2D_046
import Definitions.hex_17.hex_d6.Def_RPLib_FX_Lisse2D_047
import Definitions.hex_8d.hex_c4.Def_RPLib_FX_Lisse2D_048
import Definitions.hex_6f.hex_4f.Def_RPLib_FX_Lisse2D_049
import Definitions.hex_a1.hex_72.Def_RPLib_FX_Lisse2D_050
import Definitions.hex_6a.hex_6a.Def_RPLib_FX_Lisse2D_051
import Definitions.hex_98.hex_5c.Def_RPLib_FX_Lisse2D_052
import Definitions.hex_00.hex_5e.Def_RPLib_FX_Lisse2D_053
import Definitions.hex_77.hex_03.Def_RPLib_FX_Lisse2D_054
import Definitions.hex_95.hex_39.Def_RPLib_FX_Lisse2D_055
import Definitions.hex_a2.hex_42.Def_RPLib_FX_Lisse2D_056

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 059

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S4.Def_RP_PicDescent_D1`: S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension
* `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
* `S4.Def_RP_JacRRFam_D`: Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacLaw_Exact`: S4-JacLaw, file O6a: exact poles from hyperplane conditions
* `S4.Def_RP_JacLaw_Add`: S4-JacLaw, file O7: addition `Sym^d × Sym^e → Sym^(d+e)`
* `S4.Def_RP_JacChunkB_Act`: Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`
* `S4.Def_RP_JacChunkB_Grp`: Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`
* `S4.Def_RP_JacComplete_AJGreedy`: The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`
* `S4.Def_RP_JacDivisors_G`: S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
* `S4.Def_RP_IntersectB_Pen4`: S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`
* `S4.Def_RP_IntersectB_Pen5`: S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)
* `S4.Def_RP_IntersectC_NonDom`: S4-IntersectC, file NonDom: the projection formula (L35, O6)
* `S4.Def_RP_ThetaCube_Proj`: S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)
* `S4.Def_RP_JacSymB_Ker2`: S4-JacSymB, file E1: functions vanishing to high order along the fibre lie in `M^2`
* `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
* `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_Lefschetz_PtLift`: S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_ConeEuler`: S4-Lefschetz, L3e2a: Euler characteristic of the cone Frobenius
* `S4.Def_RP_Lefschetz_BlockLef`: S4-Lefschetz, L3f1: the Euler characteristic of one fixed block
* `S4.Def_RP_Lefschetz_AmbSub`: S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`
* `S4.Def_RP_Cone_ResAsm2`: S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart
* `S4.Def_RP_Lefschetz_ResK`: S4-Lefschetz, L3 (i): the residue hypothesis of the total cone, with its Frobenius twist
* `S4.Def_RP_Lefschetz_ClassCount`: S4-Lefschetz L2b: class traces of `F^m` from twisted counts
* `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
* `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
* `S4.Def_RP_EtOrth_AsDat`: S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`
* `S4.Def_RP_EtOrth_GosSw`: S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count
* `S4.Def_RP_GOS_B_Bij`: S4-GOS-B, part Bij: the Frobenius of the perfect complex is bijective
* `S4.Def_RP_EtOrth_AsVan`: S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model
* `S4.Def_RP_EtOrth_CntA`: S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module
* `S4.Def_RP_EtOrth_FreeE`: S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`
-/

set_option autoImplicit false

-- ===== S3.Places_A =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs -/

section CardQuot

end CardQuot

section NormCard

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra Fq S]

variable {S}

variable [FiniteQuot S]

variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

variable [Infinite S]

/-- `#(S ⧸ a) = q ^ (Σ_P cnt_P(a) deg P)`. -/
theorem card_quot_eq_pow {a : S} (ha : a ≠ 0) :
    Nat.card (S ⧸ Ideal.span {a}) = Fintype.card Fq ^
      (∑ P ∈ (finite_cnt ha).toFinset, cnt P a * deg Fq P) := by
  have hI : Ideal.span {a} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rw [← cardHom_apply, ← Ideal.finprod_heightOneSpectrum_factorization hI]
  rw [show cardHom S (∏ᶠ v : HeightOneSpectrum S, v.maxPowDividing (Ideal.span {a})) =
      (cardHom S : Ideal S →* ℕ) (∏ᶠ v : HeightOneSpectrum S, v.maxPowDividing (Ideal.span {a}))
      from rfl, MonoidHom.map_finprod _ (Ideal.hasFiniteMulSupport hI)]
  rw [finprod_eq_prod_of_mulSupport_subset (s := (finite_cnt ha).toFinset)]
  · rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun P _ => ?_
    simp only [MonoidHom.coe_coe, HeightOneSpectrum.maxPowDividing, map_pow, cardHom_apply,
      card_residue_eq Fq P, ← pow_mul, cnt, mul_comm]
  · intro P hP
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h0
    apply hP
    simp [HeightOneSpectrum.maxPowDividing, cnt] at h0 ⊢
    simp [h0]

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S4.Def_RP_PicDescent_D1 =====
section

/-!
# S4-PicDescent, part D1: the Galois action of `Gal(L/Fq)` on a constant field extension

Generic setting of C1 (`F'` with an `F`-basis `c'_j = algebraMap L F' (c j)`, `c` an `Fq`-basis of `L`).
* `fieldEquiv : L ⊗[Fq] F ≃ₐ[L] F'`; `gal τ : F' ≃ₐ[F] F'` acts by `τ ⊗ id`; `galHom` is an injective group hom;
  `gal_algebraMap_L : gal τ l' = (τ l)'`.
* `mem_range_of_forall_gal`: the fixed field of all `gal τ` is `F` (Artin, `[F' : F] = [L : Fq] = #Gal(L/Fq)`).
* On a ring `A' ≃ L ⊗ A` (C1 `tensorEquiv`): `galA' τ` with `algebraMap_galA'`, `galA'Hom`, `toA' : A → A'`,
  `exists_toA'_eq` (fixed elements of `A'` come from `A`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace RamanujanPetersson.PicDescent

section Galois

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))

/-- `τ ⊗ id` on `F'`, as a ring automorphism. -/
noncomputable def galRing (τ : L ≃ₐ[Fq] L) : F' ≃+* F' :=
  ((fieldEquiv hli hsp).toRingEquiv.symm.trans
    (Algebra.TensorProduct.congr τ (AlgEquiv.refl : F ≃ₐ[Fq] F)).toRingEquiv).trans
    (fieldEquiv hli hsp).toRingEquiv

theorem galRing_fieldEquiv (τ : L ≃ₐ[Fq] L) (t : L ⊗[Fq] F) :
    galRing hli hsp τ (fieldEquiv hli hsp t) =
      fieldEquiv hli hsp (Algebra.TensorProduct.congr τ (AlgEquiv.refl : F ≃ₐ[Fq] F) t) := by
  show fieldEquiv hli hsp (Algebra.TensorProduct.congr τ AlgEquiv.refl
    ((fieldEquiv hli hsp).symm (fieldEquiv hli hsp t))) = _
  rw [AlgEquiv.symm_apply_apply]

section Rings

variable {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)

/-- `A → A'`, `a ↦ 1 ⊗ a`. -/
noncomputable def toA' : A →+* A' :=
  (tensorEquiv hA hA' hli hsp hc).toRingHom.comp
    (Algebra.TensorProduct.includeRight : A →ₐ[Fq] L ⊗[Fq] A).toRingHom

end Rings

end Galois

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_Kummer_InfMain =====
section

/-!
# S4-Kummer K5c: parabolic Kummer classes (main theorem)

Generic chart `R0` (Dedekind, fraction field `K`), boundary data `D` whose `B` is "nonzero prime of the pro-chart".
* `forall_dvd_congr_range`: the divisibility condition `N ∣ v(a)` does not depend on the Dedekind model of the integral
  closure of `R0` in `M`.
* `fixed_of_dvd`: `N ∣ v(a)` at all primes over `R0` ⇒ boundary inertia fixing `M` fixes every `N`-th root of `a`.
* `dvd_of_mem_maxUnram`: an `N`-th root of `a` unramified over `R0` ⇒ `N ∣ v(a)` at all primes over `R0`.
* `fixed_of_mem_curveH1par`: a parabolic Kummer class is fixed by the inertia of EVERY boundary prime.
* **`kclass_mem_curveH1par_iff`**: `kclass α ∈ H¹_par ↔ α ∈ maxUnram R0 K ↔ ∀ v over R0, N ∣ v(α ^ N)`.
* Curve instance (`R0 = Rinf`): `isIntegral_iff_mem_Rinf`, `perfect_Rinf`, `Fc_mem_unramSet_inf`, `fixed_of_mem_Fc`,
  **`kclass_mem_curveH1par_iff_ord`** (orders at the infinite places of the constant level `F_m`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

section GenericInf

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] (R0 : Type) [CommRing R0] [IsDedekindDomain R0]
  [Algebra R0 K] [IsFractionRing R0 K]

variable {q N : ℕ} [NeZero N] {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ N)
  (hζΓ : ∀ σ ∈ pi1geo A K q, σ ζ = ζ) {S : Type} (D : BdryData A K q R0 S)

include hζ hζΓ in
/-- **K5c MAIN (generic chart)**: for `α` with `α ^ N = a ∈ M` (`M` a finite level of constants, unramified over `A`
and over `R0`), the Kummer class of `α` is parabolic iff `α` is unramified over `R0` iff `N` divides the valuation of
`a` at every prime of `M` over `R0`. -/
theorem kclass_mem_curveH1par_iff {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e) (hq : q = p ^ e)
    (hlift : BdryLift A K R0) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q)
    {M : IntermediateField K (AlgebraicClosure K)} (hMA : M ∈ unramSet A K) (hMR : M ∈ unramSet R0 K)
    (hperf : ∀ (p : Ideal R0) [p.IsMaximal], PerfectField p.ResidueField) (hN : IsUnit (N : R0))
    (hMfix : ∀ g ∈ pi1geo A K q, ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → g x = x)
    {a : M} (ha : a ≠ 0) {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra B M] [IsFractionRing B M]
    (hB : ∀ x : M, IsIntegral R0 x ↔ x ∈ (algebraMap B M).range)
    {α : (maxUnram A K)ˣ} (hα : α ∈ rad (pi1geo A K q) N)
    (haα : ((α : maxUnram A K) : AlgebraicClosure K) ^ N = a) :
    (kclass hζ hζΓ hα ∈ curveH1par q (triv K (maxUnram A K) N) D ↔
        ((α : maxUnram A K) : AlgebraicClosure K) ∈ maxUnram R0 K) ∧
      (kclass hζ hζΓ hα ∈ curveH1par q (triv K (maxUnram A K) N) D ↔
        ∀ v : HeightOneSpectrum B, (N : ℤ) ∣ WithZero.log (v.valuation M a)) := by
  have h1 : kclass hζ hζΓ hα ∈ curveH1par q (triv K (maxUnram A K) N) D →
      ((α : maxUnram A K) : AlgebraicClosure K) ∈ maxUnram R0 K := fun hpar =>
    mem_maxUnram_of_fixed hlift _ (fixed_of_mem_curveH1par R0 hζ hζΓ D he hq hDB hα hpar)
  have h2 : ((α : maxUnram A K) : AlgebraicClosure K) ∈ maxUnram R0 K →
      ∀ v : HeightOneSpectrum B, (N : ℤ) ∣ WithZero.log (v.valuation M a) := fun hU =>
    dvd_of_mem_maxUnram R0 hMR hperf hB hU haα
  have h3 : (∀ v : HeightOneSpectrum B, (N : ℤ) ∣ WithZero.log (v.valuation M a)) →
      kclass hζ hζΓ hα ∈ curveH1par q (triv K (maxUnram A K) N) D := fun hv => by
    rw [mem_curveH1par_iff hζ hζΓ D hα]
    intro s g hgΓ hgs
    haveI : (D.P s).IsPrime := ((hDB _).1 (D.mem s)).1
    exact fixed_of_dvd R0 hMA hN ha hB hv (P := D.P s) hgs (hMfix g hgΓ) _ haα
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h2 (h1 h), h3⟩⟩

end GenericInf

/-! ## The curve instance: `R0 = Rinf` -/

section GenericC

open PicDescent Places

end GenericC

section InfC

open PicDescent Places

end InfC

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_JacRRFam_D =====
section

/-!
# Places over an arbitrary field, part D: Dedekind domains with finite-dimensional quotients

`FDQ K S`: every `S ⧸ (a)`, `a ≠ 0`, is finite-dimensional over `K`. Then `deg K P = dim_K S/P > 0`,
`ord`, `divS` (Fintype-free copies of S3-Places), and `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). For `Oinf K`: `dim_K Oinf/(y) = -intDegree y` (`finrank_quot_Oinf`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' coe_piInf X_ne_zero' span_piInf_isMaximal residue_bijective piInf_ne_zero)

section Generic

variable (K : Type*) [Field K] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra K S]

variable {K S}

variable {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]

/-- `dim_K S/(a) = Σ_P cnt_P(a) deg P`, in `ℕ∞`. -/
theorem dq_span_eq [FDQ K S] {a : S} (ha : a ≠ 0) :
    dq K (Ideal.span {a}) = ((∑ P ∈ (finite_cnt ha).toFinset, cnt P a * deg K P : ℕ) : ℕ∞) := by
  have hI : Ideal.span {a} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [finprod_eq_prod_of_mulSupport_subset (s := (finite_cnt ha).toFinset)] at hfac
  · conv_lhs => rw [← hfac]
    rw [dq_prod _ _ fun P _ => by
      simp only [HeightOneSpectrum.maxPowDividing]
      rw [← Ideal.zero_eq_bot]; exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact P.ne_bot)]
    push_cast
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [HeightOneSpectrum.maxPowDividing]
    rw [dq_pow P.ne_bot, dq_asIdeal, cnt]
  · intro P hP
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h0
    apply hP
    simp [HeightOneSpectrum.maxPowDividing, cnt] at h0 ⊢
    simp [h0]

end Generic

section OinfDim

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

/-- The order at infinity of a nonzero element of `Oinf` is `-intDegree`. -/
theorem span_eq_pow {y : Oinf K} (hy : y ≠ 0) :
    Ideal.span {y} = Ideal.span {piInf K} ^ (-(y : RatFunc K).intDegree).toNat := by
  set n := (-(y : RatFunc K).intDegree).toNat
  have hy' : (y : RatFunc K) ≠ 0 := fun h => hy (Subtype.ext h)
  have hdeg := (mem_Oinf_iff' K hy').mp y.2
  have hn : (n : ℤ) = -(y : RatFunc K).intDegree := Int.toNat_of_nonneg (by omega)
  have hXn : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow]
  have hu0 : (y : RatFunc K) * RatFunc.X ^ n ≠ 0 := mul_ne_zero hy' (pow_ne_zero _ (X_ne_zero' K))
  have hudeg : ((y : RatFunc K) * RatFunc.X ^ n).intDegree = 0 := by
    rw [RatFunc.intDegree_mul hy' (pow_ne_zero _ (X_ne_zero' K)), hXn]
    omega
  have hu : (y : RatFunc K) * RatFunc.X ^ n ∈ Oinf K := (mem_Oinf_iff' K hu0).mpr hudeg.le
  have hui : ((y : RatFunc K) * RatFunc.X ^ n)⁻¹ ∈ Oinf K :=
    (mem_Oinf_iff' K (inv_ne_zero hu0)).mpr (by rw [RatFunc.intDegree_inv, hudeg]; simp)
  let u : Oinf K := ⟨_, hu⟩
  have h1 : u * ⟨_, hui⟩ = 1 := by
    ext
    show ((y : RatFunc K) * RatFunc.X ^ n) * ((y : RatFunc K) * RatFunc.X ^ n)⁻¹ = 1
    exact mul_inv_cancel₀ hu0
  have hunit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨_, h1⟩
  have hyu : y = u * piInf K ^ n := by
    ext
    simp only [u, MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_piInf]
    rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (X_ne_zero' K)), mul_one]
  rw [hyu, Ideal.span_singleton_pow, Ideal.span_singleton_mul_left_unit hunit]

variable {K}

/-- `dim_K Oinf/(y) = -intDegree y`, in `ℕ∞`. -/
theorem dq_span_Oinf {y : Oinf K} (hy : y ≠ 0) :
    dq K (Ideal.span {y}) = ((-(y : RatFunc K).intDegree).toNat : ℕ∞) := by
  rw [span_eq_pow K hy, dq_pow (span_piInf_ne_bot K), dq_span_piInf, mul_one]

end OinfDim

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacComplete_PlaceF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)

* `placeVal P : Valuation F ℤᵐ⁰` (the valuation of a place), `ord_eq_neg_log`;
* `placeVal_algebraMap` (trivial on `K^×`), `exists_placeVal_unif` (normalized);
* `placeVal_inl_x_le` / `one_lt_placeVal_inr_x`: finite places see `x` as integral, infinite ones as a pole;
* **`placeVal_injective`** and **`exists_placeVal_eq`**: the places of `F` are exactly the normalized discrete
  valuations of `F` trivial on `K^×` (independent of the coordinate `x`);
* **`placeEquiv σ`** for `σ : F ≃ₐ[K] F'` (two function-field structures): a bijection of places with
  `ord_placeEquiv : (placeEquiv σ P).ord (σ f) = P.ord f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Oinf piInf Rfin Rinf span_piInf_isMaximal mem_Oinf_iff')

section PlaceF

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem piInf_mem_comap (Q : HeightOneSpectrum (Rinf K F)) :
    piInf K ∈ Q.asIdeal.comap (algebraMap (Oinf K) (Rinf K F)) := by
  have := Q.isPrime
  have hne : Q.asIdeal.comap (algebraMap (Oinf K) (Rinf K F)) ≠ ⊥ := by
    obtain ⟨y, hyQ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Q.ne_bot
    exact Ideal.comap_ne_bot_of_integral_mem hy0 hyQ (integralClosure.isIntegral y)
  have hmax := Ideal.IsPrime.isMaximal (Ideal.comap_isPrime (algebraMap (Oinf K) (Rinf K F)) Q.asIdeal) hne
  rw [(IsLocalRing.eq_maximalIdeal hmax).trans (IsLocalRing.eq_maximalIdeal (span_piInf_isMaximal K)).symm]
  exact Ideal.subset_span rfl

section Range

end Range

section Equiv

end Equiv

end PlaceF

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacLaw_Exact =====
section

/-!
# S4-JacLaw, file O6a: exact poles from hyperplane conditions

* The places at infinity are finitely many (each contains `1/x`): `Finite` instance.
* `Linf_mono`.
* `exactPole_of_not_mem`: a nonzero `s ∈ L(N P∞) ∩ B` outside every hyperplane `L(N P∞ - P')`
  (`P'` at infinity) has an exact pole of order `N` at `P∞` and no other zero or pole at infinity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.RR

section Exact

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- Every place over `x = ∞` contains `1/x`. -/
theorem piR_mem (P : HeightOneSpectrum (Places.Rinf K F)) : piR K F ∈ P.asIdeal := by
  have := P.isMaximal
  have h1 : (P.asIdeal.comap (algebraMap (Places.Oinf K) (Places.Rinf K F))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P.asIdeal
  have h2 := IsLocalRing.eq_maximalIdeal h1
  have h3 := IsLocalRing.eq_maximalIdeal (Places.span_piInf_isMaximal K)
  have h4 : Places.piInf K ∈ P.asIdeal.comap (algebraMap (Places.Oinf K) (Places.Rinf K F)) := by
    rw [h2, ← h3]; exact Ideal.mem_span_singleton_self _
  exact h4

end Exact

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Add =====
section

/-!
# S4-JacLaw, file O7: addition `Sym^d × Sym^e → Sym^(d+e)`

`addMap : Sym^(d+e)(B) →ₐ Sym^d(B) ⊗ Sym^e(B)` is the `k`-algebra map of the morphism `(A, A') ↦ A + A'`,
built by the morphism criterion `liftPts` (the norm `N(w)` pulls back to `N(w) ⊗ N(w)`). The tensor
product is a f.g. domain (`isDomain_tensor`), so `k`-points determine maps into it. Points: for tuples
`a`, `b` lifting the two factors of a point `x`, `x ∘ addMap = symPt (Fin.append a b)` (`comp_addMap_eq`);
`addMap` is symmetric (`comm_addMap`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym

section Ext

end Ext

section Tensor

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {d e : ℕ}

instance isDomain_symTensor : IsDomain (SymRing k B d ⊗[k] SymRing k B e) :=
  isDomain_tensor (k := k) (B := SymRing k B d) (A := SymRing k B e)

instance finiteType_symTensor : Algebra.FiniteType k (SymRing k B d ⊗[k] SymRing k B e) :=
  Algebra.FiniteType.trans (S := SymRing k B d) inferInstance inferInstance

end Tensor

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacChunkB_Act =====
section

/-!
# Group chunk B1 (unit S4-JacChunkB): the right action `act : G ×_k X ⟶ G`

* `lamT_mul`: for a closed point `q` of `Ω`, `λ_{pr₁ q} λ_{pr₂ q} = λ_{m q}`;
* `act`: glued from the pieces `Ω ⟶ G ×_k X`, `(x, y) ↦ (ι σ x, y)` with value `ι σ (m(x, y))`;
  `PtT (act z) = PtT (pr₁ z) * lamT (pr₂ z)` at closed points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

instance (σ : C.H) : IsOpenImmersion (C.jA σ) := by unfold jA; infer_instance

@[reassoc (attr := simp)]
lemma jA_fst (σ : C.H) : C.jA σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ι C.H σ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma jA_snd (σ : C.H) : C.jA σ ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

lemma jA_fst_apply (σ : C.H) (z : (pullback (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) : Scheme.{u})) :
    pullback.fst (sG C.H) (X ↘ Spec (.of k)) (C.jA σ z) = ι C.H σ (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) z) := congrArg (fun φ => φ z) (C.jA_fst σ)

lemma jA_snd_apply (σ : C.H) (z : (pullback (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) : Scheme.{u})) :
    pullback.snd (sG C.H) (X ↘ Spec (.of k)) (C.jA σ z) = pullback.snd (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) z := congrArg (fun φ => φ z) (C.jA_snd σ)

/-- `ι_eq_iff_mul` with the total `lamT`. -/
lemma ι_eq_iff_mulT (σ τ : C.H) (x : X) (hx : IsClosed {x}) (y : X) (hy : IsClosed {y}) :
    ι C.H σ x = ι C.H τ y ↔ (σ : Bir k X) * C.lamT x = (τ : Bir k X) * C.lamT y := by
  rw [C.lamT_eq x hx, C.lamT_eq y hy]; exact C.ι_eq_iff_mul σ τ x hx y hy

end StrictChunk

instance (H : Subgroup (Bir k X)) : LocallyOfFiniteType (sG H) :=
  (inferInstance : LocallyOfFiniteType (G H ↘ Spec (.of k)))

namespace StrictChunk

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Grp =====
section

/-!
# Group chunk B4 (unit S4-JacChunkB): `G` is a group object over `Spec k`

* `GO := Over.mk (sG H)`; `kval a := PtT (a (closed point))` for a `k`-point `a : 𝟙_ ⟶ GO`;
* `hom_ext_kpt`: maps `B ⟶ GO` out of a reduced `B` locally of finite type agree once they agree on `k`-points;
* `kval_mul`, `kval_inv`, `kval_one'`: the values of `μ`, `ginv`, `η` on `k`-points;
* `grpObj`: `GrpObj GO` with `one := η`, `mul := μ`, `inv := ginv`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology MonoidalCategory CartesianMonoidalCategory

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

lemma isClosed_kpt (a : 𝟙_ (Over (Spec (.of k))) ⟶ C.GO) : IsClosed {a.left (IsLocalRing.closedPoint k)} :=
  isClosed_singleton_apply (𝟙 (Spec (.of k))) (sG C.H) a.left (Over.w a) _ (isClosed_specPt _)

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_AJGreedy =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGreedy`: generic points off a hypersurface of `Sym^n`

* `exists_update_elt`: moving one entry of a tuple, `Q ↦ symPt (update t j Q) u` is a function on `B`.
* **`exists_greedy`**: if `u` does not vanish at some point of `Sym^n`, and good finite sets of candidates
  (`τ : Y ↪ Spec_max B`) can always be extended off any finite set, there is a good injective `n`-tuple `a`
  of candidates with `u(τ ∘ a) ≠ 0` (one point at a time).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacSym RamanujanPetersson.JacLaw

section Greedy

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [Algebra k B] [IsReduced B]
  [Algebra.FiniteType k B]

/-- **Greedy choice**: a good injective tuple of candidates on which `u` does not vanish. -/
theorem exists_greedy {n : ℕ} {Y : Type*} [DecidableEq Y] (τ : Y → (B →ₐ[k] k)) (hτ : Function.Injective τ)
    (hfin : ∀ w : B, w ≠ 0 → {φ : B →ₐ[k] k | φ w = 0}.Finite)
    (Good : Finset Y → Prop) (h0 : Good ∅)
    (hext : ∀ C : Finset Y, Good C → C.card < n → ∀ Bad : Finset Y, ∃ q, q ∉ C ∧ q ∉ Bad ∧ Good (insert q C))
    (u : SymRing k B n) (t0 : Fin n → (B →ₐ[k] k)) (ht0 : symPt t0 u ≠ 0) :
    ∃ a : Fin n → Y, Function.Injective a ∧ Good (Finset.univ.image a) ∧ symPt (τ ∘ a) u ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨Fin.elim0, fun i => i.elim0, ?_, ?_⟩
    · rw [Finset.univ_eq_empty, Finset.image_empty]; exact h0
    · have e : τ ∘ (Fin.elim0 : Fin 0 → Y) = t0 := funext fun i => i.elim0
      rw [e]; exact ht0
  obtain ⟨y0, -, -, -⟩ := hext ∅ h0 (by rw [Finset.card_empty]; exact hn) ∅
  have key : ∀ m ≤ n, ∃ a : Fin n → Y, ∃ t : Fin n → (B →ₐ[k] k), symPt t u ≠ 0 ∧
      (∀ i : Fin n, i.val < m → t i = τ (a i)) ∧ Set.InjOn a {i | i.val < m} ∧
      Good ((Finset.univ.filter fun i : Fin n => i.val < m).image a) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => y0, t0, ht0, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
      have e : (Finset.univ.filter fun i : Fin n => i.val < 0) = ∅ :=
        Finset.filter_false_of_mem fun i _ => Nat.not_lt_zero _
      rw [e, Finset.image_empty]; exact h0
    | succ m ih =>
      intro hm
      obtain ⟨a, t, ht, hat, hinj, hgood⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j.val = m := ⟨⟨m, by omega⟩, rfl⟩
      obtain ⟨C, hC⟩ : ∃ C : Finset Y, C = (Finset.univ.filter fun i : Fin n => i.val < m).image a := ⟨_, rfl⟩
      have hCc : C.card < n := by
        have h1 : C.card ≤ (Finset.univ.filter fun i : Fin n => i.val < m).card := by
          rw [hC]; exact Finset.card_image_le
        have h2 : (Finset.univ.filter fun i : Fin n => i.val < m).card ≤ m := by
          calc _ ≤ (Finset.range m).card := Finset.card_le_card_of_injOn (fun i => i.val)
                (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) (fun i _ i' _ h => Fin.ext h)
            _ = m := Finset.card_range m
        omega
      obtain ⟨w, hw⟩ := exists_update_elt t j u
      have hw0 : (t j) w ≠ 0 := by rw [hw, Function.update_eq_self]; exact ht
      have hwne : w ≠ 0 := fun h => hw0 (by rw [h, map_zero])
      obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset Y, ∀ q, q ∈ Bad ↔ τ q w = 0 :=
        ⟨((hfin w hwne).preimage hτ.injOn).toFinset, fun q => by simp⟩
      obtain ⟨q, hqC, hqB, hgq⟩ := hext C (hC ▸ hgood) hCc Bad
      have hqw : τ q w ≠ 0 := fun h => hqB ((hBad q).2 h)
      have hlt : ∀ i : Fin n, i ≠ j → i.val < m + 1 → i.val < m := fun i hij hi => by
        have : i.val ≠ m := fun h => hij (Fin.ext (h.trans hj.symm))
        omega
      refine ⟨Function.update a j q, Function.update t j (τ q), ?_, ?_, ?_, ?_⟩
      · rw [← hw]; exact hqw
      · intro i hi
        by_cases hij : i = j
        · rw [hij, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hij, Function.update_of_ne hij]
          exact hat i (hlt i hij hi)
      · intro i1 hi1 i2 hi2 h
        simp only [Set.mem_ofPred_eq] at hi1 hi2
        have hmem : ∀ i : Fin n, i ≠ j → i.val < m + 1 → a i ∈ C := fun i hij hi => by
          rw [hC]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt i hij hi⟩)
        by_cases h1 : i1 = j <;> by_cases h2 : i2 = j
        · rw [h1, h2]
        · rw [h1, Function.update_self, Function.update_of_ne h2] at h
          exact absurd (h ▸ hmem i2 h2 hi2) hqC
        · rw [h2, Function.update_self, Function.update_of_ne h1] at h
          exact absurd (h.symm ▸ hmem i1 h1 hi1) hqC
        · rw [Function.update_of_ne h1, Function.update_of_ne h2] at h
          exact hinj (hlt i1 h1 hi1) (hlt i2 h2 hi2) h
      · have e : (Finset.univ.filter fun i : Fin n => i.val < m + 1).image (Function.update a j q) =
            insert q C := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hC]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases hij : i = j
            · left; rw [hij, Function.update_self]
            · right; exact ⟨i, hlt i hij hi, (Function.update_of_ne hij _ _).symm⟩
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact ⟨j, by omega, Function.update_self _ _ _⟩
            · have hij : i ≠ j := fun h => by rw [h] at hi; omega
              exact ⟨i, by omega, Function.update_of_ne hij _ _⟩
        rw [e]; exact hgq
  obtain ⟨a, t, ht, hat, hinj, hgood⟩ := key n le_rfl
  have e1 : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  have e2 : τ ∘ a = t := funext fun i => (hat i i.isLt).symm
  refine ⟨a, fun i1 i2 h => hinj i1.isLt i2.isLt h, ?_, ?_⟩
  · rw [e1] at hgood; exact hgood
  · rw [e2]; exact ht

end Greedy

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacDivisors_G =====
section

/-!
# S4-JacDivisors G (O9: Auslander-Buchsbaum, regular local rings are UFDs)
* `invertible_of_forall_isMaximal`: a nonzero ideal of a domain that is principal near every
  maximal ideal is an invertible module.
* `exists_dvd_of_ufd_localization`: a height-one prime `p` is principal near `Q` when `R_Q` is a UFD.
* `uniqueFactorizationMonoid_of_isRegularLocalRing` (O9).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open CategoryTheory IsLocalRing Ideal

universe u

variable {R : Type u} [CommRing R]

theorem uniqueFactorizationMonoid_aux : ∀ (k : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R = k → UniqueFactorizationMonoid R := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro R _ _ hk
  rw [UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one]
  intro p _ hp1
  have hk0 : (maximalIdeal R).spanFinrank ≠ 0 := by
    intro h0
    have h1 := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
    rw [hp1, ← IsRegularLocalRing.spanFinrank_maximalIdeal, h0] at h1
    exact absurd h1 (by decide)
  obtain ⟨x, hxm, hx2⟩ := exists_mem_maximalIdeal_not_mem_sq hk0
  have hx0 : x ≠ 0 := fun h => hx2 (h ▸ Ideal.zero_mem _)
  have hxp : Prime x := (Ideal.span_singleton_prime hx0).mp (isPrime_span_of_not_mem_sq hxm hx2)
  by_cases hxP : x ∈ p
  · exact ⟨x, p.eq_span_singleton_of_height_eq_one hp1 hxP hxp⟩
  refine p.isPrincipal_of_isPrincipal_localizationAway_of_prime hxp hxP
    (isPrincipal_map_away hx0 hxm p hp1 fun Q _ hxQ => ?_)
  have hQm : Q ≠ maximalIdeal R := fun h => hxQ (h ▸ hxm)
  have hlt : Q.height < ringKrullDim R := lt_of_le_of_ne Ideal.height_le_ringKrullDim_of_isPrime
    fun h => hQm (Ideal.height_eq_ringKrullDim_iff.mp h)
  have := isRegularLocalRing_localization Q
  obtain ⟨k', hk'⟩ := exists_nat_ringKrullDim_eq (R := Localization.AtPrime Q)
  have hkk : k' < k := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q), hk', hk] at hlt
    exact_mod_cast hlt
  exact ih k' hkk _ hk'

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_IntersectB_Pen4 =====
section

/-!
# S4-IntersectB, O9 part 4: the pencil function `f / (f - 1)` and its fibres over `0` and `1`

* `exists_regOpen`: the regular locus of a rational function on an integral scheme, with the
  section it defines there (sheaf gluing).
* `hid_of_res`: an identity of sections on `O ⊓ W` gives the identity on `C ∩ O` used by
  `isPullback_fibre`.
* `appLE_eq_of_local`: a section pulled back along a morphism is computed stalkwise.
* `pencil_chart`: near every point, local equations `u`, `v` of the zeros and poles of `f` with
  `(u - v) (f / (f - 1) - n) = h` for the generator `h` of the fibre over `n ∈ {0, 1}`.
* `isPullback_pencil`: the fibres over `0` and `1` of the graph family of `f / (f - 1)` on `C`
  are the subschemes `effI (div f) ⊔ C` and `effI (-div f) ⊔ C`, provided `C` misses the common
  points of the zero and pole divisors.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors

section Reg

end Reg

section Hid

end Hid

section Pencil

variable {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (C : X.IdealSheafData)

/-- Charts of the pencil: local equations `u`, `v` of the zeros and poles of `f`, the generator
`h` of the fibre over `n ∈ {0, 1}`, the identity `(u - v) (f / (f - 1) - n) = h` in `K(X)`, and
`u - v` a unit at points of the fibre when `C` misses the common points of zeros and poles. -/
theorem pencil_chart (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {f : X.functionField} (hf : f ≠ 0) (hf1 : f ≠ 1) (hfin : (Function.support (div X f)).Finite)
    (J : X.IdealSheafData) (n : ℤ)
    (hJ : J = effI (div X f) ⊔ C ∧ n = 0 ∨ J = effI (-div X f) ⊔ C ∧ n = 1) (x : X) :
    ∃ W : X.affineOpens, ∃ hxW : x ∈ (W : X.Opens), ∃ u v h : Γ(X, W),
      J.ideal W = Ideal.span {h} ⊔ C.ideal W ∧
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W x hxW (u - v)) *
        (f / (f - 1) - n) =
        algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W x hxW h) ∧
      ((∀ y, y ∈ C.support → y ∈ (effI (div X f)).support → y ∉ (effI (-div X f)).support) →
        x ∈ J.support → IsUnit (X.presheaf.germ W x hxW (u - v))) := by
  obtain ⟨W, hxW, u, v, hu, hv, huv⟩ := exists_bridge hufd hf hfin x
  have hP := mem_support_iff_germ (effI (div X f)) hxW hu
  have hN := mem_support_iff_germ (effI (-div X f)) hxW hv
  rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨W, hxW, u, v, u, ?_, ?_, ?_⟩
    · show (effI (div X f)).ideal W ⊔ C.ideal W = _
      rw [hu]
    · simp only [map_sub]
      exact pencil_K hf1 _ huv (by simp)
    · intro hCPN hx
      rw [Scheme.IdealSheafData.support_sup] at hx
      have h1 := hP.mp hx.1
      have h2 : IsUnit (X.presheaf.germ W x hxW v) := not_not.mp (mt hN.mpr (hCPN x hx.2 hx.1))
      rw [map_sub]
      exact isUnit_sub_of_nonunit h1 h2
  · refine ⟨W, hxW, u, v, v, ?_, ?_, ?_⟩
    · show (effI (-div X f)).ideal W ⊔ C.ideal W = _
      rw [hv]
    · simp only [map_sub]
      exact pencil_K hf1 _ huv (by push_cast; ring)
    · intro hCPN hx
      rw [Scheme.IdealSheafData.support_sup] at hx
      have h1 := hN.mp hx.1
      have h2 : IsUnit (X.presheaf.germ W x hxW u) :=
        not_not.mp (mt hP.mpr (fun hp => hCPN x hx.2 hp hx.1))
      rw [map_sub, ← neg_sub]
      exact (isUnit_sub_of_nonunit h1 h2).neg

end Pencil

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectB_Pen5 =====
section

/-!
# S4-IntersectB, file Pen5: the two fibres of the pencil have the same length (L34, B4)

* `mem_of_mul_mem_of_ass`, `nzd_algebraMap`: non-zero-divisors from associated primes and
  under localisation.
* `nzd_germ_subscheme`, `nzd_germ_CO`: a local equation avoiding the associated points of `C`
  is a non-zero-divisor in the stalks of `C` and of `C ∩ O`.
* `pencil_chart2`: charts of the pencil at a point of the fibre with the unit `u - v` and the
  associated-prime condition on the fibre equation.
* `hy_pencil`, `hm_pencil`: the two hypotheses of `flat_famL`.
* `len_pencil`: `len (effI (div f) ⊔ C) = len (effI (-div f) ⊔ C)` for `C` avoiding the common
  points of zeros and poles and with no associated point on them.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology IsLocalRing

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section NZD

end NZD

section Chart

variable {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (π : X ⟶ S)
  (C : X.IdealSheafData) (O : X.Opens)

/-- Charts of the pencil at a point of the fibre: the identity of `isPullback_fibre` with `a` a
unit at the point and the fibre equation `h` outside the associated primes of `C`. -/
theorem pencil_chart2 (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {f : X.functionField} (hf : f ≠ 0) (hf1 : f ≠ 1) (hfin : (Function.support (div X f)).Finite)
    (g : Γ(X, O)) (hO : genericPoint X ∈ O)
    (hg : ∀ x (hx : x ∈ O),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ O x hx g) = f / (f - 1))
    (hCPN : ∀ y, y ∈ C.support → y ∈ (effI (div X f)).support → y ∉ (effI (-div X f)).support)
    (hAss : ∀ ξ ∈ assSet C, ξ ∉ (effI (div X f)).support ∧ ξ ∉ (effI (-div X f)).support)
    (J : X.IdealSheafData) (n : ℤ)
    (hJ : J = effI (div X f) ⊔ C ∧ n = 0 ∨ J = effI (-div X f) ⊔ C ∧ n = 1)
    (l : Γ(S, ⊤)) (hl : l = n) (x : X) (hx : x ∈ J.support) :
    ∃ W : X.affineOpens, ∃ hxW : x ∈ (W : X.Opens), ∃ a h : Γ(X, W),
      IsUnit (X.presheaf.germ W x hxW a) ∧
      (∀ p ∈ associatedPrimes Γ(X, W) (Γ(X, W) ⧸ C.ideal W), h ∉ p) ∧
      (ιCO C O).app W a * (COo C O).toScheme.presheaf.map (homOfLE le_top).op
        (gCO C O g - (ιCO C O ≫ π).appTop l) = (ιCO C O).app W h := by
  obtain ⟨W, hxW, u, v, hu, hv, huv⟩ := exists_bridge hufd hf hfin x
  have hP := mem_support_iff_germ (effI (div X f)) hxW hu
  have hN := mem_support_iff_germ (effI (-div X f)) hxW hv
  have key : ∀ h : Γ(X, W), algebraMap _ X.functionField (X.presheaf.germ W x hxW (u - v)) *
      (f / (f - 1) - n) = algebraMap _ X.functionField (X.presheaf.germ W x hxW h) →
      (ιCO C O).app W (u - v) * (COo C O).toScheme.presheaf.map (homOfLE le_top).op
        (gCO C O g - (ιCO C O ≫ π).appTop l) = (ιCO C O).app W h := by
    intro h hK
    refine hid_of_res π C O g l W _ _ ?_
    have hηW : genericPoint X ∈ (W : X.Opens) :=
      ((genericPoint_spec X).mem_open_set_iff W.1.isOpen).mpr ⟨x, trivial, hxW⟩
    haveI : Nonempty (W : X.Opens) := ⟨⟨x, hxW⟩⟩
    haveI : Nonempty O := ⟨⟨_, hO⟩⟩
    have hg' := hg _ hO
    apply res_eq_of_germ (genericPoint X) (show genericPoint X ∈ O ⊓ (W : X.Opens) from ⟨hO, hηW⟩)
    simp only [map_sub, Scheme.algebraMap_germ_eq_germToFunctionField] at hK hg'
    simp only [hl, map_intCast, map_mul, map_sub, TopCat.Presheaf.germ_res_apply,
      Scheme.algebraMap_germ_eq_germToFunctionField]
    rw [hg']
    exact hK
  rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Scheme.IdealSheafData.support_sup] at hx
    refine ⟨W, hxW, u - v, u, ?_, ?_, key u ?_⟩
    · rw [map_sub]
      exact isUnit_sub_of_nonunit (hP.mp hx.1) (not_not.mp (mt hN.mpr (hCPN x hx.2 hx.1)))
    · intro p hp hup
      exact not_le_of_ass C _ (fun ξ hξ => (hAss ξ hξ).1) W p hp
        (by rw [hu]; exact (Ideal.span_singleton_le_iff_mem p).2 hup)
    · simp only [map_sub]
      exact pencil_K hf1 _ huv (by simp)
  · rw [Scheme.IdealSheafData.support_sup] at hx
    refine ⟨W, hxW, u - v, v, ?_, ?_, key v ?_⟩
    · have h2 : IsUnit (X.presheaf.germ W x hxW u) :=
        not_not.mp (mt hP.mpr (fun hp => hCPN x hx.2 hp hx.1))
      rw [map_sub, ← neg_sub]
      exact (isUnit_sub_of_nonunit (hN.mp hx.1) h2).neg
    · intro p hp hvp
      exact not_le_of_ass C _ (fun ξ hξ => (hAss ξ hξ).2) W p hp
        (by rw [hv]; exact (Ideal.span_singleton_le_iff_mem p).2 hvp)
    · simp only [map_sub]
      exact pencil_K hf1 _ huv (by push_cast; ring)

end Chart

section Len

end Len

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_IntersectC_NonDom =====
section

/-!
# S4-IntersectC, file NonDom: the projection formula (L35, O6)

* `inum_comap_nondom`: for non-dominant `φ`, `((φ^* D_1) ⋯ (φ^* D_g)) = 0`: a generic translated
  intersection of the pullbacks is stable under the (infinite) kernel, hence empty.
* `inum_comap`: **L35**, `((φ^* D_1) ⋯ (φ^* D_g)) = deg φ · (D_1 ⋯ D_g)`.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.IntersectB

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- **L35** (projection formula): `((φ^* D_1) ⋯ (φ^* D_g)) = deg φ · (D_1 ⋯ D_g)`, where
`deg φ = 0` for non-dominant `φ`. -/
theorem inum_comap (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤) (φ : A ⟶ A) [IsMonHom φ]
    (hD' : ∀ i, ((D i).comap φ.left).support ≠ ⊤) :
    inum A g hdim (fun i => (D i).comap φ.left) hD' = degree φ.left * inum A g hdim D hD := by
  by_cases h : IsDominant φ.left
  · exact inum_comap_dom A g hdim D hD φ hD'
  · rw [isogDeg_L24_zero A φ h, zero_mul]
    exact inum_comap_nondom A g hdim D φ h hD'

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_ThetaCube_Proj =====
section

/-!
# S4-ThetaCube, T7: the projection formula and positivity for pulled-back divisors (L42 inputs)

For an abelian variety `A` (proper integral group object over an algebraically closed field) with
factorial stalks, an endomorphism `φ`, a point `b` and an effective Weil divisor `D` whose support
avoids the image of the generic point under `φ ≫ transl b`:
* `cpull_mem_weilDivisors`: the Cartier pull-back of a Weil divisor is a Weil divisor.
* `iform_cpull_comp`: `((φ ≫ τ_b)^* D)^g = deg φ · (D^g)` (projection formula, `deg φ = 0` if not dominant).
* `iform_cpull_transl`: `((τ_b)^* D)^g = (D^g)`.
* `iform_Theta_pos`: `0 < (Θ^g)` on the Jacobian.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA
  RamanujanPetersson.IntersectB RamanujanPetersson.IntersectC RamanujanPetersson.ThetaSquare

universe u

section Weil

end Weil

section Proj

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left] [IsLocallyNoetherian A.left]
  [∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x)]

/-- **Projection formula** for the pull-back of an effective Weil divisor along `φ ≫ τ_b`. -/
theorem iform_cpull_comp (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g) (φ : A ⟶ A) [IsMonHom φ]
    (b : 𝟙_ (Over (Spec (.of k))) ⟶ A) {D : AlgebraicCycle A.left ℤ} (hD : D ∈ weilDivisors A.left)
    (hD0 : ∀ z, 0 ≤ D z) (hA : Avoid (φ ≫ transl A b).left D) :
    iform A g hdim (fun _ => cpull (φ ≫ transl A b).left D) =
      (degree φ.left : ℤ) * iform A g hdim (fun _ => D) := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x) := fun x => inferInstance
  have : IsProper (φ ≫ transl A b).left := isProper_left A (φ ≫ transl A b)
  have hW' := cpull_mem_weilDivisors _ hD hA
  have h0' : ∀ z, 0 ≤ cpull (φ ≫ transl A b).left D z :=
    fun z => cpull_nonneg _ hD hA z fun w _ _ => hD0 w
  have hE := support_effI_ne_top_of_weil A D hD
  have hE' := support_effI_ne_top_of_weil A _ hW'
  have hfin := support_finite_of_compact D
  rw [effI_cpull _ hD hD0 hfin hA, Over.comp_left, Scheme.IdealSheafData.comap_comp] at hE'
  rw [iform_eq_inumZ A hufd g hdim _ (fun _ => hW') (fun _ => h0'),
    iform_eq_inumZ A hufd g hdim _ (fun _ => hD) (fun _ => hD0),
    effI_cpull _ hD hD0 hfin hA, Over.comp_left, Scheme.IdealSheafData.comap_comp,
    inumZ_of A g hdim _ (fun _ => hE'), inumZ_of A g hdim _ (fun _ => hE),
    inum_comap A g hdim (fun _ => (effI D).comap (transl A b).left)
      (fun _ => support_comap_transl_ne_top A _ hE b) φ (fun _ => hE'),
    inum_shift A g hdim (fun _ => effI D) (fun _ => hE) (fun _ => b)]
  norm_cast

end Proj

section Theta

open Polynomial
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacSymB_Ker2 =====
section

/-!
# S4-JacSymB, file E1: functions vanishing to high order along the fibre lie in `M^2`

For a `k`-point `symPt a` of `Sym^g X` with maximal ideal `M`, and `K_n = ⋂_{ψ ∈ a} (ker ψ)^n`, the kernel of
`Sym^g B → Sym^g (B / K_n)` lies in `M^2` for `n` large (radical + Artin-Rees for the finite module `X^g`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Ker2

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

omit [IsAlgClosed k] [IsDomain B] in
/-- Artin-Rees for the finite `Sym^g`-module `X^g`: `Sym^g ∩ M^(c+2) X^g ⊆ M^2`. -/
theorem exists_artinRees (M : Ideal (SymRing k B g)) :
    ∃ c : ℕ, ∀ s : SymRing k B g,
      (s : XPow k B g) ∈ Ideal.map (algebraMap (SymRing k B g) (XPow k B g)) (M ^ (c + 2)) → s ∈ M ^ 2 := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul M
    (LinearMap.range (Algebra.linearMap (SymRing k B g) (XPow k B g)))
  refine ⟨c, fun s hs => ?_⟩
  have h1 : (s : XPow k B g) ∈ M ^ (c + 2) • (⊤ : Submodule (SymRing k B g) (XPow k B g)) ⊓
      LinearMap.range (Algebra.linearMap (SymRing k B g) (XPow k B g)) := by
    refine ⟨?_, ⟨s, rfl⟩⟩
    rw [Ideal.smul_top_eq_map]
    exact hs
  rw [hc (c + 2) (by omega), show c + 2 - c = 2 by omega] at h1
  have key : ∀ t ∈ M ^ 2 • (M ^ c • (⊤ : Submodule (SymRing k B g) (XPow k B g)) ⊓
      LinearMap.range (Algebra.linearMap (SymRing k B g) (XPow k B g))),
      ∃ s' ∈ M ^ 2, (s' : XPow k B g) = t := by
    intro t ht
    refine Submodule.smul_induction_on (p := fun t => ∃ s' ∈ M ^ 2, (s' : XPow k B g) = t) ht ?_ ?_
    · intro r hr n hn
      obtain ⟨s0, rfl⟩ := hn.2
      exact ⟨r * s0, Ideal.mul_mem_right _ _ hr, by simp [Algebra.smul_def]⟩
    · rintro x y ⟨s1, h1, rfl⟩ ⟨s2, h2, rfl⟩
      exact ⟨s1 + s2, add_mem h1 h2, by simp⟩
  obtain ⟨s', hs', he⟩ := key _ h1
  rwa [Subtype.val_injective he] at hs'

end Ker2

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_Cone_CdSub =====
section

/-!
# S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)

`Δ ≤ π₁^geo` closed. `E₀' := K_U^Δ ⊇ constFieldU`, `Gal(K_U/E₀') ≅ Δ` (closed: infinite Galois correspondence;
homeomorphism: compact to Hausdorff), and `hypL_of_field` applies to `K_U / E₀'`:
* C1: `isC1_subfield` (a subfield of an algebraic extension containing a C1 field is C1) with Tsen
  (`isC1_constFieldU`), giving `allC1_of_le`;
* Kummer closure: `kumClosure_of_picDiv_of_le` (from `PicDivU`).
Results: `hypL_of_closed`, **`h2_closed_eq_zero`** (`H²(Δ, M) = 0` for finite `lⁿ`-torsion `M` with open kernel),
`inertia_isClosed` (the inertia group `Q.inertia (Pi1 A K)` of a prime of the pro-chart is closed) and
`inertia_inf_isClosed` (so `I_s ∩ π₁^geo` is a closed subgroup of `π₁^geo`).
No local ramification theory is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace RamanujanPetersson.CdOne

open IntermediateField RamanujanPetersson.Tsen RamanujanPetersson.Kummer RamanujanPetersson.CurveCoh Topology

section Closed

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] {e : ℕ} (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
  [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [Algebra.IsAlgebraic (RatFunc Fq) K]

include he hq in
/-- **`HypL l Δ`** (hence `cd_l(Δ) ≤ 1`) for every closed subgroup `Δ ≤ π₁^geo`, given `Pic(V̄)/l = 0`. -/
theorem hypL_of_closed (hperf : ∀ (P : Ideal A) [P.IsMaximal], PerfectField P.ResidueField)
    (l : ℕ) [Fact l.Prime] (hN : IsUnit (l : A)) (hPic : PicDivU A K p l)
    (Δ : Subgroup (Pi1 A K)) (hΔ : IsClosed (Δ : Set (Pi1 A K))) (hΔg : Δ ≤ pi1geo A K (p ^ e)) :
    HypL l Δ := by
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have hl : (l : K) ≠ 0 := by
    rw [← map_natCast (algebraMap A K) l]
    exact (hN.map (algebraMap A K)).ne_zero
  haveI : CompactSpace Δ := isCompact_iff_compactSpace.mp hΔ.isCompact
  have hfix : (fixedField Δ).fixingSubgroup = Δ :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨Δ, hΔ⟩ : ClosedSubgroup (Pi1 A K))
  have hE₀ : constFieldU A K (p ^ e) ≤ fixedField Δ :=
    (IntermediateField.le_iff_le Δ _).2 (hΔg.trans (fixingSubgroup_constFieldU A K (p ^ e)).ge)
  obtain ⟨ζ, hζ⟩ := exists_zeta_constFieldU A K he l hl
  have hζ' : IsPrimitiveRoot (IntermediateField.inclusion hE₀ ζ) l :=
    hζ.map_of_injective (IntermediateField.inclusion hE₀).injective
  exact hypL_of_equiv l (fixEquiv A _ Δ hfix) (fixEquiv_continuous A _ Δ hfix)
    (fixEquiv_symm_continuous A _ Δ hfix)
    (hypL_of_field l hζ' (allC1_of_le A Fq he hq hE₀) (kumClosure_of_picDiv_of_le A hperf e l hN hPic hE₀))

end Closed

section Inertia

end Inertia

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_Cone_ResAsm =====
section

/-!
# S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart

S3 setting (`F / 𝔽_q`, chart `(Rfin, F, Rinf)`), boundary primes `P s` (one per `π₁^geo`-orbit), a finite level
`M ≤ K_U` with `π : π₁ → Gf` (`Gf` finite, `ker π = Gal(K_U/M)`), and `N` prime to `p`.

* `conj_mem_inertia_smul`: `x I(Q) x⁻¹ ⊆ I(x • Q)`; `Inert Q := I(Q)`, `Jt π Q := I(Q) ∩ ker π`.
* `cosQA`, `cosB`, `cosQA_base`: the cover points `x_t • P (sh t)` and the base points (trivial cosets), with the
  cover / disjointness / inertia facts proved for a general chart `(A, K, R0)` (elaboration note: statements in the
  concrete S3 chart never mention `Ideal.inertia` or a generic `[MulAction]` term directly; they go through these
  chart-generic abbreviations, which instantiate cheaply).
* `exists_norm_tau_fin` (level data discharged) is in `Def_RP_Cone_ResAsmFin`.
* The assembly `exists_resDat` is in `Def_RP_Cone_ResAsm2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Conj

end Conj

section Gen

end Gen

section CosA

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]
  {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (Γ : Subgroup (Pi1 A K)) {S : Type} (I : S → Subgroup (Pi1 A K))
  (P : S → Ideal (proChart A K R0))

theorem jt_le (hgeo : ∀ Q, IsBdryPrime A K R0 Q → Inert Q ≤ Γ) (hP : ∀ s, IsBdryPrime A K R0 (P s))
    (t : CosT π Γ I) : Jt π (cosQA π Γ I P t) ≤ Γ ⊓ π.ker := fun σ hσ =>
  Subgroup.mem_inf.2 ⟨hgeo _ (cosQA_bdry π Γ I P hP t) (Subgroup.mem_inf.1 hσ).1, (Subgroup.mem_inf.1 hσ).2⟩

variable (τ : ∀ t : CosT π Γ I, Jt π (cosQA π Γ I P t))

theorem tau_base_I (hI : ∀ s, I s = Inert (P s)) (s : S) : (τ (cosB π Γ I s) : Pi1 A K) ∈ I s :=
  (inert_cosQA_base π Γ I P hI s).le (Subgroup.mem_inf.1 (τ (cosB π Γ I s)).2).1

end CosA

section S3

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

theorem hcl (w : stalk Λ ((res j Λ).obj (pbSES s).X₂) (genPt A)) :
    IsLocallyConstant (extCocycle (hR j s K hG) w) := by
  refine isLocallyConstant_of_rep A K _ (EssSurj.isOpen_ker_fibRep A K _ (hP j s hG)) _ fun τ τ' h => ?_
  apply (hR j s K hG).inj
  rw [i_extCocycle, i_extCocycle, h]

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_PtLift =====
section

/-!
# S4-Lefschetz, L5c4a: the block count through `π₁(U)` (generic), block subgroup lemmas, open fixers

* `liftHom r hr π hker : G →* Gf` (`π` through a surjection `r` with `ker r ≤ ker π`), `liftHom_apply`;
* `card_fixed_blk_lift`: `card_fixed_blk` with `Γ`, `F`, `π` given upstairs (in `P`, e.g. `π₁(U)`), through
  `r : P →* G`: the count is `#{p ∈ π(Γ) | (p a)⁻¹ π(F) (p a) = γ}`;
* `mem_blkH_of_fix_iff` (`x ζ = ζ`: `x ∈ H_ω ↔ π x = 1`), `mem_blkH_of_ginv_iff` (`x ζ = g⁻¹ ζ`:
  `x ∈ H_ω ↔ π x = π g⁻¹`);
* `mem_fixRestrict_iff`, `isOpen_fixRestrict`, `resPt_eq_one_of_fix`: the fixer of a finite level `L ≤ K_U` is open
  and is `ker resPt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section LiftHom

end LiftHom

section PtLift

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]
variable [Finite G] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  (H : Subgroup G) {C : Type} [CommRing C] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [SMulCommClass H C B] [Algebra.IsInvariant C B H]

/-- **The block count, upstairs**: `card_fixed_blk` with `Γ`, `F` and `π` living on `P` (e.g. `π₁(U)`). -/
theorem card_fixed_blk_lift (hun : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) [IsAlgClosed Ω]
    [FaithfulSMul C B] (Fr : Ω →+* Ω) (u : A →+* Ω)
    (hfin : ∀ w : B →+* Ω, w.comp (algebraMap A B) = u → Finite (B ⧸ RingHom.ker w))
    (w0 : B →+* Ω) (hw0 : w0.comp (algebraMap A B) = u)
    {P Gf : Type} [Group P] [Group Gf] (r : P →* G) (hr : Function.Surjective r) (π : P →* Gf)
    (hker : ∀ σ, r σ = 1 → π σ = 1) (F : P) (hF : ∀ b, Fr (w0 b) = w0 (r F • b))
    (Rp : (C →+* Ω) → Prop) (Γ : Subgroup P) (hRpΓ : ∀ y ∈ Γ, Rp (ptRes C w0 (r y)))
    (hRpD : ∀ x : G, Rp (ptRes C w0 x) → ∃ y ∈ Γ, ∃ h ∈ H, x = r y * h)
    (hΓH : ∀ y ∈ Γ, r y ∈ H ↔ π y = 1) (a γ : Gf)
    (hcond : ∀ y ∈ Γ, (r y)⁻¹ * r F * r y ∈ H ↔ (π y * a)⁻¹ * π F * (π y * a) = γ) :
    Nat.card {v : C →+* Ω // (v.comp (algebraMap A C) = u ∧ Fr.comp v = v) ∧ Rp v} =
      Nat.card {p : Gf // p ∈ Γ.map π ∧ (p * a)⁻¹ * π F * (p * a) = γ} := by
  have hπb := liftHom_apply r hr π hker
  have h := card_fixed_blk H hun Fr u hfin w0 hw0 (r F) hF Rp (Γ.map r)
    (by rintro _ ⟨y, hy, rfl⟩; exact hRpΓ y hy)
    (fun x hx => by
      obtain ⟨y, hy, h, hh, rfl⟩ := hRpD x hx
      exact ⟨r y, ⟨y, hy, rfl⟩, h, hh, rfl⟩)
    (liftHom r hr π hker) (by rintro _ ⟨y, hy, rfl⟩; rw [hπb]; exact hΓH y hy) a γ
    (by rintro _ ⟨y, hy, rfl⟩; rw [hπb, hπb]; exact hcond y hy)
  rw [h, Subgroup.map_map, show (liftHom r hr π hker).comp r = π from MonoidHom.ext hπb, hπb]

end PtLift

section BlkFix

end BlkFix

section FixRestrict

end FixRestrict

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtE =====
section

/-!
# S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count

* `mem_range_thetaE_iff_fix`: `range thetaE` = the automorphisms of `K_U` fixing `E` pointwise;
* `resPt_mem_fix_iff`: `resPt x ∈ Gal(L/E) ↔ x` fixes `E`;
* `rfixE`: the `Gal(L/E)`-invariants of the integral closure of `R_fin` in `L`; `rfixEquiv : R_E ≃+* rfixE`;
* `kcInc`, `toStar`, `kappaE`: the constants of `E` in `K_U`, in `kStar`, in `rfixE`;
* `frob_apply_kStar`: a normalized Frobenius acts on `kStar` as `x ↦ x^Q`;
* `hGH_ptE`, `hcond_ptE`, `hRpG_ptE`, `hRpD_ptE`: the hypotheses of `card_fixed_blk_lift`;
* `card_pt_blk`: the `k_E`-points of `R_E` over a point `u` of `U` = `#{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {K}

section RFix

variable {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L)

theorem rfixMap_injective : Function.Injective (rfixMap Fq hEL) := fun x y h =>
  Subtype.ext (Subtype.ext (congrArg (fun c : rfixE Fq hEL =>
    (((c : integralClosure (Rfin Fq K) L) : L) : AlgebraicClosure K)) h))

theorem rfixMap_surjective [FiniteDimensional K L] [IsGalois K L] : Function.Surjective (rfixMap Fq hEL) := by
  intro c
  have hfix : ((c : integralClosure (Rfin Fq K) L) : L) ∈
      IntermediateField.fixedField (IntermediateField.restrict hEL).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    have h1 := (mem_rfixE_iff Fq hEL _).1 c.2 ⟨f, hf⟩
    exact congrArg Subtype.val h1
  rw [IsGalois.fixedField_fixingSubgroup] at hfix
  have hyE : (((c : integralClosure (Rfin Fq K) L) : L) : AlgebraicClosure K) ∈ E :=
    (IntermediateField.mem_restrict hEL _).1 hfix
  have hintL : IsIntegral Fq[X] ((c : integralClosure (Rfin Fq K) L) : L) :=
    isIntegral_trans (R := Fq[X]) (A := Rfin Fq K) _ (c : integralClosure (Rfin Fq K) L).2
  have h2 : ((IntermediateField.inclusion hEL).restrictScalars Fq[X])
      (⟨(((c : integralClosure (Rfin Fq K) L) : L) : AlgebraicClosure K), hyE⟩ : E) =
        ((c : integralClosure (Rfin Fq K) L) : L) := Subtype.ext rfl
  have hintE : IsIntegral Fq[X]
      (⟨(((c : integralClosure (Rfin Fq K) L) : L) : AlgebraicClosure K), hyE⟩ : E) := by
    refine (isIntegral_algHom_iff ((IntermediateField.inclusion hEL).restrictScalars Fq[X])
      (IntermediateField.inclusion hEL).toRingHom.injective).1 ?_
    rw [h2]
    exact hintL
  exact ⟨⟨⟨(((c : integralClosure (Rfin Fq K) L) : L) : AlgebraicClosure K), hyE⟩, hintE⟩, rfixE_ext Fq hEL rfl⟩

end RFix

section Hyp

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ConeEuler =====
section

/-!
# S4-Lefschetz, L3e2a: Euler characteristic of the cone Frobenius

For the cone `K(M) = [M → Z¹(Γ; M) × M^S → Π_s Z¹(Γ ⊓ I s; M)]` (`cx0`, `cx1`) with its Frobenius
(`ρ ψ`, `frob1`, `frob2`): `H¹` of the cone in the form of `Def_RP_Lefschetz_Euler` is `H¹_c` (`hc1Equiv`), and over a
local ring with free finite terms, `H¹_c` and `H²(K)`:
* `cone_euler`: `Tr(F | K⁰) - Tr(F | K¹) + Tr(F | K²) = Tr(frobH2K) - Tr(frobH1c)`;
* `cone_euler_tri`: the same as `Σ_{i<3} (-1)^i Tr(triMap .. i)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

/-- `H¹ = ker d¹ / im d⁰` of the cone is `H¹_c`. -/
def hc1Equiv : Hc1 (cx0 ρ Γ S hρ) (cx1 ρ Γ I hρ) (cx1_cx0 ρ Γ I hρ) ≃ₗ[k] H1c ρ Γ I :=
  (Submodule.Quotient.equiv _ _ (kerEquivZ1c ρ Γ I hρ) (by
    rw [cx0c, LinearMap.range_comp]
    rfl)).trans (h1Equiv ρ Γ I hρ)

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockLef =====
section

/-!
# S4-Lefschetz, L3f1: the Euler characteristic of one fixed block

For a block `ω = [a]` of `Gf` fixed by `π(ψ^m) · γ` with `ψ^m = c0 g` (`c0 ∈ Γ`, `g ∈ H`, `π g = a γ⁻¹ a⁻¹`):
the alternating trace of `P_ω ∘ ρPC γ⁻¹ ∘ frobPC^m` on the total perfect complex equals `c^m - Tr(F | H¹_c)` of the
`G'`-cone with coefficients `coind_{H ∩ G'}^{G'} σH` (`block_euler`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh PerfectCx MonoidAlgebra Representation

section BlockEuler

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S] (I : S → Subgroup G) [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)] {H G' : Subgroup G} (σH : Representation Λ (H.subgroupOf G') Λ) (hΓ : Γ ≤ G') (hHΓ : ∀ x ∈ Γ, x ∈ H ↔ π x = 1) (hcov : ∀ y ∈ G', ∃ c ∈ Γ, y * c⁻¹ ∈ H) (hσ : ∀ h, σH h = 1) (a : Gf)

include hHΓ hcov hσ in
/-- `Tr(P_ω ∘ ρPC γ⁻¹ ∘ frobPC^m | PC^i)` is the trace of the `G'`-cone Frobenius at `ψ^m`. -/
theorem trace_block_pow [IsLocalRing Λ] [∀ i, Module.Free Λ (PC Λ π Γ I i)] [∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    (γ : Gf) (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) (m : ℕ) (hmem : ψ ^ m ∈ G')
    (hI' : BdryCompat (Γ.subgroupOf G') (fun s => (I s).subgroupOf G') (⟨ψ ^ m, hmem⟩ : G') t^[m]
      (fun s => liftΓh hΓ (hpow Γ ψ t h m s)))
    {c0 g : G} (hc0 : c0 ∈ Γ) (hg : g ∈ H) (hψ : ψ ^ m = c0 * g) (hπg : π g = a * γ⁻¹ * a⁻¹) (i : ℕ) :
    LinearMap.trace Λ _ (PB Λ π Γ I (blk (Γ.map π) a) i * (ρPC Λ π Γ I i γ⁻¹ ∘ₗ frobPC Λ π Γ I ψ t h hI i ^ m)) =
      LinearMap.trace Λ _ (frobKN Γ I σH (⟨ψ ^ m, hmem⟩ : G') t^[m] (fun s => liftΓh hΓ (hpow Γ ψ t h m s)) hI' i) := by
  have : ∀ i, Module.Free Λ (KN Γ I σH i) := KN_free π Γ I σH hΓ hHΓ hcov hσ a
  have : ∀ i, Module.Finite Λ (KN Γ I σH i) := KN_finite π Γ I σH hΓ hHΓ hcov hσ a
  rw [frobPC_pow π Γ I hI m i]
  exact trace_block_eq π Γ I σH hΓ hHΓ hcov hσ a (⟨ψ ^ m, hmem⟩ : G') t^[m] (hpow Γ ψ t h m)
    (bdryCompat_pow Γ I hI m) hI' hc0 hg hψ hπg i

end BlockEuler

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_AmbSub =====
section

/-!
# S4-Lefschetz, L4i part 1: Shapiro with Frobenius inside an ambient subgroup `G' ≤ G`

The cone Shapiro isomorphism `shapiroH1cEquiv` needs `G = H·Γ`. For a cover `E` whose constant field is `𝔽_{q^d}`
this holds only inside the ambient subgroup `G' = H·Γ` (the degree-divisible-by-`d` part of `G`). Here every piece
of Shapiro data for `(G, Γ, H, I, J, π, x)` is moved to `(G', Γ ∩ G', H ∩ G', I ∩ G', J, π, x)` (all by definitional
unfolding: the coercions are literal), and `Γ ∩ H` computed inside `G'` is identified with `Γ ∩ H` by `eGeoT`.

* `inertiaLift_sub`, `dCover_sub`, `dDisj_sub`, `cosetReps_sub`, `hcov_sub` (`hcov'_of_le_sup`), `isOpen_sub`,
  `bdryCompat_sub`, `bdryCompat_geo_sub`, `frobMatch_sub`;
* `eGeoT : (Γ ∩ G') ∩ (H ∩ G') ≃ₜ* Γ ∩ H`, `EH : H ∩ G' ≃* H`, `intw_sub`, `intwI_sub`, `trace_geo_sub`;
* **`trace_shapiro_sub`**: `Tr(F^m | H¹_c(G'; Ind_H^{G'} σ)) = Tr(F^m | H¹_c(Γ ∩ H; σ))` for `G' = H·Γ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation CupDuality

section AmbSub

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] {Γ H G' : Subgroup G}
  {S T : Type} {I : S → Subgroup G} {J : T → Subgroup H} {π : T → S} {xT : T → Γ}

/-! ## Shapiro data inside `G'` -/

section Top

variable [IsTopologicalGroup G]

variable [Γ.Normal]

/-- **L4i1**: Shapiro with Frobenius inside an ambient subgroup `G' = H·Γ`:
`Tr(F^m | H¹_c(Γ ∩ G'; Ind_{H}^{G'} σ)) = Tr(F^m | H¹_c(Γ ∩ H; σ))`. -/
theorem trace_shapiro_sub (σ : Representation k H M) (hΓ : Γ ≤ G') (hH : H ≤ G')
    (hJ : InertiaLift Γ H I J π xT) (hT : DCover Γ H I π xT) (hD : DDisj Γ H I π xT) (R : CosetReps Γ H)
    (hcov' : ∀ x ∈ G', ∃ a ∈ H, ∃ b ∈ Γ, x = a * b) (hHo : IsOpen (H : Set G))
    (ψ : H) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I (ψ : G) τ h) (τ' : T → T) (h' : T → geoU Γ H)
    (hI' : BdryCompat (geoU Γ H) J ψ τ' h') (hM : FrobMatch Γ H I π xT ψ τ h τ' h') (m : ℕ) :
    LinearMap.trace k _ (frobH1c (pushRep (H.subgroupOf G') (σ.comp (downH H G'))) (geoU Γ G')
        (fun s => (I s).subgroupOf G') ((upH hH ψ : H.subgroupOf G') : G') τ (fun s => liftΓ hΓ (h s))
        (bdryCompat_sub hΓ (upH hH ψ : G') τ h hI) ^ m) =
      LinearMap.trace k _ (frobH1c σ (geoU Γ H) J ψ τ' h' hI' ^ m) :=
  (trace_frob_shapiro (geoU Γ G') (H.subgroupOf G') (σ.comp (downH H G')) (fun s => (I s).subgroupOf G')
    (fun t => (J t).comap (downH H G')) π (fun t => liftΓ hΓ (xT t)) (inertiaLift_sub hΓ hJ)
    (dCover_sub hΓ hH hT) (dDisj_sub hΓ hD) (cosetReps_sub hΓ R) (hcov_sub hΓ hH hcov') (isOpen_sub hHo)
    (upH hH ψ) τ (fun s => liftΓ hΓ (h s)) (bdryCompat_sub hΓ (upH hH ψ : G') τ h hI) τ'
    (fun t => upGeo hH (h' t)) (bdryCompat_geo_sub hH ψ τ' h' hI')
    (frobMatch_sub hΓ hH ψ τ h τ' h' hM) m).trans (trace_geo_sub σ hH ψ τ' h' hI' m)

end Top

end AmbSub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResAsm2 =====
section

/-!
# S4-PD E4S arithmetic ResA, part 5: assembly of `ResDat` in the S3 chart

Continues `Def_RP_Cone_ResAsm` (split for build time). With `τ t` the normalised generators of
`exists_norm_tau_fin` at the cover points `cosQA t`:

* `locGen_base`, `normAll_base`: the base-point data `σ s := τ (cosB s)`.
* `yconj_chi`: `χ (x_t σ x_t⁻¹) = χ (τ t)`; `yconj_exist`: existence at the conjugates.
* **`exists_resDat`**: under `PicDivX`, a `ResDat π π₁^geo I N (CosT π π₁^geo I)` (the input of `ResDat.toResHyp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

section Tau

variable {Gf : Type} [Group Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf) {S : Type} (P : S → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))) (I : S → Subgroup (Pi1 (Places.Rfin Fq F) F)) (hI : ∀ s, I s = Inert (P s)) (τ : ∀ t : CosT π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I, Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t))

include hI in
set_option maxHeartbeats 400000 in
theorem locGen_base {N : ℕ}
    (hT : ∀ t, TauProp (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)
      (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P t)) N (τ t)) (s : S) :
    PerfectCx.LocGen (Jt π (cosQA π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I P
      (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s))) (I s) N
        (τ (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s)) :=
  locGen_of_eq (inert_cosQA_base π _ I P hI s) (hT (cosB π (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq)) I s))

end Tau

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ResK =====
section

/-!
# S4-Lefschetz, L3 (i): the residue hypothesis of the total cone, with its Frobenius twist

For `π` cut out by a finite unramified `M` (S3 chart, true boundary permutation): `exists_resHyp_tw` gives a
`ResHyp Λ π π₁^geo I` together with the twist clause `hTW` of `h2Equiv_frob` / `trace_h2_tot` at `ψ = φ⁻¹`,
`t = trueTau`, `h = trueH`, `c = q`, for every Frobenius lift `φ` (the first half of `h2Equiv_S3`'s proof).
`trueTw_hD` and `trueTw_ht` are the other two side conditions (`hD`, `ht`), for every `ψ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Kummer CP4a Residue PerfectCx
open scoped Pointwise Polynomial

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

set_option maxHeartbeats 800000 in
/-- The side condition `hD` of `h2Equiv_frob` for the true boundary permutation of any `ψ`. -/
theorem trueTw_hD {Gf : Type} [Group Gf] (π : Pi1 (Places.Rfin Fq F) F →* Gf) {S : Type}
    (D : BdryData (Places.Rfin Fq F) F (Fintype.card Fq) (Places.Rinf Fq F) S)
    (ψ : Pi1 (Places.Rfin Fq F) F) (s : S) (d : Gf) :
    d ∈ (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ D.inertia (trueTau D ψ s)).map π ↔
      π (ψ * (trueH D ψ s : Pi1 (Places.Rfin Fq F) F)) * d * (π (ψ * (trueH D ψ s : Pi1 (Places.Rfin Fq F) F)))⁻¹ ∈
        (pi1geo (Places.Rfin Fq F) F (Fintype.card Fq) ⊓ D.inertia s).map π :=
  map_inf_conj_iff (I1 := D.inertia (trueTau D ψ s)) (I2 := D.inertia s) π _ _
    (fun y => inert_conj_iff (trueTau_smul D ψ s) y) d

set_option maxHeartbeats 800000 in
/-- The side condition `ht` of `h2Equiv_frob`: the true boundary permutation is a bijection. -/
theorem trueTw_ht {S : Type} [Finite S]
    (D : BdryData (Places.Rfin Fq F) F (Fintype.card Fq) (Places.Rinf Fq F) S) (ψ : Pi1 (Places.Rfin Fq F) F) :
    Function.Bijective (trueTau D ψ) :=
  tt_bijective D.P _ D.disj ψ (trueTau D ψ) (trueH D ψ) (trueTau_spec D ψ)

end S3

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ClassCount =====
section

/-!
# S4-Lefschetz L2b: class traces of `F^m` from twisted counts

The Lefschetz numbers of the powers of the Frobenius reduce along `Λ → Λ/(ϖ)` (`lefschetz_frob_pow_red`). Combined
with the centraliser formula `Σ (-1)^i Tr(γ⁻¹ ∘ F^m | PC^i) = |Z(γ)| · L(F^m)[γ]` (Hattori–Stallings) at the level
`ℤ/l^(n+k)` and the cancellation of the non-unit `|Z(γ)|` (`cast_eq_of_mul_eq'`), a twisted count
`Σ (-1)^i Tr(γ⁻¹ ∘ F^m | PC^i) = |Z(γ)| · N_γ` at level `n + k` gives `L(F^m)[γ] = N_γ` at level `n`
(`lefschetz_pow_eq_count`), as soon as `l^k` kills the `l`-part of `|Gf|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open CurveCoh MonoidAlgebra HattoriStallings TensorProduct PerfectCx

noncomputable section

section Red

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] {Gf : Type} [Group Gf] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)
  [Finite Λ] [Fintype Gf] {ϖ : Λ} (hsurj : Function.Surjective (algebraMap Λ Λ'))
  (ht : algebraMap Λ Λ' ϖ = 0) (hk : ∀ r, algebraMap Λ Λ' r = 0 → ∃ s, r = ϖ * s) {l N : ℕ}
  (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)
  (hπ : IsOpen (π.ker : Set G)) [Γ.Normal] (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) (m : ℕ)

include hsurj ht hk in
theorem hs_red0p [Module.Free Λ (MonoidAlgebra Λ Gf)] [Module.Finite Λ (MonoidAlgebra Λ Gf)]
    [Module.Free Λ' (MonoidAlgebra Λ' Gf)] [Module.Finite Λ' (MonoidAlgebra Λ' Gf)] (hρ : IsProj (rRep Λ Gf))
    (c : ConjClasses Gf) :
    hs (rRep Λ' Gf) (regRep Λ' π ψ ^ m) c = algebraMap Λ Λ' (hs (rRep Λ Gf) (regRep Λ π ψ ^ m) c) :=
  hs_red_of ϖ hsurj ht hρ
    (isEquivariant_pow (show RamanujanPetersson.HattoriStallings.IsEquivariant (rRep Λ Gf) (rRep Λ Gf) (regRep Λ π ψ) from
      fun x => LinearMap.ext fun a => (mulRight_regRep π (single x⁻¹ 1) ψ a).symm) m)
    _ (redA Λ Λ' Gf) (redA_surjective hsurj) (redA_ker hk) (fun x a => redA_rRep x a)
    (intertwine_pow' _ (fun a => redA_regRep π ψ a) m) c

include hsurj ht hk hΛ hall hπ in
theorem hs_red1p [Module.Free Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf))]
    [Module.Finite Λ (Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf))]
    [Module.Free Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf))]
    [Module.Finite Λ' (Z1 (regRep Λ' π) Γ × (S → MonoidAlgebra Λ' Gf))] (hρ : IsProj (rho1 Λ π Γ S))
    (c : ConjClasses Gf) :
    hs (rho1 Λ' π Γ S) (frob1 (regRep Λ' π) Γ ψ t h ^ m) c =
      algebraMap Λ Λ' (hs (rho1 Λ π Γ S) (frob1 (regRep Λ π) Γ ψ t h ^ m) c) :=
  hs_red_of ϖ hsurj ht hρ (isEquivariant_pow (frob1_equiv (Λ := Λ) (π := π) (Γ := Γ) (ψ := ψ) (t := t) (h := h)) m) _
    (red1 Λ Λ' π Γ) (red1_surjective π Γ hsurj hΛ hall hπ) (red1_ker π Γ hk hΛ hall hπ) (red1_rho1 π Γ)
    (intertwine_pow' _ (red1_frob π Γ ψ t h) m) c

include hsurj ht hk hΛ hallI hπ in
theorem hs_red2p [Module.Free Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s))]
    [Module.Finite Λ ((s : S) → Z1 (regRep Λ π) (Γ ⊓ I s))]
    [Module.Free Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s))]
    [Module.Finite Λ' ((s : S) → Z1 (regRep Λ' π) (Γ ⊓ I s))] (hρ : IsProj (rho2 Λ π Γ I))
    (c : ConjClasses Gf) :
    hs (rho2 Λ' π Γ I) (frob2 (regRep Λ' π) Γ I ψ t h hI ^ m) c =
      algebraMap Λ Λ' (hs (rho2 Λ π Γ I) (frob2 (regRep Λ π) Γ I ψ t h hI ^ m) c) :=
  hs_red_of ϖ hsurj ht hρ
    (isEquivariant_pow (frob2_equiv (Λ := Λ) (π := π) (Γ := Γ) (I := I) (ψ := ψ) (t := t) (h := h) hI) m) _
    (red2 Λ Λ' π Γ I) (red2_surjective π Γ I hsurj hΛ hallI hπ) (red2_ker π Γ I hk hΛ hallI hπ)
    (red2_rho2 π Γ I) (intertwine_pow' _ (red2_frob π Γ I ψ t h hI) m) c

end Red

section Count

end Count

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_SwB =====
section

/-!
# S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`

S4-GOS-C states K4 with `swanQ` (S4-Swan's ramification function of the inertia local data on the `Rinf` chart,
base ring `Rinf Fq Fq(X)`), S4-Swan's `swanInf_Lpsi` is about `GalCover.swanInf` (inertia local data on
`infChart`, base ring `O_∞`). Both charts are `integralClosure O_∞ Mf`, the valuations and the chosen uniformizers
agree, and the two inertia groups agree; **`swanQ_eq_swanInf`** is the bridge for `coverOf Rfin Fq(X) Mf hM`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.EtPi1Geo

open Places GalCover GOS

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf]
  [IsGalois (RatFunc Fq) Mf] (hM : Mf ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

instance covM_action : MulSemiringAction (covM Fq hM).G Mf :=
  inferInstanceAs (MulSemiringAction (Mf ≃ₐ[RatFunc Fq] Mf) Mf)

instance covM_smulDistribClass : SMulDistribClass (covM Fq hM).G (covM Fq hM).B Mf :=
  inferInstanceAs (SMulDistribClass (Mf ≃ₐ[RatFunc Fq] Mf) (integralClosure (Rfin Fq (RatFunc Fq)) Mf) Mf)

/-- The two inertia groups at a place over `∞` agree. -/
theorem inertia_rinf_eq (Q : HeightOneSpectrum (Rinf Fq Mf)) :
    (letI := actRinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf);
      Q.asIdeal.inertia (Mf ≃ₐ[RatFunc Fq] Mf)) =
      ((covM Fq hM).infInertia Fq Mf Q.asIdeal : Subgroup (Mf ≃ₐ[RatFunc Fq] Mf)) := by
  ext σ
  exact Iff.rfl

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_GOS_B_Cov =====
section

/-!
# S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)

`M` finite Galois over `K = RatFunc 𝔽_q`, `G = Gal(M/K)`:
* `rfinEquiv`: `R_fin(M) ≃ O_M` (the integral closure of `R_fin(K)` in `M` used by S4-Lefschetz), `G`-equivariant
  (`rfinEquiv_smul`);
* `hun_rfin`: every prime of `R_fin(M)` has trivial inertia if `M` is unramified over `R_fin(K)`;
  **`hfin_of_unram`** (O4u): the `hfin` hypothesis of `chiPC_eq_Phi_of`;
* `iotaG`: `Gal(M/K) →* Gf` with `iotaG (resPt σ) = π σ` (O8b), injective; surjective if `π` is.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz

section Cov

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))) [FiniteDimensional (RatFunc Fq) M]
  [IsGalois (RatFunc Fq) M]

variable {M} (hMU : M ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

variable {Gf : Type} [Group Gf] (π : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) →* Gf)
  (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)

include hπM in
theorem pi_eq_of_resPt_eq {a b : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)}
    (h : resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU a = resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU b) :
    π a = π b := by
  have h1 : resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU (a⁻¹ * b) = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have h2 := (hπM _).2 ((resPt_eq_one_iff Fq hMU _).1 h1)
  rw [map_mul, map_inv, inv_mul_eq_one] at h2
  exact h2

end Cov

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtOrth_AsDat =====
section

/-!
# S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`

For `f ∈ R_fin = 𝔽_q[T]` (`Rfin Fq (RatFunc Fq)`): the Artin-Schreier field **`asMf Fq f`** (`asField`, the splitting
field of `Y^q - Y + f`, finite Galois, unramified over `R_fin`, inside `K_U`), its Galois group with the restriction
**`asPi Fq f : π₁ ⟶ Gal(M_f/K)`** (surjective, open kernel, kernel = fixing group), the root **`asY Fq f`** in `M_f`, and
**`isASGen`**: `y` is an Artin-Schreier generator of the cover `covM` of degree `N` when `deg f = N ≥ 1`, `(N, q) = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- Restriction `π₁ ⟶ Gal(M_f/K)`. -/
abbrev asPi : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) →* (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) :=
  resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (asMf_le Fq f)

theorem asPi_eq_one_iff (σ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    asPi Fq f σ = 1 ↔ σ ∈ (IntermediateField.restrict (asMf_le Fq f)).fixingSubgroup :=
  resPt_eq_one_iff Fq (asMf_le Fq f) σ

theorem asPi_surjective : Function.Surjective (asPi Fq f) :=
  resPt_surjective _ _ (asMf_le Fq f)

theorem isOpen_ker_asPi : IsOpen ((asPi Fq f).ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))) := by
  have h : ((asPi Fq f).ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))) =
      (IntermediateField.restrict (asMf_le Fq f)).fixingSubgroup := by
    ext σ
    exact asPi_eq_one_iff Fq f σ
  rw [h]
  have : FiniteDimensional (RatFunc Fq) (IntermediateField.restrict (asMf_le Fq f)) :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv (asMf_le Fq f)).toLinearEquiv
  exact IntermediateField.fixingSubgroup_isOpen _

/-- **`y` is an Artin-Schreier generator** of the cover of `M_f`, of degree `N = deg f`. -/
theorem isASGen {N : ℕ} (hdeg : (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f).intDegree = N)
    (h1 : 1 ≤ N) (hc : Nat.Coprime N (Fintype.card Fq)) :
    (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N where
  eq := asY_pow Fq f
  ne_zero := by
    intro h0
    rw [h0, RatFunc.intDegree_zero] at hdeg
    omega
  deg := hdeg
  one_le := h1
  coprime := hc
  gen := fun σ hσ => eq_one_of_fix Fq f σ hσ

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_GosSw =====
section

/-!
# S4-EtOrth, part 13b (COUNT, C3-C4): the Artin-Schreier cover data for the count

For the Artin-Schreier field `M_f` of `f ∈ 𝔽_q[T]` (`π = asPi`): **`val_asPi`** (the AS value of the cover is `asVal`),
**`iotaG_asPi`** (`iotaG = id`), **`swanQ_as`** (Swan conductor at `∞` of any representation: `N · cod`),
`invCardAs` (`|Gal(M_f/K)|` invertible in `𝔽_l`) and the arithmetic step `count_alg`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- The Artin-Schreier value of the cover is `asVal` along `asPi`. -/
theorem val_asPi {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) (σ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    h.val (asPi Fq f σ) = asVal Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f σ := by
  apply (algebraMap Fq (AlgebraicClosure (RatFunc Fq))).injective
  rw [asVal_spec]
  have h2 : ((asPi Fq f σ (asY Fq f) : asMf Fq f) : AlgebraicClosure (RatFunc Fq)) =
      ((σ (asRootU Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) : maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
        AlgebraicClosure (RatFunc Fq)) :=
    resPt_apply (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (asMf_le Fq f) σ (asY Fq f)
  have h1 : ((asPi Fq f σ (asY Fq f) : asMf Fq f) : AlgebraicClosure (RatFunc Fq)) =
      ((asY Fq f + algebraMap (RatFunc Fq) (asMf Fq f) (algebraMap Fq (RatFunc Fq) (h.val (asPi Fq f σ))) :
        asMf Fq f) : AlgebraicClosure (RatFunc Fq)) :=
    congrArg Subtype.val (h.val_spec (asPi Fq f σ))
  rw [← h2, h1]
  push_cast
  rw [show ((asY Fq f : asMf Fq f) : AlgebraicClosure (RatFunc Fq)) =
    asRoot Fq (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f from rfl,
    ← IsScalarTower.algebraMap_apply Fq (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))]
  ring

end AS

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_GOS_B_Bij =====
section

/-!
# S4-GOS-B, part Bij: the Frobenius of the perfect complex is bijective

* `frob1_surjective`: `frob1 ψ t h` is onto for bijective `t` (explicit right inverse via `frob1_comp`);
* `frobPC_surjective`: every `frobPC Λ π Γ I ψ t h hI i` is onto (bijective `t`, exact boundary conjugation);
* **`frobPC_bijective_true`**: for the true boundary data of any `ψ` and finite `Λ`, every `frobPC` is bijective.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace RamanujanPetersson.GOS

open CurveCoh PerfectCx Lefschetz CupDuality

section Gen

end Gen

section PC

end PC

section True

open Places Residue CP4a
open scoped Polynomial

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

set_option maxHeartbeats 800000 in
theorem frobPC_bijective_true {Λ : Type} [CommRing Λ] [Finite Λ] {Gf : Type} [Group Gf]
    (π : Pi1 (Rfin Fq F) F →* Gf) {S : Type} [Finite S]
    (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S) (ψ : Pi1 (Rfin Fq F) F)
    [∀ i, Module.Finite Λ (PC Λ π (pi1geo (Rfin Fq F) F (Fintype.card Fq)) D.inertia i)] (i : ℕ) :
    Function.Bijective (frobPC Λ π (pi1geo (Rfin Fq F) F (Fintype.card Fq)) D.inertia ψ (trueTau D ψ)
      (trueH D ψ) (trueCompat D ψ) i) :=
  frobPC_bijective (Λ := Λ) π _ D.inertia ψ _ _ _ (trueTw_ht D ψ)
    (fun s g _ hg => (inert_conj_iff (trueTau_smul D ψ s) g).1 hg) i

end True

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtOrth_AsVan =====
section

/-!
# S4-EtOrth, part 18 (COUNT, C7 for `N = 1`): `H¹_c(L_ψ(f)) = 0` in the `π₁` model

For the Artin-Schreier cover of `f ∈ R_fin` of degree `N = 1` with `π₁^geo ↠ Gal(M_f/K)`:
**`subsingleton_h1c_as_one`** (every finite `𝔽_l`-representation `τ`: `h¹_c = 0` by `finrank_h1c_as` and the
finiteness `finite_h1c_gos`), the rank-one representation **`asRepL`** `g ↦ ψ(val g)` with
**`lpsi_eq_asRepL`** `lpsi f = asRepL ∘ asPi`, and **`subsingleton_h1c_lpsi_one`**: `H¹_c(lpsi f) = 0` over every
finite ring `Λ` killed by `l^m` (dévissage `dev_subsingleton` from the base case **`subsingleton_h1c_as_int`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- The character `g ↦ ψ(val g)` of the AS group. -/
def asChi {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ) :
    (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) →* Λ where
  toFun g := ψ (h.val g)
  map_one' := (congrArg ψ h.val_one).trans (AddChar.map_zero_eq_one ψ)
  map_mul' a b := (congrArg ψ (h.val_mul a b)).trans (AddChar.map_add_eq_mul ψ _ _)

/-- The rank-one representation `g ↦ ψ(val g)` of the AS group on `Λ`. -/
def asRepL {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ) :
    Representation Λ (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) Λ :=
  (Algebra.lmul Λ Λ).toRingHom.toMonoidHom.comp (asChi Fq f h ψ)

end AS

end RamanujanPetersson.EtOrth

end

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

/-- The AS character `g ↦ ψ(val g)` acting by scalars on a `Λ`-module `W`. -/
def asRepW {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
    (W : Type) [AddCommGroup W] [Module Λ W] :
    Representation Λ (asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) W :=
  (Algebra.lsmul Λ Λ W).toRingHom.toMonoidHom.comp (asChi Fq f h ψ)

theorem asRepW_apply {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
    (W : Type) [AddCommGroup W] [Module Λ W] (g : asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) (w : W) :
    asRepW Fq f h ψ W g w = ψ (h.val g) • w := rfl

/-- Every `Λ`-linear map is equivariant for the scalar AS character. -/
theorem isEquivariant_asRepW {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
    {W W' : Type} [AddCommGroup W] [Module Λ W] [AddCommGroup W'] [Module Λ W'] (φ : W →ₗ[Λ] W') :
    IsEquivariant ((asRepW Fq f h ψ W).comp (asPi Fq f)) ((asRepW Fq f h ψ W').comp (asPi Fq f)) φ :=
  fun _ _ => φ.map_smul _ _

theorem isOpen_ker_asRepW {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
    (W : Type) [AddCommGroup W] [Module Λ W] :
    IsOpen (((asRepW Fq f h ψ W).comp (asPi Fq f)).ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))) :=
  isOpen_comp_ker (asPi Fq f) (asRepW Fq f h ψ W) (isOpen_ker_asPi Fq f)

end AS

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_FreeE =====
section

/-!
# S4-EtOrth, part 25: **COUNT** `H⁰_c(A¹_K, L_ψ(f)) = 0` and `H¹_c(A¹_K, L_ψ(f))` free of rank `N - 1`

For `K` algebraically closed and algebraic over `𝔽_q`, `f ∈ K[T]` of degree `N ≥ 1` with `p ∤ N`, and `Λ` a finite
local ring with principal maximal ideal, killed by `l^n` (`l ≠ p`), with `ψ a - 1` a unit for some `a`:
**`lpsiCount`**. `H⁰_c` is S4-EtPD2-A; `H¹_c` goes through `h1cLpsiEquiv` (étale ↔ `π₁`), `lpsi_trace` to the finite
field `F = 𝔽_q(coefficients of f)` (**`basis_lpsi_K`**), `lpsi_phiG`/`h1cA1` (`k[X]` ↔ `R_fin`) and the `π₁`-model
freeness `basis_h1c_asRepW` (**`basis_h1c_kX`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtLpsi

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- The rank-one AS representation is the scalar one on `W = Λ`. -/
theorem asRepL_eq_asRepW {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ) :
    asRepL Fq f h ψ = asRepW Fq f h ψ Λ :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => rfl

end AS

section One

end One

section Field

end Field

section Main

end Main

end RamanujanPetersson.EtOrth

end

end


