-- Prove2me | Definitions.hex_77.hex_03.Def_RPLib_FX_Lisse2D_054
-- name    : RPLib_FX_Lisse2D_054
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:15:09.251758+00:00
-- url     : https://prove2.me/theorems/77030117-9b02-57cd-a0f7-c9cd0fbeead2
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 054
-- statement:
--   File 054 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
--   * `S4.Def_RP_CP4a_Main`: S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)
--   * `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
--   * `S4.Def_RP_HattoriStallings_Complex`: Hattori–Stallings traces, part B2: bounded complexes (Lefschetz numbers)
--   * `S4.Def_RP_GOS_B_Cot2`: S4-GOS-B, part Cot2: the cotrace Weil differential and abstract Riemann-Hurwitz (O2b)
--   * `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
--   * `S4.Def_RP_GOS_B_Ass`: S4-GOS-B, part Ass: the character of the perfect complex is `Φ`, given the subgroup sums (O6) and `hfin`
--   * `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
--   * `S4.Def_RP_Lisse2D_StkR`: S4-Lisse2D, part 1b: `Λ`-linear stalks of `R^q f_!`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_28.Def_RPLib_FX_Lisse2D_040
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 054

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4a_BdS`: S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty
* `S4.Def_RP_CP4a_Main`: S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)
* `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
* `S4.Def_RP_HattoriStallings_Complex`: Hattori–Stallings traces, part B2: bounded complexes (Lefschetz numbers)
* `S4.Def_RP_GOS_B_Cot2`: S4-GOS-B, part Cot2: the cotrace Weil differential and abstract Riemann-Hurwitz (O2b)
* `S4.Def_RP_PerfectCx_Red`: S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)
* `S4.Def_RP_GOS_B_Ass`: S4-GOS-B, part Ass: the character of the perfect complex is `Φ`, given the subgroup sums (O6) and `hfin`
* `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
* `S4.Def_RP_Lisse2D_StkR`: S4-Lisse2D, part 1b: `Λ`-linear stalks of `R^q f_!`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CP4a_BdS =====
section

/-!
# S4-CP4a, part f3: the boundary data over `∞` exist, finite and nonempty

* `bdrySetoid`, `BdryS`, `bdryData`: for any chart `R0`, the `π₁^geo`-orbits of nonzero primes of the pro-chart
  with chosen representatives form a `BdryData` whose `B` is exactly `IsBdryPrime` (`bdryData_B`).
* For `R0 = Rinf` of a function field `F/𝔽_q`: `piInf_mem` (`π_∞` lies under every boundary prime),
  `bres_pow_card` (all residues lie in `𝔽_{q^M}`, `M = (#Rinf/(π_∞))!`), `finite_bdry` (any boundary data over `∞`
  has finitely many points: `s ↦ sres s` factors through the finite ring `Rinf/(π_∞)` into `𝔽_{q^M}`) and
  `nonempty_bdry` (lying over a place at `∞`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section Orb

end Orb

section Setoid

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)
  (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]

set_option synthInstance.maxHeartbeats 200000 in
/-- Two boundary primes are equivalent iff they lie in one `π₁^geo`-orbit. -/
abbrev bdrySetoid : Setoid {Q : Ideal (proChart A K R0) // IsBdryPrime A K R0 Q} :=
  orbSetoid (X := Ideal (proChart A K R0)) (pi1geo A K q) (IsBdryPrime A K R0)

/-- The geometric boundary points over the chart `R0`. -/
def BdryS : Type := Quotient (bdrySetoid A K q R0)

set_option synthInstance.maxHeartbeats 200000 in
/-- The canonical boundary data: all nonzero primes, one representative per `π₁^geo`-orbit. -/
def bdryData : BdryData A K q R0 (BdryS A K q R0) where
  B := IsBdryPrime A K R0
  B_smul := isBdryPrime_smul A K R0
  P s := (Quotient.out s).1
  mem s := (Quotient.out s).2
  cover Q hQ := by
    obtain ⟨g, hg, h⟩ := (orbSetoid_r _ _).1 (Quotient.mk_out (s := bdrySetoid A K q R0) ⟨Q, hQ⟩)
    exact ⟨Quotient.mk _ ⟨Q, hQ⟩, g, hg, h⟩
  disj s t g hg h := Quotient.out_equiv_out.1 ((orbSetoid_r _ _).2 ⟨g, hg, h⟩)

theorem bdryData_B (Q : Ideal (proChart A K R0)) : (bdryData A K q R0).B Q ↔ IsBdryPrime A K R0 Q := Iff.rfl

end Setoid

section Fin

end Fin

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Main =====
section

/-!
# S4-CP4a, part h: the assembled Lefschetz point count (Core B as a hypothesis)

For a function field `F/𝔽_q` with full constant field (`hk`), its affine chart `U = Spec Rfin` (the complement of
the places over `∞` of `𝔽_q(x)`) and every prime `l ∤ q`, `n > 0`, ASSUMING the Core B statement `CoreBHyp hk l`:
* `lefschetz_point_count`: for EVERY lift `φ` of the arithmetic Frobenius to `π₁(U)` and every `m ≥ 1`,
  `Tr(F^m | H²_c(Ū, ℤ/l^n)) - Tr(F^m | H¹_c(Ū, ℤ/l^n)) = #U(𝔽_{q^m})` in `ℤ/l^n`, where
  `#U(𝔽_{q^m}) := #Hom_{𝔽_q}(Rfin, L)` for any finite `L/𝔽_q` of degree `m`, the cohomology is the S4-CurveCoh
  cohomology with the canonical boundary data over `∞` and `F` is geometric Frobenius (`φ⁻¹`).
* `cp4a_lefschetz`: the same with a Frobenius lift that exists (`exists_frobLift`), so the statement is not vacuous;
  `finite_bdryS` / `nonempty_bdryS`: the canonical boundary is a nonempty finite set.
No hypothesis other than Core B is left: the Frobenius lift, the roots of unity, the units `N` in the charts,
the boundary data and the inertia lifting are all constructed (parts f1-f4).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section Main

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p]

/-- The canonical boundary data of `U` over `∞` (one prime of the pro-chart per `π₁^geo`-orbit). -/
abbrev bdryInf (Fq F : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] [Field F] [Algebra Fq F]
    [Algebra Fq[X] F] [Algebra (RatFunc Fq) F] [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F]
    [FunctionField Fq F] [Algebra.IsSeparable (RatFunc Fq) F] :
    BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F)) :=
  bdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F)

end Main

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_EtArith_A_FrobNat =====
section

/-!
# S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`

* `hcMapU c a n : H^n_c(X, F) →+ H^n_c(X, G)` for a sheaf map `a : F ⟶ G` (`S = univ`);
* `hcIso_natural`: `hcIso` (S4-EtPBC-B) commutes with `hcMapU`.
(Part 6b, `Def_RP_EtArith_A_FrobNatB`: `hcTr_natural`, `arithHc_natural`, `frobHc_natural`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section ExtAlg

end ExtAlg

variable {Λ : Type u} [CommRing Λ]

section Map

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem hcMapU_apply {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c a n x = x.comp (Ext.mk₀ ((c.ext Λ).map ((cutUnivIso F).hom ≫ a ≫ (cutUnivIso G).inv)))
      (add_zero n) := rfl

end Map

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_HattoriStallings_Core =====
section

/-!
# Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)

A `R[G]`-module is a representation `ρ : Representation R G P` on a free finite `R`-module `P`.
Projectivity over `R[G]` is expressed by Higman's criterion (`IsHigman ρ E`:
`∑ h, ρ h ∘ E ∘ ρ h⁻¹ = id`). The Hattori–Stallings trace of an equivariant `φ` is the class function
`hs ρ φ c = ∑_{g ∈ c} Tr_R (ρ g⁻¹ ∘ φ ∘ E)`; it is independent of `E` and is the vector of class-sum
coordinates of the classical HS trace in `R[G]/[R[G], R[G]]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap

section ClassSum

end ClassSum

section Higman

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {T : Type*} [AddCommGroup T] [Module R T]

variable {ρ : Representation R G P} {σ : Representation R G Q}

variable [Module.Free R P] [Module.Finite R P] [Module.Free R Q] [Module.Finite R Q]

/-- `hs` is computed by ANY Higman datum. -/
theorem hs_eq {E : P →ₗ[R] P} (hE : IsHigman ρ E) {φ : P →ₗ[R] P} (hφ : IsEquivariant ρ ρ φ) :
    hs ρ φ = classSum (hsFun ρ E φ) := by
  have hp : IsProj ρ := ⟨E, hE⟩
  rw [hs, dif_pos hp]
  have := classSum_hsFun_comp_comm hp.choose_spec hE LinearMap.id φ isEquivariant_id hφ
  simpa using this

/-- Trace property across two projective representations. -/
theorem hs_comp_comm (hρ : IsProj ρ) (hσ : IsProj σ) (f : P →ₗ[R] Q) (g : Q →ₗ[R] P)
    (hf : IsEquivariant ρ σ f) (hg : IsEquivariant σ ρ g) :
    hs ρ (g ∘ₗ f) = hs σ (f ∘ₗ g) := by
  obtain ⟨EP, hP⟩ := hρ
  obtain ⟨EQ, hQ⟩ := hσ
  rw [hs_eq hP (hg.comp hf), hs_eq hQ (hf.comp hg)]
  exact classSum_hsFun_comp_comm hP hQ f g hf hg

end Higman

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_HattoriStallings_Twisted =====
section

/-!
# Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change

* `trace_inv_comp_eq_sum`, `trace_inv_comp_eq_card_mul_hs`:
  `Tr_R (ρ γ⁻¹ ∘ φ) = ∑_h hsFun (h⁻¹ γ h) = |Z(γ)| · hs φ [γ]` (`trace_eq_card_mul_hs_one` for `γ = 1`).
* `trace_coinvMap_tprod` (SGA 4½ *Rapport*, twisted trace formula): on the coinvariants
  `(P ⊗ M)_G = P ⊗_{R[G]} M`, `Tr (φ ⊗ ψ) = ∑_g hsFun E φ g · Tr (τ g⁻¹ ∘ ψ) = ∑_c hs φ c · χ_ψ c`.
* `hs_baseChange`: `hs` commutes with base change `R → A` (e.g. reduction `ZMod (ℓ^n) → ZMod (ℓ^m)`).
* `hs_conj`: invariance under equivariant isomorphisms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section TraceRel

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}
variable [Module.Free R P] [Module.Finite R P]

/-- `Tr_R (ρ γ⁻¹ ∘ φ) = |Z(γ)| · hs φ [γ]`. -/
theorem trace_inv_comp_eq_card_mul_hs (hρ : IsProj ρ) {φ : P →ₗ[R] P}
    (hφ : IsEquivariant ρ ρ φ) (γ : G) :
    trace R P (ρ γ⁻¹ ∘ₗ φ) =
      (Nat.card {z : G // z⁻¹ * γ * z = γ} : R) * hs ρ φ (ConjClasses.mk γ) := by
  obtain ⟨E, hE⟩ := hρ
  rw [trace_inv_comp_eq_sum hE hφ, hs_eq hE hφ, sum_conj_eq_card_mul_classSum]

end TraceRel

section Coinv

end Coinv

section Twisted

end Twisted

section BaseChange

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}
variable (A : Type*) [CommRing A] [Algebra R A]

variable {A}

variable [Module.Free R P] [Module.Finite R P]

/-- **Compatibility with base change** (e.g. reduction `ZMod (ℓ^n) → ZMod (ℓ^m)`). -/
theorem hs_baseChange (hρ : IsProj ρ) {φ : P →ₗ[R] P} (hφ : IsEquivariant ρ ρ φ)
    (c : ConjClasses G) :
    hs (repBaseChange A ρ) (φ.baseChange A) c = algebraMap R A (hs ρ φ c) := by
  obtain ⟨E, hE⟩ := hρ
  have hf : hsFun (repBaseChange A ρ) (E.baseChange A) (φ.baseChange A) =
      fun g => algebraMap R A (hsFun ρ E φ g) := funext fun g => hsFun_baseChange E φ g
  rw [hs_eq hE.baseChange hφ.baseChange, hs_eq hE hφ, ← classSum_algebraMap, hf]

end BaseChange

section Conj

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {ρ : Representation R G P} {σ : Representation R G Q}
variable [Module.Free R P] [Module.Finite R P] [Module.Free R Q] [Module.Finite R Q]

/-- `hs` is invariant under equivariant isomorphisms. -/
theorem hs_conj (hρ : IsProj ρ) (e : P ≃ₗ[R] Q) (he : IsEquivariant ρ σ e.toLinearMap)
    {φ : P →ₗ[R] P} (hφ : IsEquivariant ρ ρ φ) :
    hs σ (e.toLinearMap ∘ₗ φ ∘ₗ e.symm.toLinearMap) = hs ρ φ := by
  have he' : IsEquivariant σ ρ e.symm.toLinearMap := isEquivariant_iff.2 fun g x => by
    apply e.injective
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, ← LinearEquiv.coe_coe, he.apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have hσ : IsProj σ := hρ.retract he' he (LinearMap.ext fun x => by simp)
  have := hs_comp_comm hσ hρ e.symm.toLinearMap (e.toLinearMap ∘ₗ φ) he' (he.comp hφ)
  rw [← LinearMap.comp_assoc, this]
  congr 1
  exact LinearMap.ext fun x => by simp

end Conj

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_HattoriStallings_Complex =====
section

/-!
# Hattori–Stallings traces, part B2: bounded complexes (Lefschetz numbers)

A bounded complex of projective `R[G]`-modules is a family `ρ i : Representation R G (P i)`
(`i ∈ ℕ`, only `i ≤ N` matters) with equivariant differentials `d i : P i → P (i+1)`.
The Lefschetz number of an endomorphism `φ` is the alternating sum of Hattori–Stallings traces
`lefschetz ρ N φ = ∑_{i ≤ N} (-1)^i hs (φ i)`.

* `lefschetz_sub_eq`, `lefschetz_homotopy`: homotopic maps have the same Lefschetz number.
* `lefschetz_eq_zero_of_contractible`: contractible complexes have Lefschetz number `0`.
* `lefschetz_ses`: additivity on termwise short exact sequences of complexes.
* `lefschetz_coinv`: the twisted trace formula for complexes (SGA 4½ *Rapport*).
* `lefschetz_baseChange`: compatibility with base change (reduction mod `ℓ^m`).
* `lefschetz_trace_inv_comp`, `lefschetz_trace`: `∑ (-1)^i Tr (γ⁻¹ ∘ φ i) = |Z(γ)| · L(φ)[γ]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section Complex

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : ℕ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable [∀ i, Module.Free R (P i)] [∀ i, Module.Finite R (P i)]

variable {ρ : ∀ i, Representation R G (P i)}

/-- `∑ (-1)^i Tr_R (ρ γ⁻¹ ∘ φ i) = |Z(γ)| · L(φ)[γ]`. -/
theorem lefschetz_trace_inv_comp (hρ : ∀ i, IsProj (ρ i)) {φ : ∀ i, P i →ₗ[R] P i}
    (hφ : ∀ i, IsEquivariant (ρ i) (ρ i) (φ i)) (N : ℕ) (γ : G) :
    ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i * trace R (P i) (ρ i γ⁻¹ ∘ₗ φ i) =
      (Nat.card {z : G // z⁻¹ * γ * z = γ} : R) * lefschetz ρ N φ (ConjClasses.mk γ) := by
  have key : ∀ i, trace R (P i) (ρ i γ⁻¹ ∘ₗ φ i) =
      (Nat.card {z : G // z⁻¹ * γ * z = γ} : R) * hs (ρ i) (φ i) (ConjClasses.mk γ) :=
    fun i => trace_inv_comp_eq_card_mul_hs (hρ i) (hφ i) γ
  simp only [key, lefschetz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Complex

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_GOS_B_Cot2 =====
section

/-!
# S4-GOS-B, part Cot2: the cotrace Weil differential and abstract Riemann-Hurwitz (O2b)

For `c : Cotrace dK dL` and a Weil differential `η ∈ Ω_K(W)`:
* `omega`: `α ↦ η (T s)` for any semilocal `s ≡ α mod A_L(con W + d)` (F1; F2 makes it well defined);
* `omega_apply`: `ω α = η (T s)` whenever `α - s ∈ A_L(con W + d)`, `s ∈ S`;
* `omega_mem_Omega`: `ω ∈ Ω_L(con W + d)`;
* `eta_mem_of_omega_mem`: F4 + R turn `ω ∈ Ω_L(con W + d + Q0)` into `η ∈ Ω_K(W + pr Q0)`;
* **`isCanonical_con`**: `W` canonical for `K` ⟹ `con W + d` canonical for `L`.
-/

set_option autoImplicit false

noncomputable section

open WithZero RamanujanPetersson.RR

namespace RamanujanPetersson.GOS

variable {Fq K L ιK ιL : Type*} [Field Fq] [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
  [Algebra K L] [IsScalarTower Fq K L]

namespace Cotrace

variable {dK : Data Fq K ιK} {dL : Data Fq L ιL} (c : Cotrace dK dL)
variable {W : ιK →₀ ℤ} {η : Module.Dual Fq dK.adeles}

/-- **Riemann-Hurwitz, abstract form.** `con W + d` is canonical for `L` if `W` is canonical for `K`. -/
theorem isCanonical_con (hW : dK.IsCanonical W) : dL.IsCanonical (c.con W + c.d) := by
  classical
  obtain ⟨η, hη0, hηW⟩ := hW
  have hη : η ∈ dK.Omega W := (hηW W).2 le_rfl
  have hmax : ∀ D, c.omega hη ∈ dL.Omega D ↔ D ≤ c.con W + c.d := by
    intro D
    refine ⟨fun hD => ?_, fun hD => dL.Omega_anti hD (c.omega_mem_Omega hη)⟩
    by_contra hle
    obtain ⟨Q0, hQ0⟩ : ∃ Q0, (c.con W + c.d) Q0 < D Q0 := by
      by_contra h
      push Not at h
      exact hle h
    have h1 : c.con W + c.d + Finsupp.single Q0 1 ≤ D ⊔ (c.con W + c.d) := by
      intro Q
      rw [Finsupp.add_apply, Finsupp.sup_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; exact le_sup_of_le_left (by omega)
      · rw [add_zero]; exact le_sup_right
    have h2 : c.omega hη ∈ dL.Omega (D ⊔ (c.con W + c.d)) := by
      rw [dL.Omega_sup]; exact ⟨hD, c.omega_mem_Omega hη⟩
    have h4 := (hηW _).1 (c.eta_mem_of_omega_mem hη Q0 (dL.Omega_anti h1 h2)) (c.pr Q0)
    simp at h4
  refine ⟨c.omega hη, fun h0 => ?_, hmax⟩
  have hne : Nonempty ιK := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply hη0
    ext α
    have : α = 0 := Subtype.ext (funext fun i => isEmptyElim i)
    simp [this]
  obtain ⟨P0⟩ := hne
  have h5 := (hmax (c.con W + c.d + Finsupp.single (c.sec P0) 1)).1 (by rw [h0]; exact Submodule.zero_mem _)
    (c.sec P0)
  simp at h5

end Cotrace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_PerfectCx_Red =====
section

/-!
# S4-PD (5), E3: reduction mod `t` (e.g. `ℓⁿ → ℓᵐ`)

`Λ' = Λ/(t)` is encoded as a `Λ`-algebra with `algebraMap` onto, `t ↦ 0` and kernel `t Λ`. A `Λ`-linear `f : V → V'`
onto a `Λ'`-module with kernel in `t V` induces `Λ' ⊗ V ≃ V'` (`redEquiv`), which intertwines base changes of maps
compatible with the reductions (`redEquiv_comm`); Hattori–Stallings traces then reduce (`hs_red_of`). For
`A = Λ[Gf]`: coefficientwise reduction `redA` (onto, kernel `t A`) and the induced map on cocycles
`redZ1 : Z¹(Δ; Λ[Gf]) → Z¹(Δ; Λ'[Gf])`, onto with kernel `t Z¹` under `H2All` (`redZ1_surjective`, `redZ1_ker`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings TensorProduct

noncomputable section

section BC

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] (t : Λ)
  (hsurj : Function.Surjective (algebraMap Λ Λ')) (ht : algebraMap Λ Λ' t = 0)
  {V V' : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Module Λ' V']
  [IsScalarTower Λ Λ' V']

variable {W W' : Type} [AddCommGroup W] [Module Λ W] [AddCommGroup W'] [Module Λ W'] [Module Λ' W']
  [IsScalarTower Λ Λ' W']

variable {G : Type} [Group G] [Fintype G]

include hsurj ht in
/-- **Reduction of Hattori–Stallings traces**: if `f : V → V'` is onto with kernel in `t • V` and intertwines `ρ, φ`
with `ρ', φ'`, then `hs ρ' φ' = algebraMap (hs ρ φ)`. -/
theorem hs_red_of [Module.Free Λ V] [Module.Finite Λ V] [Module.Free Λ' V'] [Module.Finite Λ' V']
    {ρ : Representation Λ G V} (hρ : IsProj ρ) {ρ' : Representation Λ' G V'} {φ : V →ₗ[Λ] V}
    (hφ : RamanujanPetersson.HattoriStallings.IsEquivariant ρ ρ φ) (φ' : V' →ₗ[Λ'] V') (f : V →ₗ[Λ] V') (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 → ∃ y, x = t • y) (hfρ : ∀ g x, f (ρ g x) = ρ' g (f x))
    (hfφ : ∀ x, f (φ x) = φ' (f x)) (c : ConjClasses G) :
    hs ρ' φ' c = algebraMap Λ Λ' (hs ρ φ c) := by
  let e := redEquiv t hsurj ht f hf hk
  have he : RamanujanPetersson.HattoriStallings.IsEquivariant (repBaseChange Λ' ρ) ρ' e.toLinearMap := isEquivariant_iff.2 fun g u =>
    redEquiv_comm t hsurj ht f hf hk f hf hk (ρ g) (ρ' g) (hfρ g) u
  have hφ' : e.toLinearMap ∘ₗ φ.baseChange Λ' ∘ₗ e.symm.toLinearMap = φ' := LinearMap.ext fun y => by
    obtain ⟨u, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact redEquiv_comm t hsurj ht f hf hk f hf hk φ φ' hfφ u
  rw [← hφ', hs_conj hρ.baseChange e he hφ.baseChange]
  exact hs_baseChange hρ hφ c

end BC

section RedA

end RedA

section RedZ1

end RedZ1

end

end PerfectCx
end RamanujanPetersson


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
variable {p e : ℕ} [Fact p.Prime] [CharP K p]
variable [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))] [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))] {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)

omit [Fintype Gf] in
/-- `chi^{l,1}(g^l) = chi^{l,1}(g)`. -/
theorem chiPC_pow_prime_one (l : ℕ) [Fact l.Prime]
    [∀ i, Module.Free (ZMod (l ^ 1))
      (PC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)]
    [∀ i, Module.Finite (ZMod (l ^ 1))
      (PC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)] (g : Gf) :
    chiPC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia (g ^ l) =
      chiPC (ZMod (l ^ 1)) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia g := by
  have key : ∀ N : ℕ, N = l → ∀ [∀ i, Module.Free (ZMod N)
      (PC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)]
      [∀ i, Module.Finite (ZMod N)
      (PC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia i)],
      chiPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia (g ^ l) =
        chiPC (ZMod N) π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia g := by
    intro N hN
    subst hN
    intro _ _
    exact chi_pow_prime _ 2 g
  exact key (l ^ 1) (pow_one l)

end Ass

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtOrth_Fib =====
section

/-!
# S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`

`S` noetherian, locally of finite type over `K` (algebraically closed), `A^1_S = A^1_K ×_K S` with the
compactification `A1.cptOver K gS`.
* `fibSec K gS s : A^1_K ⟶ A^1_S`, the fibre at a `K`-rational geometric point `s` (through `fibA1Iso`);
  `fibSec_fst : fibSec ≫ pr_1 = 𝟙`, `fibSec_snd : fibSec ≫ pr_2 = (_ ⟶ Spec Ω) ≫ s.pt`;
* **`isZero_rshriek_A1_of_fib`**: if `H^q_c(A^1_K, fibSec^* F) = 0` at every `K`-rational `s`, then `R^q pr_! F = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C2

section Sec

end Sec

section Van

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **Fibrewise vanishing**: if `H^q_c(A^1_K, fibSec^* F) = 0` at every `K`-rational geometric point, then
`R^q pr_! F = 0` for `pr : A^1_S ⟶ S`. -/
theorem isZero_rshriek_A1_of_fib (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (q : ℕ)
    (h : ∀ (s : GeomPt S) [IsIso (s.pt ≫ gS)],
      Subsingleton ((A1.cpt K).Hc Λ Set.univ ((pull (fibSec K gS s) Λ).obj F) q)) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj F) := by
  refine isZero_of_closed gS _ fun x hx => ?_
  show IsZero (stalk Λ _ x)
  have := isIso_geomPtAt gS x hx
  obtain ⟨e⟩ := rshriek_stalk_A1 K Λ p l hl m hΛ gS (geomPtAt x) F q
  have h1 := subsingleton_fib_of_sec K Λ gS (geomPtAt x) F q (h (geomPtAt x))
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

end Van

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_LineBC =====
section

/-!
# S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`

* `bcbcIso`: the iterated base change `(c ×_B S) ×_S Y` and `c ×_B Y` are isomorphic compactification data;
* **`lineBcIso`**: for a family `F` on `A¹_T × S` and a line `g : A¹_s ⟶ S` over `K`,
  `g^* R^q pr_! F ≅ R^q pr_! ((1 × g)^* F)` (S4-EtPBC-C3 `bcIsoBC` + `cptTr` along `bcbcIso`);
* `hcIsoOfIso`: `H^n_c` along an isomorphism of sheaves;
* **`fovLine_bc`**: `H⁰_c(A¹_s, g^* R¹ pr_! F) = 0` whenever `(1 × g)^* F ≅ L_ψ(P(T) + s·l(T)) ⊗ pr_T^* M`
  (FOV-LINE for `lineSh`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

universe u

section BcBc

end BcBc

section Line

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]
  (hg : g ≫ gS = A1.toSpecK K)

/-- **Base change along a line** `g : A¹_s ⟶ S` over `K`: `g^* R^q pr_! F ≅ R^q pr_! ((1 × g)^* F)`. -/
def lineBcIso (q : ℕ) (F : EtSh Λ (pullback (A1.toSpecK K) gS)) :
    (pull g Λ).obj ((((A1.cpt K).baseChange gS).Rshriek Λ q).obj F) ≅
      (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ q).obj ((pull (lineMap K gS g hg) Λ).obj F) :=
  bcIsoBC K Λ p l hl m hΛ gS g ((A1.cpt K).baseChange gS) (isTower_bcA1 K gS) q F ≪≫
    ((((A1.cpt K).baseChange gS).baseChange g).Rshriek Λ q).mapIso
      ((pullCongr Λ (lineMap_eq K gS g hg)).app F ≪≫
        (pullCompIso Λ (bcbcIso (A1.cpt K) gS g hg).eX.hom (lineMap K gS g hg)).app F) ≪≫
    ((cptTr (bcbcIso (A1.cpt K) gS g hg) Λ q).app _).symm ≪≫ (RamanujanPetersson.EtLeray.pullIdIso Λ (A1 K)).app _

end Line

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_Lisse2D_StkR =====
section

/-!
# S4-Lisse2D, part 1b: `Λ`-linear stalks of `R^q f_!`

* **`hcIsoL`**: `H^q_c` along a sheaf isomorphism, `Λ`-linearly;
* **`rshriekStalkL`**: `(R^q f_! F)_s ≃ₗ[Λ] H^q_c(X_s, F|X_s)` given `PBCGood` (`pbcEquivL`, `extBC`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.Lisse2D

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLin

universe u

section Iso

variable (Λ : Type u) [CommRing Λ]

/-- **`H^q_c` along a sheaf isomorphism, `Λ`-linearly** (the linear `hcIso`). -/
def hcIsoL {Y B' : Scheme.{u}} {f' : Y ⟶ B'} (c' : Cpt f') {G G' : EtSh Λ Y} (e : G ≅ G') (q : ℕ) :
    c'.Hc Λ Set.univ G q ≃ₗ[Λ] c'.Hc Λ Set.univ G' q :=
  HisoW ((c'.ext Λ).mapIso (cutUnivIso (Λ := Λ) G ≪≫ e ≪≫ (cutUnivIso (Λ := Λ) G').symm)) q

/-- **Stalks of `R^q f_!`, `Λ`-linearly** (the linear `rshriek_stalk`). -/
def rshriekStalkL {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B) (hg : PBCGood Λ c.fbar s)
    (F : EtSh Λ X) (q : ℕ) :
    ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) ≃ₗ[Λ]
      (fibCpt c s).Hc Λ Set.univ ((pull (cptιX c s) Λ).obj F) q :=
  (pbcW c.fbar s hg ((c.ext Λ).obj F) q).trans (HisoW (extBC c s Λ F ≪≫
    ((fibCpt c s).ext Λ).mapIso (cutUnivIso (Λ := Λ) ((pull (cptιX c s) Λ).obj F)).symm) q)

end Iso

end RamanujanPetersson.Lisse2D

end

end


