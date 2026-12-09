-- Prove2me | Definitions.hex_8d.hex_c4.Def_RPLib_FX_Lisse2D_048
-- name    : RPLib_FX_Lisse2D_048
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:13:38.484415+00:00
-- url     : https://prove2.me/theorems/8dc4512b-9d99-5386-a4d6-f8eefed11ebe
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 048
-- statement:
--   File 048 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Kummer_Inf`: S4-Kummer K5c: Kummer classes at the boundary (generic core)
--   * `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
--   * `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
--   * `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
--   * `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
--   * `S4.Def_RP_TameInertia_Up`: Tame inertia, part Up: the upper bound `#Hom(I, ℤ/N) ≤ N` (S4-PD item (2), T2 + T3)
--   * `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
--   * `S4.Def_RP_TameInertia_Stab`: Tame inertia, part Stab: the decomposition group fixes the small root (S4-PD item (2), T10a)
--   * `S4.Def_RP_Cone_LocKum`: S4-PD (4), E4L part 1: local Kummer theory at a finite level, for subgroups of an inertia group
--   * `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
--   * `S4.Def_RP_Cone_ResOrb`: S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate
--   * `S4.Def_RP_Cone_ResRad`: S4-PD (4), E4B part 5a: radicands in constant levels, and normalisation along constant extensions
--   * `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
--   * `S4.Def_RP_Cone_ResSum`: S4-PD (4), E4B part 4: the residue theorem at a level
--   * `S4.Def_RP_Cone_ResMax`: S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels
--   * `S4.Def_RP_Cone_ResTr`: S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation
--   * `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
--   * `S4.Def_RP_Cone_TwNorm`: S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation
--   * `S4.Def_RP_EtOrth_AsDat`: S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 048

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Kummer_Inf`: S4-Kummer K5c: Kummer classes at the boundary (generic core)
* `S4.Def_RP_Kummer_InfMain`: S4-Kummer K5c: parabolic Kummer classes (main theorem)
* `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
* `S4.Def_RP_ArtinSchreier`: S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)
* `S4.Def_RP_Cone_CdSub`: S4-PD (4)/(5), E1: `cd_l ≤ 1` for every CLOSED subgroup of `π₁^geo` (e.g. boundary inertia groups)
* `S4.Def_RP_TameInertia_Up`: Tame inertia, part Up: the upper bound `#Hom(I, ℤ/N) ≤ N` (S4-PD item (2), T2 + T3)
* `S4.Def_RP_TameInertia_Fix`: Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)
* `S4.Def_RP_TameInertia_Stab`: Tame inertia, part Stab: the decomposition group fixes the small root (S4-PD item (2), T10a)
* `S4.Def_RP_Cone_LocKum`: S4-PD (4), E4L part 1: local Kummer theory at a finite level, for subgroups of an inertia group
* `S4.Def_RP_Cone_ResFrob`: S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees
* `S4.Def_RP_Cone_ResOrb`: S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate
* `S4.Def_RP_Cone_ResRad`: S4-PD (4), E4B part 5a: radicands in constant levels, and normalisation along constant extensions
* `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
* `S4.Def_RP_Cone_ResSum`: S4-PD (4), E4B part 4: the residue theorem at a level
* `S4.Def_RP_Cone_ResMax`: S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels
* `S4.Def_RP_Cone_ResTr`: S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation
* `S4.Def_RP_Cone_ResAsm`: S4-PD E4S arithmetic ResA, part 4: cover points and inertia in the S3 chart
* `S4.Def_RP_Cone_TwNorm`: S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation
* `S4.Def_RP_EtOrth_AsDat`: S4-EtOrth, part 11 (COUNT, C1-C2): the Galois data of `L_ψ(f)` over `𝔽_q(T)`
* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Kummer_Inf =====
section

/-!
# S4-Kummer K5c: Kummer classes at the boundary (generic core)

`R0` is a chart of the boundary (for curves `R0 = Rinf`), `proChart A K R0` its integral closure in `K_U`.
* `mem_curveH1par_iff` (a): with trivial `ZMod N` coefficients, `kclass α ∈ H¹_par` iff `α` is fixed by the geometric
  boundary inertia `I_s ∩ π₁^geo`.
* `fixed_of_bdry_inertia` (b-core): an inertia element of the pro-chart fixing a finite level `M` fixes every `N`-th
  root of `a ∈ M` with `I^N (a) = 1` over `R0` (restriction to a finite level + `fixed_of_inertia`).
* `inertia_le_pi1geo`: boundary inertia fixes the constants (it lies in `π₁^geo`).
* `BdryLift` (explicit TRUE hypothesis: inertia groups surject under restriction) and `mem_maxUnram_of_fixed`
  (c-core): an element of `K_U` fixed by all boundary inertia lies in the maximal extension unramified over `R0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

/-! ## (a) Parabolic Kummer classes -/

section Par

end Par

/-! ## Restriction of pro-chart inertia to finite levels -/

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] (R0 : Type) [CommRing R0] [Algebra R0 K]

/-- The integral closure of `R0` in a finite level `L ≤ K_U`, mapped into the pro-chart. -/
def inclU {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) :
    integralClosure R0 L →ₐ[R0] proChart A K R0 :=
  ((IntermediateField.inclusion hLU).restrictScalars R0).mapIntegralClosure

variable {R0}

theorem restrict_mem_inertia {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    {P : Ideal (proChart A K R0)} {g : Pi1 A K} (hg : g ∈ P.inertia (Pi1 A K)) {τ : L ≃ₐ[K] L}
    (hτ : ∀ y : L, ((τ y : L) : AlgebraicClosure K) =
      ((g (IntermediateField.inclusion hLU y) : maxUnram A K) : AlgebraicClosure K)) :
    τ ∈ (P.comap (inclU R0 hLU)).inertia (L ≃ₐ[K] L) := by
  refine AddSubgroup.mem_inertia.2 fun y => ?_
  have h : g • inclU R0 hLU y - inclU R0 hLU y ∈ P := AddSubgroup.mem_inertia.1 hg (inclU R0 hLU y)
  show inclU R0 hLU (τ • y - y) ∈ P
  convert h using 1
  apply Subtype.ext; apply Subtype.ext
  show ((τ (y : L) : L) : AlgebraicClosure K) - ((y : L) : AlgebraicClosure K) =
    ((g ((inclU R0 hLU y : proChart A K R0) : maxUnram A K) : maxUnram A K) : AlgebraicClosure K) -
      ((y : L) : AlgebraicClosure K)
  rw [hτ]
  rfl

/-- **(b-core)** A pro-chart inertia element fixing the finite level `M ∈ unramSet A K` fixes every `α ∈ K_U` with
`α ^ N = a ∈ M`, when `I ^ N (a) = 1` for a fractional ideal `I` of `R0`'s integral closure in `M`. -/
theorem fixed_of_bdry_inertia {M : IntermediateField K (AlgebraicClosure K)} (hM : M ∈ unramSet A K)
    [IsFractionRing (integralClosure R0 M) M] {N : ℕ} [NeZero N] (hN : IsUnit (N : R0))
    {P : Ideal (proChart A K R0)} [P.IsPrime] {g : Pi1 A K} (hg : g ∈ P.inertia (Pi1 A K))
    (hgM : ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → g x = x) {a : M}
    (I : FractionalIdeal (nonZeroDivisors (integralClosure R0 M)) M)
    (hI : I ^ N * FractionalIdeal.spanSingleton _ a = 1)
    (α : maxUnram A K) (hα : (α : AlgebraicClosure K) ^ N = a) : g α = α := by
  obtain ⟨L1, hL1, hle1⟩ := exists_unramSet_of_finite A K {(α : AlgebraicClosure K)} (by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact α.2)
  have hL : L1 ⊔ M ∈ unramSet A K := sup_mem_unramSet A K hL1 hM
  have hLU : L1 ⊔ M ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hL
  haveI : IsGalois K ↥(L1 ⊔ M) := hL.2.1
  have hML : M ≤ L1 ⊔ M := le_sup_right
  obtain ⟨τ, hτ⟩ := exists_restrict hLU g
  have hτI := restrict_mem_inertia hLU hg hτ
  haveI : (P.comap (inclU R0 hLU)).IsPrime := Ideal.IsPrime.comap _
  have hτM : ∀ x : M, τ (IntermediateField.inclusion hML x) = IntermediateField.inclusion hML x := by
    intro x
    apply Subtype.ext
    rw [hτ]
    exact congrArg Subtype.val (hgM ⟨x, hLU (hML x.2)⟩ x.2)
  have hαL : (α : AlgebraicClosure K) ∈ L1 ⊔ M :=
    (le_sup_left : L1 ≤ L1 ⊔ M) (hle1 (IntermediateField.subset_adjoin K _ (by simp)))
  have hpow : (⟨α, hαL⟩ : ↥(L1 ⊔ M)) ^ N = IntermediateField.inclusion hML a :=
    Subtype.ext (by simpa using hα)
  have hfix := fixed_of_inertia hML hN (P.comap (inclU R0 hLU)) τ hτI hτM I hI ⟨α, hαL⟩ hpow
  have h2 := hτ ⟨α, hαL⟩
  rw [hfix] at h2
  exact Subtype.ext h2.symm

variable (A K R0) in
/-- **Inertia lifting** at the chart `R0` (explicit TRUE hypothesis: inertia groups surject under restriction, as in
`CurveCoh.InertiaLift`): an inertia element of a finite Galois level `L ≤ K_U` at a nonzero prime of `R0`'s integral
closure is the restriction of an inertia element of a boundary prime of the pro-chart. -/
def BdryLift : Prop :=
  ∀ (L : IntermediateField K (AlgebraicClosure K)) (hLU : L ≤ maxUnram A K), FiniteDimensional K L →
    IsGalois K L → ∀ Q : Ideal (integralClosure R0 L), Q.IsPrime → Q ≠ ⊥ → ∀ τ ∈ Q.inertia (L ≃ₐ[K] L),
      ∃ P : Ideal (proChart A K R0), IsBdryPrime A K R0 P ∧ ∃ g ∈ P.inertia (Pi1 A K), ∀ y : L,
        ((τ y : L) : AlgebraicClosure K) = ((g (IntermediateField.inclusion hLU y) : maxUnram A K) : AlgebraicClosure K)

/-- **(c-core)** An element of `K_U` fixed by the inertia of every boundary prime of the pro-chart lies in the maximal
extension unramified over `R0` (the normal closure of `K(α)` is unramified over `R0`, by `BdryLift`). -/
theorem mem_maxUnram_of_fixed [IsDomain R0] [IsFractionRing R0 K] (hlift : BdryLift A K R0) (α : maxUnram A K)
    (hfix : ∀ P : Ideal (proChart A K R0), IsBdryPrime A K R0 P → ∀ g ∈ P.inertia (Pi1 A K), g α = α) :
    (α : AlgebraicClosure K) ∈ maxUnram R0 K := by
  have hconj : ∀ σ : Pi1 A K, ∀ P : Ideal (proChart A K R0), IsBdryPrime A K R0 P →
      ∀ g ∈ P.inertia (Pi1 A K), g (σ α) = σ α := by
    intro σ P hP g hg
    have h2 := hfix _ (isBdryPrime_smul A K R0 σ⁻¹ hP) _ (conj_mem_inertia_smul A K R0 σ⁻¹ hg)
    simp only [AlgEquiv.mul_apply, inv_inv] at h2
    have h3 := congrArg σ h2
    rwa [← AlgEquiv.mul_apply σ σ⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at h3
  have haint : IsIntegral K (α : AlgebraicClosure K) := Algebra.IsIntegral.isIntegral _
  set P0 := minpoly K (α : AlgebraicClosure K) with hP0
  have hsep : P0.Separable := by
    rw [hP0, ← IntermediateField.minpoly_eq]
    exact Algebra.IsSeparable.isSeparable K α
  have hroot : ∀ y ∈ P0.rootSet (AlgebraicClosure K), ∃ σ : Pi1 A K,
      ((σ α : maxUnram A K) : AlgebraicClosure K) = y := by
    intro y hy
    have hy0 : aeval y P0 = 0 := (mem_rootSet.1 hy).2
    have hsplit : ((minpoly K α).map (algebraMap K (maxUnram A K))).Splits := Normal.splits inferInstance α
    rw [IntermediateField.minpoly_eq] at hsplit
    have hmem : y ∈ maxUnram A K := (IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).1 hsplit _ hy
    have hmin : minpoly K (⟨y, hmem⟩ : maxUnram A K) = minpoly K α := by
      rw [IntermediateField.minpoly_eq, IntermediateField.minpoly_eq]
      exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible haint) hy0 (minpoly.monic haint)).symm
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.1
      ((Normal.minpoly_eq_iff_mem_orbit (F := K) (E := ↥(maxUnram A K))).1 hmin)
    exact ⟨σ, by rw [← AlgEquiv.smul_def, hσ]⟩
  set E : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K (P0.rootSet (AlgebraicClosure K))
    with hEdef
  have hspl : IsSplittingField K E P0 := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K E := IsSplittingField.finiteDimensional E P0
  have : IsGalois K E := IsGalois.of_separable_splitting_field hsep
  have hEU : E ≤ maxUnram A K := by
    rw [hEdef, IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨σ, hσ⟩ := hroot y hy
    rw [← hσ]
    exact (σ α).2
  have hE : E ∈ unramSet R0 K := by
    refine ⟨inferInstance, inferInstance, fun Q hQ => ?_⟩
    rw [eq_bot_iff]
    intro τ hτ
    rw [Subgroup.mem_bot]
    by_cases hQ0 : Q = ⊥
    · subst hQ0
      haveI : IsFractionRing (integralClosure R0 E) E :=
        integralClosure.isFractionRing_of_finite_extension (A := R0) K E
      exact eq_one_of_mem_inertia_bot hτ
    · obtain ⟨P, hP, g, hg, hgτ⟩ := hlift E hEU inferInstance inferInstance Q hQ hQ0 τ hτ
      obtain ⟨σ', hσ'⟩ : ∃ σ' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ y : E,
          σ' (y : AlgebraicClosure K) = ((τ y : E) : AlgebraicClosure K) :=
        ⟨τ.liftNormal (AlgebraicClosure K), fun y => τ.liftNormal_commutes (AlgebraicClosure K) y⟩
      have hσE : σ' ∈ E.fixingSubgroup := by
        apply mem_fixingSubgroup_adjoin
        intro y hy
        obtain ⟨σ, hσ⟩ := hroot y hy
        have hyE : y ∈ E := IntermediateField.subset_adjoin K _ hy
        have h2 : IntermediateField.inclusion hEU ⟨y, hyE⟩ = σ α := Subtype.ext hσ.symm
        calc σ' y = ((τ ⟨y, hyE⟩ : E) : AlgebraicClosure K) := hσ' ⟨y, hyE⟩
          _ = ((g (IntermediateField.inclusion hEU ⟨y, hyE⟩) : maxUnram A K) : AlgebraicClosure K) :=
              hgτ ⟨y, hyE⟩
          _ = y := by rw [h2, hconj σ P hP g hg]; exact hσ
      ext y
      rw [AlgEquiv.one_apply, ← hσ']
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσE _ y.2
  have hαE : (α : AlgebraicClosure K) ∈ E :=
    IntermediateField.subset_adjoin K _ (mem_rootSet.2 ⟨minpoly.ne_zero haint, minpoly.aeval K _⟩)
  exact le_iSup (fun L : unramSet R0 K => (L : IntermediateField K (AlgebraicClosure K))) ⟨E, hE⟩ hαE

end Chart

end

end Kummer
end RamanujanPetersson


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

/-- **(b)** `N ∣ v(a)` at every prime over `R0` (in any Dedekind model `B`) ⇒ a pro-chart inertia element fixing the
finite level `M ∈ unramSet A K` fixes every `N`-th root of `a`. -/
theorem fixed_of_dvd {M : IntermediateField K (AlgebraicClosure K)} (hM : M ∈ unramSet A K) {N : ℕ} [NeZero N]
    (hN : IsUnit (N : R0)) {a : M} (ha : a ≠ 0) {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra B M]
    [IsFractionRing B M] (hB : ∀ x : M, IsIntegral R0 x ↔ x ∈ (algebraMap B M).range)
    (hv : ∀ v : HeightOneSpectrum B, (N : ℤ) ∣ WithZero.log (v.valuation M a))
    {P : Ideal (proChart A K R0)} [P.IsPrime] {g : Pi1 A K} (hg : g ∈ P.inertia (Pi1 A K))
    (hgM : ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → g x = x)
    (α : maxUnram A K) (hα : (α : AlgebraicClosure K) ^ N = a) : g α = α := by
  haveI : FiniteDimensional K M := hM.1
  haveI : IsGalois K M := hM.2.1
  haveI : IsFractionRing (integralClosure R0 M) M :=
    integralClosure.isFractionRing_of_finite_extension (A := R0) K M
  haveI : IsDedekindDomain (integralClosure R0 M) := integralClosure.isDedekindDomain (A := R0) (K := K) (L := M)
  obtain ⟨I, hI⟩ := exists_pow_mul_spanSingleton_eq_one ha ((forall_dvd_congr_range R0 hB (N : ℤ) a).1 hv)
  exact fixed_of_bdry_inertia hM hN hg hgM I hI α hα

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

-- ===== S4.Def_RP_CP4a_Lift =====
section

/-!
# S4-CP4a, part f4: inertia lifting (`BdryLift`) holds

* `exists_mul_mem_inertia` (abstract, profinite): if `H` acts on `B` with invariants `A'` and `g₁` acts trivially on
  `A' / (P ∩ A')`, then some `g₁ h` (`h ∈ H`) lies in the inertia group of `P`.
* `exists_prime_comap_eq`: lying over along an injective integral algebra map.
* `bdryLift`: `BdryLift A K R0` for every chart ring `R0`: inertia groups of finite levels `L ≤ K_U` at nonzero primes
  are restrictions of inertia groups of boundary primes of the pro-chart.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section AbsLift

end AbsLift

section AbsLiftFix

end AbsLiftFix

section Concrete

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

theorem inclU_injective {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) :
    Function.Injective (inclU R0 hLU) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : proChart A K R0 => ((z : maxUnram A K) : AlgebraicClosure K)) h

/-- Elements of the pro-chart fixed by `Gal(K_U/L)` come from the integral closure of `R0` in `L`. -/
theorem exists_inclU_eq {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    (b : proChart A K R0)
    (hb : ∀ σ ∈ (IntermediateField.restrict hLU).fixingSubgroup, σ (b : maxUnram A K) = b) :
    ∃ y : integralClosure R0 L, inclU R0 hLU y = b := by
  have hmemF : (b : maxUnram A K) ∈ IntermediateField.restrict hLU := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.restrict hLU)]
    exact (IntermediateField.mem_fixedField_iff _ _).2 hb
  have hmemL : ((b : maxUnram A K) : AlgebraicClosure K) ∈ L :=
    (IntermediateField.mem_restrict hLU _).1 hmemF
  let yL : L := ⟨_, hmemL⟩
  have hint : IsIntegral R0 yL := by
    have h1 : IsIntegral R0 (((IntermediateField.inclusion hLU).restrictScalars R0) yL) := b.2
    exact (isIntegral_algHom_iff ((IntermediateField.inclusion hLU).restrictScalars R0)
      (IntermediateField.inclusion hLU).injective).1 h1
  exact ⟨⟨yL, hint⟩, Subtype.ext (Subtype.ext rfl)⟩

/-- A lift `g₁` of an inertia element `τ` acts trivially modulo `P` on the image of the finite level. -/
theorem inclU_sub_mem {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    {Q : Ideal (integralClosure R0 L)} {τ : L ≃ₐ[K] L} (hτ : τ ∈ Q.inertia (L ≃ₐ[K] L))
    {P : Ideal (proChart A K R0)} (hPQ : P.comap (inclU R0 hLU) = Q) {g1 : Pi1 A K}
    (hg1L : ∀ y : L, g1 (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU (τ y))
    (y : integralClosure R0 L) : g1 • inclU R0 hLU y - inclU R0 hLU y ∈ P := by
  have hτy : τ • y - y ∈ Q := AddSubgroup.mem_inertia.1 hτ y
  rw [← hPQ, Ideal.mem_comap] at hτy
  convert hτy using 1
  apply Subtype.ext
  apply Subtype.ext
  show ((g1 (IntermediateField.inclusion hLU (y : L)) : maxUnram A K) : AlgebraicClosure K) -
      ((y : L) : AlgebraicClosure K) = ((τ (y : L) : L) : AlgebraicClosure K) - ((y : L) : AlgebraicClosure K)
  rw [hg1L]
  rfl

end Concrete

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_ArtinSchreier =====
section

/-!
# S4-ArtinSchreier (K1), part 2: the Artin-Schreier character and the sheaves `L_ψ(f)` (Katz pp.12-13)

For `f ∈ A` the roots `y` of `X^q - X + f` (`y - y^q = f`) lie in `K_U` (part 1), and `σ ↦ σ y - y ∈ F_q`
is a continuous character `asChar : π₁(U) → F_q`. At an arithmetic Frobenius of a closed point `P` its value is
`-Tr_{k(P)/F_q}(f mod P)`; at the geometric Frobenius it is `+Tr` (Katz's `ψ(Tr f(x))`).
`L_ψ(f)` is the rank-one lisse sheaf `σ ↦ ψ(asVal σ)`; its eigenvalues are `q`-th roots of unity,
so it is pure of weight `0`. Coefficients: any commutative ring, e.g. `Z_l[ζ_p]` with `ψ_q = ψ ∘ Tr_{F_q/F_p}`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson
namespace ArtinSchreier

section Char

variable (Fq : Type) [Field Fq] [Fintype Fq]
variable (A K : Type) [CommRing A] [Field K] [Algebra A K] [Algebra Fq A] [Algebra Fq K]
  [IsScalarTower Fq A K]

/-- The value does not depend on the root. -/
theorem asVal_eq_of_root (f : A) (σ : Pi1 A K) {y : maxUnram A K}
    (hy : (y : AlgebraicClosure K) ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K)) :
    algebraMap Fq (AlgebraicClosure K) (asVal Fq A K f σ) =
      ((σ y : maxUnram A K) : AlgebraicClosure K) - y := by
  obtain ⟨e, he⟩ := root_sub_root Fq A K (asRoot_mem Fq A K f) hy
  have hyU : y = asRootU Fq A K f + cU Fq A K e := by
    apply Subtype.ext
    show (y : AlgebraicClosure K) = asRoot Fq A K f + (cU Fq A K e : AlgebraicClosure K)
    rw [coe_cU, he]
    ring
  have key : ((σ y : maxUnram A K) : AlgebraicClosure K) - y =
      ((σ (asRootU Fq A K f) : maxUnram A K) : AlgebraicClosure K) - asRoot Fq A K f := by
    rw [hyU, map_add, map_cU]
    show ((σ (asRootU Fq A K f) : maxUnram A K) : AlgebraicClosure K) + (cU Fq A K e : AlgebraicClosure K) -
      (asRoot Fq A K f + (cU Fq A K e : AlgebraicClosure K)) = _
    ring
  rw [key, asVal_spec]

theorem smul_eq_add (f : A) (σ : Pi1 A K) {y : maxUnram A K}
    (hy : (y : AlgebraicClosure K) ∈ (asPoly Fq A K f).rootSet (AlgebraicClosure K)) :
    σ y = y + cU Fq A K (asVal Fq A K f σ) := by
  apply Subtype.ext
  show ((σ y : maxUnram A K) : AlgebraicClosure K) =
    (y : AlgebraicClosure K) + (cU Fq A K (asVal Fq A K f σ) : AlgebraicClosure K)
  rw [coe_cU, asVal_eq_of_root Fq A K f σ hy]
  ring

theorem smul_asRootU (f : A) (σ : Pi1 A K) :
    σ (asRootU Fq A K f) = asRootU Fq A K f + cU Fq A K (asVal Fq A K f σ) :=
  smul_eq_add Fq A K f σ (y := asRootU Fq A K f) (asRoot_mem Fq A K f)

end Char

section Trace

end Trace

section Sheaf

end Sheaf

section Zeta

end Zeta

end ArtinSchreier
end RamanujanPetersson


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

end Closed

section Inertia

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]

/-- The inertia group of an ideal of the pro-chart is closed in `π₁(U)`. -/
theorem inertia_isClosed (Q : Ideal (proChart A K R0)) :
    IsClosed ((Q.inertia (Pi1 A K) : Subgroup (Pi1 A K)) : Set (Pi1 A K)) := by
  have h : ((Q.inertia (Pi1 A K) : Subgroup (Pi1 A K)) : Set (Pi1 A K)) =
      ⋂ x : proChart A K R0, (fun σ : Pi1 A K => σ • x) ⁻¹' {y | y - x ∈ Q} := by
    ext σ
    exact ⟨fun h => Set.mem_iInter.2 fun x => h x, fun h x => Set.mem_iInter.1 h x⟩
  rw [h]
  exact isClosed_iInter fun x =>
    ⟨by rw [← Set.preimage_compl]; exact isLocallyConstant_smul_proChart A K R0 x _⟩

/-- `I_Q ∩ π₁^geo` is closed. -/
theorem inertia_inf_isClosed (q : ℕ) (Q : Ideal (proChart A K R0)) :
    IsClosed ((Q.inertia (Pi1 A K) ⊓ pi1geo A K q : Subgroup (Pi1 A K)) : Set (Pi1 A K)) := by
  rw [Subgroup.coe_inf]
  exact (inertia_isClosed A K R0 Q).inter (pi1geo_isClosed A K q)

end Inertia

end RamanujanPetersson.CdOne


end

-- ===== S4.Def_RP_TameInertia_Up =====
section

/-!
# Tame inertia, part Up: the upper bound `#Hom(I, ℤ/N) ≤ N` (S4-PD item (2), T2 + T3)

* `exists_pow_mul_of_dvd` (T2): in a Dedekind domain, `N ∣ v(x)` gives `x · s = c^N · b` with `b, s ∉ v`.
* `fixed_of_mem_adjoin`: elements of `K_U` lying in the field generated by `Γ`-fixed elements are `Γ`-fixed.
* `exists_ne_eq_of_family` (T3, pigeonhole): among `N + 1` locally constant characters `I → ℤ/N` of the inertia
  group of a nonzero prime of the pro-chart, two coincide (Kummer theory + the `v`-adic valuation mod `N` of the
  radicands at the prime under `Q` + the local Kummer lemma `fix_of_inertia_local`).
* `exists_eq_mul_of_surj`: if one character `θ` is onto, every character is a multiple of `θ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

section Val

end Val

section Up

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

variable {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- T3 (pigeonhole): among `N + 1` locally constant characters of the inertia group of a nonzero prime `Q` of the
pro-chart, two coincide. -/
theorem exists_ne_eq_of_family {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q) {N : ℕ} [NeZero N]
    (hN : IsUnit (N : R0)) {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ N)
    (hζI : ∀ σ ∈ Q.inertia (Pi1 A K), σ ζ = ζ)
    (χ : Fin (N + 1) → Q.inertia (Pi1 A K) → ZMod N) (hχc : ∀ i, IsLocallyConstant (χ i))
    (hχ : ∀ i σ τ, χ i (σ * τ) = χ i σ + χ i τ) : ∃ i j, i ≠ j ∧ χ i = χ j := by
  classical
  haveI := hQ.1
  choose α hαr hαχ using fun i => exists_kchar_eq hζ hζI (χ i) (hχc i) (hχ i)
  -- the finite level `M = K(α_i ^ N)`
  obtain ⟨s, hs⟩ : ∃ s : Finset (AlgebraicClosure K), s = Finset.univ.image
      (fun i => ((((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) : AlgebraicClosure K)) := ⟨_, rfl⟩
  have hsmem : ∀ i, ((((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) : AlgebraicClosure K) ∈
      (s : Set (AlgebraicClosure K)) := fun i => by
    rw [hs, Finset.coe_image]
    exact ⟨i, by simp, rfl⟩
  obtain ⟨L, hL, hML⟩ := exists_unramSet_of_finite A K s (by
    intro x hx
    rw [hs, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact SetLike.coe_mem _)
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField K (AlgebraicClosure K),
      M = IntermediateField.adjoin K (s : Set (AlgebraicClosure K)) := ⟨_, rfl⟩
  rw [← hMdef] at hML
  haveI : FiniteDimensional K L := hL.1
  haveI : IsGalois K L := hL.2.1
  have hLU : L ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hL
  have hMU : M ≤ maxUnram A K := hML.trans hLU
  haveI : FiniteDimensional K M := FiniteDimensional.of_injective
    (IntermediateField.inclusion hML).toLinearMap (IntermediateField.inclusion hML).injective
  haveI : Algebra.IsSeparable K M :=
    Algebra.IsSeparable.of_algHom (F := K) (E' := L) (IntermediateField.inclusion hML)
  haveI : IsFractionRing (integralClosure R0 M) M :=
    integralClosure.isFractionRing_of_finite_extension (A := R0) K M
  haveI : IsDedekindDomain (integralClosure R0 M) := integralClosure.isDedekindDomain (A := R0) (K := K) (L := M)
  -- `M` is fixed by the inertia group
  have hfixM : ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → ∀ σ ∈ Q.inertia (Pi1 A K), σ x = x := by
    intro x hx σ hσ
    rw [hMdef] at hx
    refine fixed_of_mem_adjoin (Γ := Q.inertia (Pi1 A K)) ?_ hx σ hσ
    intro y hy
    rw [hs, Finset.coe_image] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact ⟨_, rfl, fun τ hτ => hαr i τ hτ⟩
  -- the prime `P` of `B_M` under `Q`
  obtain ⟨P, hPdef⟩ : ∃ P : Ideal (integralClosure R0 M), P = Q.comap (inclU R0 hMU) := ⟨_, rfl⟩
  have hPp : P.IsPrime := by rw [hPdef]; exact Ideal.IsPrime.comap _
  have hP0 : P ≠ ⊥ := by
    haveI : Nontrivial R0 := (algebraMap R0 K).domain_nontrivial
    obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ.2
    have h1 : Q.comap (algebraMap R0 (proChart A K R0)) ≠ ⊥ :=
      Ideal.comap_ne_bot_of_integral_mem hx0 hxQ (Algebra.IsIntegral.isIntegral x)
    obtain ⟨r, hrQ, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    refine (Submodule.ne_bot_iff _).2 ⟨algebraMap R0 (integralClosure R0 M) r, ?_, ?_⟩
    · rw [hPdef, Ideal.mem_comap, AlgHom.commutes]
      exact hrQ
    · intro h
      have h3 : algebraMap R0 M r = 0 := by
        rw [IsScalarTower.algebraMap_apply R0 (integralClosure R0 M) M, h, map_zero]
      rw [IsScalarTower.algebraMap_apply R0 K M] at h3
      have h4 : algebraMap R0 K r = 0 := (map_eq_zero_iff _ (algebraMap K M).injective).1 h3
      exact hr0 (IsFractionRing.injective R0 K (h4.trans (map_zero _).symm))
  let v : HeightOneSpectrum (integralClosure R0 M) := ⟨P, hPp, hP0⟩
  -- the radicands as elements of `M`
  let aM : Fin (N + 1) → M := fun i =>
    ⟨((((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) : AlgebraicClosure K), by
      rw [hMdef]; exact IntermediateField.subset_adjoin K _ (hsmem i)⟩
  have haM0 : ∀ i, aM i ≠ 0 := by
    intro i h
    have h1 : ((((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) : AlgebraicClosure K) = 0 :=
      congrArg Subtype.val h
    have h2 : (((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) = 0 := Subtype.ext h1
    exact pow_ne_zero _ (α i).ne_zero h2
  -- pigeonhole on `log v(aM i) mod N`
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => ((WithZero.log (v.valuation M (aM i)) : ℤ) : ZMod N)) (by rw [ZMod.card, Fintype.card_fin]; omega)
  refine ⟨i, j, hij, ?_⟩
  have hdvd : (N : ℤ) ∣ WithZero.log (v.valuation M (aM i / aM j)) := by
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (haM0 i)) ((Valuation.ne_zero_iff _).2 (haM0 j))]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 hfij.symm
  obtain ⟨c, b, s', hc0, hb, hs', hcbs⟩ := exists_pow_mul_of_dvd v (div_ne_zero (haM0 i) (haM0 j)) hdvd
  have hNp : IsUnit (N : proChart A K R0) := by
    simpa using hN.map (algebraMap R0 (proChart A K R0))
  have hγ : ((α i : maxUnram A K) / (α j : maxUnram A K)) ^ N *
      ((inclU R0 hMU s' : proChart A K R0) : maxUnram A K) =
      (IntermediateField.inclusion hMU c) ^ N * ((inclU R0 hMU b : proChart A K R0) : maxUnram A K) := by
    have h1 := congrArg (IntermediateField.inclusion hMU) hcbs
    simp only [map_mul, map_div₀, map_pow] at h1
    have e1 : ∀ k, IntermediateField.inclusion hMU (aM k) = ((α k : (maxUnram A K)ˣ) : maxUnram A K) ^ N :=
      fun k => Subtype.ext rfl
    have e2 : ∀ y : integralClosure R0 M, IntermediateField.inclusion hMU (algebraMap _ M y) =
        ((inclU R0 hMU y : proChart A K R0) : maxUnram A K) := fun y => rfl
    rw [e1, e1, e2, e2] at h1
    rw [div_pow]
    exact h1
  have hbQ : inclU R0 hMU b ∉ Q := fun h => hb (by
    show b ∈ P
    rw [hPdef]
    exact h)
  have hsQ : inclU R0 hMU s' ∉ Q := fun h => hs' (by
    show s' ∈ P
    rw [hPdef]
    exact h)
  funext σ
  have hfix := fix_of_inertia_local A K R0 hNp σ.2
    ((map_ne_zero (IntermediateField.inclusion hMU)).2 hc0) hbQ hsQ
    (hfixM _ c.2 σ σ.2) (hfixM _ (b : M).2 σ σ.2) (hfixM _ (s' : M).2 σ σ.2) hγ
  have hi := kchar_spec hζ (hαr i) σ
  have hj := kchar_spec hζ (hαr j) σ
  rw [hαχ i σ] at hi
  rw [hαχ j σ] at hj
  have hαi0 : ((α i : (maxUnram A K)ˣ) : maxUnram A K) ≠ 0 := (α i).ne_zero
  have hαj0 : ((α j : (maxUnram A K)ˣ) : maxUnram A K) ≠ 0 := (α j).ne_zero
  have hb0 := epow_ne_zero hζ (χ j σ)
  rw [map_div₀, hi, hj, div_eq_div_iff (mul_ne_zero hb0 hαj0) hαj0] at hfix
  apply epow_injective hζ
  have h5 : (epow ζ (χ i σ) - epow ζ (χ j σ)) *
      (((α i : (maxUnram A K)ˣ) : maxUnram A K) * ((α j : (maxUnram A K)ˣ) : maxUnram A K)) = 0 := by
    linear_combination hfix
  rcases mul_eq_zero.1 h5 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hαi0 hαj0)

end Up

section Cyc

end Cyc

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Fix =====
section

/-!
# Tame inertia, part Fix: the Abhyankar polynomial and the inertia-fixed small root (S4-PD item (2), T5 applied + T7)

* `abhy p N f = X^(N(p+1)) - f X^N + 1 ∈ A[X]`; in characteristic `p`, `z · G'(z) = -N` at every root
  (`abhy_ud`), so every root lies in `K_U` when `N` is a unit of `A` (`mem_maxUnram_abhy`).
* `valuation_smul_lt_one`: an inertia element preserves `v_P(w) < 1`.
* `fix_small_root`: an inertia element fixes the unique root `w` with `v_P(w) < 1` of a split trinomial
  `X^(p+1) - F X + 1` with `1 < v_P(F)` and `F` fixed (Newton uniqueness, `trin_existsUnique_small`).
* `one_lt_valuation_level`: a pole of `a ∈ K` at `x = Q ∩ R0` is a pole at the prime `Q ∩ B_L` of every level.
* `fix_of_inertia_small`: pro-chart inertia elements fix the small root at a finite Galois level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

section Abhy

end Abhy

section Gen

end Gen

section Level

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

/-- A pole at `x = Q ∩ R0` is a pole at the prime `Q ∩ B_L` of every finite level. -/
theorem one_lt_valuation_level {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [IsDedekindDomain (integralClosure R0 L)] [IsFractionRing (integralClosure R0 L) L]
    {Q : Ideal (proChart A K R0)} (x : HeightOneSpectrum R0)
    (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    (P : HeightOneSpectrum (integralClosure R0 L)) (hP : P.asIdeal = Q.comap (inclU R0 hLU))
    {a : K} (ha : 1 < x.valuation K a) : 1 < P.valuation L (algebraMap K L a) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact not_lt_of_ge zero_le' ha
  have hinv : x.valuation K a⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ ha
  obtain ⟨n, d, hnd⟩ := x.exists_primeCompl_mul_eq_of_integer a⁻¹ hinv.le
  have hn : n ∈ x.asIdeal := by
    refine (x.valuation_lt_one_iff_mem (K := K) n).1 ?_
    show x.valuation K (algebraMap R0 K n) < 1
    rw [← hnd, map_mul, (x.valuation_eq_one_iff_notMem (K := K)).2 d.2, mul_one]
    exact hinv
  have hmem : ∀ r : R0, algebraMap R0 (integralClosure R0 L) r ∈ P.asIdeal ↔ r ∈ x.asIdeal := by
    intro r
    rw [hP, hx, Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
  have h1 : P.valuation L (algebraMap _ L (algebraMap R0 (integralClosure R0 L) (d : R0))) = 1 :=
    (P.valuation_eq_one_iff_notMem (K := L)).2 fun h => d.2 ((hmem d).1 h)
  have h2 : P.valuation L (algebraMap _ L (algebraMap R0 (integralClosure R0 L) n)) < 1 :=
    (P.valuation_lt_one_iff_mem (K := L) _).2 ((hmem n).2 hn)
  have hL : (algebraMap K L a)⁻¹ * algebraMap _ L (algebraMap R0 (integralClosure R0 L) (d : R0)) =
      algebraMap _ L (algebraMap R0 (integralClosure R0 L) n) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R0 K L, IsScalarTower.algebraMap_apply R0 K L n, ← map_inv₀, ← map_mul, hnd]
  rw [← hL, map_mul, h1, mul_one, map_inv₀] at h2
  have hpos : 0 < P.valuation L (algebraMap K L a) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha0))
  exact (inv_lt_one₀ hpos).1 h2

end Level

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia_Stab =====
section

/-!
# Tame inertia, part Stab: the decomposition group fixes the small root (S4-PD item (2), T10a)

`Fix` shows that inertia elements fix the unique small root of the split trinomial `X^(p+1) - F X + 1`. The same proof
only uses that `σ` stabilises the prime (`σ • b ∈ P ↔ b ∈ P`), so it holds for the whole decomposition group:
`valuation_smul_lt_one_stab`, `fix_small_root_stab`, and at a finite level of the pro-chart `fix_of_stab_small`.
Also: inertia elements stabilise their prime (`stab_of_mem_inertia`), and the inertia group is normalised by the
stabiliser (`inertia_conj`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

section Gen

end Gen

section Level

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

/-- Restriction to a finite level preserves stabilising the prime. -/
theorem restrict_stab {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    {Q : Ideal (proChart A K R0)} {g : Pi1 A K} (hg : ∀ b : proChart A K R0, g • b ∈ Q ↔ b ∈ Q)
    {τ : L ≃ₐ[K] L} (hτ : ∀ y : L, ((τ y : L) : AlgebraicClosure K) =
      ((g (IntermediateField.inclusion hLU y) : maxUnram A K) : AlgebraicClosure K))
    (y : integralClosure R0 L) :
    τ • y ∈ Q.comap (inclU R0 hLU) ↔ y ∈ Q.comap (inclU R0 hLU) := by
  have e : inclU R0 hLU (τ • y) = g • inclU R0 hLU y := by
    apply Subtype.ext; apply Subtype.ext
    show ((τ (y : L) : L) : AlgebraicClosure K) =
      ((g ((inclU R0 hLU y : proChart A K R0) : maxUnram A K) : maxUnram A K) : AlgebraicClosure K)
    rw [hτ]
    rfl
  rw [Ideal.mem_comap, Ideal.mem_comap, e, hg]

/-- **T10a.** Elements of `Pi1` stabilising `Q` fix the small root of the trinomial at a finite Galois level. -/
theorem fix_of_stab_small {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [FiniteDimensional K L] [IsGalois K L]
    [IsDedekindDomain (integralClosure R0 L)] [IsFractionRing (integralClosure R0 L) L]
    {Q : Ideal (proChart A K R0)} (P : HeightOneSpectrum (integralClosure R0 L))
    (hP : P.asIdeal = Q.comap (inclU R0 hLU)) {p : ℕ} (hp : 0 < p) {a : K}
    (hF : 1 < P.valuation L (algebraMap K L a)) (hs : (trin p (algebraMap K L a)).Splits) {w : L}
    (hw : (trin p (algebraMap K L a)).IsRoot w) (hwv : P.valuation L w < 1) {σ : Pi1 A K}
    (hσ : ∀ b : proChart A K R0, σ • b ∈ Q ↔ b ∈ Q) :
    σ (IntermediateField.inclusion hLU w) = IntermediateField.inclusion hLU w := by
  obtain ⟨τ, hτ⟩ := exists_restrict hLU σ
  have hτP : ∀ b : integralClosure R0 L, τ • b ∈ P.asIdeal ↔ b ∈ P.asIdeal := by
    rw [hP]
    exact restrict_stab hLU hσ hτ
  have hfix : τ • w = w := fix_small_root_stab (fun _ _ => rfl) P hp hF hs hτP (τ.commutes a) hw hwv
  apply Subtype.ext
  rw [← hτ w]
  exact congrArg Subtype.val hfix

end Level

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_LocKum =====
section

/-!
# S4-PD (4), E4L part 1: local Kummer theory at a finite level, for subgroups of an inertia group

Let `Q` be a prime of the pro-chart, `M ≤ K_U` a finite level with the prime `v = Q ∩ B_M` (`B_M = integralClosure R0 M`),
and `Γ' ≤ I(Q)` a subgroup fixing `M` pointwise (e.g. `Γ' = I(Q) ⊓ H` for the open subgroup `H` fixing a cover level).

* `fix_of_val_dvd_lev`: `γ ^ N = a ∈ M` with `N ∣ v(a)` ⇒ every `σ ∈ I(Q)` fixing `M` fixes `γ` (local Kummer lemma at `M`).
* `kchar_eq_of_val_lev`: Kummer characters on `Γ'` of radicals `α, β` with `α ^ N, β ^ N ∈ M` agree as soon as
  `v(α ^ N) ≡ v(β ^ N) mod N`.
* `exists_ne_eq_of_family_le` (T3 for `Γ'`): among `N + 1` locally constant characters `Γ' → ℤ/N` two coincide, so
  `#Hom_cont(Γ', ℤ/N) ≤ N`; with an onto character `exists_eq_mul_of_surj` makes `Hom_cont(Γ', ℤ/N)` cyclic.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh IsDedekindDomain Kummer

noncomputable section

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- Local Kummer lemma at a finite level `M`: if `γ ^ N = a ∈ M` and `N ∣ v(a)` at `v = Q ∩ B_M`, every inertia
element fixing `M` fixes `γ`. -/
theorem fix_of_val_dvd_lev {Q : Ideal (proChart A K R0)} [Q.IsPrime] {N : ℕ} (hN : IsUnit (N : R0))
    {M : IntermediateField K (AlgebraicClosure K)} (hMU : M ≤ maxUnram A K)
    [IsDedekindDomain (integralClosure R0 M)] [IsFractionRing (integralClosure R0 M) M]
    (v : HeightOneSpectrum (integralClosure R0 M)) (hv : v.asIdeal = Q.comap (inclU R0 hMU))
    {σ : Pi1 A K} (hσ : σ ∈ Q.inertia (Pi1 A K))
    (hσM : ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → σ x = x)
    {γ : maxUnram A K} {a : M} (ha0 : a ≠ 0) (hγ : γ ^ N = IntermediateField.inclusion hMU a)
    (hdvd : (N : ℤ) ∣ WithZero.log (v.valuation M a)) : σ γ = γ := by
  obtain ⟨c, b, s', hc0, hb, hs', hcbs⟩ := exists_pow_mul_of_dvd v ha0 hdvd
  have hNp : IsUnit (N : proChart A K R0) := by
    simpa using hN.map (algebraMap R0 (proChart A K R0))
  have hγ' : γ ^ N * ((inclU R0 hMU s' : proChart A K R0) : maxUnram A K) =
      (IntermediateField.inclusion hMU c) ^ N * ((inclU R0 hMU b : proChart A K R0) : maxUnram A K) := by
    have h1 := congrArg (IntermediateField.inclusion hMU) hcbs
    simp only [map_mul, map_pow] at h1
    have e2 : ∀ y : integralClosure R0 M, IntermediateField.inclusion hMU (algebraMap _ M y) =
        ((inclU R0 hMU y : proChart A K R0) : maxUnram A K) := fun y => rfl
    rw [e2, e2] at h1
    rw [hγ]
    exact h1
  have hbQ : inclU R0 hMU b ∉ Q := fun h => hb (by rw [hv]; exact h)
  have hsQ : inclU R0 hMU s' ∉ Q := fun h => hs' (by rw [hv]; exact h)
  exact fix_of_inertia_local A K R0 hNp hσ ((map_ne_zero (IntermediateField.inclusion hMU)).2 hc0) hbQ hsQ
    (hσM _ c.2) (hσM _ (b : M).2) (hσM _ (s' : M).2) hγ'

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- Kummer characters on `Γ' ≤ I(Q)` (fixing the level `M`) of radicals with `N`-th powers in `M` are determined by
the valuations of the radicands mod `N`. -/
theorem kchar_eq_of_val_lev {Q : Ideal (proChart A K R0)} [Q.IsPrime] {N : ℕ} [NeZero N] (hN : IsUnit (N : R0))
    {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ N) {Γ' : Subgroup (Pi1 A K)} (hΓ' : Γ' ≤ Q.inertia (Pi1 A K))
    {M : IntermediateField K (AlgebraicClosure K)} (hMU : M ≤ maxUnram A K)
    [IsDedekindDomain (integralClosure R0 M)] [IsFractionRing (integralClosure R0 M) M]
    (v : HeightOneSpectrum (integralClosure R0 M)) (hv : v.asIdeal = Q.comap (inclU R0 hMU))
    (hΓM : ∀ σ ∈ Γ', ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → σ x = x)
    {α β : (maxUnram A K)ˣ} (hα : α ∈ rad Γ' N) (hβ : β ∈ rad Γ' N) {a b : M} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : (α : maxUnram A K) ^ N = IntermediateField.inclusion hMU a)
    (hb : (β : maxUnram A K) ^ N = IntermediateField.inclusion hMU b)
    (hab : ((WithZero.log (v.valuation M a) : ℤ) : ZMod N) = ((WithZero.log (v.valuation M b) : ℤ) : ZMod N)) :
    kchar hζ (Γ := Γ') α = kchar hζ (Γ := Γ') β := by
  funext σ
  have hdvd : (N : ℤ) ∣ WithZero.log (v.valuation M (a / b)) := by
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 ha0) ((Valuation.ne_zero_iff _).2 hb0)]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 hab.symm
  have hγ : ((α : maxUnram A K) / (β : maxUnram A K)) ^ N = IntermediateField.inclusion hMU (a / b) := by
    rw [div_pow, ha, hb, map_div₀]
  have hfix := fix_of_val_dvd_lev hN hMU v hv (hΓ' σ.2) (hΓM σ σ.2) (div_ne_zero ha0 hb0) hγ hdvd
  have hi := kchar_spec hζ hα σ
  have hj := kchar_spec hζ hβ σ
  have hα0 : ((α : (maxUnram A K)ˣ) : maxUnram A K) ≠ 0 := α.ne_zero
  have hβ0 : ((β : (maxUnram A K)ˣ) : maxUnram A K) ≠ 0 := β.ne_zero
  have hb0' := epow_ne_zero hζ (kchar hζ (Γ := Γ') β σ)
  rw [map_div₀, hi, hj, div_eq_div_iff (mul_ne_zero hb0' hβ0) hβ0] at hfix
  apply epow_injective hζ
  have h5 : (epow ζ (kchar hζ (Γ := Γ') α σ) - epow ζ (kchar hζ (Γ := Γ') β σ)) *
      (((α : (maxUnram A K)ˣ) : maxUnram A K) * ((β : (maxUnram A K)ˣ) : maxUnram A K)) = 0 := by
    linear_combination hfix
  rcases mul_eq_zero.1 h5 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hα0 hβ0)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- T3 for a subgroup `Γ' ≤ I(Q)`: among `N + 1` locally constant characters `Γ' → ℤ/N` two coincide. -/
theorem exists_ne_eq_of_family_le {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q) {N : ℕ} [NeZero N]
    (hN : IsUnit (N : R0)) {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ N) {Γ' : Subgroup (Pi1 A K)}
    (hΓ' : Γ' ≤ Q.inertia (Pi1 A K)) (hζΓ : ∀ σ ∈ Γ', σ ζ = ζ)
    (χ : Fin (N + 1) → Γ' → ZMod N) (hχc : ∀ i, IsLocallyConstant (χ i))
    (hχ : ∀ i σ τ, χ i (σ * τ) = χ i σ + χ i τ) : ∃ i j, i ≠ j ∧ χ i = χ j := by
  classical
  haveI := hQ.1
  choose α hαr hαχ using fun i => exists_kchar_eq hζ hζΓ (χ i) (hχc i) (hχ i)
  obtain ⟨s, hs⟩ : ∃ s : Finset (AlgebraicClosure K), s = Finset.univ.image
      (fun i => ((((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) : AlgebraicClosure K)) := ⟨_, rfl⟩
  have hsmem : ∀ i, ((((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) : AlgebraicClosure K) ∈
      (s : Set (AlgebraicClosure K)) := fun i => by
    rw [hs, Finset.coe_image]
    exact ⟨i, by simp, rfl⟩
  obtain ⟨L, hL, hML⟩ := exists_unramSet_of_finite A K s (by
    intro x hx
    rw [hs, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact SetLike.coe_mem _)
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField K (AlgebraicClosure K),
      M = IntermediateField.adjoin K (s : Set (AlgebraicClosure K)) := ⟨_, rfl⟩
  rw [← hMdef] at hML
  haveI : FiniteDimensional K L := hL.1
  haveI : IsGalois K L := hL.2.1
  have hLU : L ≤ maxUnram A K := by
    rw [maxUnram_eq_sSup]
    exact le_sSup hL
  have hMU : M ≤ maxUnram A K := hML.trans hLU
  haveI : FiniteDimensional K M := FiniteDimensional.of_injective
    (IntermediateField.inclusion hML).toLinearMap (IntermediateField.inclusion hML).injective
  haveI : Algebra.IsSeparable K M :=
    Algebra.IsSeparable.of_algHom (F := K) (E' := L) (IntermediateField.inclusion hML)
  haveI : IsFractionRing (integralClosure R0 M) M :=
    integralClosure.isFractionRing_of_finite_extension (A := R0) K M
  haveI : IsDedekindDomain (integralClosure R0 M) := integralClosure.isDedekindDomain (A := R0) (K := K) (L := M)
  -- `M` is fixed by `Γ'`
  have hfixM : ∀ σ ∈ Γ', ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M → σ x = x := by
    intro σ hσ x hx
    rw [hMdef] at hx
    refine fixed_of_mem_adjoin (Γ := Γ') ?_ hx σ hσ
    intro y hy
    rw [hs, Finset.coe_image] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact ⟨_, rfl, fun τ hτ => hαr i τ hτ⟩
  obtain ⟨P, hPdef⟩ : ∃ P : Ideal (integralClosure R0 M), P = Q.comap (inclU R0 hMU) := ⟨_, rfl⟩
  have hPp : P.IsPrime := by rw [hPdef]; exact Ideal.IsPrime.comap _
  have hP0 : P ≠ ⊥ := by
    haveI : Nontrivial R0 := (algebraMap R0 K).domain_nontrivial
    obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ.2
    have h1 : Q.comap (algebraMap R0 (proChart A K R0)) ≠ ⊥ :=
      Ideal.comap_ne_bot_of_integral_mem hx0 hxQ (Algebra.IsIntegral.isIntegral x)
    obtain ⟨r, hrQ, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    refine (Submodule.ne_bot_iff _).2 ⟨algebraMap R0 (integralClosure R0 M) r, ?_, ?_⟩
    · rw [hPdef, Ideal.mem_comap, AlgHom.commutes]
      exact hrQ
    · intro h
      have h3 : algebraMap R0 M r = 0 := by
        rw [IsScalarTower.algebraMap_apply R0 (integralClosure R0 M) M, h, map_zero]
      rw [IsScalarTower.algebraMap_apply R0 K M] at h3
      have h4 : algebraMap R0 K r = 0 := (map_eq_zero_iff _ (algebraMap K M).injective).1 h3
      exact hr0 (IsFractionRing.injective R0 K (h4.trans (map_zero _).symm))
  let v : HeightOneSpectrum (integralClosure R0 M) := ⟨P, hPp, hP0⟩
  let aM : Fin (N + 1) → M := fun i =>
    ⟨((((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) : AlgebraicClosure K), by
      rw [hMdef]; exact IntermediateField.subset_adjoin K _ (hsmem i)⟩
  have haM0 : ∀ i, aM i ≠ 0 := by
    intro i h
    have h1 : ((((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) : AlgebraicClosure K) = 0 :=
      congrArg Subtype.val h
    have h2 : (((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N : maxUnram A K) = 0 := Subtype.ext h1
    exact pow_ne_zero _ (α i).ne_zero h2
  have haM : ∀ i, ((α i : (maxUnram A K)ˣ) : maxUnram A K) ^ N = IntermediateField.inclusion hMU (aM i) :=
    fun i => Subtype.ext rfl
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => ((WithZero.log (v.valuation M (aM i)) : ℤ) : ZMod N)) (by rw [ZMod.card, Fintype.card_fin]; omega)
  refine ⟨i, j, hij, ?_⟩
  funext σ
  rw [← hαχ i σ, ← hαχ j σ]
  exact congrFun (kchar_eq_of_val_lev hN hζ hΓ' hMU v hPdef hfixM (hαr i) (hαr j) (haM0 i) (haM0 j)
    (haM i) (haM j) hfij) σ

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResFrob =====
section

/-!
# S4-PD (4), E4B part 3b: Frobenius elements in decomposition groups and boundary residue degrees

* `isUnit_of_pow_eq_self`, `card_le_of_pow_eq`: elementary facts on `d ^ n = d`.
* `exists_frob_mem` (abstract, profinite `H` with invariants `A'`): some `h ∈ H` acts as `x ↦ x^(p^k)` modulo `P`.
* `exists_frob_level`: at the pro-chart, for a level `L` on whose ring `y^(p^k) ≡ y` modulo `P`.
* `mem_fix_sup`, `mem_fix_constLevel`: such an `h` fixes `L ⊔ K(𝔽_{p^k})`.
* `card_quot_sup_le`: the residue field of `L ⊔ K(𝔽_{p^k})` under `P` has at most `p^k` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section AbsFrob

end AbsFrob

section AbsFrobFix

end AbsFrobFix

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- The profinite step at the pro-chart: a Frobenius-type element of `Gal(K_U/L)` at `P`. -/
theorem exists_fix_frob {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [FiniteDimensional K L] (P : Ideal (proChart A K R0)) [P.IsPrime] (p k : ℕ)
    [ExpChar (proChart A K R0 ⧸ P) p] [PerfectRing (proChart A K R0 ⧸ P) p]
    (hk : ∀ y : integralClosure R0 L, y ^ (p ^ k) - y ∈ P.comap (inclU R0 hLU)) :
    ∃ h ∈ (IntermediateField.restrict hLU).fixingSubgroup, ∀ b : proChart A K R0, h • b - b ^ (p ^ k) ∈ P := by
  haveI : FiniteDimensional K (IntermediateField.restrict hLU) :=
    (IntermediateField.restrictAlgEquiv hLU).toLinearEquiv.finiteDimensional
  letI : TopologicalSpace (proChart A K R0) := ⊥
  haveI : DiscreteTopology (proChart A K R0) := ⟨rfl⟩
  haveI : ContinuousSMul (Pi1 A K) (proChart A K R0) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    refine Subgroup.isOpen_mono (H₁ := fixElt A K (x : maxUnram A K)) (fun σ hσ => ?_) (fixElt_isOpen A K _)
    exact Subtype.ext hσ
  haveI : CompactSpace (IntermediateField.restrict hLU).fixingSubgroup :=
    isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed _).isCompact
  refine exists_frob_mem_fix (R0 := R0) (IntermediateField.restrict hLU).fixingSubgroup P p k fun b hb => ?_
  obtain ⟨y, rfl⟩ := exists_inclU_eq hLU b fun σ hσ => congrArg Subtype.val (hb σ hσ)
  have h := hk y
  rw [Ideal.mem_comap, map_sub, map_pow] at h
  exact h

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
/-- `exists_fix_frob` with its perfectness hypotheses discharged (`R0` with finite quotients). -/
theorem exists_frob_level [Ring.HasFiniteQuotients R0] {L : IntermediateField K (AlgebraicClosure K)}
    (hLU : L ≤ maxUnram A K) [FiniteDimensional K L] (P : Ideal (proChart A K R0)) [P.IsPrime]
    (hP0 : P.under R0 ≠ ⊥) (k : ℕ)
    (hk : ∀ y : integralClosure R0 L, y ^ (p ^ k) - y ∈ P.comap (inclU R0 hLU)) :
    ∃ h ∈ (IntermediateField.restrict hLU).fixingSubgroup, ∀ b : proChart A K R0, h • b - b ^ (p ^ k) ∈ P := by
  haveI hm0 : (P.under R0).IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hP0
  haveI : Finite (R0 ⧸ P.under R0) := Ring.HasFiniteQuotients.finiteQuotient hP0
  haveI : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R0) P hm0
  letI : Field (R0 ⧸ P.under R0) := Ideal.Quotient.field _
  letI : Field (proChart A K R0 ⧸ P) := Ideal.Quotient.field P
  haveI : Algebra.IsIntegral (R0 ⧸ P.under R0) (proChart A K R0 ⧸ P) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver (p := P.under R0) (P := P)
  haveI : Algebra.IsAlgebraic (R0 ⧸ P.under R0) (proChart A K R0 ⧸ P) := Algebra.IsIntegral.isAlgebraic
  haveI : PerfectField (proChart A K R0 ⧸ P) := Algebra.IsAlgebraic.perfectField (R0 ⧸ P.under R0)
  haveI : CharP (maxUnram A K) p := charP_of_injective_algebraMap (algebraMap K (maxUnram A K)).injective p
  haveI : CharP (proChart A K R0 ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    have h0 : ((p : ℕ) : proChart A K R0) = 0 := by
      apply Subtype.ext
      simpa using CharP.cast_eq_zero (maxUnram A K) p
    rw [← map_natCast (Ideal.Quotient.mk P), h0, map_zero])
  haveI : ExpChar (proChart A K R0 ⧸ P) p := ExpChar.prime hp.out
  exact exists_fix_frob hLU P p k hk

/-! ## Fixed levels of one element -/

/-- On a level fixed by `h`, `h • b ≡ b^n` gives `y^n ≡ y` modulo `P`. -/
theorem pow_sub_mem_of_fix {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    {P : Ideal (proChart A K R0)} {h : Pi1 A K} {n : ℕ} (hP : ∀ b : proChart A K R0, h • b - b ^ n ∈ P)
    (hL : h ∈ (IntermediateField.restrict hLU).fixingSubgroup) (y : integralClosure R0 L) :
    y ^ n - y ∈ P.comap (inclU R0 hLU) := by
  have hfix : h • inclU R0 hLU y = inclU R0 hLU y := Subtype.ext
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hL _ ((IntermediateField.mem_restrict hLU _).2 (y : L).2))
  have h1 := hP (inclU R0 hLU y)
  rw [hfix] at h1
  rw [Ideal.mem_comap, map_sub, map_pow]
  have h2 := P.neg_mem h1
  rwa [neg_sub] at h2

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResOrb =====
section

/-!
# S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate

Any chart `(A, K, R0)` and a finite level `L ≤ K_U`.
* `smul_inclU_of_fix`, `comap_smul_of_fix`: `Gal(K_U/L)` fixes `B_L`, so conjugate primes have the same trace on `B_L`.
* `exists_fix_smul`: `Gal(K_U/L)` is transitive on the primes of the pro-chart over one prime of `B_L` (profinite).
* `exists_fix_stab`: the stabilizer of `Q` in `Gal(K_U/L)` surjects onto the ring automorphisms of `B ⧸ Q` fixing `B_L`.
* `exists_geo_fix_smul`: if `L ⊇ K(𝔽_{p^k})` and `y ^ (p^k) ≡ y` on `B_L` modulo `Q` (the residue field of `L` at `Q`
  is `𝔽_{p^k}`), two boundary-type primes over the same prime of `B_L` are conjugate under `π₁^geo ∩ Gal(K_U/L)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section AbsStab

end AbsStab

section AbsStabFix

end AbsStabFix

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

/-- `Gal(K_U/L)` fixes the image of `B_L`. -/
theorem smul_inclU_of_fix {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) {σ : Pi1 A K}
    (hσ : σ ∈ (IntermediateField.restrict hLU).fixingSubgroup) (y : integralClosure R0 L) :
    σ • inclU R0 hLU y = inclU R0 hLU y :=
  Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
    ((IntermediateField.mem_restrict hLU _).2 (y : L).2))

/-- `Gal(K_U/L)`-conjugate primes have the same trace on `B_L`. -/
theorem comap_smul_of_fix {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) {σ : Pi1 A K}
    (hσ : σ ∈ (IntermediateField.restrict hLU).fixingSubgroup) (Q : Ideal (proChart A K R0)) :
    (σ • Q).comap (inclU R0 hLU) = Q.comap (inclU R0 hLU) := by
  ext y
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    smul_inclU_of_fix hLU (inv_mem hσ) y]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- **Transitivity over a level** (profinite): primes of the pro-chart with the same trace on `B_L` are
`Gal(K_U/L)`-conjugate. -/
theorem exists_fix_smul {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [FiniteDimensional K L] (Q Q' : Ideal (proChart A K R0)) [Q.IsPrime] [Q'.IsPrime]
    (h : Q.comap (inclU R0 hLU) = Q'.comap (inclU R0 hLU)) :
    ∃ σ ∈ (IntermediateField.restrict hLU).fixingSubgroup, Q' = σ • Q := by
  haveI : FiniteDimensional K (IntermediateField.restrict hLU) :=
    (IntermediateField.restrictAlgEquiv hLU).toLinearEquiv.finiteDimensional
  letI : TopologicalSpace (proChart A K R0) := ⊥
  haveI : DiscreteTopology (proChart A K R0) := ⟨rfl⟩
  haveI : ContinuousSMul (Pi1 A K) (proChart A K R0) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    refine Subgroup.isOpen_mono (H₁ := fixElt A K (x : maxUnram A K)) (fun σ hσ => ?_) (fixElt_isOpen A K _)
    exact Subtype.ext hσ
  haveI : CompactSpace (IntermediateField.restrict hLU).fixingSubgroup :=
    isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed _).isCompact
  haveI : Algebra.IsInvariant (FixedPoints.subalgebra R0 (proChart A K R0) (IntermediateField.restrict hLU).fixingSubgroup)
      (proChart A K R0) (IntermediateField.restrict hLU).fixingSubgroup := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have hu : Q.under (FixedPoints.subalgebra R0 (proChart A K R0) (IntermediateField.restrict hLU).fixingSubgroup) =
      Q'.under (FixedPoints.subalgebra R0 (proChart A K R0) (IntermediateField.restrict hLU).fixingSubgroup) := by
    ext b
    obtain ⟨y, hy⟩ := exists_inclU_eq hLU (b : proChart A K R0) fun σ hσ =>
      congrArg Subtype.val ((b.2 : ∀ g : (IntermediateField.restrict hLU).fixingSubgroup,
        g • (b : proChart A K R0) = b) ⟨σ, hσ⟩)
    have h1 : y ∈ Q.comap (inclU R0 hLU) ↔ y ∈ Q'.comap (inclU R0 hLU) := by rw [h]
    rw [Ideal.mem_comap, Ideal.mem_comap, hy] at h1
    exact h1
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := (IntermediateField.restrict hLU).fixingSubgroup) Q Q' hu
  exact ⟨σ, σ.2, hσ⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- **Decomposition over a level**: a ring automorphism of `B ⧸ Q` fixing the image of `B_L` comes from the
stabilizer of `Q` in `Gal(K_U/L)`. -/
theorem exists_fix_stab {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [FiniteDimensional K L] (Q : Ideal (proChart A K R0)) [Q.IsPrime]
    (eR : (proChart A K R0 ⧸ Q) ≃+* (proChart A K R0 ⧸ Q))
    (heR : ∀ y : integralClosure R0 L,
      eR (Ideal.Quotient.mk Q (inclU R0 hLU y)) = Ideal.Quotient.mk Q (inclU R0 hLU y)) :
    ∃ δ ∈ (IntermediateField.restrict hLU).fixingSubgroup, δ • Q = Q ∧
      ∀ b, Ideal.Quotient.mk Q (δ • b) = eR (Ideal.Quotient.mk Q b) := by
  haveI : FiniteDimensional K (IntermediateField.restrict hLU) :=
    (IntermediateField.restrictAlgEquiv hLU).toLinearEquiv.finiteDimensional
  letI : TopologicalSpace (proChart A K R0) := ⊥
  haveI : DiscreteTopology (proChart A K R0) := ⟨rfl⟩
  haveI : ContinuousSMul (Pi1 A K) (proChart A K R0) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    refine Subgroup.isOpen_mono (H₁ := fixElt A K (x : maxUnram A K)) (fun σ hσ => ?_) (fixElt_isOpen A K _)
    exact Subtype.ext hσ
  haveI : CompactSpace (IntermediateField.restrict hLU).fixingSubgroup :=
    isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed _).isCompact
  refine exists_stab_mem_fix (R0 := R0) (IntermediateField.restrict hLU).fixingSubgroup Q eR fun b hb => ?_
  obtain ⟨y, rfl⟩ := exists_inclU_eq hLU b fun σ hσ => congrArg Subtype.val (hb σ hσ)
  exact heR y

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResRad =====
section

/-!
# S4-PD (4), E4B part 5a: radicands in constant levels, and normalisation along constant extensions

* `exists_sup_constLevel_of_fixed`: an element of `K_U` fixed by `π₁^geo ∩ Gal(K_U/M)` lies in
  `M ⊔ K(𝔽_{p^(e k)})` for some `k > 0` (infinite Galois correspondence on `K_U / K`).
* `log_val_eq_of_inertia_fix`: if `M ≤ M'` are finite levels and every inertia element at `Q` fixing `M` fixes `M'`
  (e.g. `M'` a constant extension of `M`), valuations of elements of `M` agree at `Q ∩ B_M` and `Q ∩ B_M'`.
* `kchar_norm_of_le`: a tame generator normalised by the radicands of `M` is normalised by those of `M'`, once every
  valuation class of an `M'`-radicand is one of an `M`-radicand.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer TameInertia IsDedekindDomain

noncomputable section

section Rad

end Rad

section Val

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

set_option synthInstance.maxHeartbeats 400000 in
/-- Normalisation propagates from `M` to `M' ⊇ M` when the valuation classes of `M'`-radicands come from `M`. -/
theorem kchar_norm_of_le {Q : Ideal (proChart A K R0)} [Q.IsPrime] {N : ℕ} [NeZero N] (hN : IsUnit (N : R0))
    {ζN : maxUnram A K} (hζN : IsPrimitiveRoot ζN N) {J : Subgroup (Pi1 A K)} (hJ : J ≤ Q.inertia (Pi1 A K))
    {M M' : IntermediateField K (AlgebraicClosure K)} (hMM : M ≤ M') (hMU : M ≤ maxUnram A K)
    (hMU' : M' ≤ maxUnram A K)
    [IsDedekindDomain (integralClosure R0 M)] [IsFractionRing (integralClosure R0 M) M]
    [IsDedekindDomain (integralClosure R0 M')] [IsFractionRing (integralClosure R0 M') M']
    (v : HeightOneSpectrum (integralClosure R0 M)) (v' : HeightOneSpectrum (integralClosure R0 M'))
    (hv' : v'.asIdeal = Q.comap (inclU R0 hMU'))
    (hJM' : ∀ σ ∈ J, ∀ x : maxUnram A K, (x : AlgebraicClosure K) ∈ M' → σ x = x)
    (hval : ∀ b : M, WithZero.log (v'.valuation M' (IntermediateField.inclusion hMM b)) =
      WithZero.log (v.valuation M b))
    (hS : ∀ (α : (maxUnram A K)ˣ) (b : M'), (α : maxUnram A K) ^ N = IntermediateField.inclusion hMU' b →
      ∃ (β : (maxUnram A K)ˣ) (c : M), (β : maxUnram A K) ^ N = IntermediateField.inclusion hMU c ∧
        ((WithZero.log (v.valuation M c) : ℤ) : ZMod N) = ((WithZero.log (v'.valuation M' b) : ℤ) : ZMod N))
    {τ : J} (hτ : ∀ (β : (maxUnram A K)ˣ) (c : M), (β : maxUnram A K) ^ N = IntermediateField.inclusion hMU c →
      kchar hζN (Γ := J) β τ = ((WithZero.log (v.valuation M c) : ℤ) : ZMod N))
    (α : (maxUnram A K)ˣ) (b : M') (hα : (α : maxUnram A K) ^ N = IntermediateField.inclusion hMU' b) :
    kchar hζN (Γ := J) α τ = ((WithZero.log (v'.valuation M' b) : ℤ) : ZMod N) := by
  obtain ⟨β, c, hβ, hc⟩ := hS α b hα
  have hrad : ∀ (γ : (maxUnram A K)ˣ) (a : M'), (γ : maxUnram A K) ^ N = IntermediateField.inclusion hMU' a →
      γ ∈ rad J N := by
    intro γ a h σ hσ
    rw [h]
    exact hJM' σ hσ _ a.2
  have hne : ∀ (γ : (maxUnram A K)ˣ) (a : M'), (γ : maxUnram A K) ^ N = IntermediateField.inclusion hMU' a →
      a ≠ 0 := by
    intro γ a h ha
    rw [ha, map_zero] at h
    exact pow_ne_zero _ γ.ne_zero h
  have hβ' : (β : maxUnram A K) ^ N = IntermediateField.inclusion hMU' (IntermediateField.inclusion hMM c) := hβ
  have heq := kchar_eq_of_val_lev hN hζN hJ hMU' v' hv' hJM' (hrad α b hα) (hrad β _ hβ')
    (hne α b hα) (hne β _ hβ') hα hβ' (by rw [hval, hc])
  rw [heq, hτ β c hβ, hc]

end Val

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResBdry =====
section

/-!
# S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level

S3 setting: a function field `F / 𝔽_q`, the chart `(Rfin, F, Rinf)` and a finite level `L ≤ K_U`.
* `hasFiniteQuotients_of_finiteQuot`: the S3 finiteness class gives Mathlib's `Ring.HasFiniteQuotients`.
* `finite_card_quot_sup`: `card_quot_sup_le` together with finiteness of the residue field.
* `exists_bdry_pow`: one `m0 > 0` with `y ^ (q ^ (m0 j)) ≡ y` modulo every boundary prime of `L`.
* `exists_prim_sup`: a level containing `K(𝔽_{p^(e m)})` contains a primitive `(q^m - 1)`-th root of unity.
* (`card_bdry_sup`, exact boundary degrees, is in `Def_RP_Cone_ResBdry2`.)
* `card_fin_level`: every finite residue field of a level containing `𝔽_{q^m}` has `q^(m k)` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
/-- `card_quot_sup_le` with finiteness of the residue field. -/
theorem finite_card_quot_sup [Ring.HasFiniteQuotients R0] [Nontrivial R0]
    {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [FiniteDimensional K L]
    {k : ℕ} (hk : 0 < k) (hCU : constLevel K p k ≤ maxUnram A K) (P : Ideal (proChart A K R0)) [P.IsPrime]
    (hP : P ≠ ⊥) (hres : ∀ y : integralClosure R0 L, y ^ (p ^ k) - y ∈ P.comap (inclU R0 hLU)) :
    Finite (integralClosure R0 ↥(L ⊔ constLevel K p k) ⧸ P.comap (inclU R0 (sup_le hLU hCU))) ∧
    Nat.card (integralClosure R0 ↥(L ⊔ constLevel K p k) ⧸ P.comap (inclU R0 (sup_le hLU hCU))) ≤ p ^ k := by
  have hP0 : P.under R0 ≠ ⊥ := by
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hxP (Algebra.IsIntegral.isIntegral x)
  obtain ⟨h, hhL, hfr⟩ := exists_frob_level hLU P hP0 k hres
  have hL' := mem_fix_sup hLU hCU hhL (mem_fix_constLevel hk hCU hfr)
  set w := P.comap (inclU R0 (sup_le hLU hCU)) with hw
  have hwu : w.comap (algebraMap R0 (integralClosure R0 ↥(L ⊔ constLevel K p k))) = P.under R0 := by
    ext r
    show inclU R0 (sup_le hLU hCU) (algebraMap R0 _ r) ∈ P ↔ algebraMap R0 (proChart A K R0) r ∈ P
    rw [AlgHom.commutes]
  haveI : w.IsPrime := Ideal.comap_isPrime _ _
  haveI : w.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R0) w
    (by rw [hwu]; exact Ring.HasFiniteQuotients.maximalOfPrime hP0)
  letI : Field (integralClosure R0 ↥(L ⊔ constLevel K p k) ⧸ w) := Ideal.Quotient.field w
  refine card_le_of_pow_eq (one_lt_pow_p hk) fun z => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_pow]
  exact Ideal.Quotient.eq.2 (pow_sub_mem_of_fix (sup_le hLU hCU) hfr hL' y)

end Chart

section Level

end Level

end

end Residue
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

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

/-- A boundary prime of the pro-chart restricts to a nonzero prime of `B_L`. -/
theorem comap_inclU_ne_bot [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
    {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q) : Q.comap (inclU R0 hLU) ≠ ⊥ := by
  have := hQ.1
  have hinj := algebraMap_proChart_injective (A := A) (K := K) (R0 := R0)
  have hPu : Q.under R0 ≠ ⊥ := by
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ.2
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hxP (Algebra.IsIntegral.isIntegral x)
  obtain ⟨r, hrP, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPu
  intro h
  have h1 : algebraMap R0 (integralClosure R0 L) r ∈ Q.comap (inclU R0 hLU) := by
    rw [Ideal.mem_comap, AlgHom.commutes]; exact hrP
  rw [h, Ideal.mem_bot] at h1
  have h2 := congrArg (inclU R0 hLU) h1
  rw [AlgHom.commutes, map_zero] at h2
  exact hr0 (hinj (h2.trans (map_zero _).symm))

/-- Lying over: every nonzero prime of `B_L` is the trace of a boundary prime of the pro-chart. -/
theorem exists_bdry_comap_eq {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    (w : Ideal (integralClosure R0 L)) [hwP : w.IsPrime] (hw : w ≠ ⊥) :
    ∃ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q ∧ Q.comap (inclU R0 hLU) = w := by
  obtain ⟨P, hP, hPw⟩ := exists_prime_comap_eq (R0 := R0) (S := proChart A K R0)
    (inclU R0 hLU) (inclU_injective _) w
  refine ⟨P, ⟨hP, ?_⟩, hPw⟩
  rintro rfl
  apply hw
  rw [← hPw]
  exact Ideal.comap_bot_of_injective _ (inclU_injective _)

/-- Onto: every nonzero prime of `B_L` is the trace of one of the orbit representatives. -/
theorem exists_rep_comap_eq {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) {q : ℕ}
    {T : Type} (Qt : T → Ideal (proChart A K R0))
    (hcover : ∀ Q, IsBdryPrime A K R0 Q → ∃ t, ∃ g ∈ pi1geo A K q,
      g ∈ (IntermediateField.restrict hLU).fixingSubgroup ∧ Q = g • Qt t)
    (w : Ideal (integralClosure R0 L)) [hwP : w.IsPrime] (hw : w ≠ ⊥) :
    ∃ t, (Qt t).comap (inclU R0 hLU) = w := by
  obtain ⟨Q, hQ, hQw⟩ := exists_bdry_comap_eq hLU w hw
  obtain ⟨t, g, -, hgL, rfl⟩ := hcover Q hQ
  exact ⟨t, by rw [← hQw, comap_smul_of_fix hLU hgL]⟩

end Chart

section Level

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResMax =====
section

/-!
# S4-PD (4), E4B part 5b: one normalised tame generator for all constant levels

* `exists_stable`: finitely many families of subsets of `ℤ/N`, monotone along divisibility, are all constant on the
  multiples of one index `k₀`.
* `radVal` (valuation classes of the radicands of a level at `Q ∩ B_L`), `radVal_mono` (they grow along extensions in
  which inertia fixing the smaller level fixes the larger one).
* `exists_stable_tau`: for boundary primes `Q t` (`t` in a finite type) there are `k₀ > 0` and generators `τ t`
  normalised at every constant level `M ⊔ K(𝔽_{p^(e k)})` with `k₀ ∣ k` (from one normalisation per level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial

noncomputable section

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

/-- The place `Q ∩ B_L` of a level under a boundary prime `Q`. -/
def bdryPlace {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [IsDedekindDomain (integralClosure R0 L)] : HeightOneSpectrum (integralClosure R0 L) :=
  ⟨Q.comap (inclU R0 hLU), haveI := hQ.1; Ideal.IsPrime.comap _, comap_inclU_ne_bot hLU hQ⟩

/-- Valuation classes mod `N`, at `Q ∩ B_L`, of the radicands `α ^ N = b ∈ L` (`α ∈ K_U`). -/
def radVal (Q : Ideal (proChart A K R0)) {L : IntermediateField K (AlgebraicClosure K)}
    (hLU : L ≤ maxUnram A K) [IsDedekindDomain (integralClosure R0 L)]
    [IsFractionRing (integralClosure R0 L) L] (N : ℕ) : Set (ZMod N) :=
  {c | ∃ (α : (maxUnram A K)ˣ) (b : L), (α : maxUnram A K) ^ N = IntermediateField.inclusion hLU b ∧
    ∀ v : HeightOneSpectrum (integralClosure R0 L), v.asIdeal = Q.comap (inclU R0 hLU) →
      ((WithZero.log (v.valuation L b) : ℤ) : ZMod N) = c}

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_ResTr =====
section

/-!
# S4-PD E4S arithmetic ResA, part 2: transport of normalised generators under geometric conjugation

* `inclU_restrict`, `exists_valuation_transport` (L3): if `τ` is the restriction of `g` to a normal level `L`, the
  place of `L` under `g • Q` is the transport of the place under `Q`, and `v_{gQ}(τ b) = v_Q(b)`.
* `norm_conj` (L4, one level): a generator normalised at `(L, Q)` conjugates by `x` (fixing `ζ_N`) to a generator
  normalised at `(L, x • Q)`.
* `NormAll`, `normAll_conj` (L4, S3 chart): the same at all constant levels `M ⊔ K(𝔽_{p^(e k)})`, `k₀ ∣ k`.
* `chi_eq_of_norm` (L5): two generators normalised at the same prime have the same value under every locally
  constant hom `Γ_H → ℤ/N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Transport

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

/-- The restriction `τ` of `g` to `L` commutes with `inclU`. -/
theorem inclU_restrict {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    {g : Pi1 A K} {τ : L ≃ₐ[K] L}
    (hτ : ∀ y : L, ((τ y : L) : AlgebraicClosure K) =
      ((g (IntermediateField.inclusion hLU y) : maxUnram A K) : AlgebraicClosure K))
    (y : integralClosure R0 L) :
    inclU R0 hLU ((τ.restrictScalars R0).mapIntegralClosure y) = g • inclU R0 hLU y := by
  apply Subtype.ext
  apply Subtype.ext
  show ((τ (y : L) : L) : AlgebraicClosure K) =
    ((g ((inclU R0 hLU y : proChart A K R0) : maxUnram A K) : maxUnram A K) : AlgebraicClosure K)
  rw [hτ]
  rfl

/-- **(L3) Valuation transport**: the place under `g • Q` is the `τ`-transport of the place under `Q`. -/
theorem exists_valuation_transport {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K)
    [IsDedekindDomain (integralClosure R0 L)] [IsFractionRing (integralClosure R0 L) L]
    {g : Pi1 A K} {τ : L ≃ₐ[K] L}
    (hτ : ∀ y : L, ((τ y : L) : AlgebraicClosure K) =
      ((g (IntermediateField.inclusion hLU y) : maxUnram A K) : AlgebraicClosure K))
    {Q : Ideal (proChart A K R0)} (v' : HeightOneSpectrum (integralClosure R0 L))
    (hv' : v'.asIdeal = (g • Q).comap (inclU R0 hLU)) :
    ∃ v : HeightOneSpectrum (integralClosure R0 L), v.asIdeal = Q.comap (inclU R0 hLU) ∧
      ∀ b : L, v'.valuation L (τ b) = v.valuation L b := by
  let e : integralClosure R0 L ≃+* integralClosure R0 L :=
    ((τ.restrictScalars R0).mapIntegralClosure).toRingEquiv
  have he : ∀ y, inclU R0 hLU (e y) = g • inclU R0 hLU y := inclU_restrict hLU hτ
  have hvv : HeightOneSpectrum.equivOfRingEquiv e (HeightOneSpectrum.equivOfRingEquiv e.symm v') = v' := by
    apply HeightOneSpectrum.ext
    ext y
    show e.symm.symm (e.symm y) ∈ v'.asIdeal ↔ y ∈ v'.asIdeal
    rw [RingEquiv.symm_symm, RingEquiv.apply_symm_apply]
  refine ⟨HeightOneSpectrum.equivOfRingEquiv e.symm v', ?_, fun b => ?_⟩
  · ext y
    show e.symm.symm y ∈ v'.asIdeal ↔ inclU R0 hLU y ∈ Q
    rw [RingEquiv.symm_symm, hv', Ideal.mem_comap, he, Ideal.smul_mem_pointwise_smul_iff]
  · have h := ZetaSB.valuation_equiv e (τ : L →+* L) (fun r => rfl)
      (HeightOneSpectrum.equivOfRingEquiv e.symm v') b
    rw [hvv] at h
    exact h

end Transport

section Conj

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

/-- **(L4) at one level**: if `τ ∈ J` (fixing `L`) is normalised at `(L, Q)` and `x` fixes `ζ_N`, then
`x τ x⁻¹ ∈ J'` is normalised at `(L, x • Q)`. -/
theorem norm_conj {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    [hD : IsDedekindDomain (integralClosure R0 L)] [hF : IsFractionRing (integralClosure R0 L) L]
    {N : ℕ} [NeZero N] {ζN : maxUnram A K} (hζN : IsPrimitiveRoot ζN N)
    {J J' : Subgroup (Pi1 A K)} (τ : J) {x : Pi1 A K} (hx : x ζN = ζN)
    (hτ' : x * (τ : Pi1 A K) * x⁻¹ ∈ J')
    (hτL : ∀ y : L, (τ : Pi1 A K) (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU y)
    (Q : Ideal (proChart A K R0))
    (hn : ∀ v : HeightOneSpectrum (integralClosure R0 L), v.asIdeal = Q.comap (inclU R0 hLU) →
      ∀ (α : (maxUnram A K)ˣ) (b : L), (α : maxUnram A K) ^ N = IntermediateField.inclusion hLU b →
        kchar hζN (Γ := J) α τ = ((WithZero.log (v.valuation L b) : ℤ) : ZMod N))
    (v' : HeightOneSpectrum (integralClosure R0 L)) (hv' : v'.asIdeal = (x • Q).comap (inclU R0 hLU))
    (α : (maxUnram A K)ˣ) (b : L) (hαb : (α : maxUnram A K) ^ N = IntermediateField.inclusion hLU b) :
    kchar hζN (Γ := J') α ⟨x * (τ : Pi1 A K) * x⁻¹, hτ'⟩ =
      ((WithZero.log (v'.valuation L b) : ℤ) : ZMod N) := by
  obtain ⟨σL, hσL⟩ := exists_restrict hLU x
  obtain ⟨v, hv, hval⟩ := exists_valuation_transport hLU hσL v' hv'
  have hxi : ∀ y : L, x (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU (σL y) :=
    fun y => Subtype.ext (hσL y).symm
  let β : (maxUnram A K)ˣ := Units.map (x⁻¹ : Pi1 A K).toRingEquiv.toMonoidHom α
  have hβ' : (β : maxUnram A K) = (x⁻¹ : Pi1 A K) α := rfl
  have hβ : (α : maxUnram A K) = x (β : maxUnram A K) := by
    rw [hβ', ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hb' : (β : maxUnram A K) ^ N = IntermediateField.inclusion hLU (σL.symm b) := by
    have h := hxi (σL.symm b)
    rw [AlgEquiv.apply_symm_apply] at h
    rw [hβ', ← map_pow, hαb, ← h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hpow : ((τ : Pi1 A K) (β : maxUnram A K) / β) ^ N = 1 := by
    rw [div_pow, ← map_pow, hb', hτL, div_self]
    rw [← hb']
    exact pow_ne_zero _ β.ne_zero
  rw [kchar_conj hζN hx hβ τ hτ' hpow, hn v hv β (σL.symm b) hb', ← hval, AlgEquiv.apply_symm_apply]

end Conj

section S3

end S3

end

end Residue
end RamanujanPetersson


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

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

/-- The part `I(Q) ∩ ker π` of the inertia of `Q`. -/
abbrev Jt {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (Q : Ideal (proChart A K R0)) : Subgroup (Pi1 A K) :=
  Q.inertia (Pi1 A K) ⊓ π.ker

theorem stabI_gen (Q : Ideal (proChart A K R0)) (δ : Pi1 A K) (h : δ ∈ Inert Q) : δ • Q = Q :=
  MulAction.mem_stabilizer_iff.1 (Ideal.inertia_le_stabilizer Q h)

end Conj

section Gen

end Gen

section CosA

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]
  {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (Γ : Subgroup (Pi1 A K)) {S : Type} (I : S → Subgroup (Pi1 A K))
  (P : S → Ideal (proChart A K R0))

theorem i_le_of_bdry (hI : ∀ s, I s = Inert (P s)) (hgeo : ∀ Q, IsBdryPrime A K R0 Q → Inert Q ≤ Γ)
    (hP : ∀ s, IsBdryPrime A K R0 (P s)) (s : S) : I s ≤ Γ :=
  (hI s).le.trans (hgeo _ (hP s))

end CosA

section S3

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwNorm =====
section

/-!
# S4-PD (4), arithmetic twist part B1: normalised generators under twisted conjugation

The twisted forms of `kchar_conj`, `norm_conj`, `normAll_conj` and `chi_eq_of_norm` (`Def_RP_Cone_ResTr`): if `x`
acts on `ζ_N` by `x ζ_N = ζ_N ^ w` (e.g. a Frobenius lift, `w = q`), then conjugating a normalised generator by `x`
gives a generator `w`-normalised at `x • Q` (`NormAllTw`), and a `w`-normalised generator has `w` times the
`χ`-value of a normalised one at the same prime (`chi_eq_of_normTw`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section ConjTw

end ConjTw

section Conj

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

/-- **Twisted (L4) at one level**: if `τ ∈ J` (fixing `L`) is normalised at `(L, Q)` and `x ζ_N = ζ_N ^ w`, then
`x τ x⁻¹ ∈ J'` is `w`-normalised at `(L, x • Q)`. -/
theorem norm_conj_tw {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    [hD : IsDedekindDomain (integralClosure R0 L)] [hF : IsFractionRing (integralClosure R0 L) L]
    {N : ℕ} [NeZero N] {ζN : maxUnram A K} (hζN : IsPrimitiveRoot ζN N)
    {J J' : Subgroup (Pi1 A K)} (τ : J) {x : Pi1 A K} {w : ZMod N} (hx : x ζN = epow ζN w)
    (hτ' : x * (τ : Pi1 A K) * x⁻¹ ∈ J')
    (hτL : ∀ y : L, (τ : Pi1 A K) (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU y)
    (Q : Ideal (proChart A K R0))
    (hn : ∀ v : HeightOneSpectrum (integralClosure R0 L), v.asIdeal = Q.comap (inclU R0 hLU) →
      ∀ (α : (maxUnram A K)ˣ) (b : L), (α : maxUnram A K) ^ N = IntermediateField.inclusion hLU b →
        kchar hζN (Γ := J) α τ = ((WithZero.log (v.valuation L b) : ℤ) : ZMod N))
    (v' : HeightOneSpectrum (integralClosure R0 L)) (hv' : v'.asIdeal = (x • Q).comap (inclU R0 hLU))
    (α : (maxUnram A K)ˣ) (b : L) (hαb : (α : maxUnram A K) ^ N = IntermediateField.inclusion hLU b) :
    kchar hζN (Γ := J') α ⟨x * (τ : Pi1 A K) * x⁻¹, hτ'⟩ =
      w * ((WithZero.log (v'.valuation L b) : ℤ) : ZMod N) := by
  obtain ⟨σL, hσL⟩ := exists_restrict hLU x
  obtain ⟨v, hv, hval⟩ := exists_valuation_transport hLU hσL v' hv'
  have hxi : ∀ y : L, x (IntermediateField.inclusion hLU y) = IntermediateField.inclusion hLU (σL y) :=
    fun y => Subtype.ext (hσL y).symm
  let β : (maxUnram A K)ˣ := Units.map (x⁻¹ : Pi1 A K).toRingEquiv.toMonoidHom α
  have hβ' : (β : maxUnram A K) = (x⁻¹ : Pi1 A K) α := rfl
  have hβ : (α : maxUnram A K) = x (β : maxUnram A K) := by
    rw [hβ', ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hb' : (β : maxUnram A K) ^ N = IntermediateField.inclusion hLU (σL.symm b) := by
    have h := hxi (σL.symm b)
    rw [AlgEquiv.apply_symm_apply] at h
    rw [hβ', ← map_pow, hαb, ← h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hpow : ((τ : Pi1 A K) (β : maxUnram A K) / β) ^ N = 1 := by
    rw [div_pow, ← map_pow, hb', hτL, div_self]
    rw [← hb']
    exact pow_ne_zero _ β.ne_zero
  rw [kchar_conj_tw hζN hx hβ τ hτ' hpow, hn v hv β (σL.symm b) hb', ← hval, AlgEquiv.apply_symm_apply]

end Conj

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `τ ∈ J` is `w`-normalised at `Q` at every constant level `M ⊔ K(𝔽_{p^(e k)})` with `k₀ ∣ k`. -/
abbrev NormAllTw (p e : ℕ) {N : ℕ} [NeZero N] {ζN : maxUnram (Places.Rfin Fq F) F} (hζN : IsPrimitiveRoot ζN N)
    (M : IntermediateField F (AlgebraicClosure F))
    (Q : Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))) (J : Subgroup (Pi1 (Places.Rfin Fq F) F))
    (τ : J) (k₀ : ℕ) (w : ZMod N) : Prop :=
  ∀ k, 0 < k → k₀ ∣ k → ∀ (hLU : M ⊔ constLevel F p (e * k) ≤ maxUnram (Places.Rfin Fq F) F)
    [IsDedekindDomain (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))]
    [IsFractionRing (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))
      ↥(M ⊔ constLevel F p (e * k))]
    (v : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) ↥(M ⊔ constLevel F p (e * k)))),
    v.asIdeal = Q.comap (inclU (Places.Rinf Fq F) hLU) →
    ∀ (α : (maxUnram (Places.Rfin Fq F) F)ˣ) (b : ↥(M ⊔ constLevel F p (e * k))),
      (α : maxUnram (Places.Rfin Fq F) F) ^ N = IntermediateField.inclusion hLU b →
      kchar hζN (Γ := J) α τ = w * ((WithZero.log (v.valuation ↥(M ⊔ constLevel F p (e * k)) b) : ℤ) : ZMod N)

end S3

end

end Residue
end RamanujanPetersson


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

theorem asMf_mem : asMf Fq f ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq) :=
  asField_mem_unramSet Fq _ _ f

theorem asMf_le : asMf Fq f ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq) :=
  asField_le_maxUnram Fq _ _ f

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtPi1Geo_Fm =====
section

/-!
# S4-EtPi1Geo, part (2): the prime matching at `∞`

Given a ring isomorphism `ι : K_U ≃ K_U^{F_q}` (`maxUnram A K ≃+* maxUnram R_fin 𝔽_q(T)`) carrying the chart
algebra at `∞` into `R_∞`-integral elements (`hgen`) and `s ↦ s(1/T)` on `𝔽_q[u]` (`hev`), `fMap` maps the
`K`-pro-chart `proChart A K k[X]` into the `𝔽_q`-pro-chart at `∞`; **`primeInf`** (`locIdeal` of the chart
prime `P_∞`) is a boundary prime of `𝔽_q(T)` and, for `r` compatible with `ι`, **`mem_inertia_primeInf_iff`**:
`r σ ∈ I(primeInf) ↔ σ ∈ I(P_∞)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt Polynomial CurveCoh Places

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

/-- `K_U` of `𝔽_q(T)`. -/
abbrev MF (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] : Type :=
  maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)] [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))] [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))] [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))] (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k] (ι : maxUnram A K ≃+* MF Fq) (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (algebraMap (Polynomial k) (maxUnram A K) a)))

set_option synthInstance.maxHeartbeats 400000 in
include hgen in
theorem isIntegral_iota (c : proChart A K (Polynomial k)) : IsIntegral (Rinf Fq (RatFunc Fq)) (ι c) := by
  let g : Polynomial k →+* BInf Fq := ((ι.toRingHom).comp (algebraMap (Polynomial k) (maxUnram A K))).codRestrict
    (integralClosure (Rinf Fq (RatFunc Fq)) (MF Fq)) hgen
  have hx : IsIntegral (BInf Fq) (ι.toRingHom (c : maxUnram A K)) :=
    IsIntegral.map_of_comp_eq (R := Polynomial k) (S := maxUnram A K) (T := BInf Fq) (U := MF Fq) g ι.toRingHom
      (RingHom.ext fun _ => rfl) c.2
  exact isIntegral_trans (R := Rinf Fq (RatFunc Fq)) (A := BInf Fq) _ hx

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm1 =====
section

/-!
# S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`

The concrete field identification **`iotaR : maxUnram k[X] FK ≃+* maxUnram R_fin 𝔽_q(T)`** (`iotaA1`
followed by `maxUnram 𝔽_q[X] = maxUnram R_fin`), the matching **`rA1 σ = pi1Congr (cmpA1 σ)`** with
`hrA1 : iotaR (σ y) = rA1 σ (iotaR y)`, the chart hypotheses `hevA` (`s ↦ s(1/T)`) and `hgenA`, and the
resulting boundary prime **`primeA1`** of `𝔽_q(T)` with **`mem_inertP1_A1_iff`**:
`σ ∈ inertP1 FK (chartA1 k) ∞ ↔ rA1 σ ∈ I(primeA1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.Lefschetz Polynomial CurveCoh Places

section Asm1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem mem_iotaR_symm (x : MF Fq) : (x : AlgebraicClosure (RatFunc Fq)) ∈ maxUnram Fq[X] (RatFunc Fq) := by
  rw [hU Fq]; exact x.2

omit [Fintype Fq] [CharP Fq p] in
theorem isIntegral_of_isConst {x : MF Fq} {n : ℕ} (hn : 0 < n) (hx : x ^ p ^ n = x) :
    _root_.IsIntegral (Rinf Fq (RatFunc Fq)) x := by
  have hp : 1 < p ^ n := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
  refine ⟨X ^ (p ^ n) - X, monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast hp)), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_X, hx, sub_self]

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end


