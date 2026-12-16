-- Prove2me | Definitions.hex_aa.hex_73.Def_RPLib_FX_EtCupB_002
-- name    : RPLib_FX_EtCupB_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:13:40.000936+00:00
-- url     : https://prove2.me/theorems/aa730b9a-876f-547f-b9fe-b2c537642d5c
-- title:
--   Duality for the cup pairing on the affine line, library file 002
-- statement:
--   File 002 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
--   * `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
--   * `S4.Def_RP_TameInertia`: Tame inertia (S4-PD item (2)): `Hom(I_x, M) = M(-1)` at a boundary place
--   * `S4.Def_RP_EtH2C_TmI`: S4-EtH2-C phase T (TmI): a tame character of order `N` on `I_∞ ⊆ π₁(A¹)`
--   * `S4.Def_RP_EtH2C_Stk`: S4-EtH2-C (FL a): a section of `R¹ j_* G` on `P¹` is determined by its germ at `∞`
--   * `S4.Def_RP_Degeneration_PU1`: S4-Degeneration, pullback is unital (part 1): stalks of `tensPre`
--   * `S4.Def_RP_EtCupB_Alg`: S4-EtCup-B, part 1: linear algebra of perfect pairings
--   * `S4.Def_RP_EtCupB_Stk`: S4-EtCup-B, part 2: stalk pairings and the closed-point test for `curry`
--   * `S4.Def_RP_EtCupB_Ssw`: S4-EtCup-B2, file 1: the stalk pairing and the symmetry
--   * `S4.Def_RP_EtCupB_Pst`: S4-EtCup-B, file 36: naturality of the stalk pairings
--   * `S4.Def_RP_EtCupB_Prf`: S4-EtCup-B, file 35: linear algebra of perfect pairings into a free module of rank one, by counting
--   * `S4.Def_RP_EtCupB_Bid`: S4-EtCup-B, file 35: the stalk evaluation of lisse sheaves and biduality
--   * `S4.Def_RP_EtCupB_Abq`: S4-EtCup-B, file 37: pairings over `Spec K`, injectivity on the stalk from injectivity on sections
--   * `S4.Def_RP_EtCupB_Evc`: S4-EtCup-B2, file 2: the stalk evaluation into a constant sheaf, by counting
--   * `S4.Def_RP_EtCupB_Ppf`: S4-EtCup-B, file 38: perfect pairings of lisse sheaves
--   * `S4.Def_RP_EtCupB_Wdu`: S4-EtCup-B, file 44: `W∞` passes through a pairing
--   * `S4.Def_RP_EtCupB_Fov`: S4-EtCup-B, file 45: the fibre data `FibAt` of the relative line
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_ea.hex_33.Def_RPLib_FX_EtCupA_018
import Definitions.hex_38.hex_cd.Def_RPLib_FX_EtCupA_019

/-!
# Duality for the cup pairing on the affine line, library file 002

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
* `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
* `S4.Def_RP_TameInertia`: Tame inertia (S4-PD item (2)): `Hom(I_x, M) = M(-1)` at a boundary place
* `S4.Def_RP_EtH2C_TmI`: S4-EtH2-C phase T (TmI): a tame character of order `N` on `I_∞ ⊆ π₁(A¹)`
* `S4.Def_RP_EtH2C_Stk`: S4-EtH2-C (FL a): a section of `R¹ j_* G` on `P¹` is determined by its germ at `∞`
* `S4.Def_RP_Degeneration_PU1`: S4-Degeneration, pullback is unital (part 1): stalks of `tensPre`
* `S4.Def_RP_EtCupB_Alg`: S4-EtCup-B, part 1: linear algebra of perfect pairings
* `S4.Def_RP_EtCupB_Stk`: S4-EtCup-B, part 2: stalk pairings and the closed-point test for `curry`
* `S4.Def_RP_EtCupB_Ssw`: S4-EtCup-B2, file 1: the stalk pairing and the symmetry
* `S4.Def_RP_EtCupB_Pst`: S4-EtCup-B, file 36: naturality of the stalk pairings
* `S4.Def_RP_EtCupB_Prf`: S4-EtCup-B, file 35: linear algebra of perfect pairings into a free module of rank one, by counting
* `S4.Def_RP_EtCupB_Bid`: S4-EtCup-B, file 35: the stalk evaluation of lisse sheaves and biduality
* `S4.Def_RP_EtCupB_Abq`: S4-EtCup-B, file 37: pairings over `Spec K`, injectivity on the stalk from injectivity on sections
* `S4.Def_RP_EtCupB_Evc`: S4-EtCup-B2, file 2: the stalk evaluation into a constant sheaf, by counting
* `S4.Def_RP_EtCupB_Ppf`: S4-EtCup-B, file 38: perfect pairings of lisse sheaves
* `S4.Def_RP_EtCupB_Wdu`: S4-EtCup-B, file 44: `W∞` passes through a pairing
* `S4.Def_RP_EtCupB_Fov`: S4-EtCup-B, file 45: the fibre data `FibAt` of the relative line
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_LisseDual =====
section

/-!
# S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual

`IsLisseProj Λ F`: `F` is locally constant with finite projective values (over a local ring such as
`Λ = O/λ^n` these are the lisse sheaves with free values). The class is stable under `f^*`, `⊗`,
`Hom` and the dual (`IsLisseProj.pull/tens/hom/dual`), and the stalk of `F^∨` at every geometric
point is the dual of the stalk of `F` (`IsLisseProj.stalk_dual`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **The dual of an `IsLisseProj` sheaf is `IsLisseProj`.** -/
theorem IsLisseProj.dual {F : EtSh Λ X} (hF : IsLisseProj Λ F) : IsLisseProj Λ (dualSh F) := by
  intro x
  obtain ⟨U, v, hv, M, hM, hP, ⟨e⟩⟩ := hF x
  exact ⟨U, v, hv, ModuleCat.of Λ (Module.Dual Λ M), inferInstance, inferInstance,
    ⟨dualLocalIso U M e⟩⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_TameInertia_Coef =====
section

/-!
# Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)

Abstract step: let `θ : Γ → ℤ/N` with `θ σ₀ = 1` be such that every locally constant homomorphism `Γ → ℤ/N` is a
multiple of `θ`. Then for every abelian group `M` killed by `N`, every locally constant homomorphism `χ : Γ → M` is
`σ ↦ (θ σ).val • χ σ₀` (`eq_val_nsmul_of_gen`), and conversely `σ ↦ (θ σ).val • m` is a locally constant homomorphism
for every `m` with value `m` at `σ₀`. So `Hom(Γ, M) ≅ M` by evaluation at `σ₀`. The proof separates points of `M` by
characters `M → ℚ/ℤ` (`CharacterModule`) and identifies the `N`-torsion of `ℚ/ℤ` with `ℤ/N` (`toQCircle`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

noncomputable section

section Circ

end Circ

section Gen

variable {Γ : Type*} [Mul Γ] [TopologicalSpace Γ] {N : ℕ} [NeZero N] {θ : Γ → ZMod N}
  {M : Type*} [AddCommGroup M] (hM : ∀ m : M, N • m = 0)

include hM in
/-- `σ ↦ (θ σ).val • m` is a homomorphism. -/
theorem val_nsmul_mul (hθm : ∀ σ τ, θ (σ * τ) = θ σ + θ τ) (m : M) (σ τ : Γ) :
    (θ (σ * τ)).val • m = (θ σ).val • m + (θ τ).val • m := by
  rw [hθm, ZMod.val_add, nsmul_mod_eq hM, add_nsmul]

theorem isLocallyConstant_val_nsmul (hθc : IsLocallyConstant θ) (m : M) :
    IsLocallyConstant (fun σ => (θ σ).val • m) :=
  hθc.comp (fun k : ZMod N => k.val • m)

end Gen

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_TameInertia =====
section

/-!
# Tame inertia (S4-PD item (2)): `Hom(I_x, M) = M(-1)` at a boundary place

Let `Q` be a boundary prime of the pro-chart of `K_U / K` (the maximal extension unramified over the affine ring `A`)
lying over a place `x` of `R0` where some `a ∈ A` has a pole, let `N` be a unit in `A` and `R0`, and let `ζ ∈ K_U` be a
primitive `N`-th root of unity fixed by the inertia group `I(Q) ≤ Pi1 A K`. Then (`tame_inertia`) there are a locally
constant homomorphism `θ : I(Q) → ℤ/N` (the tame character) and `σ₀ ∈ I(Q)` with `θ σ₀ = 1` such that

* (twist) for every `φ ∈ Pi1` stabilising `Q` (the decomposition group) with `φ ζ = ζ ^ w`,
  `θ σ = w * θ (φ⁻¹ σ φ)`: `θ` transforms by the cyclotomic character, i.e. `Hom(I(Q), ℤ/N) ≅ ℤ/N(-1)`;
* (coefficients) for every abelian group `M` killed by `N` (e.g. any `Λ`-module with `N Λ = 0`, such as `O/λ^n`),
  every locally constant homomorphism `χ : I(Q) → M` is `σ ↦ (θ σ).val • χ σ₀`, and every `m ∈ M` arises this way;
  so evaluation at `σ₀` is a bijection `Hom_cont(I(Q), M) ≅ M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

open CurveCoh Kummer

noncomputable section

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R0 : Type} [CommRing R0] [IsDedekindDomain R0] [Algebra R0 K] [IsFractionRing R0 K]

/-- **Tame inertia (S4-PD item (2)).** `Hom_cont(I(Q), M) ≅ M(-1)` for every `N`-torsion coefficient group `M`,
with the twist by the cyclotomic character of the decomposition group. -/
theorem tame_inertia {Q : Ideal (proChart A K R0)} (hQ : IsBdryPrime A K R0 Q)
    [Ring.HasFiniteQuotients R0] {p : ℕ} [Fact p.Prime] [CharP K p] {N : ℕ} [NeZero N]
    (hNA : IsUnit (N : A)) (hNR : IsUnit (N : R0)) {ζ : maxUnram A K} (hζ : IsPrimitiveRoot ζ N)
    (hζI : ∀ σ ∈ Q.inertia (Pi1 A K), σ ζ = ζ)
    (x : IsDedekindDomain.HeightOneSpectrum R0) (hx : x.asIdeal = Q.comap (algebraMap R0 (proChart A K R0)))
    {a : A} (ha : 1 < x.valuation K (algebraMap A K a)) :
    ∃ θ : Q.inertia (Pi1 A K) → ZMod N, ∃ σ₀ : Q.inertia (Pi1 A K),
      IsLocallyConstant θ ∧ (∀ σ τ, θ (σ * τ) = θ σ + θ τ) ∧ θ σ₀ = 1 ∧
      (∀ φ : Pi1 A K, ∀ hφ : (∀ b : proChart A K R0, φ • b ∈ Q ↔ b ∈ Q), ∀ w : ZMod N, φ ζ = epow ζ w →
        ∀ σ (hσ : σ ∈ Q.inertia (Pi1 A K)), θ ⟨σ, hσ⟩ = w * θ ⟨φ⁻¹ * σ * φ, inertia_conj hφ hσ⟩) ∧
      ∀ (M : Type) [AddCommGroup M], (∀ m : M, N • m = 0) →
        (∀ χ : Q.inertia (Pi1 A K) → M, IsLocallyConstant χ → (∀ σ τ, χ (σ * τ) = χ σ + χ τ) →
          ∀ σ, χ σ = (θ σ).val • χ σ₀) ∧
        ∀ m : M, IsLocallyConstant (fun σ => (θ σ).val • m) ∧
          (∀ σ τ, (θ (σ * τ)).val • m = (θ σ).val • m + (θ τ).val • m) ∧ (θ σ₀).val • m = m := by
  obtain ⟨θ, hθc, hθm, ⟨σ₀, hθ1⟩, huniq, htw⟩ := exists_tame_char (p := p) hQ hNA hNR hζ hζI x hx ha
  refine ⟨θ, σ₀, hθc, hθm, hθ1, htw, fun M _ hM => ⟨fun χ hχc hχ σ => ?_, fun m => ⟨?_, ?_, ?_⟩⟩⟩
  · exact eq_val_nsmul_of_gen hM hθ1 (fun χ' hc' h' => (huniq χ' hc' h').exists) χ hχc hχ σ
  · exact isLocallyConstant_val_nsmul hθc m
  · exact val_nsmul_mul hM hθm m
  · rw [hθ1]
    exact one_val_nsmul hM m

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtH2C_TmI =====
section

/-!
# S4-EtH2-C phase T (TmI): a tame character of order `N` on `I_∞ ⊆ π₁(A¹)`

`TameInertia.tame_inertia` in the `𝔽_q`-model (`A = R_fin`, `R₀ = R_∞`, `Q = primeA1`), moved to the `K`-model
inertia `inertP1 FK (chartA1 k) ∞` along `rA1` (`= cmpR`, a homeomorphism onto `π₁^geo`, `mem_inertP1_A1_iff`):
* **`exists_tameChar_inertP1`**: for `N` prime to `p` there is a locally constant surjective
  `θ : inertP1 →* Multiplicative (ZMod N)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.CP4a RamanujanPetersson.TameInertia
  RamanujanPetersson.Residue Polynomial CurveCoh Places IsDedekindDomain

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem continuous_rA1 : Continuous (rA1 p Fq k FK) := by
  have h : rA1 p Fq k FK = fun σ => ((cmpR p Fq k FK σ : pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
      (Fintype.card Fq)) : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :=
    funext fun σ => (coe_cmpR p Fq k FK σ).symm
  rw [h]
  exact continuous_subtype_val.comp (cmpR p Fq k FK).continuous

theorem rA1_mul (σ τ : Pi1 k[X] FK) : rA1 p Fq k FK (σ * τ) = rA1 p Fq k FK σ * rA1 p Fq k FK τ := by
  rw [← phiG_apply, ← phiG_apply, ← phiG_apply, map_mul]

theorem rA1_one : rA1 p Fq k FK 1 = 1 := by
  rw [← phiG_apply, map_one]

include p in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **A tame character of order `N` on `I_∞`.** -/
theorem exists_tameChar_inertP1 {N : ℕ} [NeZero N] (hN : ((N : ℕ) : RatFunc Fq) ≠ 0) :
    ∃ θ : inertP1 FK (chartA1 k) (P1.infPt k) →* Multiplicative (ZMod N),
      Function.Surjective θ ∧ IsLocallyConstant θ := by
  have : CharP (RatFunc Fq) p := charP_RF Fq p
  obtain ⟨e', -, hq⟩ := FiniteField.card Fq p
  have he : 0 < (e' : ℕ) := e'.pos
  have hQ : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))
      (primeA1 p Fq k FK) := isBdryPrime_primeA1 p Fq k FK
  have : (primeA1 p Fq k FK).IsPrime := hQ.1
  have : Ring.HasFiniteQuotients (Rinf Fq (RatFunc Fq)) :=
    Residue.hasFiniteQuotients_of_finiteQuot (S := Rinf Fq (RatFunc Fq))
  obtain ⟨ζ, hζ, hζg⟩ := exists_zeta_geo (F := RatFunc Fq) hq he hN
  have hζI : ∀ σ ∈ (primeA1 p Fq k FK).inertia (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)), σ ζ = ζ := fun σ hσ =>
    hζg σ (Kummer.inertia_le_pi1geo (hP := hQ.1) he hq hσ)
  have hne : (primeA1 p Fq k FK).comap (algebraMap (Rinf Fq (RatFunc Fq))
      (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))) ≠ ⊥ := by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ.2
    exact Ideal.comap_ne_bot_of_integral_mem hz0 hz (Algebra.IsIntegral.isIntegral z)
  let x : HeightOneSpectrum (Rinf Fq (RatFunc Fq)) :=
    ⟨(primeA1 p Fq k FK).comap (algebraMap (Rinf Fq (RatFunc Fq))
      (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))), Ideal.IsPrime.comap _, hne⟩
  have ha := JacComplete.one_lt_placeVal_inr_x (K := Fq) (F := RatFunc Fq) x
  obtain ⟨θ, σ₀, hθc, hθm, hθ1, -, -⟩ := tame_inertia hQ (isUnit_cast_Rfin hN) (isUnit_cast_Rinf hN) hζ hζI x rfl
    (a := (⟨algebraMap Fq[X] (RatFunc Fq) X, isIntegral_algebraMap⟩ : Rfin Fq (RatFunc Fq))) ha
  let θr : inertP1 FK (chartA1 k) (P1.infPt k) → ZMod N := fun τ =>
    θ ⟨rA1 p Fq k FK τ, by exact (mem_inertP1_A1_iff p Fq k FK τ).1 τ.2⟩
  have hθ0 : θ 1 = 0 := by
    have h := hθm 1 1
    rw [mul_one] at h
    exact (add_eq_left.1 h.symm)
  have hθr1 : θr 1 = 0 := by
    show θ ⟨rA1 p Fq k FK 1, _⟩ = 0
    convert hθ0 using 2
    exact Subtype.ext (rA1_one p Fq k FK)
  have hθrm : ∀ a b, θr (a * b) = θr a + θr b := fun a b => by
    show θ ⟨rA1 p Fq k FK (a * b), _⟩ = θ ⟨rA1 p Fq k FK a, _⟩ + θ ⟨rA1 p Fq k FK b, _⟩
    convert hθm ⟨rA1 p Fq k FK a, by exact (mem_inertP1_A1_iff p Fq k FK a).1 a.2⟩
      ⟨rA1 p Fq k FK b, by exact (mem_inertP1_A1_iff p Fq k FK b).1 b.2⟩ using 2
    exact Subtype.ext (rA1_mul p Fq k FK a b)
  let θ' : inertP1 FK (chartA1 k) (P1.infPt k) →* Multiplicative (ZMod N) :=
    { toFun := fun τ => Multiplicative.ofAdd (θr τ)
      map_one' := by rw [hθr1, ofAdd_zero]
      map_mul' := fun a b => by rw [hθrm, ofAdd_add] }
  refine ⟨θ', ?_, ?_⟩
  · -- surjective: a preimage of `σ₀` under `rA1`
    have hσ₀g : (σ₀ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) ∈ pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
        (Fintype.card Fq) := inertia_le_geo_S3 hq he hQ σ₀.2
    obtain ⟨τ, hτ⟩ := (cmpR p Fq k FK).surjective ⟨_, hσ₀g⟩
    have hτr : rA1 p Fq k FK τ = σ₀ := by
      rw [← coe_cmpR p Fq k FK, hτ]
    have hτI : τ ∈ inertP1 FK (chartA1 k) (P1.infPt k) := by
      rw [mem_inertP1_A1_iff p Fq k FK, hτr]
      exact σ₀.2
    have hθτ : θ' ⟨τ, hτI⟩ = Multiplicative.ofAdd 1 := by
      show Multiplicative.ofAdd (θ ⟨rA1 p Fq k FK τ, _⟩) = _
      congr 1
      convert hθ1 using 2
      exact Subtype.ext hτr
    intro z
    refine ⟨⟨τ, hτI⟩ ^ (Multiplicative.toAdd z).val, ?_⟩
    rw [map_pow, hθτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · have hθrc : IsLocallyConstant θr :=
      hθc.comp_continuous (((continuous_rA1 p Fq k FK).comp continuous_subtype_val).subtype_mk _)
    show IsLocallyConstant (fun τ => Multiplicative.ofAdd (θr τ))
    exact hθrc.comp Multiplicative.ofAdd

end RamanujanPetersson.EtH2C
end

end

-- ===== S4.Def_RP_EtH2C_Stk =====
section

/-!
# S4-EtH2-C (FL a): a section of `R¹ j_* G` on `P¹` is determined by its germ at `∞`

`j = chartA1 k : A¹ ⟶ P¹`. The stalk of `R¹ j_* G = coker(j_* I → j_* (I/G))` vanishes on the range of `j`
(`isZero_stalk_R1_range`), so `b : Λ_{P¹} ⟶ R¹ j_* G` with zero stalk map at `∞` is zero (`R1_hom_eq_zero`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] {Λ : Type} [CommRing Λ]

theorem isZero_stalk_R1_range (G : EtSh Λ (A1 k)) (u : A1 k) :
    IsZero (((geomPtAt (chartA1 k u)).stalkF Λ).obj (LerayG.R1 (push (chartA1 k) Λ) G)) :=
  GPtIso.isZero_cokernel (s := geomPtAt (chartA1 k u)) (φ := LerayG.pushπ (push (chartA1 k) Λ) G)
    (h := ParSuf.epi_push_stalk_range (chartA1 k) (cokernel.π (Injective.ι G)) u inferInstance)

/-- **FL (a)**: `b ∈ Γ(P¹, R¹ j_* G)` with zero germ at `∞` is zero. -/
theorem R1_hom_eq_zero (G : EtSh Λ (A1 k)) (b : unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G)
    (hb : ((geomPtAt (P1.infPt k)).stalkF Λ).map b = 0) : b = 0 := by
  apply hom_ext_stalk
  intro x
  rw [Functor.map_zero]
  by_cases hx : x = P1.infPt k
  · subst hx
    exact hb
  · obtain ⟨u, rfl⟩ := (P1.mem_range_chartA1_iff k x).2 hx
    exact (isZero_stalk_R1_range k G u).eq_of_tgt _ _

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_Degeneration_PU1 =====
section

/-!
# S4-Degeneration, pullback is unital (part 1): stalks of `tensPre`

* **`fib_tensPre_μ`**: the presheaf-fibre `μ` followed by the fibre of `tensPre` is the (Mathlib, localized) `μ`
  of the sheaf fibre;
* **`fib_ptm_μ`**: through `sheafFiberComapIso`, the stalk of `pullTensMap` is the sheaf-fibre `μ` (L1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

theorem fib_toSheafify_inv {Z : Scheme.{u}} (t : Point.{u} Z.smallEtaleTopology)
    (P : (Z.Etale)ᵒᵖ ⥤ ModuleCat.{u} Λ) :
    (t.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app P =
      t.presheafFiber.map (toSheafify Z.smallEtaleTopology P) :=
  rfl

theorem toSheafify_sheafIso_inv {Z : Scheme.{u}} (A : EtSh Λ Z) :
    toSheafify Z.smallEtaleTopology A.obj ≫ (sheafificationIso A).inv.hom = 𝟙 _ := by
  rw [sheafificationIso_inv_hom, ← isoSheafify_hom (J := Z.smallEtaleTopology) A.2, Iso.hom_inv_id]

/-- **Stalks of `tensPre`**. -/
theorem fib_tensPre_μ {Z : Scheme.{u}} (t : Point.{u} Z.smallEtaleTopology) (A B : EtSh Λ Z) :
    Functor.LaxMonoidal.μ t.presheafFiber A.obj B.obj ≫ t.presheafFiber.map (tensPre Λ A B) =
      Functor.LaxMonoidal.μ (t.sheafFiber (A := ModuleCat.{u} Λ)) A B := by
  have hT := NatTrans.IsMonoidal.tensor (τ := (t.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv)
    A.obj B.obj
  have hA : (t.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app A.obj ≫
      t.sheafFiber.map (sheafificationIso A).inv = 𝟙 _ := by
    rw [fib_toSheafify_inv]
    erw [← Functor.map_comp, toSheafify_sheafIso_inv]
    exact CategoryTheory.Functor.map_id _ _
  have hB : (t.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app B.obj ≫
      t.sheafFiber.map (sheafificationIso B).inv = 𝟙 _ := by
    rw [fib_toSheafify_inv]
    erw [← Functor.map_comp, toSheafify_sheafIso_inv]
    exact CategoryTheory.Functor.map_id _ _
  rw [tensPre, Functor.map_comp, ← fib_toSheafify_inv, reassoc_of% hT, Functor.LaxMonoidal.comp_μ]
  have hI : t.presheafFiber.map (tensIso Λ A B).inv.hom = t.sheafFiber.map (tensIso Λ A B).inv := rfl
  rw [hI, tensIso, Iso.trans_inv, tensorIso_inv, Functor.map_comp, Functor.Monoidal.μIso_inv]
  have key : t.sheafFiber.map (Functor.LaxMonoidal.μ (presheafToSheaf Z.smallEtaleTopology (ModuleCat.{u} Λ))
      A.obj B.obj) ≫ t.sheafFiber.map (Functor.OplaxMonoidal.δ
        (presheafToSheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)) A.obj B.obj) = 𝟙 _ := by
    rw [← Functor.map_comp, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id]
  erw [Category.assoc, reassoc_of% key, ← Functor.LaxMonoidal.μ_natural,
    tensorHom_comp_tensorHom_assoc, hA, hB]
  simp

section L1

end L1

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtCupB_Alg =====
section

/-!
# S4-EtCup-B, part 1: linear algebra of perfect pairings

* `curry_comp_rTensor`: `curry (ev ∘ (c ⊗ 1)) a = curry ev (c a)`;
* **`bijective_of_pair_inj`**: if the adjoint `C → Hom(B, D)` of `ev : C ⊗ B → D` is injective and the adjoint of
  `ev ∘ (c ⊗ 1)` is bijective, then `c : A → C` is bijective (the stalk form of A4, with `c` = stalk of `curry μ`);
* **`bijective_of_cmp`**: a pairing identified with a perfect pairing by linear equivalences on its three modules is
  perfect (used for STALK transport relative → absolute and for ABS-PERF absolute → pi1 model).
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtCupB

variable {R : Type*} [CommRing R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- `curry (ev ∘ (c ⊗ 1)) a = curry ev (c a)`. -/
theorem curry_comp_rTensor (c : A →ₗ[R] C) (ev : C ⊗[R] B →ₗ[R] D) (a : A) :
    TensorProduct.curry (ev ∘ₗ c.rTensor B) a = TensorProduct.curry ev (c a) := by
  refine LinearMap.ext fun b => ?_
  rw [TensorProduct.curry_apply, TensorProduct.curry_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul]

/-- **A perfect pairing through an injective evaluation detects bijectivity.** -/
theorem bijective_of_pair_inj (c : A →ₗ[R] C) (ev : C ⊗[R] B →ₗ[R] D)
    (hev : Function.Injective (TensorProduct.curry ev))
    (h : Function.Bijective (TensorProduct.curry (ev ∘ₗ c.rTensor B))) : Function.Bijective c := by
  refine ⟨fun a a' haa => h.1 ?_, fun y => ?_⟩
  · rw [curry_comp_rTensor, curry_comp_rTensor, haa]
  · obtain ⟨a, ha⟩ := h.2 (TensorProduct.curry ev y)
    exact ⟨a, hev ((curry_comp_rTensor c ev a).symm.trans ha)⟩

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Stk =====
section

/-!
# S4-EtCup-B, part 2: stalk pairings and the closed-point test for `curry`

For `μ : P ⊗ F ⟶ G` and a geometric point `s` (stalks read as presheaf fibres, as in `EtLpsi.isIso_curry`):
* `stkPair s μ : P_s ⊗ F_s ⟶ G_s` (`δ⁻¹`, then the fibre of `tensPre ≫ μ`), `cPair s μ : P_s → F_s → G_s` its curry;
* `stkEv s F G : Hom(F, G)_s ⊗ F_s ⟶ G_s` (fibre of `EtLpsi.evPre`), `cEv` its curry;
* **`isIso_curry_of_closed`**: over `X` locally of finite type over a field, `curry μ` is an isomorphism if at every
  closed point `cEv` is injective and `cPair` is bijective. (Rank-`r` replacement of the rank-one `EtLpsi.isIso_curry`.)
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- The stalk `G_s`, read as the presheaf fibre (the form of `EtLpsi.isIso_curry`). -/
abbrev stkM (s : GeomPt X) (G : EtSh Λ X) : ModuleCat.{u} Λ :=
  s.point.presheafFiber.obj G.obj -- from Def_RP_EtSheaves_Stalk.lean (GeomPt.point) / Def_RP_EtLpsi_DualBij.lean

/-- **The stalk pairing** `P_s ⊗ F_s ⟶ G_s` of `μ : P ⊗ F ⟶ G`. -/
def stkPair (s : GeomPt X) {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) : stkM s P ⊗ stkM s F ⟶ stkM s G :=
  inv (Functor.OplaxMonoidal.δ s.point.presheafFiber P.obj F.obj) ≫
    s.point.presheafFiber.map (tensPre Λ P F) ≫ -- from Def_RP_EtSheaves_PullTens.lean
    s.point.presheafFiber.map μ.hom

/-- **The stalk evaluation** `Hom(F, G)_s ⊗ F_s ⟶ G_s`. -/
def stkEv (s : GeomPt X) (F G : EtSh Λ X) : stkM s (homSh F G) ⊗ stkM s F ⟶ stkM s G := -- homSh from Def_RP_EtSheaves_Hom.lean
  inv (Functor.OplaxMonoidal.δ s.point.presheafFiber (homSh F G).obj F.obj) ≫
    s.point.presheafFiber.map (evPre F G) -- from Def_RP_EtLpsi_Curry.lean

/-- The curried stalk pairing `P_s → Hom(F_s, G_s)`. -/
def cPair (s : GeomPt X) {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) : stkM s P →ₗ[Λ] stkM s F →ₗ[Λ] stkM s G :=
  TensorProduct.curry (stkPair s μ).hom -- CHECK: elaboration of `↑(A ⊗ B) = ↑A ⊗[Λ] ↑B` (same defeq as `EtLpsi.isIso_of_pair`)

/-- The curried stalk evaluation `Hom(F, G)_s → Hom(F_s, G_s)`. -/
def cEv (s : GeomPt X) (F G : EtSh Λ X) : stkM s (homSh F G) →ₗ[Λ] stkM s F →ₗ[Λ] stkM s G :=
  TensorProduct.curry (stkEv s F G).hom

/-- **Closed-point test for `curry`**: injective stalk evaluation and perfect stalk pairing at every closed point. -/
theorem isIso_curry_of_closed {K : Type u} [Field K] (gX : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gX]
    {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G)
    (hev : ∀ x : X, IsClosed ({x} : Set X) → Function.Injective (cEv (geomPtAt x) F G))
    (hpair : ∀ x : X, IsClosed ({x} : Set X) → Function.Bijective (cPair (geomPtAt x) μ)) :
    IsIso (EtLpsi.curry μ) := by -- curry from Def_RP_EtLpsi_Curry.lean
  refine isIso_of_closed gX (EtLpsi.curry μ) fun x hx => ?_ -- from Def_RP_EtPBC_B_NatZ.lean
  -- the same identity as `e1` in `EtLpsi.isIso_curry` (Def_RP_EtLpsi_DualBij.lean), copied rewrite for rewrite
  have e1 : ((geomPtAt x).point.presheafFiber.map (EtLpsi.curry μ).hom ▷
      (geomPtAt x).point.presheafFiber.obj F.obj) ≫ stkEv (geomPtAt x) F G = stkPair (geomPtAt x) μ := by
    rw [stkEv, stkPair, IsIso.eq_inv_comp, ← Category.assoc, Functor.OplaxMonoidal.δ_natural_left, Category.assoc,
      IsIso.hom_inv_id_assoc, ← Functor.map_comp, EtLpsi.curry_ev, Functor.map_comp] -- curry_ev from Def_RP_EtLpsi_Curry.lean
  have hb := hpair x hx
  rw [cPair, ← e1] at hb
  -- CHECK: the next line uses the defeqs `(f ≫ g).hom = g.hom ∘ₗ f.hom`, `(f ▷ M).hom = f.hom.rTensor M`
  -- (as `EtLpsi.isIso_of_pair` does) and `((geomPtAt x).stalkF Λ).map φ = presheafFiber.map φ.hom` (as
  -- `EtLpsi.isIso_curry` does). Fallback: `change Function.Bijective ((geomPtAt x).point.presheafFiber.map
  -- (EtLpsi.curry μ).hom).hom` first, and `exact (by exact hb : Function.Bijective (TensorProduct.curry (_ ∘ₗ _)))`.
  exact bijective_of_pair_inj ((geomPtAt x).point.presheafFiber.map (EtLpsi.curry μ).hom).hom
    (stkEv (geomPtAt x) F G).hom (hev x hx) hb

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Ssw =====
section

/-!
# S4-EtCup-B2, file 1: the stalk pairing and the symmetry

* `presheafFiber_δ_braid`: the comultiplication `δ` of the presheaf fibre functor commutes with the braiding (germs);
* `stkPair_swap`: `stkPair s (swap ≫ φ) = β ≫ stkPair s φ` (`EtCupA.tensPre_braid` moves the sheaf braiding to the
  presheaf tensor product);
* **`cPair_swap`**: `cPair s (swap ≫ φ) = (cPair s φ).flip`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite GrothendieckTopology TensorProduct

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C4

attribute [local instance] Sheaf.braidedCategory

section Fibre

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

/-- **`δ` commutes with the braiding** (check on germs, as `EtLpsi.presheafFiber_δ_natural`). -/
theorem presheafFiber_δ_braid (s : GeomPt X) (P Q : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) :
    s.point.presheafFiber.map (β_ P Q).hom ≫ Functor.OplaxMonoidal.δ s.point.presheafFiber Q P =
      Functor.OplaxMonoidal.δ s.point.presheafFiber P Q ≫
        (β_ (s.point.presheafFiber.obj P) (s.point.presheafFiber.obj Q)).hom := by
  refine s.point.presheafFiber_hom_ext (fun U x => ?_) -- from Mathlib (as in Def_RP_EtLin_Fun.lean)
  -- CHECK: the braiding of the functor category is pointwise by `rfl`; fallback `erw` at `hb`, or
  -- `simp only [Functor.braiding_hom_app]` if Mathlib has that simp lemma in the pinned version.
  have hb : (β_ P Q).hom.app (op U) = (β_ (P.obj (op U)) (Q.obj (op U))).hom := rfl
  -- from Mathlib: Point.toPresheafFiber_naturality(_assoc), Point.toPresheafFiber_δ (Def_RP_EtLpsi_TensAut.lean)
  rw [Point.toPresheafFiber_naturality_assoc, Point.toPresheafFiber_δ, hb]
  conv_rhs => rw [← Category.assoc, Point.toPresheafFiber_δ]
  rw [BraidedCategory.braiding_naturality]

/-- `δ⁻¹` and the braiding. -/
theorem inv_δ_braid (s : GeomPt X) (P Q : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) :
    inv (Functor.OplaxMonoidal.δ s.point.presheafFiber P Q) ≫ s.point.presheafFiber.map (β_ P Q).hom =
      (β_ (s.point.presheafFiber.obj P) (s.point.presheafFiber.obj Q)).hom ≫
        inv (Functor.OplaxMonoidal.δ s.point.presheafFiber Q P) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← presheafFiber_δ_braid, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

theorem inv_δ_braid_assoc (s : GeomPt X) (P Q : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) {Z : ModuleCat.{0} Λ}
    (h : s.point.presheafFiber.obj (Q ⊗ P) ⟶ Z) :
    inv (Functor.OplaxMonoidal.δ s.point.presheafFiber P Q) ≫ s.point.presheafFiber.map (β_ P Q).hom ≫ h =
      (β_ (s.point.presheafFiber.obj P) (s.point.presheafFiber.obj Q)).hom ≫
        inv (Functor.OplaxMonoidal.δ s.point.presheafFiber Q P) ≫ h := by
  rw [← Category.assoc, inv_δ_braid, Category.assoc]

/-- **The stalk pairing of `swap ≫ φ`** is the braiding followed by the stalk pairing of `φ`. -/
theorem stkPair_swap (s : GeomPt X) {A B G : EtSh Λ X} (φ : A ⊗ B ⟶ G) :
    stkPair s ((tensSwap B A).hom ≫ φ) = (β_ (stkM s B) (stkM s A)).hom ≫ stkPair s φ := by
  -- tensSwap from Def_RP_EtPBC_C4_Kun.lean is `β_` of `Sheaf.braidedCategory` (the local instance here)
  have e1 : ((tensSwap B A).hom ≫ φ).hom = (β_ B A).hom.hom ≫ φ.hom := rfl
  rw [stkPair, stkPair, e1, Functor.map_comp, ← Functor.map_comp_assoc,
    EtCupA.tensPre_braid Λ B A, -- from Def_RP_EtCupA_KSw.lean
    Functor.map_comp_assoc, inv_δ_braid_assoc]

end Fibre

/-- **The curried stalk pairing commutes with the symmetry.** -/
theorem cPair_swap {Λ : Type} [CommRing Λ] {X : Scheme.{0}} {A B G : EtSh Λ X} (φ : A ⊗ B ⟶ G) (s : GeomPt X) :
    cPair s ((tensSwap B A).hom ≫ φ) = (cPair s φ).flip := by
  refine LinearMap.ext fun b => LinearMap.ext fun a => ?_
  change (stkPair s ((tensSwap B A).hom ≫ φ)).hom (b ⊗ₜ a) = (stkPair s φ).hom (a ⊗ₜ b)
  rw [stkPair_swap]
  -- CHECK: `(β ≫ f).hom (b ⊗ₜ a) = f.hom (a ⊗ₜ b)` by `rfl` (ModuleCat braiding is `TensorProduct.comm`, and
  -- `TensorProduct.lift.tmul` is `rfl`); fallback
  -- `rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]`.
  rfl

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Pst =====
section

/-!
# S4-EtCup-B, file 36: naturality of the stalk pairings

* `stkPair_eq_μ`: `stkPair s φ = μ_s ≫ φ_s` with Mathlib's `μ` of the sheaf fibre;
* `cPair_tensorHom`: `cPair s ((f ⊗ g) ≫ φ) a b = cPair s φ (f_s a) (g_s b)`; `cPair_comp`: postcomposition;
* **`cPair_pull_closed`**: at a closed point `y` of `X`, the stalk pairing of `k^*φ` is that of `φ` at `k y`
  (through `stalkPullClosedIso`); `bijective_cPair_pull`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite GrothendieckTopology TensorProduct

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.Degeneration

section Alg

end Alg

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

/-- The stalk pairing through Mathlib's `μ` of the sheaf fibre. -/
theorem stkPair_eq_μ (s : GeomPt X) {A B T : EtSh Λ X} (φ : A ⊗ B ⟶ T) :
    stkPair s φ = Functor.LaxMonoidal.μ (s.point.sheafFiber (A := ModuleCat.{0} Λ)) A B ≫ s.point.sheafFiber.map φ := by
  have h : inv (Functor.OplaxMonoidal.δ s.point.presheafFiber A.obj B.obj) =
      Functor.LaxMonoidal.μ s.point.presheafFiber A.obj B.obj :=
    IsIso.inv_eq_of_hom_inv_id (Functor.Monoidal.δ_μ _ _ _)
  rw [stkPair, h, ← fib_tensPre_μ Λ s.point A B, Category.assoc]
  rfl

theorem stkPair_tensorHom (s : GeomPt X) {A A' B B' T : EtSh Λ X} (f : A ⟶ A') (g : B ⟶ B') (φ : A' ⊗ B' ⟶ T) :
    stkPair s ((f ⊗ₘ g) ≫ φ) =
      ((s.point.sheafFiber (A := ModuleCat.{0} Λ)).map f ⊗ₘ (s.point.sheafFiber (A := ModuleCat.{0} Λ)).map g) ≫
        stkPair s φ := by
  rw [stkPair_eq_μ, stkPair_eq_μ, Functor.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural, Category.assoc]

theorem cPair_tensorHom (s : GeomPt X) {A A' B B' T : EtSh Λ X} (f : A ⟶ A') (g : B ⟶ B') (φ : A' ⊗ B' ⟶ T)
    (a : stkM s A) (b : stkM s B) :
    cPair s ((f ⊗ₘ g) ≫ φ) a b = cPair s φ (((s.stalkF Λ).map f).hom a) (((s.stalkF Λ).map g).hom b) := by
  change (stkPair s ((f ⊗ₘ g) ≫ φ)).hom (a ⊗ₜ b) = (stkPair s φ).hom (_ ⊗ₜ _)
  rw [stkPair_tensorHom]
  rfl

section Pull

end Pull

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Prf =====
section

/-!
# S4-EtCup-B, file 35: linear algebra of perfect pairings into a free module of rank one, by counting

* `flip_bijective`: the flip of a perfect pairing `A → Hom(B, D)`, `D ≃ R`, `B` reflexive, is perfect;
* **`bijective_of_inj_inj`**: over a finite ring, with `A`, `B` finite free and `D ≃ R`, injections `A → Hom(B, D)` and
  `B → Hom(A, D)` are bijective.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCupB

variable {R A B D : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D]
  [Module R D]

theorem flip_bijective (P : A →ₗ[R] B →ₗ[R] D) (eD : D ≃ₗ[R] R) [Module.IsReflexive R B] (h : Function.Bijective P) :
    Function.Bijective P.flip := by
  let e : A ≃ₗ[R] Module.Dual R B := (LinearEquiv.ofBijective P h).trans (LinearEquiv.congrRight eD)
  have h1 : (P.flip : B → A →ₗ[R] D) = ((LinearEquiv.congrRight (M := A) eD).symm : (A →ₗ[R] R) → A →ₗ[R] D) ∘ e.flip := by
    funext b
    refine LinearMap.ext fun a => ?_
    apply eD.injective
    simp [e, LinearEquiv.congrRight, LinearEquiv.arrowCongr]
  rw [h1]
  exact (LinearEquiv.bijective _).comp e.flip.bijective

theorem card_hom_eq [Finite R] (eD : D ≃ₗ[R] R) [Module.Free R B] [Module.Finite R B] :
    Nat.card (B →ₗ[R] D) = Nat.card B := by
  classical
  let b := Module.Free.chooseBasis R B
  exact Nat.card_congr ((LinearEquiv.congrRight (M := B) eD).trans b.toDualEquiv.symm).toEquiv

theorem bijective_of_inj_inj [Finite R] (eD : D ≃ₗ[R] R) [Module.Free R A] [Module.Finite R A] [Module.Free R B]
    [Module.Finite R B] (P : A →ₗ[R] B →ₗ[R] D) (Q : B →ₗ[R] A →ₗ[R] D) (hP : Function.Injective P)
    (hQ : Function.Injective Q) : Function.Bijective P := by
  have : Finite A := Module.finite_of_finite R
  have : Finite B := Module.finite_of_finite R
  have : Finite D := Finite.of_equiv R eD.symm.toEquiv
  have f1 : Finite (B →ₗ[R] D) := DFunLike.finite _
  have f2 : Finite (A →ₗ[R] D) := DFunLike.finite _
  refine hP.bijective_of_nat_card_le ?_
  rw [card_hom_eq eD]
  exact (Nat.card_le_card_of_injective _ hQ).trans (card_hom_eq eD).le

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Bid =====
section

/-!
# S4-EtCup-B, file 35: the stalk evaluation of lisse sheaves and biduality

* **`cEv_injective`**: `Hom(F, G)_s → Hom(F_s, G_s)` is injective for `F` lisse (any `G`, `Λ` finite);
* **`isIso_curry_lisse`**: `curry μ` is an isomorphism once the closed stalk pairings of `μ` are perfect;
* `cEv_dual_bijective`, `cPair_evD`, `cPair_evU_bijective`: the evaluation `F^∨ ⊗ F ⟶ Λ` is perfect on stalks;
* **`isIso_curry_evD`**, **`isIso_curry_evU`** (biduality).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite GrothendieckTopology TensorProduct

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtCupA RamanujanPetersson.EtArithB2T RamanujanPetersson.EtArithP

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}} {F G : EtSh Λ X}

/-- The stalk evaluation on germs. -/
theorem stkEv_germ (s : GeomPt X) {V : X.Etale} (b : s.point.fiber.obj V) (y : (homSh F G).obj.obj (op V))
    (c : F.obj.obj (op V)) :
    (stkEv s F G).hom ((s.point.toPresheafFiber V b (homSh F G).obj).hom y ⊗ₜ[Λ] (s.point.toPresheafFiber V b F.obj).hom c) =
      (s.point.toPresheafFiber V b G.obj).hom (((evPre F G).app (op V)).hom (y ⊗ₜ c)) := by
  have h : s.point.toPresheafFiber V b ((homSh F G).obj ⊗ F.obj) ≫ s.point.presheafFiber.map (evPre F G) =
      (s.point.toPresheafFiber V b (homSh F G).obj ⊗ₘ s.point.toPresheafFiber V b F.obj) ≫ stkEv s F G := by
    rw [stkEv, ← Point.toPresheafFiber_δ, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [Point.toPresheafFiber_naturality] at h
  exact (ConcreteCategory.congr_hom h (y ⊗ₜ c)).symm

/-- **The stalk evaluation is injective** for `F` lisse. -/
theorem cEv_injective [Finite Λ] (hF : IsLisse Λ F) (s : GeomPt X) : Function.Injective (cEv s F G) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨W, a, x, hx⟩ := s.point.toPresheafFiber_jointly_surjective (P := (homSh F G).obj) z
  obtain ⟨V, f, b, hb, h0⟩ := homOver_nondeg hF s a (homShSec F G W x) (by
    intro V f b hb c
    have h1 := stkEv_germ s b (((homSh F G).obj.map f.op).hom x) c
    have h3 : (s.point.toPresheafFiber V b (homSh F G).obj).hom (((homSh F G).obj.map f.op).hom x) = z := by
      rw [EtArithP.germ_map, hb]
      exact hx
    rw [h3, evPre_tmul, homShSec_map] at h1
    exact h1.symm.trans (LinearMap.congr_fun hz ((s.point.toPresheafFiber V b F.obj).hom c)))
  have hx0 : ((homSh F G).obj.map f.op).hom x = 0 := by
    apply (homShSec F G V).injective
    rw [homShSec_map, h0, map_zero]
  rw [← hx, ← hb]
  refine (EtArithP.germ_map s (homSh F G).obj f b x).symm.trans ?_
  rw [hx0, map_zero]

/-- **Closed-point test for `curry`**, second sheaf lisse. -/
theorem isIso_curry_lisse [Finite Λ] {K : Type} [Field K] (gX : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gX]
    {P : EtSh Λ X} (hF : IsLisse Λ F) (μ : P ⊗ F ⟶ G)
    (hpair : ∀ x : X, IsClosed ({x} : Set X) → Function.Bijective (cPair (geomPtAt x) μ)) : IsIso (EtLpsi.curry μ) :=
  isIso_curry_of_closed gX μ (fun x _ => cEv_injective hF (geomPtAt x)) hpair

/-- The stalk pairing of the evaluation is the stalk evaluation. -/
theorem cPair_evD (s : GeomPt X) : cPair s (evD F) = cEv s F (unitSh Λ X) := by
  have h : tensPre Λ (homSh F (unitSh Λ X)) F ≫ (evD F).hom = evPre F (unitSh Λ X) := tensPre_evSh F (unitSh Λ X)
  have h2 : stkPair s (evD F) = stkEv s F (unitSh Λ X) := by
    rw [stkPair, stkEv]
    exact congrArg (fun t => inv (Functor.OplaxMonoidal.δ s.point.presheafFiber (homSh F (unitSh Λ X)).obj F.obj) ≫ t)
      ((s.point.presheafFiber.map_comp _ _).symm.trans (congrArg s.point.presheafFiber.map h))
  rw [cPair, cEv, h2]

/-- The unit sheaf has stalk `Λ`. -/
def unitStk (s : GeomPt X) : stkM s (unitSh Λ X) ≃ₗ[Λ] Λ :=
  (constStalkIso Λ s (ModuleCat.of Λ Λ)).toLinearEquiv

theorem cEv_dual_bijective [Finite Λ] (hF : IsLisseProj Λ F) (s : GeomPt X) :
    Function.Bijective (cEv s F (unitSh Λ X)) := by
  obtain ⟨e⟩ := hF.stalk_dual s
  have h1 : Finite (stkM s F) := finite_stalk hF.isLisse s
  have h2 : Finite Λ := inferInstance
  have h3 : Finite (stkM s (unitSh Λ X)) := Finite.of_equiv Λ (unitStk s).symm.toEquiv
  have h4 : Finite (stkM s F →ₗ[Λ] stkM s (unitSh Λ X)) := DFunLike.finite _
  let E : stkM s (homSh F (unitSh Λ X)) ≃ₗ[Λ] (stkM s F →ₗ[Λ] stkM s (unitSh Λ X)) :=
    e.toLinearEquiv.trans (LinearEquiv.congrRight (unitStk s)).symm
  exact (cEv_injective hF.isLisse s).bijective_of_nat_card_le (Nat.card_congr E.toEquiv).ge

theorem isReflexive_stk (hF : IsLisseProj Λ F) (s : GeomPt X) : Module.IsReflexive Λ (stkM s F) := by
  obtain ⟨U, v, hv, M, hM, hP, ⟨e⟩⟩ := hF s.center
  obtain ⟨i⟩ := nonempty_stalk_iso U v M e s hv
  have h1 : Module.IsReflexive Λ M := inferInstance
  exact Module.equiv (M := M) (N := stkM s F) i.symm.toLinearEquiv

theorem cPair_evU_bijective [Finite Λ] (hF : IsLisseProj Λ F) (s : GeomPt X) : Function.Bijective (cPair s (evU F)) := by
  have h1 : cPair s (evU F) = (cPair s (evD F)).flip := cPair_swap (evD F) s
  have := isReflexive_stk hF s
  rw [h1]
  refine flip_bijective (cPair s (evD F)) (unitStk s) ?_
  rw [cPair_evD]
  exact cEv_dual_bijective hF s

/-- **Biduality** `F ≅ F^∨∨` by the evaluation. -/
theorem isIso_curry_evU [Finite Λ] {K : Type} [Field K] (gX : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gX]
    (hF : IsLisseProj Λ F) : IsIso (EtLpsi.curry (evU F)) :=
  isIso_curry_lisse gX hF.dual.isLisse (evU F) fun x _ => cPair_evU_bijective hF (geomPtAt x)

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Abq =====
section

/-!
# S4-EtCup-B, file 37: pairings over `Spec K`, injectivity on the stalk from injectivity on sections

* `eq_zero_of_cPair`: a pairing with zero stalk pairings is zero;
* `exists_sec`: for `K` separably closed every stalk element of a sheaf on `Spec K` comes from a section `Λ ⟶ A`;
* **`cPair_injective_of_sec`**: if `(v ▷ B) ≫ μ = 0` forces `v = 0`, the stalk pairing of `μ` is injective;
* `freeClosedStalks_unitSh`; **`bijective_cPair_of_sec`**: perfectness from both injectivities.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite GrothendieckTopology TensorProduct

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtCompact

variable {Λ : Type} [CommRing Λ]

theorem freeClosedStalks_unitSh (X : Scheme.{0}) : FreeClosedStalks Λ (unitSh Λ X) := fun x _ =>
  ⟨Module.Free.of_equiv (unitStk (Λ := Λ) (geomPtAt x)).symm, Module.Finite.equiv (unitStk (Λ := Λ) (geomPtAt x)).symm⟩

theorem eq_zero_of_cPair {X : Scheme.{0}} {A B T : EtSh Λ X} (φ : A ⊗ B ⟶ T) (h : ∀ x : X, cPair (geomPtAt x) φ = 0) :
    φ = 0 := by
  refine eq_zero_of_stalk φ fun x => ?_
  have h1 : stkPair (geomPtAt x) φ = 0 :=
    ModuleCat.hom_ext (TensorProduct.ext' fun a b => LinearMap.congr_fun (LinearMap.congr_fun (h x) a) b)
  have h2 : (inv (Functor.OplaxMonoidal.δ (geomPtAt x).point.presheafFiber A.obj B.obj) ≫
      (geomPtAt x).point.presheafFiber.map (tensPre Λ A B)) ≫ ((geomPtAt x).stalkF Λ).map φ = 0 := by
    rw [Category.assoc]
    exact h1
  exact (cancel_epi _).1 (h2.trans comp_zero.symm)

variable {K : Type} [Field K] [IsSepClosed K]

instance subsingleton_spec : Subsingleton ↥(Spec (CommRingCat.of K)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum K))

theorem exists_sec {A : EtSh Λ (Spec (CommRingCat.of K))} (x : ↥(Spec (CommRingCat.of K))) (a : stkM (geomPtAt x) A) :
    ∃ v : unitSh Λ (Spec (CommRingCat.of K)) ⟶ A, (((geomPtAt x).stalkF Λ).map v).hom (oneAt Λ x) = a := by
  obtain rfl : x = specPt K := Subsingleton.elim _ _
  have hg := gal_subsingleton (specPt K)
  let c := constStalkIso Λ (geomPtAt (specPt K)) (ModuleCat.of Λ Λ)
  let ℓ : stalk Λ (unitSh Λ (Spec (CommRingCat.of K))) (specPt K) →ₗ[Λ] stalk Λ A (specPt K) :=
    (LinearMap.toSpanSingleton Λ (stalk Λ A (specPt K)) a).comp c.hom.hom
  have hℓ : ∀ σ : Gal (specPt K), ℓ ∘ₗ galRep Λ (unitSh Λ (Spec (CommRingCat.of K))) (specPt K) σ =
      galRep Λ A (specPt K) σ ∘ₗ ℓ := by
    intro σ
    rw [Subsingleton.elim σ 1, map_one, map_one]
    exact LinearMap.ext fun v => by simp
  refine ⟨(specField_homEquiv (specPt K) Λ _ A).symm ⟨ℓ, hℓ⟩, ?_⟩
  have h1 : (((geomPtAt (specPt K)).stalkF Λ).map ((specField_homEquiv (specPt K) Λ _ A).symm ⟨ℓ, hℓ⟩)).hom = ℓ :=
    congrArg Subtype.val ((specField_homEquiv (specPt K) Λ _ A).apply_symm_apply ⟨ℓ, hℓ⟩)
  rw [h1]
  have h2 : c.hom.hom (oneAt Λ (specPt K)) = (1 : Λ) := by
    change (c.inv ≫ c.hom).hom (1 : Λ) = 1
    rw [Iso.inv_hom_id]
    rfl
  change LinearMap.toSpanSingleton Λ (stalk Λ A (specPt K)) a (c.hom.hom (oneAt Λ (specPt K))) = a
  rw [h2, LinearMap.toSpanSingleton_apply, one_smul]

/-- **Injectivity on the stalk from injectivity on sections** over `Spec K`. -/
theorem cPair_injective_of_sec {A B T : EtSh Λ (Spec (CommRingCat.of K))} (μ : A ⊗ B ⟶ T)
    (h : ∀ v : unitSh Λ (Spec (CommRingCat.of K)) ⟶ A, (v ▷ B) ≫ μ = 0 → v = 0) (x : ↥(Spec (CommRingCat.of K))) :
    Function.Injective (cPair (geomPtAt x) μ) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨v, hv⟩ := exists_sec x a
  have h0 : (v ▷ B) ≫ μ = 0 := by
    refine eq_zero_of_cPair _ fun y => ?_
    obtain rfl : y = x := Subsingleton.elim _ _
    refine LinearMap.ext fun u => LinearMap.ext fun b => ?_
    have h1 := cPair_tensorHom (geomPtAt y) v (𝟙 B) μ u b
    rw [tensorHom_id] at h1
    refine h1.trans ?_
    have h2 : ((((geomPtAt y).stalkF Λ).map v).hom u : stkM (geomPtAt y) A) =
        (constStalkIso Λ (geomPtAt y) (ModuleCat.of Λ Λ)).hom.hom u • a := by
      conv_lhs => rw [← smul_oneAt Λ y u]
      rw [map_smul]
      exact congrArg _ hv
    rw [h2, map_smul, ha, smul_zero]
    rfl
  rw [← hv, h v h0, Functor.map_zero]
  rfl

/-- **Perfectness over `Spec K` from the two injectivities on sections**. -/
theorem bijective_cPair_of_sec [Finite Λ] {A B T : EtSh Λ (Spec (CommRingCat.of K))} (hA : FreeClosedStalks Λ A)
    (hB : FreeClosedStalks Λ B) (eT : T ≅ unitSh Λ (Spec (CommRingCat.of K))) {T' : EtSh Λ (Spec (CommRingCat.of K))}
    (eT' : T' ≅ unitSh Λ (Spec (CommRingCat.of K))) (μ : A ⊗ B ⟶ T) (ν : B ⊗ A ⟶ T')
    (h : ∀ v : unitSh Λ (Spec (CommRingCat.of K)) ⟶ A, (v ▷ B) ≫ μ = 0 → v = 0)
    (h' : ∀ v : unitSh Λ (Spec (CommRingCat.of K)) ⟶ B, (v ▷ A) ≫ ν = 0 → v = 0) (x : ↥(Spec (CommRingCat.of K))) :
    Function.Bijective (cPair (geomPtAt x) μ) := by
  have hx : IsClosed ({x} : Set ↥(Spec (CommRingCat.of K))) := (Set.subsingleton_of_subsingleton (s := {x})).isClosed
  have a1 : Module.Free Λ (stkM (geomPtAt x) A) := (hA x hx).1
  have a2 : Module.Finite Λ (stkM (geomPtAt x) A) := (hA x hx).2
  have b1 : Module.Free Λ (stkM (geomPtAt x) B) := (hB x hx).1
  have b2 : Module.Finite Λ (stkM (geomPtAt x) B) := (hB x hx).2
  let eD : stkM (geomPtAt x) T ≃ₗ[Λ] Λ := (((geomPtAt x).stalkF Λ).mapIso eT).toLinearEquiv.trans (unitStk (geomPtAt x))
  let eD' : stkM (geomPtAt x) T' ≃ₗ[Λ] Λ :=
    (((geomPtAt x).stalkF Λ).mapIso eT').toLinearEquiv.trans (unitStk (geomPtAt x))
  exact bijective_of_inj_inj (A := stkM (geomPtAt x) A) (B := stkM (geomPtAt x) B) eD (cPair (geomPtAt x) μ)
    ((LinearEquiv.congrRight (eD'.trans eD.symm)).toLinearMap ∘ₗ cPair (geomPtAt x) ν) (cPair_injective_of_sec μ h x)
    (fun u v huv => cPair_injective_of_sec ν h' x ((LinearEquiv.congrRight (eD'.trans eD.symm)).injective huv))

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Evc =====
section

/-!
# S4-EtCup-B2, file 2: the stalk evaluation into a constant sheaf, by counting

For `F` locally constant with finite projective value near `x` (`LocProj`) and `N` finite:
* `homConstLocalIso`: `U^* Hom(F, N_X) ≅ Hom_Λ(M, N)_U` (`pullHomIso`, `homShCongr`, `homConstConstIso`);
* **`cEv_injective_of_surj`**: `cEv : Hom(F, N_X)_x → Hom(F_x, N_x)` is injective once surjective (finite sets of the
  same cardinality, `Finite.injective_iff_surjective_of_equiv`);
* `cEv_surjective_of_pair`: a perfect stalk pairing makes `cEv` surjective (`cPair = cEv ∘ fibre of curry`);
* **`isIso_curry_of_closed_const`**: `curry μ` into a constant sheaf is an iso once the stalk pairing of `μ` is perfect
  at every closed point (no `EvInj` input). `locProj_of_free`: lisse + free closed stalks gives `LocProj` there.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4

universe u

section Loc

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- `stkPair = (fibre of curry) ▷ _ ≫ stkEv` (the identity `e1` of `isIso_curry_of_closed`, at any point). -/
theorem stkPair_eq_comp (s : GeomPt X) {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) :
    (s.point.presheafFiber.map (EtLpsi.curry μ).hom ▷ s.point.presheafFiber.obj F.obj) ≫ stkEv s F G =
      stkPair s μ := by
  rw [stkEv, stkPair, IsIso.eq_inv_comp, ← Category.assoc, Functor.OplaxMonoidal.δ_natural_left, Category.assoc,
    IsIso.hom_inv_id_assoc, ← Functor.map_comp, EtLpsi.curry_ev, Functor.map_comp] -- curry_ev: Def_RP_EtLpsi_Curry.lean

end Loc

section Card

end Card

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Ppf =====
section

/-!
# S4-EtCup-B, file 38: perfect pairings of lisse sheaves

For `F`, `G` lisse with projective values and `e : F ⊗ G ⟶ Λ` with `curry e` an isomorphism:
* `cPair_bijective_of_curry`: every stalk pairing of `e` is bijective;
* **`isIso_curry_swap_lisse`**: `curry (swap ≫ e)` is an isomorphism;
* **`isIso_curry_pullPair`**: `curry` of the pulled back pairing is an isomorphism.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtCupA RamanujanPetersson.EtPBC.EtMV

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

/-- `cPair = cEv ∘ (curry)_s`. -/
theorem cPair_eq_comp (s : GeomPt X) {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) (a : stkM s P) :
    cPair s μ a = cEv s F G ((s.point.presheafFiber.map (EtLpsi.curry μ).hom).hom a) := by
  rw [cPair, ← stkPair_eq_comp]
  rfl

theorem cPair_bijective_of_curry [Finite Λ] {F G : EtSh Λ X} (hG : IsLisseProj Λ G) (e : F ⊗ G ⟶ unitSh Λ X)
    (he : IsIso (EtLpsi.curry e)) (s : GeomPt X) : Function.Bijective (cPair s e) := by
  have h1 : IsIso ((s.stalkF Λ).map (EtLpsi.curry e)) := inferInstance
  have h2 : Function.Bijective (s.point.presheafFiber.map (EtLpsi.curry e).hom).hom :=
    (ConcreteCategory.isIso_iff_bijective ((s.stalkF Λ).map (EtLpsi.curry e))).1 h1
  have h3 : (cPair s e : stkM s F → _) = cEv s G (unitSh Λ X) ∘ (s.point.presheafFiber.map (EtLpsi.curry e).hom).hom :=
    funext (cPair_eq_comp s e)
  rw [h3]
  exact (cEv_dual_bijective hG s).comp h2

theorem cPair_swap_bijective {F G : EtSh Λ X} (hG : IsLisseProj Λ G) (e : F ⊗ G ⟶ unitSh Λ X) (s : GeomPt X)
    (h : Function.Bijective (cPair s e)) : Function.Bijective (cPair s ((tensSwap G F).hom ≫ e)) := by
  have := isReflexive_stk hG s
  rw [cPair_swap]
  exact flip_bijective (cPair s e) (unitStk s) h

section Geo

variable {K : Type} [Field K] (gX : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gX]

include gX in
/-- **Perfect pairings are symmetric.** -/
theorem isIso_curry_swap_lisse [Finite Λ] {F G : EtSh Λ X} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G)
    (e : F ⊗ G ⟶ unitSh Λ X) (he : IsIso (EtLpsi.curry e)) : IsIso (EtLpsi.curry ((tensSwap G F).hom ≫ e)) :=
  isIso_curry_lisse gX hF.isLisse _ fun _ _ => cPair_swap_bijective hG e _ (cPair_bijective_of_curry hG e he _)

end Geo

section Pull

end Pull

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Wdu =====
section

/-!
# S4-EtCup-B, file 44: `W∞` passes through a pairing

* `eq_zero_of_proUnit`: a `P`-invariant linear form on a module without `P`-fixed vectors is zero (`P` pro-unit);
* `cPair_galRep`: the stalk pairing is Galois-equivariant;
* **`wInf_of_pairing`**: `W∞` for `F` gives `W∞` for `G` when `e : F ⊗ G ⟶ Λ` is non-degenerate on `G` at the generic stalk.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi Polynomial

/-- A `P`-invariant linear map out of a module with no `P`-fixed vector is zero, for `P` pro-unit. -/
theorem eq_zero_of_proUnit {Λ Γ M T : Type} [CommRing Λ] [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module Λ M]
    [AddCommGroup T] [Module Λ T] (ρ : Representation Λ Γ M) (hρ : IsOpen (ρ.ker : Set Γ)) (P : Subgroup Γ)
    (hP : EtH2W.ProUnit Λ P) (hM : ∀ m, (∀ π ∈ P, ρ π m = m) → m = 0) (f : M →ₗ[Λ] T)
    (hf : ∀ π ∈ P, ∀ m, f (ρ π m) = f m) (m : M) : f m = 0 := by
  have hd := hP ρ.ker hρ inferInstance
  by_cases h0 : (ρ.ker.subgroupOf P).index = 0
  · rw [h0, Nat.cast_zero, isUnit_zero_iff] at hd
    have : Subsingleton Λ := subsingleton_of_zero_eq_one hd
    have : Subsingleton T := Module.subsingleton Λ T
    exact Subsingleton.elim _ _
  have h1 : (ρ.ker.subgroupOf P).FiniteIndex := ⟨h0⟩
  set H := ρ.ker.subgroupOf P
  have h2 : Fintype (↥P ⧸ H) := Fintype.ofFinite _
  have hwd : ∀ a b : ↥P, QuotientGroup.leftRel H a b → ρ a m = ρ b m := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hb : (b : Γ) = a * ((a⁻¹ * b : ↥P) : Γ) := by simp
    have hk : ρ ((a⁻¹ * b : ↥P) : Γ) = 1 := Subgroup.mem_subgroupOf.1 hab
    rw [hb, map_mul, hk, mul_one]
  let g : ↥P ⧸ H → M := Quotient.lift (fun a : ↥P => ρ a m) hwd
  have hgs : ∀ (π : ↥P) (q : ↥P ⧸ H), g (π • q) = ρ π (g q) := by
    intro π q
    induction q using QuotientGroup.induction_on with
    | H a =>
      change ρ ((π * a : ↥P) : Γ) m = ρ π (ρ a m)
      rw [Subgroup.coe_mul, map_mul]
      rfl
  have hfg : ∀ q, f (g q) = f m := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a => exact hf a a.2 m
  have hS : ∑ q, g q = 0 := by
    refine hM _ fun π hπ => ?_
    rw [map_sum]
    have h3 : ∑ q, g ((⟨π, hπ⟩ : ↥P) • q) = ∑ q, g q := Equiv.sum_comp (MulAction.toPerm (⟨π, hπ⟩ : ↥P)) g
    simpa only [hgs] using h3
  have h4 : ((H.index : ℕ) : Λ) • f m = 0 := by
    have h5 := congrArg f hS
    rw [map_sum, map_zero, Finset.sum_congr rfl (fun q _ => hfg q), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at h5
    rw [Nat.cast_smul_eq_nsmul]
    exact h5
  exact (hd.smul_eq_zero).1 h4

section Eq

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}}

theorem cPair_eq_tens (s : GeomPt X) {A B T : EtSh Λ X} (φ : A ⊗ B ⟶ T) (a : stkM s A) (b : stkM s B) :
    cPair s φ a b = ((s.stalkF Λ).map φ).hom ((tensStalk s A B).inv.hom (a ⊗ₜ[Λ] b)) := rfl

/-- **The stalk pairing is Galois-equivariant.** -/
theorem cPair_galRep (x : X) (σ : Gal x) {A B T : EtSh Λ X} (φ : A ⊗ B ⟶ T) (a : stalk Λ A x) (b : stalk Λ B x) :
    cPair (geomPtAt x) φ (galRep Λ A x σ a) (galRep Λ B x σ b) = galRep Λ T x σ (cPair (geomPtAt x) φ a b) := by
  have h1 : (tensStalk (geomPtAt x) A B).inv.hom (galRep Λ A x σ a ⊗ₜ[Λ] galRep Λ B x σ b) =
      galRep Λ (A ⊗ B) x σ ((tensStalk (geomPtAt x) A B).inv.hom (a ⊗ₜ[Λ] b)) := by
    have h := stalkAut_tensStalk (Λ := Λ) (geomPtAt x) (galSpec_comp x σ) A B
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
    exact (congrArg (fun t => t.hom (a ⊗ₜ[Λ] b)) h).symm
  change (((geomPtAt x).stalkF Λ).map φ).hom ((tensStalk (geomPtAt x) A B).inv.hom (galRep Λ A x σ a ⊗ₜ[Λ] galRep Λ B x σ b)) =
    galRep Λ T x σ ((((geomPtAt x).stalkF Λ).map φ).hom ((tensStalk (geomPtAt x) A B).inv.hom (a ⊗ₜ[Λ] b)))
  rw [h1]
  exact congrArg (fun t => t ((tensStalk (geomPtAt x) A B).inv.hom (a ⊗ₜ[Λ] b))) (galRep_natural (Λ := Λ) φ x σ)

end Eq

/-- **`W∞` through a pairing**: from `F` to `G` for `e : F ⊗ G ⟶ Λ` non-degenerate on `G` at the generic stalk. -/
theorem wInf_of_pairing (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] [Finite Λ] {F G : EtSh Λ (A1 K)}
    (hF : IsLisse Λ F) (e : F ⊗ G ⟶ unitSh Λ (A1 K))
    (he : Function.Injective (cPair (geomPtAt (GenBr.genPt K[X])) e).flip) (hW : EtH2W.WInf K F) : EtH2W.WInf K G := by
  have hne : Nonempty (Spec (CommRingCat.of K[X])) := ⟨GenBr.genPt _⟩
  intro Q hQ hQt
  obtain ⟨Pw, h1, h2, h3, h4⟩ := hW Q hQ hQt
  refine ⟨Pw, h1, h2, h3, fun v hv => ?_⟩
  let iF := GenTr.genIso K[X] K[X] (EtH2W.jInf K) (EtH2W.sInf K) Λ F
  let iG := GenTr.genIso K[X] K[X] (EtH2W.jInf K) (EtH2W.sInf K) Λ G
  let θ := GenTr.genGal K[X] K[X] (EtH2W.jInf K) (EtH2W.sInf K)
  have f1 : Module.Finite Λ (stalk Λ F (GenBr.genPt K[X])) := hF.finite_stalkF _
  have f2 : Module.Finite Λ (stalk Λ ((push (EtH2W.jInf K) Λ).obj ((res (EtH2W.sInf K) Λ).obj F)) (GenBr.genPt K[X])) :=
    Module.Finite.equiv iF.toLinearEquiv.symm
  have hfix : ∀ π ∈ Pw, galRep Λ G (GenBr.genPt K[X]) (θ π) (iG.hom.hom v) = iG.hom.hom v := fun π hπ => by
    have h := GenTr.genIso_galRep K[X] K[X] (EtH2W.jInf K) (EtH2W.sInf K) Λ G π v
    rw [hv π hπ] at h
    exact h.symm
  let f := ((cPair (geomPtAt (GenBr.genPt K[X])) e).flip (iG.hom.hom v)) ∘ₗ iF.hom.hom
  have hf : ∀ n, f n = 0 := eq_zero_of_proUnit
    (galRep Λ ((push (EtH2W.jInf K) Λ).obj ((res (EtH2W.sInf K) Λ).obj F)) (GenBr.genPt K[X]))
    (EtH2W.isOpen_ker_galRep_of_finite _ _ f2) Pw h3 h4 f fun π hπ n => by
      change cPair (geomPtAt (GenBr.genPt K[X])) e (iF.hom.hom (galRep Λ _ _ π n)) (iG.hom.hom v) =
        cPair (geomPtAt (GenBr.genPt K[X])) e (iF.hom.hom n) (iG.hom.hom v)
      have h := GenTr.genIso_galRep K[X] K[X] (EtH2W.jInf K) (EtH2W.sInf K) Λ F π n
      have h5 := cPair_galRep (GenBr.genPt K[X]) (θ π) e (iF.hom.hom n) (iG.hom.hom v)
      rw [hfix π hπ, galRep_unitSh] at h5
      exact (congrArg (fun t => cPair (geomPtAt (GenBr.genPt K[X])) e t (iG.hom.hom v)) h).trans h5
  have h7 : (cPair (geomPtAt (GenBr.genPt K[X])) e).flip (iG.hom.hom v) = 0 := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨n, rfl⟩ := iF.toLinearEquiv.surjective a
    exact hf n
  have h6 : iG.hom.hom v = 0 := he (h7.trans (map_zero _).symm)
  exact iG.toLinearEquiv.map_eq_zero_iff.1 h6

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Fov =====
section

/-!
# S4-EtCup-B, file 45: the fibre data `FibAt` of the relative line

* `secPt`: the section `Spec K ⟶ S` of a `K`-rational geometric point; `fibSec_eq_secL`: `EtOrth.fibSec` is its section square;
* `wInf_pair`: `W∞` through a perfect pairing of locally free sheaves;
* **`fibAt_over`**: `FibAt` for `A1.cptOver K gS` from `W∞` of the fibres of one sheaf and a perfect pairing;
* **`fibAt_cU`**: the same for S4-EtCup-A's `cU K gS ι` (`ι` an isomorphism, the case in which every fibre is `A¹`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth Polynomial

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

section Sec

end Sec

/-- `W∞` through a perfect pairing of locally free sheaves. -/
theorem wInf_pair [Finite Λ] {F G : EtSh Λ (A1 K)} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G)
    (e : F ⊗ G ⟶ unitSh Λ (A1 K)) (he : IsIso (curry e)) (hW : EtH2W.WInf K F) : EtH2W.WInf K G := by
  refine wInf_of_pairing K hF.isLisse e ?_ hW
  have h := (cPair_swap_bijective hG e (geomPtAt (GenBr.genPt K[X]))
    (cPair_bijective_of_curry hG e he (geomPtAt (GenBr.genPt K[X])))).1
  rwa [cPair_swap] at h

end RamanujanPetersson.EtCupB

end

end


