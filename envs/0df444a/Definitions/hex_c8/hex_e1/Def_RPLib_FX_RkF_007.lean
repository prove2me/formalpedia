-- Prove2me | Definitions.hex_c8.hex_e1.Def_RPLib_FX_RkF_007
-- name    : RPLib_FX_RkF_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:19:04.375559+00:00
-- url     : https://prove2.me/theorems/c8e11846-2f2d-587f-8b11-adf4cc986d45
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 007
-- statement:
--   File 007 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_ZlCone`: S4-Lefschetz, L7c1: the `ℤ_l` tower of a lisse sheaf on a curve satisfies `ConeHyp`
--   * `S4.Def_RP_RankinFamily_Den`: S4-RankinFamily, file Den: from invariant row vectors over a big field to spans over `O`
--   * `S4.Def_RP_RankinFamily_Main`: S4-RankinFamily, file Main: Rankin on a curve, all Frobenius eigenvalues have one absolute value (K10)
--   * `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
--   * `S4.Def_RP_SpaceFill_A_Dense`: S4-SpaceFill-A, file Dense: every element of a finite quotient is `ρ(geo) · ρ(φ)^k`
--   * `S4.Def_RP_SpaceFill_A_ChebP`: S4-SpaceFill-A, file ChebP: from finite-field points to Frobenius elements of `π₁(A¹)`
--   * `S4.Def_RP_FibBound_B_Roots`: S4-FibBound-B, step Roots: monic factors of a polynomial with `n` distinct roots
--   * `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
--   * `S4.Def_RP_FibBound_B_Deg`: S4-FibBound-B, step Deg: degree bounds uniform in the slope
--   * `S4.Def_RP_FibBound_B_O1`: S4-FibBound-B, second pass: proof of O1 (`(X)`-adic completeness of `R⟦X⟧`)
--   * `S4.Def_RP_FibBound_B_WSub`: S4-FibBound-B, second pass, O2 step 1: the weighted substitution `wsub`
--   * `S4.Def_RP_FibBound_B_WCoef`: S4-FibBound-B, second pass, O2 step 2: coefficients and degree of `wsub`
--   * `S4.Def_RP_FibBound_B_O2`: S4-FibBound-B, second pass: proof of O2 (weighted-degree bound for monic factors)
--   * `S4.Def_RP_FibBound_B_O3b`: S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`
--   * `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
--   * `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
--   * `S4.Def_RP_SpaceFill_A_Jordan`: S4-SpaceFill-A, file Jordan: a group is not a union of conjugates of a proper subgroup
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_b6.hex_2d.Def_RPLib_FX_EtArithC2_005
import Definitions.hex_d4.hex_7f.Def_RPLib_FX_EtArithC2_006

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 007

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_ZlCone`: S4-Lefschetz, L7c1: the `ℤ_l` tower of a lisse sheaf on a curve satisfies `ConeHyp`
* `S4.Def_RP_RankinFamily_Den`: S4-RankinFamily, file Den: from invariant row vectors over a big field to spans over `O`
* `S4.Def_RP_RankinFamily_Main`: S4-RankinFamily, file Main: Rankin on a curve, all Frobenius eigenvalues have one absolute value (K10)
* `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
* `S4.Def_RP_SpaceFill_A_Dense`: S4-SpaceFill-A, file Dense: every element of a finite quotient is `ρ(geo) · ρ(φ)^k`
* `S4.Def_RP_SpaceFill_A_ChebP`: S4-SpaceFill-A, file ChebP: from finite-field points to Frobenius elements of `π₁(A¹)`
* `S4.Def_RP_FibBound_B_Roots`: S4-FibBound-B, step Roots: monic factors of a polynomial with `n` distinct roots
* `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
* `S4.Def_RP_FibBound_B_Deg`: S4-FibBound-B, step Deg: degree bounds uniform in the slope
* `S4.Def_RP_FibBound_B_O1`: S4-FibBound-B, second pass: proof of O1 (`(X)`-adic completeness of `R⟦X⟧`)
* `S4.Def_RP_FibBound_B_WSub`: S4-FibBound-B, second pass, O2 step 1: the weighted substitution `wsub`
* `S4.Def_RP_FibBound_B_WCoef`: S4-FibBound-B, second pass, O2 step 2: coefficients and degree of `wsub`
* `S4.Def_RP_FibBound_B_O2`: S4-FibBound-B, second pass: proof of O2 (weighted-degree bound for monic factors)
* `S4.Def_RP_FibBound_B_O3b`: S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`
* `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
* `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
* `S4.Def_RP_SpaceFill_A_Jordan`: S4-SpaceFill-A, file Jordan: a group is not a union of conjugates of a proper subgroup
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_ZlCone =====
section

/-!
# S4-Lefschetz, L7c1: the `ℤ_l` tower of a lisse sheaf on a curve satisfies `ConeHyp`

* `zl_good`: the tower `ℤ/l^n` (`CoeffTower.zl`) is good (local, finite, surjective transitions with principal
  kernel `l^n`, `l`-power torsion).
* `exists_quot_level`, `exists_level`: a representation of `π₁(U)` with open kernel factors through the finite
  quotient `π₁ → Gf` cut out by a finite Galois unramified `M ⊆ K_U` (the data consumed by `cone_free` and
  `lefschetz_main`).
* `coneHyp_zl`: for a function field `K/𝔽_q` with full constant field and `l ∤ q`, every `RepTower` over `ℤ_l` on
  `π₁(U)` satisfies `ConeHyp` for `Γ = π₁^geo` and the boundary inertia groups.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue

section ZlGood

end ZlGood

section Level

/-- A representation trivial on the fixer of a finite normal `E` factors through a finite quotient `π` with
`ker π = Fix(E)` (open). -/
theorem exists_quot_level {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    [FiniteDimensional F E] [Normal F E] {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V]
    (ρ : Representation Λ (L ≃ₐ[F] L) V) (hle : E.fixingSubgroup ≤ ρ.ker) :
    ∃ (Gf : Type) (_ : Group Gf) (_ : Fintype Gf) (π : (L ≃ₐ[F] L) →* Gf) (τ : Representation Λ Gf V),
      (∀ σ, π σ = 1 ↔ σ ∈ E.fixingSubgroup) ∧ IsOpen (π.ker : Set (L ≃ₐ[F] L)) ∧ τ.comp π = ρ := by
  have hker : (AlgEquiv.restrictNormalHom (K₁ := L) E).ker = E.fixingSubgroup :=
    IntermediateField.restrictNormalHom_ker E
  have hPρ : (AlgEquiv.restrictNormalHom (K₁ := L) E).ker ≤ ρ.ker := hker ▸ hle
  have : Finite ((L ≃ₐ[F] L) ⧸ (AlgEquiv.restrictNormalHom (K₁ := L) E).ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (AlgEquiv.restrictNormalHom (K₁ := L) E))
  refine ⟨(L ≃ₐ[F] L) ⧸ (AlgEquiv.restrictNormalHom (K₁ := L) E).ker, inferInstance, Fintype.ofFinite _,
    QuotientGroup.mk' _, QuotientGroup.lift _ ρ hPρ, fun σ => ?_, ?_, QuotientGroup.lift_comp_mk' _ ρ hPρ⟩
  · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hker]
  · rw [QuotientGroup.ker_mk', hker]
    exact E.fixingSubgroup_isOpen

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- **Level data**: a representation of `π₁(U)` with open kernel factors through `π : π₁ → Gf` with
`ker π = Fix(M)` for a finite Galois unramified `M ⊆ K_U`. -/
theorem exists_level {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] (ρ : Representation Λ (Pi1 A K) V)
    (hρ : IsOpen (ρ.ker : Set (Pi1 A K))) :
    ∃ (Mf : IntermediateField K (AlgebraicClosure K)) (_ : Mf ∈ unramSet A K) (hMU : Mf ≤ maxUnram A K)
      (Gf : Type) (_ : Group Gf) (_ : Fintype Gf) (π : Pi1 A K →* Gf) (τ : Representation Λ Gf V),
      (∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup) ∧
      IsOpen (π.ker : Set (Pi1 A K)) ∧ τ.comp π = ρ := by
  classical
  obtain ⟨L, hL, -, hfix⟩ := exists_unramSet_fix A K ρ.ker hρ ∅ (by simp)
  have hMU : L ≤ maxUnram A K := le_maxUnram_of_mem hL
  have : FiniteDimensional K L := hL.1
  have : IsGalois K L := hL.2.1
  have : FiniteDimensional K (IntermediateField.restrict hMU) :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv hMU).toLinearEquiv
  have : Normal K (IntermediateField.restrict hMU) := Normal.of_algEquiv (IntermediateField.restrictAlgEquiv hMU)
  have hle : (IntermediateField.restrict hMU).fixingSubgroup ≤ ρ.ker := by
    intro σ hσ
    apply hfix
    intro y hy
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y ((IntermediateField.mem_restrict hMU y).2 hy)
  obtain ⟨Gf, i1, i2, π, τ, h1, h2, h3⟩ := exists_quot_level (IntermediateField.restrict hMU) ρ hle
  exact ⟨L, hL, hMU, Gf, i1, i2, π, τ, h1, h2, h3⟩

end Level

section ZlCone

end ZlCone

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_Den =====
section

/-!
# S4-RankinFamily, file Den: from invariant row vectors over a big field to spans over `O`

`O` a domain with fraction field `E`, `O ⊆ Ω` a field, `f γ` (`γ ∈ Γ`) and `B` square matrices over `O`. If every row
vector `w` over `Ω` with `w f(γ) = w` for all `γ ∈ Γ` satisfies `w B = 0`, then for some `c ≠ 0` in `O` every column of
`c • B` lies in the `O`-span of the vectors `f(γ) v - v` (**`exists_smul_col_mem_span`**): duality over `E` and
clearing denominators.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace RankinFamily

open scoped Matrix

variable {O : Type*} [CommRing O] (E : Type*) [Field E] [Algebra O E] [IsFractionRing O E] {r : ℕ} {X : Type*}
  (f : X → Matrix (Fin r) (Fin r) O) (Γ : Set X)

/-- A vector in the `E`-span of the generators is, up to a denominator, in their `O`-span. -/
theorem exists_smul_eq_of_mem_span {y : Fin r → E}
    (hy : y ∈ Submodule.span E {y | ∃ γ ∈ Γ, ∃ v : Fin r → O, y = algebraMap O E ∘ (f γ *ᵥ v - v)}) :
    ∃ c : O, c ≠ 0 ∧ ∃ x ∈ Submodule.span O {x | ∃ γ ∈ Γ, ∃ v : Fin r → O, x = f γ *ᵥ v - v},
      algebraMap O E c • y = algebraMap O E ∘ x := by
  have : IsDomain O := (IsFractionRing.injective O E).isDomain _
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨γ, hγ, v, rfl⟩ := hy
    exact ⟨1, one_ne_zero, _, Submodule.subset_span ⟨γ, hγ, v, rfl⟩, by rw [map_one, one_smul]⟩
  | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by funext i; simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, hc, x, hx, h1⟩ := hy
    obtain ⟨c', hc', x', hx', h2⟩ := hz
    refine ⟨c * c', mul_ne_zero hc hc', c' • x + c • x',
      Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hx'), ?_⟩
    funext i
    have e1 := congrFun h1 i
    have e2 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.add_apply, map_mul, map_add] at e1 e2 ⊢
    rw [← e1, ← e2]
    ring
  | smul a y _ hy =>
    obtain ⟨c, hc, x, hx, h1⟩ := hy
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := O) a
    have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
    have hvE : algebraMap O E v ≠ 0 := fun h0 => hv0 (IsFractionRing.injective O E (by rw [h0, map_zero]))
    refine ⟨c * v, mul_ne_zero hc hv0, u • x, Submodule.smul_mem _ _ hx, ?_⟩
    funext i
    have e1 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at e1 ⊢
    rw [← e1]
    field_simp

include E in
/-- **Duality**: invariant row vectors over `Ω` detect the span over `O`, up to a denominator. -/
theorem exists_smul_col_mem_span {Ω : Type*} [Field Ω] [Algebra O Ω] (hΩ : Function.Injective (algebraMap O Ω))
    (B : Matrix (Fin r) (Fin r) O)
    (hinv : ∀ w : Fin r → Ω, (∀ γ ∈ Γ, w ᵥ* (f γ).map (algebraMap O Ω) = w) → w ᵥ* B.map (algebraMap O Ω) = 0) :
    ∃ c : O, c ≠ 0 ∧ ∀ j, (fun i => (c • B) i j) ∈
      Submodule.span O {x | ∃ γ ∈ Γ, ∃ v : Fin r → O, x = f γ *ᵥ v - v} := by
  have : IsDomain O := (IsFractionRing.injective O E).isDomain _
  have key : ∀ j, (algebraMap O E ∘ fun i => B i j) ∈
      Submodule.span E {y | ∃ γ ∈ Γ, ∃ v : Fin r → O, y = algebraMap O E ∘ (f γ *ᵥ v - v)} := by
    intro j
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    set w : Fin r → E := fun i => φ (Pi.single i 1) with hw
    have hφw : ∀ z : Fin r → E, φ z = w ⬝ᵥ z := fun z => by
      rw [LinearMap.pi_apply_eq_sum_univ φ z, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm, hw]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    have hcol : ∀ M : Matrix (Fin r) (Fin r) O, ∀ j, (w ᵥ* M.map (algebraMap O E)) j =
        φ (algebraMap O E ∘ fun i => M i j) := fun M j => by
      rw [hφw]; rfl
    have hfix : ∀ γ ∈ Γ, w ᵥ* (f γ).map (algebraMap O E) = w := by
      intro γ hγ
      funext j
      have h1 := hφ _ (Submodule.subset_span ⟨γ, hγ, Pi.single j 1, rfl⟩)
      have e : (algebraMap O E ∘ (f γ *ᵥ Pi.single j 1 - Pi.single j 1) : Fin r → E) =
          (algebraMap O E ∘ fun i => f γ i j) - Pi.single j 1 := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      rw [e, map_sub, sub_eq_zero] at h1
      rw [hcol, h1]
    let g : E →+* Ω := IsFractionRing.lift hΩ
    have hg : ∀ x, g (algebraMap O E x) = algebraMap O Ω x := fun x => IsFractionRing.lift_algebraMap hΩ x
    have hmap : ∀ M : Matrix (Fin r) (Fin r) O, (M.map (algebraMap O E)).map g = M.map (algebraMap O Ω) := fun M => by
      ext i j; simp only [Matrix.map_apply, hg]
    have h0 := hinv (g ∘ w) fun γ hγ => by
      funext j
      rw [← hmap, ← RingHom.map_vecMul, hfix γ hγ]
      rfl
    have h1 := congrFun h0 j
    rw [← hmap, ← RingHom.map_vecMul, hcol, Pi.zero_apply] at h1
    exact (map_eq_zero g).1 h1
  choose c hc x hx hcx using fun j => exists_smul_eq_of_mem_span E f Γ (key j)
  refine ⟨∏ j, c j, Finset.prod_ne_zero_iff.2 fun j _ => hc j, fun j => ?_⟩
  have e : (fun i => ((∏ j, c j) • B) i j) = (∏ j' ∈ Finset.univ.erase j, c j') • x j := by
    funext i
    apply IsFractionRing.injective O E
    have h2 := congrFun (hcx j) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h2
    rw [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← h2,
      ← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j), map_mul]
    ring
  rw [e]
  exact Submodule.smul_mem _ _ (hx j)

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_Main =====
section

/-!
# S4-RankinFamily, file Main: Rankin on a curve, all Frobenius eigenvalues have one absolute value (K10)

Katz pp. 23-26 on a curve `U = Spec Rfin` over `𝔽_q`: `F` a lisse `O`-tower, `GeomMono` for the Zariski closure of
its geometric monodromy in `GL_d(Ω)` (so `H²_c((F ⊗ F^∨)^{⊗2a})` is pure of weight 2, `H2Ad`), and real nonnegative
traces of `F ⊗ F^∨` at all Frobenii (`PosTr`, K8b). Then for a Frobenius `σ0` at a point of degree `d0`, Rankin's
argument (Positive Coefficient Lemma, domination of one Euler factor by `L(U, (F ⊗ F^∨)^{⊗2a})^{d0}`, `a → ∞`) gives
`‖α / β‖ ≤ 1` for all eigenvalues `α, β` of `F(σ0⁻¹)`: **`rankin_curve`**, all eigenvalues have the same absolute
value.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial PowerSeries
open scoped Matrix ComplexOrder

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue Lefschetz

section Series

theorem derivative_pow_ode {L : PowerSeries ℂ} {N : ℕ → ℂ}
    (hL : derivative ℂ L = L * PowerSeries.mk fun k => N (k + 1)) (j : ℕ) :
    derivative ℂ (L ^ j) = L ^ j * PowerSeries.mk fun k => (j : ℂ) * N (k + 1) := by
  induction j with
  | zero =>
    rw [pow_zero, Derivation.map_one_eq_zero, one_mul]
    ext n
    simp
  | succ j ih =>
    have e : (PowerSeries.mk fun k => ((j + 1 : ℕ) : ℂ) * N (k + 1)) =
        (PowerSeries.mk fun k => (j : ℂ) * N (k + 1)) + PowerSeries.mk fun k => N (k + 1) := by
      ext n
      simp [add_mul]
    rw [pow_succ, Derivation.leibniz, ih, hL, smul_eq_mul, smul_eq_mul, e]
    ring

end Series

section Curve

end Curve

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B3_SepL =====
section

/-!
# S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization

`L0` a finite Galois subextension of `K̄/K` unramified over `A` (`IsUnramifiedSub A K L0`), `Rp` a
Dedekind subring of `K` containing `A` (in use: the localization of `A` at a height-one prime).
* `iO`: the inclusion `integralClosure A L0 → integralClosure Rp L0`, `Gal(L0/K)`-equivariant;
* `inertia_S_eq_bot`: every inertia group of `Gal(L0/K)` on `integralClosure Rp L0` is trivial;
* `isGaloisGroup_S`: `Gal(L0/K)` is a Galois group of `integralClosure Rp L0` over `Rp`;
* **`isGalois_quot_S`**: for `Q` maximal over a maximal `p ⊂ Rp`, the residue extension is Galois
  (SepD: finite flat with trivial inertia);
* `exists_sep_poly`: a lift `G' ∈ Rp[X]` of a separable residue polynomial with `G'(s) ∈ Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson
open scoped Pointwise

section SepL

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

variable [FiniteDimensional K L0] [IsGalois K L0] [IsDedekindDomain Rp]

theorem algebraMap_S_injective : Function.Injective (algebraMap Rp (integralClosure Rp L0)) := by
  intro x y hxy
  have h := congrArg (fun z : integralClosure Rp L0 => (z : L0)) hxy
  change algebraMap Rp L0 x = algebraMap Rp L0 y at h
  rw [IsScalarTower.algebraMap_apply Rp K L0 x, IsScalarTower.algebraMap_apply Rp K L0 y] at h
  exact Subtype.ext ((algebraMap K L0).injective h)

end SepL

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_SpaceFill_A_Dense =====
section

/-!
# S4-SpaceFill-A, file Dense: every element of a finite quotient is `ρ(geo) · ρ(φ)^k`

`π₁^geo ⊔ ⟨φ⟩` is dense for any Frobenius lift `φ` (B1 `ExtF.dense_geo_frob`). So it meets the open coset
`σ · ker ρ`. Since `π₁^geo` is normal, `π₁^geo ⊔ ⟨φ⟩ = π₁^geo · ⟨φ⟩` (Mathlib `Subgroup.normal_mul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh

theorem exists_geo_zpow_of_mem_range {A K : Type} [CommRing A] [Field K] [Algebra A K] (Fq : Type)
    [Field Fq] [Fintype Fq] [Algebra Fq K] {Gf : Type} [Group Gf] (ρ : Pi1 A K →* Gf)
    (hρ : IsOpen (ρ.ker : Set (Pi1 A K))) {φ : Pi1 A K} (hφ : IsFrobLift A K (Fintype.card Fq) φ)
    {γ : Gf} (hγ : γ ∈ ρ.range) : ∃ g ∈ pi1geo A K (Fintype.card Fq), ∃ k : ℤ, γ = ρ g * ρ φ ^ k := by
  obtain ⟨σ, rfl⟩ := hγ
  have hU : IsOpen {x : Pi1 A K | ρ x = ρ σ} := by
    have h : {x : Pi1 A K | ρ x = ρ σ} = (fun x => σ⁻¹ * x) ⁻¹' (ρ.ker : Set (Pi1 A K)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, map_mul,
        map_inv, inv_mul_eq_one]
      exact eq_comm
    rw [h]
    exact (continuous_const_mul σ⁻¹).isOpen_preimage _ hρ
  have hD : Dense ((pi1geo A K (Fintype.card Fq) ⊔ Subgroup.zpowers φ : Subgroup (Pi1 A K)) :
      Set (Pi1 A K)) := by
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe,
      EtArithB1.ExtF.dense_geo_frob A K Fq hφ, Subgroup.coe_top]
    -- from Def_RP_EtArith_B1_ExtF.lean
  obtain ⟨d, hdU, hdD⟩ := hD.inter_open_nonempty _ hU ⟨σ, rfl⟩
  rw [Subgroup.normal_mul, Set.mem_mul] at hdD
  -- `pi1geo_normal` (instance, Def_RP_CurveCoh_Curve.lean)
  obtain ⟨g, hg, y, hy, rfl⟩ := hdD
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  have hdU' : ρ (g * φ ^ k) = ρ σ := hdU
  exact ⟨g, hg, k, by rw [← hdU', map_mul, map_zpow]⟩

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_ChebP =====
section

/-!
# S4-SpaceFill-A, file ChebP: from finite-field points to Frobenius elements of `π₁(A¹)`

* `exists_hom_of_finite`: a finite field of characteristic `p` embeds in an algebraically closed field of
  characteristic `p`;
* `exists_isFrobPt_of_level`: a point `w₀ : O_L → Ω` of an unramified finite Galois level `L` with finite image and
  `w₀ ∘ γ = Fr ∘ w₀` gives a point `u` of the base, fixed by `Fr`, and a Frobenius element `F ∈ π₁` at `u` with
  `F|_L = γ|_L` (extend `w₀` to the pro-chart, take any Frobenius element there, and use that the Galois action on
  the points of an unramified cover is free).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module

namespace RamanujanPetersson.SpaceFillA

noncomputable section

open GalCover CurveCoh Lefschetz

/-- A finite field of characteristic `p` embeds in every algebraically closed field of characteristic `p`. -/
theorem exists_hom_of_finite (p : ℕ) [Fact p.Prime] (κ Ω : Type) [Field κ] [Finite κ] [CharP κ p] [Field Ω]
    [IsAlgClosed Ω] [CharP Ω p] : Nonempty (κ →+* Ω) := by
  letI : Algebra (ZMod p) κ := ZMod.algebra κ p
  letI : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  haveI : Module.Finite (ZMod p) κ := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (ZMod p) κ := Algebra.IsAlgebraic.of_finite (ZMod p) κ
  exact ⟨(IsAlgClosed.lift : κ →ₐ[ZMod p] Ω).toRingHom⟩

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  [IsNoetherianRing A]

/-- Extension of a homomorphism to an algebraically closed field along an injective ring map `j : C → B` with `B`
integral over a common base ring. -/
theorem exists_hom_comp_eq {A C B Ω : Type} [CommRing A] [CommRing C] [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field Ω] [IsAlgClosed Ω] (i : A →+* C) (j : C →+* B) (hj : Function.Injective j)
    (hij : ∀ a, j (i a) = algebraMap A B a) (w0 : C →+* Ω) : ∃ w : B →+* Ω, w.comp j = w0 := by
  letI : Algebra C B := j.toAlgebra
  letI : Algebra A C := i.toAlgebra
  haveI : IsScalarTower A C B := IsScalarTower.of_algebraMap_eq fun a => (hij a).symm
  haveI : Algebra.IsIntegral C B := Algebra.IsIntegral.tower_top A
  haveI : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective _ _).2 hj
  obtain ⟨w, hw⟩ := exists_hom_extend (B := B) w0
  exact ⟨w, RingHom.ext fun b => RingHom.congr_fun hw b⟩

/-- A point of a finite level extends to the pro-chart. -/
theorem exists_extend_jPt {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) (w0 : integralClosure A L →+* Ω) :
    ∃ w : proChart A K A →+* Ω, ∀ b, w (jPt A K hLU b) = w0 b := by
  have hinj : Function.Injective (jPt A K hLU) := fun x y hxy => by
    have h2 := congrArg (fun z : proChart A K A => ((z : maxUnram A K) : AlgebraicClosure K)) hxy
    simp only [jPt_val] at h2
    exact Subtype.ext (Subtype.ext h2)
  obtain ⟨w, hw⟩ := exists_hom_comp_eq (algebraMap A (integralClosure A L)) (jPt A K hLU) hinj
    (fun a => jPt_algebraMap A K hLU a) w0
  exact ⟨w, fun b => RingHom.congr_fun hw b⟩

/-- **From a twisted point of a finite unramified level to a Frobenius element of `π₁`.** -/
theorem exists_isFrobPt_of_level {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω)
    {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K) (hLU : L ≤ maxUnram A K) [Normal K L]
    (γ : Pi1 A K) (w0 : integralClosure A L →+* Ω) (hfin : (Set.range w0).Finite)
    (hw0 : ∀ b, w0 (resPt A K hLU γ • b) = Fr (w0 b)) :
    ∃ (u : A →+* Ω) (F : Pi1 A K), (∀ a, Fr (u a) = u a) ∧ IsFrobPt A K Fr u F ∧
      resPt A K hLU F = resPt A K hLU γ := by
  obtain ⟨w, hw⟩ := exists_extend_jPt hLU w0
  have hwa : ∀ a : A, w (algebraMap A _ a) = w0 (algebraMap A _ a) := fun a => by rw [← hw, jPt_algebraMap]
  have hFr : ∀ a : A, Fr (w (algebraMap A _ a)) = w (algebraMap A _ a) := fun a => by
    rw [hwa, ← hw0, smul_algebraMap]
  obtain ⟨F, hF⟩ := exists_frob_pro A K Fr w hFr (hfin.subset (by
    rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap A _ a, (hwa a).symm⟩))
  refine ⟨w.comp (algebraMap A _), F, hFr, ⟨w, rfl, hF⟩, ?_⟩
  have h1 : ∀ b, w0 (resPt A K hLU F • b) = w0 (resPt A K hLU γ • b) := fun b => by
    rw [← hw, jPt_smul, hF, hw, hw0]
  have h2 : resPt A K hLU F * (resPt A K hLU γ)⁻¹ = 1 :=
    hom_smul_free hL.2.2 w0 fun b => by
      rw [mul_smul, h1, smul_smul, mul_inv_cancel, one_smul]
  exact mul_inv_eq_one.1 h2

end

end RamanujanPetersson.SpaceFillA


end

-- ===== S4.Def_RP_FibBound_B_Roots =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Roots: monic factors of a polynomial with `n` distinct roots

Over a domain `D`, a monic `F` of degree `n` with `n` distinct roots `r_i` is `∏ (T - r_i)`
(`eq_prod_of_roots`), and every monic divisor of `F` is `∏_{i ∈ S} (T - r_i)` with `#S` its degree
(`eq_prod_of_dvd`).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {D : Type} [CommRing D] [IsDomain D]

theorem roots_eq_of_roots {n : ℕ} {F : D[X]} (hF : F.Monic) (hn : F.natDegree = n) {r : Fin n → D}
    (hr : Function.Injective r) (hroot : ∀ i, F.IsRoot (r i)) : F.roots = Finset.univ.val.map r := by
  have hF0 : F ≠ 0 := hF.ne_zero
  have hle : Finset.univ.val.map r ≤ F.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map hr Finset.univ.nodup)).2 fun a ha => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
      exact (mem_roots hF0).2 (hroot i)
  have hcard : Multiset.card F.roots ≤ Multiset.card (Finset.univ.val.map r) := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, ← hn]
    exact card_roots' F
  exact (Multiset.eq_of_le_of_card_le hle hcard).symm

/-- A monic polynomial of degree `n` with `n` distinct roots is the product of the linear factors. -/
theorem eq_prod_of_roots {n : ℕ} {F : D[X]} (hF : F.Monic) (hn : F.natDegree = n) {r : Fin n → D}
    (hr : Function.Injective r) (hroot : ∀ i, F.IsRoot (r i)) : F = ∏ i, (X - C (r i)) := by
  have heq := roots_eq_of_roots hF hn hr hroot
  have hc : Multiset.card F.roots = F.natDegree := by
    rw [heq, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hn]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hF hc]
  rw [heq, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

/-- **Monic divisors are partial products.** -/
theorem eq_prod_of_dvd {n : ℕ} {F G : D[X]} (hF : F.Monic) (hn : F.natDegree = n) {r : Fin n → D}
    (hr : Function.Injective r) (hroot : ∀ i, F.IsRoot (r i)) (hG : G.Monic) (hGF : G ∣ F) :
    ∃ S : Finset (Fin n), G = ∏ i ∈ S, (X - C (r i)) ∧ G.natDegree = S.card := by
  classical
  have hrF := roots_eq_of_roots hF hn hr hroot
  have hF0 : F ≠ 0 := hF.ne_zero
  have hG0 : G ≠ 0 := hG.ne_zero
  obtain ⟨H, hH⟩ := hGF
  have hGH0 : G * H ≠ 0 := hH ▸ hF0
  have hH0 : H ≠ 0 := right_ne_zero_of_mul hGH0
  have h1 : Multiset.card F.roots = n := by
    rw [hrF, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have h2 : F.roots = G.roots + H.roots := by rw [hH, roots_mul hGH0]
  have h3 : F.natDegree = G.natDegree + H.natDegree := by rw [hH, natDegree_mul hG0 hH0]
  have h4 := card_roots' G
  have h5 := card_roots' H
  rw [h2, Multiset.card_add] at h1
  have hGc : Multiset.card G.roots = G.natDegree := by omega
  have hGle : G.roots ≤ Finset.univ.val.map r := hrF ▸ roots.le_of_dvd hF0 ⟨H, hH⟩
  have hnd : (Finset.univ.val.map r).Nodup := Multiset.Nodup.map hr Finset.univ.nodup
  let S : Finset (Fin n) := Finset.univ.filter fun i => r i ∈ G.roots
  have hGS : G.roots = S.val.map r := by
    refine (Multiset.Nodup.ext (Multiset.nodup_of_le hGle hnd) (Multiset.Nodup.map hr S.nodup)).2 fun a => ?_
    constructor
    · intro ha
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le hGle ha)
      exact Multiset.mem_map.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ha⟩, rfl⟩
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
      have hi' : i ∈ S := hi
      obtain ⟨-, h2⟩ := Finset.mem_filter.1 hi'
      exact h2
  refine ⟨S, ?_, ?_⟩
  · conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hG hGc]
    rw [hGS, Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  · rw [← hGc, hGS, Multiset.card_map, Finset.card_val]

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Hen =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`

* `O1Stmt` (**OPEN O1**): `K[s]⟦b⟧` is `(b)`-adically complete, for any coefficient ring.
* `exists_roots`: Hensel's lemma (Mathlib `HenselianRing`) for a monic `F ∈ R⟦b⟧[T]` whose reduction
  mod `b` is `∏ (T - c_j)` with `c_i - c_j` units: roots `r_i` with constant terms `c_i`.
* `GoodGen K n`: the data of a good generic polynomial (monic, degree `n`, `NoPMF` over `Frac(A2 K)`, split
  with distinct roots over the origin).
* `genRoot`: the `n` roots of `Qhat P = Qs P ∈ K[s]⟦b⟧[T]`, with constant terms `C (c i)`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

/-- **OPEN O1**: `(X)`-adic completeness of power series rings. -/
def O1Stmt : Prop :=
  ∀ (R : Type) [CommRing R], IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries R)

theorem hom_eval {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (p : R[X]) (x : R) :
    g (p.eval x) = (p.map g).eval (g x) := by
  rw [eval_map, eval₂_hom]

theorem eval_derivative_prod {R : Type} [CommRing R] {n : ℕ} (c : Fin n → R) (i : Fin n) :
    (derivative (∏ j, (X - C (c j)))).eval (c i) = ∏ j ∈ Finset.univ.erase i, (c i - c j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (c j)) (Finset.mem_univ i), derivative_mul,
    derivative_X_sub_C, eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_one, one_mul, eval_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [eval_sub, eval_X, eval_C]

theorem constantCoeff_sub_C_eq_zero {R : Type} [CommRing R] {a : PowerSeries R} {c : R}
    (h : a - PowerSeries.C (R := R) c ∈ Ideal.span {PowerSeries.X}) : PowerSeries.constantCoeff a = c := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h
  exact h

/-- **Hensel roots.** `F ∈ R⟦b⟧[T]` monic with `F mod b = ∏ (T - c_j)`, all `c_i - c_j` (`i ≠ j`) units:
roots `r_i` with constant terms `c_i`. -/
theorem exists_roots (h1 : O1Stmt) {R : Type} [CommRing R] {n : ℕ} (F : (PowerSeries R)[X]) (hF : F.Monic)
    (c : Fin n → R) (hc : ∀ i j, i ≠ j → IsUnit (c i - c j))
    (h0 : F.map (PowerSeries.constantCoeff (R := R)) = ∏ j, (X - C (c j))) :
    ∃ r : Fin n → PowerSeries R, (∀ i, F.IsRoot (r i)) ∧ ∀ i, PowerSeries.constantCoeff (r i) = c i := by
  have := h1 R
  have key : ∀ i, ∃ a : PowerSeries R, F.IsRoot a ∧
      a - PowerSeries.C (R := R) (c i) ∈ Ideal.span {PowerSeries.X} := by
    intro i
    refine HenselianRing.is_henselian F hF (PowerSeries.C (R := R) (c i)) ?_ ?_
    · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hom_eval, h0, PowerSeries.constantCoeff_C,
        eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])
    · refine IsUnit.map _ ?_
      rw [PowerSeries.isUnit_iff_constantCoeff, hom_eval, ← derivative_map, h0, PowerSeries.constantCoeff_C,
        eval_derivative_prod]
      exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
        (fun j hj => hc i j (Finset.ne_of_mem_erase hj).symm)
  choose r hr hmem using key
  exact ⟨r, hr, fun i => constantCoeff_sub_C_eq_zero (hmem i)⟩

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Deg =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Deg: degree bounds uniform in the slope

* `natDegree_slopeHom_le`: `deg_b (f(s0·b, b)) ≤ totalDegree f`, for every `s0`;
* `eBound P`: the largest total degree of a coefficient of `P`; `natDegree_coeff_Qs0_le`;
* `O2Stmt` (**OPEN O2**, weighted degree): a monic divisor `G` of a monic `F ∈ K[b][T]` whose coefficients have
  `b`-degree `≤ e` has coefficients of `b`-degree `≤ e · deg_T F`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {K : Type} [Field K]

/-- **OPEN O2**: weighted-degree bound for monic factors. -/
def O2Stmt : Prop :=
  ∀ (K : Type) [Field K] (e : ℕ) (F G : K[X][X]), F.Monic → G.Monic → G ∣ F →
    (∀ k, (F.coeff k).natDegree ≤ e) → ∀ k, (G.coeff k).natDegree ≤ e * F.natDegree

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O1 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass: proof of O1 (`(X)`-adic completeness of `R⟦X⟧`)

* `mem_spanX_pow_smul_top_iff`: `φ ∈ (X)^n • ⊤` iff the first `n` coefficients of `φ` vanish;
* `isHausdorff_X`, `isPrecomplete_X` (limit `PowerSeries.mk fun k => coeff k (f (k + 1))`);
* **`o1_holds : O1Stmt`**.
-/

noncomputable section

namespace RamanujanPetersson.FibBoundB

/-- Membership in `(X)^n • ⊤` is vanishing of the first `n` coefficients. -/
theorem mem_spanX_pow_smul_top_iff {R : Type} [CommRing R] (n : ℕ) (φ : PowerSeries R) :
    φ ∈ (Ideal.span {(PowerSeries.X : PowerSeries R)} ^ n • ⊤ :
        Submodule (PowerSeries R) (PowerSeries R)) ↔
      ∀ m, m < n → PowerSeries.coeff m φ = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff]

theorem isHausdorff_X (R : Type) [CommRing R] :
    IsHausdorff (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries R) := by
  refine ⟨fun x hx => PowerSeries.ext fun m => ?_⟩
  have h := hx (m + 1)
  rw [SModEq.sub_mem, sub_zero, mem_spanX_pow_smul_top_iff] at h
  rw [h m (Nat.lt_succ_self m), map_zero]

theorem isPrecomplete_X (R : Type) [CommRing R] :
    IsPrecomplete (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries R) := by
  refine ⟨fun f hf => ⟨PowerSeries.mk fun k => PowerSeries.coeff k (f (k + 1)), fun n => ?_⟩⟩
  rw [SModEq.sub_mem, mem_spanX_pow_smul_top_iff]
  intro m hm
  have h1 := @hf (m + 1) n (Nat.lt_iff_add_one_le.1 hm)
  rw [SModEq.sub_mem, mem_spanX_pow_smul_top_iff] at h1
  have h2 := h1 m (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h2
  rw [map_sub, PowerSeries.coeff_mk, ← h2, sub_self]

/-- **O1 holds.** -/
theorem o1_holds : O1Stmt := by
  intro R _
  exact { toIsHausdorff := isHausdorff_X R, toIsPrecomplete := isPrecomplete_X R }

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_WSub =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O2 step 1: the weighted substitution `wsub`

For a commutative ring `R` and `e : ℕ`, write `P ∈ R[b][T]` (`R[X][X]`: inner variable `b`, outer `T`).
`wsub e : R[b][T] →+* R[b][T][Z]` sends `b ↦ b·Z`, `T ↦ T·Z^e`. So the monomial `c b^j T^k` goes to
`c b^j T^k Z^(j + e·k)`, and the `Z`-degree of `wsub e P` is the `(1, e)`-weighted degree of `P`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {R : Type} [CommRing R]

/-- Constants `R → R[b][T][Z]`. -/
abbrev wC : R →+* R[X][X][X] :=
  (C : R[X][X] →+* R[X][X][X]).comp ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))

/-- `R[b] → R[b][T][Z]`, `b ↦ b·Z`. -/
def wIn : R[X] →+* R[X][X][X] :=
  eval₂RingHom wC ((C (C (X : R[X])) : R[X][X][X]) * X)

/-- **The weighted substitution** `b ↦ b·Z`, `T ↦ T·Z^e`. -/
def wsub (e : ℕ) : R[X][X] →+* R[X][X][X] :=
  eval₂RingHom wIn ((C (X : R[X][X]) : R[X][X][X]) * X ^ e)

theorem wsub_monomial (e k j : ℕ) (c : R) :
    wsub e (monomial k (monomial j c)) = monomial (j + e * k) (monomial k (monomial j c)) := by
  rw [wsub, coe_eval₂RingHom, eval₂_monomial, wIn, coe_eval₂RingHom, eval₂_monomial,
    ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, wC, RingHom.comp_apply]
  ring

theorem wsub_eq_sum (e : ℕ) (P : R[X][X]) :
    wsub e P = ∑ k ∈ P.support, ∑ j ∈ (P.coeff k).support,
      monomial (j + e * k) (monomial k (monomial j ((P.coeff k).coeff j))) := by
  conv_lhs => rw [P.as_sum_support, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [(P.coeff k).as_sum_support, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => wsub_monomial e k j _

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_WCoef =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O2 step 2: coefficients and degree of `wsub`

* `coeff_wsub`: the coefficient of `Z^(j+e·k) T^k b^j` in `wsub e P` is the coefficient of `T^k b^j` in `P`;
* `natDegree_wsub_le`, `le_natDegree_wsub` (the `Z`-degree is the weighted degree), `wsub_ne_zero`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {R : Type} [CommRing R]

theorem coeff_wsub (e : ℕ) (P : R[X][X]) (k j : ℕ) :
    (((wsub e P).coeff (j + e * k)).coeff k).coeff j = (P.coeff k).coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a1 a2 h1 h2 => simp only [map_add, coeff_add, h1, h2]
    | monomial m c =>
      rw [wsub_monomial]
      by_cases hn : n = k
      · rw [← hn]
        by_cases hm : m = j
        · rw [← hm]
          simp only [coeff_monomial_same]
        · have h' : j + e * n ≠ m + e * n := fun h => hm (Nat.add_right_cancel h).symm
          simp only [coeff_monomial_of_ne (monomial n (monomial m c)) h', coeff_monomial_same,
            coeff_monomial_of_ne c (Ne.symm hm), coeff_zero]
      · have hkn : k ≠ n := Ne.symm hn
        by_cases h : m + e * n = j + e * k
        · rw [h]
          simp only [coeff_monomial_same, coeff_monomial_of_ne (monomial m c) hkn, coeff_zero]
        · simp only [coeff_monomial_of_ne (monomial n (monomial m c)) (Ne.symm h),
            coeff_monomial_of_ne (monomial m c) hkn, coeff_zero]

/-- The `Z`-degree of `wsub e P` is at most any bound on the weighted degrees of the monomials of `P`. -/
theorem natDegree_wsub_le (e N : ℕ) (P : R[X][X])
    (h : ∀ k j, (P.coeff k).coeff j ≠ 0 → j + e * k ≤ N) : (wsub e P).natDegree ≤ N := by
  rw [wsub_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (natDegree_monomial_le _).trans (h k j (mem_support_iff.1 hj))

theorem le_natDegree_wsub (e : ℕ) (P : R[X][X]) (k j : ℕ) (h : (P.coeff k).coeff j ≠ 0) :
    j + e * k ≤ (wsub e P).natDegree :=
  le_natDegree_of_ne_zero fun h0 => h (by rw [← coeff_wsub e P k j, h0, coeff_zero, coeff_zero])

theorem wsub_ne_zero [Nontrivial R] (e : ℕ) {P : R[X][X]} (hP : P.Monic) : wsub e P ≠ 0 := by
  intro h0
  have h := coeff_wsub e P P.natDegree 0
  rw [h0, coeff_zero, coeff_zero, coeff_zero, hP.coeff_natDegree, coeff_one_zero] at h
  exact zero_ne_one h

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O2 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass: proof of O2 (weighted-degree bound for monic factors)

`F = G · H` with `F, G` monic in `R[b][T]`, `R` a domain. Apply the ring map `wsub e`. Then
`deg_Z (wsub F) = deg_Z (wsub G) + deg_Z (wsub H)` (domain, both nonzero because monic), and
`deg_Z (wsub F) ≤ e · deg_T F`. A nonzero coefficient `b^j` of `T^k` in `G` gives `j + e·k ≤ deg_Z (wsub G)`.

* `natDegree_coeff_le_of_dvd` (generic, `[CommRing R] [IsDomain R]`);
* **`o2_holds : O2Stmt`**.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {R : Type} [CommRing R] [IsDomain R]

/-- The `Z`-degree of `wsub e F` is at most `e · deg_T F` when `F` is monic with coefficients of `b`-degree `≤ e`. -/
theorem natDegree_wsub_monic_le (e : ℕ) {F : R[X][X]} (hF : F.Monic)
    (he : ∀ k, (F.coeff k).natDegree ≤ e) : (wsub e F).natDegree ≤ e * F.natDegree := by
  refine natDegree_wsub_le e _ F fun k' j hj => ?_
  rcases lt_trichotomy k' F.natDegree with hlt | heq | hgt
  · have hj' : j ≤ e := (le_natDegree_of_ne_zero hj).trans (he k')
    calc j + e * k' ≤ e + e * k' := Nat.add_le_add_right hj' _
      _ = e * (k' + 1) := by ring
      _ ≤ e * F.natDegree := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
  · rw [heq] at hj ⊢
    rw [hF.coeff_natDegree] at hj
    have hj0 : j ≤ 0 := (le_natDegree_of_ne_zero hj).trans natDegree_one.le
    have hj00 : j = 0 := Nat.le_zero.1 hj0
    subst hj00
    exact (zero_add _).le
  · exfalso
    exact hj (by rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_zero])

/-- **Weighted-degree bound** (generic form of O2). -/
theorem natDegree_coeff_le_of_dvd (e : ℕ) {F G : R[X][X]} (hF : F.Monic) (hG : G.Monic) (hGF : G ∣ F)
    (he : ∀ k, (F.coeff k).natDegree ≤ e) (k : ℕ) :
    (G.coeff k).natDegree ≤ e * F.natDegree := by
  obtain ⟨H, hH⟩ := hGF
  have hHm : H.Monic := hG.of_mul_monic_left (by rw [← hH]; exact hF)
  have hmul : (wsub e F).natDegree = (wsub e G).natDegree + (wsub e H).natDegree := by
    rw [hH, map_mul, Polynomial.natDegree_mul (wsub_ne_zero e hG) (wsub_ne_zero e hHm)]
  by_cases hk : G.coeff k = 0
  · rw [hk, natDegree_zero]
    exact Nat.zero_le _
  · have h1 := le_natDegree_wsub e G k (G.coeff k).natDegree
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 hk)
    calc (G.coeff k).natDegree ≤ (G.coeff k).natDegree + e * k := Nat.le_add_right _ _
      _ ≤ (wsub e G).natDegree := h1
      _ ≤ (wsub e F).natDegree := by rw [hmul]; exact Nat.le_add_right _ _
      _ ≤ e * F.natDegree := natDegree_wsub_monic_le e hF he

/-- **O2 holds.** -/
theorem o2_holds : O2Stmt := by
  intro K _ e F G hF hG hGF he k
  exact natDegree_coeff_le_of_dvd e hF hG hGF he k

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O3b =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`

`DM = S_M ⧸ ptM` sits in `Ω = maxUnram B L` in two ways: `psi1` and `psi2 g`. Make `Ω` a `DM`-algebra by `psi1`
and `K̄_L := AlgebraicClosure L` a `DM`-algebra by `psi2 g`. `Ω` is algebraic over `DM` (`exists_poly_psi1`). So
`IsAlgClosed.lift` gives a `DM`-algebra map `λ : Ω → K̄_L` with `λ ∘ psi1 = psi2 g`. It fixes `B`, hence `L`, so
it is an `L`-embedding. Restricting to the normal `Ω/L` (`AlgHom.restrictNormal'`) gives `σ ∈ π₁(B)` with
`σ (w (jPt y)) = w (jPt (g • y))`.

* `algHomOfAgree` (generic): an `R`-algebra map that agrees with `algebraMap` on `L` is an `L`-algebra map.
* **`exists_sigma`**: O3' with the extra hypothesis `A → B` onto.
* `O3sStmt` (O3' with `Function.Surjective (algebraMap A B)`), **`o3s_holds : O3sStmt`**.
* **`surjective_of_stab_s`**: if every `g ∈ Gal(M/K)` fixes `ptM`, then `res_M ∘ i_* : π₁(B) → Gal(M/K)` is onto
  (`h = res (i_* σ)` agrees with `g` modulo `ptM`, so `g⁻¹ h` is inertia, trivial by unramifiedness).

The hypothesis `A → B` onto is used only in `exists_poly_psi1` (algebraicity of `Ω` over the image of `DM`); in the
one use (the line `X₀ = s0·X₁`) it is `slopeHom_surjective` (DVR).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3
open scoped Pointwise

section Generic

/-- An `R`-algebra map `E → E'` that agrees with `algebraMap` on `L` is an `L`-algebra map. -/
def algHomOfAgree {R L E E' : Type} [CommSemiring R] [CommSemiring L] [Semiring E] [Semiring E']
    [Algebra R E] [Algebra R E'] [Algebra L E] [Algebra L E'] (φ : E →ₐ[R] E')
    (h : ∀ x : L, φ (algebraMap L E x) = algebraMap L E' x) : E →ₐ[L] E' :=
  { toRingHom := φ.toRingHom, commutes' := h }

theorem algHomOfAgree_apply {R L E E' : Type} [CommSemiring R] [CommSemiring L] [Semiring E] [Semiring E']
    [Algebra R E] [Algebra R E'] [Algebra L E] [Algebra L E'] (φ : E →ₐ[R] E')
    (h : ∀ x : L, φ (algebraMap L E x) = algebraMap L E' x) (x : E) : algHomOfAgree φ h x = φ x :=
  rfl

end Generic

-- variable block copied from Def_RP_FibBound_B_Pi.lean

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O5c1 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover
open scoped Pointwise

section Generic

/-- A monic `P` of degree `n` whose image in a domain `D` has `n` distinct roots `ι (c j)`, `c j ∈ k`, reduces over
`k` to `∏ (T - c j)`. -/
theorem map_eq_prod_of_roots {R k D : Type} [CommRing R] [Field k] [CommRing D] [IsDomain D] {P : R[X]}
    (hP : P.Monic) (ev : R →+* k) (ι : k →+* D) (φ : R →+* D) (hφ : ι.comp ev = φ) {n : ℕ} (c : Fin n → k)
    (hc : Function.Injective c) (hn : P.natDegree = n) (hroot : ∀ j, P.eval₂ φ (ι (c j)) = 0) :
    P.map ev = ∏ j, (X - C (c j)) := by
  have hprod : P.map φ = ∏ j, (X - C (ι (c j))) :=
    eq_prod_of_roots (hP.map _) (by rw [hP.natDegree_map, hn]) (ι.injective.comp hc) fun j => by
      rw [IsRoot.def, eval_map, hroot j]
  apply Polynomial.map_injective ι ι.injective
  rw [Polynomial.map_map, hφ, hprod, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

end Generic

section Theta

  -- from Mathlib Algebra.Polynomial.AlgebraMap (`aeval_algHom_apply : aeval (f x) p = f (aeval x p)`)

  -- from Mathlib FieldTheory.Galois.Basic (`IsGalois.fixedField_fixingSubgroup (K)`, `IntermediateField.fixedField_bot`)

  -- from Mathlib FieldTheory.Minpoly.IsIntegrallyClosed (`minpoly.isIntegrallyClosed_eq_field_fractions' (K) (hs)`),
  -- Mathlib FieldTheory.IntermediateField.Adjoin.Basic (`adjoin.finrank (hx)`, `finrank_top'`)
  -- CHECK: `IsIntegrallyClosed (A2 K)` from Mathlib's UFD instance (`MvPolynomial` over a field is a UFD;
  -- `UniqueFactorizationMonoid.instIsIntegrallyClosed`, RingTheory.Polynomial.RationalRoot)

  -- from Def_RP_FibBound_B_NoPMF.lean (`NoPMF`, `noPMF_of_irreducible`)

end Theta

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O6 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)

Generic form (rule 4). `A ⊂ K = Frac A` is integrally closed, `L0 / K` is finite Galois inside `K̄`,
`f : A → B` with `B` a domain, and `Rp ⊂ K` is a localization of `A` at `ker f` (in use: `locSub K (ker f)`).
For a prime `P'` of `integralClosure A L0` over `ker f`:
1. `pLoc = (ker f)·Rp` is maximal (Res). Going up gives a maximal `Q0` of `integralClosure Rp L0` over `pLoc`.
2. `Q0.comap iO` is a prime of `integralClosure A L0` over `ker f` (`comap_pLoc`, `iO_comp_algebraMap`).
3. `Gal(L0/K)` acts transitively on the primes of `integralClosure A L0` over `ker f`
   (`IsGaloisGroup.of_isFractionRing`, `Algebra.IsInvariant.exists_smul_of_under_eq`). So `P' = g • Q0.comap iO`.
4. `Q := g • Q0` lies over `pLoc`, so it is maximal (integral extension), and `Q.comap iO = P'` (`smul_comap_iO`).

* `algebraMap_Rp_S_injective`, `iO_comp_algebraMap`, `comap_pLoc`;
* `exists_max_over_of_isLocalization` (generic);
* **`o6_holds : O6Stmt`**.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

attribute [local instance] RingHom.ker_isPrime

open RamanujanPetersson.EtArithB3
open scoped Pointwise

section Generic

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

/-- Copy of `EtArithB3.algebraMap_S_injective` without the Galois/Dedekind hypotheses (which it does not use). -/
theorem algebraMap_Rp_S_injective : Function.Injective (algebraMap Rp (integralClosure Rp L0)) := by
  intro x y hxy
  have h := congrArg (fun z : integralClosure Rp L0 => (z : L0)) hxy
  change algebraMap Rp L0 x = algebraMap Rp L0 y at h
  rw [IsScalarTower.algebraMap_apply Rp K L0 x, IsScalarTower.algebraMap_apply Rp K L0 y] at h
  exact Subtype.ext ((algebraMap K L0).injective h)
  -- as in Def_RP_EtArith_B3_SepL.lean (`algebraMap_S_injective`; same text)

  -- from Def_RP_EtArith_B3_SepL.lean (`iO`, `iO_algebraMap`)

  -- from Mathlib RingTheory.Localization.Ideal
  -- (`IsLocalization.under_map_of_isPrime_disjoint (M) (S) (hI : I.IsPrime) (hM : Disjoint ↑M ↑I) : (I.map _).under R = I`)

  -- `smul_comap_iO` from Def_RP_FibBound_B_Loc.lean

end Generic

  -- `locSub` from Def_RP_FibBound_B_Loc.lean; its `IsLocalization` instance is Mathlib's
  -- `Localization.isLocalization_ofField`

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_SpaceFill_A_Jordan =====
section

/-!
# S4-SpaceFill-A, file Jordan: a group is not a union of conjugates of a proper subgroup

* `exists_conj_rep`: if every `t` is conjugate into `H`, then every `t` is `c.out * h * c.out⁻¹` for some
  `c : T ⧸ H` and `h ∈ H`;
* **`jordan_core`**: in a finite group `T`, if every element is conjugate into `H` then `H = ⊤`. This is the
  count `|T| - 1 ≤ [T : H] (|H| - 1)`;
* **`jordan_cover`**: the relative form used for Lemma 6. With `H ≤ T` and `H_f` normalising `H` and `T`:
  if every `t ∈ T` is conjugate into `H` by an element of `T · H_f`, then `H = T`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

theorem exists_conj_rep {T : Type} [Group T] (H : Subgroup T) (hc : ∀ t : T, ∃ s : T, s * t * s⁻¹ ∈ H)
    (t : T) : ∃ c : T ⧸ H, ∃ h ∈ H, t = c.out * h * c.out⁻¹ := by
  obtain ⟨s, hs⟩ := hc t
  obtain ⟨h0, hh0⟩ := QuotientGroup.mk_out_eq_mul H s⁻¹
  refine ⟨(QuotientGroup.mk s⁻¹ : T ⧸ H), (h0 : T)⁻¹ * (s * t * s⁻¹) * h0,
    H.mul_mem (H.mul_mem (H.inv_mem h0.2) hs) h0.2, ?_⟩
  rw [hh0]
  group

/-- **Jordan**: a finite group is not the union of the conjugates of a proper subgroup. -/
theorem jordan_core {T : Type} [Group T] [Finite T] (H : Subgroup T)
    (hc : ∀ t : T, ∃ s : T, s * t * s⁻¹ ∈ H) : H = ⊤ := by
  classical
  have : Fintype T := Fintype.ofFinite T
  have : Fintype (T ⧸ H) := Fintype.ofFinite _
  have : Fintype H := Fintype.ofFinite _
  have hsub : Finset.univ.erase (1 : T) ⊆ (Finset.univ ×ˢ Finset.univ.erase (1 : H)).image
      (fun x : (T ⧸ H) × H => x.1.out * (x.2 : T) * x.1.out⁻¹) := by
    intro t ht
    obtain ⟨c, h, hh, rfl⟩ := exists_conj_rep H hc t
    refine Finset.mem_image.2 ⟨(c, ⟨h, hh⟩),
      Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩, rfl⟩
    intro h1
    have h1' : h = 1 := congrArg Subtype.val h1
    apply (Finset.mem_erase.1 ht).1
    rw [h1', mul_one, mul_inv_cancel]
  have h2 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ] at h2
  have hL : Fintype.card T = Fintype.card (T ⧸ H) * Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have hposQ : 0 < Fintype.card (T ⧸ H) := Fintype.card_pos
  have hms := Nat.mul_sub_one (Fintype.card (T ⧸ H)) (Fintype.card H)
  rw [hL, hms] at h2
  have hma : Fintype.card (T ⧸ H) ≤ Fintype.card (T ⧸ H) * Fintype.card H :=
    Nat.le_mul_of_pos_right _ hpos
  have hidx : Fintype.card (T ⧸ H) = 1 := by omega
  rw [← Subgroup.index_eq_one, Subgroup.index, Nat.card_eq_fintype_card, hidx]

/-- **Relative Jordan lemma** (Lemma 6 form). -/
theorem jordan_cover {G : Type} [Group G] [Finite G] (T H Hf : Subgroup G) (hHT : H ≤ T)
    (hHn : ∀ h ∈ Hf, ∀ x ∈ H, h⁻¹ * x * h ∈ H) (hTn : ∀ h ∈ Hf, ∀ x ∈ T, h⁻¹ * x * h ∈ T)
    (hcov : ∀ t ∈ T, ∃ τ ∈ T, ∃ h ∈ Hf, τ * h * t * (τ * h)⁻¹ ∈ H) : H = T := by
  have hc : ∀ t : T, ∃ s : T, s * t * s⁻¹ ∈ H.subgroupOf T := by
    intro t
    obtain ⟨τ, hτ, h, hh, hx⟩ := hcov t t.2
    refine ⟨⟨h⁻¹ * τ * h, hTn h hh τ hτ⟩, ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    show h⁻¹ * τ * h * (t : G) * (h⁻¹ * τ * h)⁻¹ ∈ H
    have heq : h⁻¹ * τ * h * (t : G) * (h⁻¹ * τ * h)⁻¹ = h⁻¹ * (τ * h * t * (τ * h)⁻¹) * h := by group
    rw [heq]
    exact hHn h hh _ hx
  exact le_antisymm hHT (Subgroup.subgroupOf_eq_top.1 (jordan_core (H.subgroupOf T) hc))

end RamanujanPetersson.SpaceFillA

end


end


