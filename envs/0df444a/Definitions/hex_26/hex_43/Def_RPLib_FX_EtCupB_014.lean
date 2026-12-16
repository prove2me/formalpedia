-- Prove2me | Definitions.hex_26.hex_43.Def_RPLib_FX_EtCupB_014
-- name    : RPLib_FX_EtCupB_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:12:36.486532+00:00
-- url     : https://prove2.me/theorems/2643c392-8167-5154-b0ed-8859ad095a42
-- title:
--   Duality for the cup pairing on the affine line, library file 014
-- statement:
--   File 014 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
--   * `S4.Def_RP_EtPi1Geo_Asm3`: S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology
--   * `S4.Def_RP_EtH2W_PiB`: S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`
--   * `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_8f.hex_05.Def_RPLib_FX_AuxSheaf_013

/-!
# Duality for the cup pairing on the affine line, library file 014

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
* `S4.Def_RP_EtPi1Geo_Asm3`: S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology
* `S4.Def_RP_EtH2W_PiB`: S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`
* `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
* `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AbsWild_Cnj =====
section

/-!
# S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`

`Ω_A = (genS A).Ω = SeparableClosure κ0` with `κ0 = Frac A`.

* `conjK : Gal(genPt A) ≃* Gal(Ω_A/κ0)` (conjugation by `sepE`), with `conjK_open` (the `IPro.phi_open` pattern);
* `Pw A k h0 hk := (Pw0 κ0 k h0 hk).comap conjK`, with **`pw_stab`**, **`pw_normal`**, **`proUnit_pw`** and
  **`exists_pw_restr`** (`Pw` maps onto every finite-level `W L`);
* `A = k[X]`, `t` closed: `PwT k t ht Q hQ hQt` and **`wildBase_of_pw`**: `WildBase t jI G'` as soon as every
  `Pw`-invariant stalk element vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.AbsWild

section Cnj

end Cnj

section Pw

variable (A : Type) [CommRing A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈
    Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))

/-- **`Pw` maps onto every finite-level wild inertia group.** -/
theorem exists_pw_restr {p : ℕ} [Fact p.Prime] [CharP (EtCompact.GenFrac.κ0 A) p]
    (L : FiniteGaloisIntermediateField (EtCompact.GenFrac.κ0 A) (EtCompact.GenPt.genS A).Ω)
    {τ : L ≃ₐ[EtCompact.GenFrac.κ0 A] L} (hτ : τ ∈ W k h0 hk L) :
    ∃ σ ∈ Pw A k h0 hk, rst L (conjK A σ) = τ := by
  obtain ⟨σ, hσ, hστ⟩ := exists_pw0_rst k h0 hk (p := p) L hτ
  refine ⟨(conjK A).symm σ, ?_, ?_⟩
  · rw [mem_Pw, MulEquiv.apply_symm_apply]
    exact hσ
  · rw [MulEquiv.apply_symm_apply]
    exact hστ

end Pw

section Base

open Polynomial

end Base

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtPi1Geo_HTr =====
section

/-!
# S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups

For `φ : G' →* G`, subgroups `Γ' ≤ G'`, `Γ ≤ G`, a topological isomorphism `e : Γ' ≃ₜ* Γ` with `e g = φ g`, an index
bijection `σ : S' ≃ S` and inertia families with `g ∈ I' s' ↔ φ g ∈ I (σ s')` on `Γ'`: **`h0Tr`**, **`h1cTr`**,
**`h2cTr`** identify the cohomology of `ρ ∘ φ` on `(Γ', I')` with that of `ρ` on `(Γ, I)`, Λ-linearly; `h1cTr_mk`
gives it on cocycles and `h0Tr_mapH0`, `h1cTr_mapH1c` give the naturality in `ρ`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open CurveCoh

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)

include he in
theorem coinvKer_eq : Representation.Coinvariants.ker ((ρ.comp φ).comp Γ'.subtype) =
    Representation.Coinvariants.ker (ρ.comp Γ.subtype) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    refine Representation.Coinvariants.mem_ker_of_eq (e g) x _ ?_
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, he]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    refine Representation.Coinvariants.mem_ker_of_eq (e.symm g) x _ ?_
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← he, ContinuousMulEquiv.apply_symm_apply]

/-- **`H²_c` transport.** -/
def h2cTr : H2c (ρ.comp φ) Γ' ≃ₗ[k] H2c ρ Γ := Submodule.quotEquivOfEq _ _ (coinvKer_eq ρ φ e he)

theorem h2cTr_mk (m : M) :
    h2cTr ρ φ e he (Representation.Coinvariants.mk _ m) = Representation.Coinvariants.mk _ m := rfl

end Tr

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm3 =====
section

/-!
# S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology

For every representation `ρ` of `π₁(R_fin, 𝔽_q(T))` over any commutative ring `Λ`:
* **`h0A1 ρ : H0 (ρ ∘ φ) ⊤ ≃ₗ[Λ] curveH0 q ρ`**,
* **`h1cA1 ρ : H1c (ρ ∘ φ) ⊤ (b ↦ inertP1 FK (chartA1 k) b) ≃ₗ[Λ] curveH1c q ρ (bdryInf 𝔽_q 𝔽_q(T))`**
  (transport along `cmpR` with the inertia at `∞` matched by `hI_A1`, then the conjugation `h1cConj` onto the
  inertia family of `bdryInf`),
* **`h2cA1 ρ : H2c (ρ ∘ φ) ⊤ ≃ₗ[Λ] curveH2c q ρ`**,
with `φ = phiG = subtype ∘ cmpR` and `q = #𝔽_q`; naturality in `ρ`: **`h0A1_mapH0`**, **`h1cA1_mapH1c`**, and
`h2cA1_mk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section Asm3

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) M)

/-- **A5-CMP, `H²_c`**: coinvariants of `ρ ∘ φ` under `⊤` are the curve `H²_c`. -/
def h2cA1 : H2c (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK)) ≃ₗ[Λ] curveH2c (Fintype.card Fq) ρ :=
  h2cTr ρ (phiG p Fq k FK) (eTop p Fq k FK) (he_A1 p Fq k FK)

end Asm3

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2W_PiB =====
section

/-!
# S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`

R27's `π₁`-form of W∞ is a sufficient hypothesis for `WInf` (ROUTE_DECISION_1202.md section 4, (f0)).

* `PiA.exists_fgal_of_open`: an open subgroup of a Krull Galois group, transported along a field isomorphism,
  contains the kernel of restriction to a finite Galois level;
* `PiA.exists_pow_trick`: a power of `σ` with the same `r`-image whose image in a finite quotient is a `p`-element;
* `PiA.exists_conj_mem_W`: finite-level transitivity, conjugating `p`-elements of inertia at `Q₁` into `W L Q₂`;
* `pp_over`, `exists_fgal_galRep` (`galRep G ∘ θ∞` factors through a finite level of `Ω_∞`);
* **`wInf_of_pi1`** (f0).
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace RamanujanPetersson.EtH2W.PiA

/-- An open subgroup of `Gal(Ω'/F)`, transported along a ring isomorphism `e : Ω' ≃ Ω` to a Galois
extension `Ω/K`, contains every element whose partner restricts trivially to some finite Galois level. -/
theorem exists_fgal_of_open {F Ω' K Ω : Type} [Field F] [Field Ω'] [Algebra F Ω'] [Field K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] (N : Subgroup (Ω' ≃ₐ[F] Ω')) (hN : IsOpen (N : Set (Ω' ≃ₐ[F] Ω')))
    (e : Ω' ≃+* Ω) :
    ∃ L : FiniteGaloisIntermediateField K Ω, ∀ (x : Ω' ≃ₐ[F] Ω') (y : Ω ≃ₐ[K] Ω),
      (∀ z, y (e z) = e (x z)) → AlgEquiv.restrictNormalHom L y = 1 → x ∈ N := by
  obtain ⟨E, hE, hEN⟩ := (krullTopology_mem_nhds_one_iff F Ω' (N : Set (Ω' ≃ₐ[F] Ω'))).mp
    (hN.mem_nhds N.one_mem)
  let b := Module.finBasis F E
  let S : Set Ω := Set.range (fun i => e (b i : Ω'))
  have : Finite S := Set.finite_range _
  refine ⟨FiniteGaloisIntermediateField.adjoin K S, fun x y hxy hy => hEN ?_⟩
  have hfix : ∀ w : Ω, w ∈ (FiniteGaloisIntermediateField.adjoin K S).toIntermediateField → y w = w := by
    intro w hw
    have h1 := AlgEquiv.restrictNormal_commutes y (FiniteGaloisIntermediateField.adjoin K S) ⟨w, hw⟩
    have h2 : y.restrictNormal (FiniteGaloisIntermediateField.adjoin K S) = 1 := hy
    rw [h2] at h1
    exact h1.symm
  have hb : ∀ i, x (b i : Ω') = b i := by
    intro i
    apply e.injective
    rw [← hxy]
    exact hfix _ (FiniteGaloisIntermediateField.subset_adjoin K S ⟨i, rfl⟩)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro w hw
  have hw' : w = ((⟨w, hw⟩ : E) : Ω') := rfl
  rw [hw', ← b.sum_repr ⟨w, hw⟩]
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, map_sum, map_smul, hb]

section Conj

end Conj

end RamanujanPetersson.EtH2W.PiA

namespace RamanujanPetersson.EtH2W

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

omit [IsAlgClosed k] in
/-- The chosen prime `PP` of the `∞`-chart lies over `t∞`. -/
theorem pp_over : OverInf k (GenPt.PP k[X] (tInf k)) := by
  ext a
  rw [← GenPt.PP_ker, RingHom.mem_ker, EtPi1Geo.chi_eq_zero_iff]

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2C_InfT =====
section

/-!
# S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`

* `continuous_of_intertwine`: a homomorphism of Krull Galois groups intertwined by an injective ring map
  `e (φ σ x) = σ (e x)` is continuous;
* **`psiInf`** `= genToPi1 ∘ θ∞ : Gal(η̄, ∞-chart) →* π₁(A¹)` and **`continuous_psiInf`**;
* **`isClosed_II`**: the stabiliser `II A t` of `PP A t` is closed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift Polynomial

section Gen

end Gen

section II

variable (A : Type) [CommRing A] [IsDomain A] (t : Spec (CommRingCat.of A))

/-- **`II A t` is closed** (each condition is constant on cosets of the open fixer of one element). -/
theorem isClosed_II : IsClosed (GenPt.II A t : Set (Gal (GenBr.genPt A))) := by
  have hII : (GenPt.II A t : Set (Gal (GenBr.genPt A))) =
      ⋂ b, {σ | galB (GenPt.conj A σ) b ∈ GenPt.PP A t ↔ b ∈ GenPt.PP A t} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact GenPt.mem_II A t σ
  rw [hII]
  refine isClosed_iInter fun b => ?_
  let z := (GenPt.sepE A).symm (b : (GenPt.genS A).Ω)
  let H := (IntermediateField.adjoin (GenBr.genField A) ({z} : Set (SeparableClosure (GenBr.genField A)))).fixingSubgroup
  have : FiniteDimensional (GenBr.genField A)
      (IntermediateField.adjoin (GenBr.genField A) ({z} : Set (SeparableClosure (GenBr.genField A)))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hO : IsOpen (H : Set (Gal (GenBr.genPt A))) := IntermediateField.fixingSubgroup_isOpen _
  have hfix : ∀ σ τ : Gal (GenBr.genPt A), τ ∈ H → galB (GenPt.conj A (σ * τ)) b = galB (GenPt.conj A σ) b := by
    intro σ τ hτ
    apply Subtype.ext
    rw [galB_coe, galB_coe, GenPt.conj_apply, GenPt.conj_apply, AlgEquiv.mul_apply]
    have hz : τ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ z
      (IntermediateField.mem_adjoin_simple_self _ z)
    exact congrArg (fun w => GenPt.sepE A (σ w)) hz
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨σ • (H : Set (Gal (GenBr.genPt A))), ?_, hO.smul σ, ⟨1, H.one_mem, by show σ * 1 = σ; exact mul_one σ⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  intro h
  apply hσ
  have h' : galB (GenPt.conj A (σ * τ)) b ∈ GenPt.PP A t ↔ b ∈ GenPt.PP A t := h
  rwa [hfix σ τ hτ] at h'

end II

section Psi

end Psi

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfC1 =====
section

/-!
# S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`

`∞`-chart, `Q := PP k[X] t∞`, finite Galois levels `L` of `Ω / κ0`:
* `fL L = rst_L ∘ conjK` and `fL_mem_inertia` (`II` lands in the inertia group of `Q_L`);
* `phiL L : II →* inertia(Q_L)`, `KL L := ker(II → inertia(Q_L) ⧸ G_1)`, **`isCyclic_KL`** (`II ⧸ KL L` cyclic),
  `mem_KL_iff`, **`KL_mono`** (`L₁ ≤ L₂ → KL L₂ ≤ KL L₁`);
* `pw_le_II`, `exists_pw_of_mem_W` (wild decomposition) and **`exists_level`** (open `V` contains `ker fL` for some `L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The finite Galois levels of `Ω / κ0` on the `∞`-chart. -/
abbrev FL := FiniteGaloisIntermediateField (GenFrac.κ0 k[X]) (GenPt.genS k[X]).Ω

/-- `h0` for `Q = PP k[X] t∞`. -/
theorem h0I : (GenPt.PP k[X] (tInf k)).comap
    (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) ≠ ⊥ :=
  AbsWild.h0_of_over (isClosed_tInf k) (pp_over k)

/-- `hk` for `Q = PP k[X] t∞`. -/
theorem hkI : ∀ a : k[X], ∃ c : k, a - algebraMap k k[X] c ∈ (GenPt.PP k[X] (tInf k)).comap
    (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) :=
  AbsWild.hk_of_over k (isClosed_tInf k) (pp_over k)

/-- The level map `fL L = rst_L ∘ conjK`. -/
abbrev fL (L : FL k) : Gal (GenBr.genPt k[X]) →* (L ≃ₐ[GenFrac.κ0 k[X]] L) :=
  (AbsWild.rst L).comp (AbsWild.conjK k[X]).toMonoidHom

/-- The inertia group of `Q_L`. -/
abbrev DL (L : FL k) : Subgroup (L ≃ₐ[GenFrac.κ0 k[X]] L) :=
  (AbsWild.QL (GenPt.PP k[X] (tInf k)) L).inertia (L ≃ₐ[GenFrac.κ0 k[X]] L)

/-- The wild inertia `G_1 ≤ DL L`. -/
abbrev WL (L : FL k) : Subgroup (DL k L) :=
  (AbsWild.locData k (h0I k) (hkI k) L).ramFn.lower 1

theorem fL_mem_inertia {σ : Gal (GenBr.genPt k[X])} (hσ : σ ∈ GenPt.II k[X] (tInf k)) (L : FL k) :
    fL k L σ ∈ DL k L :=
  AbsWild.rst_mem_inertia_of_stab k (h0I k) (hkI k) (fun y => by
    have h5 := (GenPt.mem_II k[X] (tInf k) σ).1 hσ y
    rw [AbsWild.galB_conj_eq_smul] at h5
    exact h5) L

/-- `phiL L : II →* inertia(Q_L)`. -/
def phiL (L : FL k) : GenPt.II k[X] (tInf k) →* DL k L :=
  ((fL k L).comp (GenPt.II k[X] (tInf k)).subtype).codRestrict _ fun σ => fL_mem_inertia k σ.2 L

theorem coe_phiL (L : FL k) (σ : GenPt.II k[X] (tInf k)) : (phiL k L σ : L ≃ₐ[GenFrac.κ0 k[X]] L) = fL k L σ :=
  rfl

/-- `KL L = ker (II → inertia(Q_L) ⧸ G_1)`. -/
def KL (L : FL k) : Subgroup (GenPt.II k[X] (tInf k)) :=
  ((QuotientGroup.mk' (WL k L)).comp (phiL k L)).ker

instance KL_normal (L : FL k) : (KL k L).Normal := MonoidHom.normal_ker _

theorem mem_KL_iff (L : FL k) (σ : GenPt.II k[X] (tInf k)) :
    σ ∈ KL k L ↔ fL k L σ ∈ AbsWild.W k (h0I k) (hkI k) L := by
  rw [KL, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact (AbsWild.mem_W_iff k (h0I k) (hkI k) L (phiL k L σ)).symm

theorem KL_le_comap (L : FL k) : KL k L ≤ (WL k L).comap (phiL k L) := fun σ hσ => by
  rw [Subgroup.mem_comap]
  rw [KL, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hσ
  exact hσ

variable {k} in
theorem fL_eq_of_le {L₁ L₂ : FL k} (h : L₁ ≤ L₂) {σ σ' : Gal (GenBr.genPt k[X])}
    (he : fL k L₂ σ = fL k L₂ σ') : fL k L₁ σ = fL k L₁ σ' :=
  AbsWild.rst_eq_of_le h he

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem pw_le_II : AbsWild.Pw k[X] k (h0I k) (hkI k) ≤ GenPt.II k[X] (tInf k) := fun π hπ =>
  (GenPt.mem_II k[X] (tInf k) π).2 fun y => AbsWild.pw_stab k[X] k (h0I k) (hkI k) hπ y

include p in
theorem exists_pw_of_mem_W (L : FL k) {σ : Gal (GenBr.genPt k[X])}
    (hσ : fL k L σ ∈ AbsWild.W k (h0I k) (hkI k) L) :
    ∃ π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k), fL k L π = fL k L σ := by
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  exact AbsWild.exists_pw_restr k[X] k (h0I k) (hkI k) (p := p) L hσ

/-- **Level of an open subgroup.** -/
theorem exists_level (V : Subgroup (Gal (GenBr.genPt k[X]))) (hV : IsOpen (V : Set (Gal (GenBr.genPt k[X])))) :
    ∃ L : FL k, ∀ x, fL k L x = 1 → x ∈ V := by
  obtain ⟨L, hL⟩ := @EtH2W.PiA.exists_fgal_of_open _ _ (GenFrac.κ0 k[X]) (GenPt.genS k[X]).Ω _ _ _ _ _
    (AbsWild.algKS k[X]) (AbsWild.isGalois_KS k[X]) V hV (GenPt.sepE k[X])
  exact ⟨L, fun x hx => hL x (AbsWild.conjK k[X] x)
    (fun z => by
      rw [AbsWild.conjK_apply]
      exact congrArg (fun w => GenPt.sepE k[X] (x w)) ((GenPt.sepE k[X]).symm_apply_apply z)) hx⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin2 =====
section

/-!
# S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`

`II = GenPt.II k[X] t∞` (absolute inertia at `∞`), `ρ` a representation of `Gal(genPt k[X])` with open kernel on a
finite `M`, `Λ` killed by `l ^ m` (`l ≠ p`).
* `exists_level_z1`: a cocycle vanishes on `ker f_L` for some level `L`;
* `z1_KL_eq_zero`: a cocycle vanishing on `Pw` vanishes on `K_{L'}` for all large `L'`;
* `exists_rep_pw`: every class has a representative vanishing on `Pw` (`exists_cobdry_pro`, `proUnit_pw`);
* **`finite_H1II`** / **`card_H1II_le`** (pigeonhole: on a common level `L`, `c ↦ c(g_L)` is injective, `g_L`
  a generator of the cyclic `II ⧸ K_L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh Polynomial

variable (k : Type) [Field k] [IsAlgClosed k] {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ (Gal (GenBr.genPt k[X])) M)

theorem exists_level_z1 {c : GenPt.II k[X] (tInf k) → M} (hc : c ∈ Z1 ρ (GenPt.II k[X] (tInf k))) :
    ∃ L : FL k, ∀ x : GenPt.II k[X] (tInf k), fL k L x = 1 → c x = 0 := by
  have hcl := hc.1
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hcl.isOpen_fiber 0)
  have h1U : (1 : Gal (GenBr.genPt k[X])) ∈ U := by
    have h : (1 : GenPt.II k[X] (tInf k)) ∈ (Subtype.val ⁻¹' U : Set (GenPt.II k[X] (tInf k))) := by
      rw [hUe]
      exact Z1_one ρ _ hc
    exact h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
  obtain ⟨L, hL⟩ := exists_level k V.toSubgroup V.isOpen'
  refine ⟨L, fun x hx => ?_⟩
  have h : x ∈ (Subtype.val ⁻¹' U : Set (GenPt.II k[X] (tInf k))) := hV (hL _ hx)
  rw [hUe] at h
  exact h

variable {p : ℕ} [Fact p.Prime] [CharP k p]

include p in
theorem z1_KL_eq_zero {c : GenPt.II k[X] (tInf k) → M} (hc : c ∈ Z1 ρ (GenPt.II k[X] (tInf k)))
    (hPw : ∀ (π : Gal (GenBr.genPt k[X])) (hπ : π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k)),
      c ⟨π, pw_le_II k hπ⟩ = 0) :
    ∃ L : FL k, ∀ L' : FL k, L ≤ L' → ∀ x ∈ KL k L', c x = 0 := by
  obtain ⟨L, hL⟩ := exists_level_z1 k ρ hc
  refine ⟨L, fun L' hLL' x hx => ?_⟩
  obtain ⟨π, hπ, hπx⟩ := exists_pw_of_mem_W k (p := p) L' ((mem_KL_iff k L' x).1 hx)
  have hy : fL k L (((⟨π, pw_le_II k hπ⟩ : GenPt.II k[X] (tInf k))⁻¹ * x : GenPt.II k[X] (tInf k)) :
      Gal (GenBr.genPt k[X])) = 1 := by
    show fL k L (π⁻¹ * (x : Gal (GenBr.genPt k[X]))) = 1
    rw [map_mul, map_inv, fL_eq_of_le hLL' hπx, inv_mul_cancel]
  have hcy := hL _ hy
  have hxe : x = (⟨π, pw_le_II k hπ⟩ : GenPt.II k[X] (tInf k)) *
      ((⟨π, pw_le_II k hπ⟩ : GenPt.II k[X] (tInf k))⁻¹ * x) := (mul_inv_cancel_left _ _).symm
  rw [hxe, ((mem_Z1 ρ _ c).1 hc).2, hPw π hπ, hcy, map_zero, add_zero]

end RamanujanPetersson.EtH2C

end

end


