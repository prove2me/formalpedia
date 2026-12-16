-- Prove2me | Definitions.hex_4f.hex_de.Def_RPLib_FX_FibB_004
-- name    : RPLib_FX_FibB_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T17:06:51.953964+00:00
-- url     : https://prove2.me/theorems/4fded33a-9b5f-52e0-a771-91df1de7f2be
-- title:
--   A good line in the affine plane, library file 004
-- statement:
--   File 004 of the library for the good line in the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
--   * `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
--   * `S4.Def_RP_FibBound_B_Loc`: S4-FibBound-B, step Loc: primes over a height-one prime after localization
--   * `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
--   * `S4.Def_RP_FibBound_B_DVR`: S4-FibBound-B, step DVR: the line `X₀ = s0·X₁` is a regular height-one prime of `A²`
--   * `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
--
--   **Formalization note.** One file of a library formalizing a Bertini-type theorem for the étale fundamental group of the affine plane: for a homomorphism $\rho$ from $\pi_1(\mathbb A^2)$ with open kernel there is a line through the origin whose fundamental group has the same image under $\rho$. `goodLine_main` is the case of an algebraically closed base field, `exists_goodLineData` the case of a finite base field $\mathbb F_q$, where the line is defined over a finite extension of $\mathbb F_q$ and the geometric fundamental groups are compared. `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` is the Galois group of the maximal subextension of an algebraic closure of `K` that is unramified over `A`, and `pi1geo A K p` is its subgroup fixing the elements algebraic over the prime field. The proof is direct: a primitive element of the covering gives a monic polynomial over $K[x, y]$; its restriction to a line of slope $s$ factors over $K[[t]]$, degree bounds for monic factors show that only finitely many slopes are bad, and on a good line the decomposition group is everything. It builds on the fundamental group libraries `RPLib_FX_EtP1_*`, `RPLib_FX_EtArithB1_*` and `RPLib_FX_EtArithB3_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1; J.-P. Jouanolou, Théorèmes de Bertini et applications, Progress in Math. 42 (1983); N. M. Katz, Affine cohomological transforms, perversity, and monodromy, J. Amer. Math. Soc. 6 (1993), 149-222; N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132

import Mathlib
import Definitions.hex_d8.hex_96.Def_RPLib_FX_EtArithB3_007
import Definitions.hex_39.hex_04.Def_RPLib_FX_FibB_001
import Definitions.hex_33.hex_9a.Def_RPLib_FX_FibB_002
import Definitions.hex_4b.hex_2e.Def_RPLib_FX_FibB_003

/-!
# A good line in the affine plane, library file 004

Declarations of the formalization of a Bertini-type theorem for the étale fundamental group of the affine
plane: for a homomorphism from pi_1(A^2) with open kernel there is a line through the origin whose fundamental
group has the same image (goodLine_main over an algebraically closed field, exists_goodLineData for the
geometric fundamental groups over a finite field): factorization of a primitive polynomial over power series,
degree bounds for monic factors, finiteness of the bad slopes, decomposition groups along the line, and descent
of the line to a finite field, re-hosted declaration by declaration from the library modules below, on top of
the fundamental group libraries RPLib_FX_EtP1_*, RPLib_FX_EtArithB1_* and RPLib_FX_EtArithB3_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
* `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
* `S4.Def_RP_FibBound_B_Loc`: S4-FibBound-B, step Loc: primes over a height-one prime after localization
* `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
* `S4.Def_RP_FibBound_B_DVR`: S4-FibBound-B, step DVR: the line `X₀ = s0·X₁` is a regular height-one prime of `A²`
* `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FibBound_B_Dec =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group

* **`stabilizer_eq_top_of_irreducible`** (general; `S/R` finite flat with Galois group `G`, `Q` maximal over
  maximal `p`): if `θ ∈ S` is a root mod `Q` of `F̄ = F mod p`, `F̄` irreducible and `|G| ≤ deg F`, then
  `Stab(Q) = G` (`|Stab| = e·f ≥ f ≥ deg F̄ ≥ |G|`).
* **`stabilizer_eq_top_S`**: the instance for `S = integralClosure Rp L0` (SepL setting), with `θ` from
  `integralClosure A L0` and `F ∈ A[T]`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson.EtArithB3
open scoped Pointwise

section General

end General

/-! Shortcut instances: elaborating `MulAction.stabilizer (L0 ≃ₐ[K] L0) Q` for
`Q : Ideal (integralClosure Rp L0)` can time out in typeclass search; the four instances below give the
search a direct path and are defeq to the ones it would find. -/
section Shortcut

end Shortcut

section Instance

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

variable [FiniteDimensional K L0] [IsGalois K L0] [IsDedekindDomain Rp]

/-- **`Stab(Q) = Gal(L0/K)`** for `S = integralClosure Rp L0`, from an irreducible residue polynomial. -/
theorem stabilizer_eq_top_S (p : Ideal Rp) [p.IsMaximal] (Q : Ideal (integralClosure Rp L0)) [Q.IsMaximal]
    [Q.LiesOver p] (F : A[X]) (hF : F.Monic) (hdeg : Module.finrank K L0 ≤ F.natDegree)
    (θ : integralClosure A L0) (hθ : aeval θ F = 0)
    (hirr : Irreducible ((F.map (algebraMap A Rp)).map (Ideal.Quotient.mk p))) :
    MulAction.stabilizer (L0 ≃ₐ[K] L0) Q = ⊤ := by
  have : Module.Finite Rp (integralClosure Rp L0) :=
    IsIntegralClosure.finite Rp K L0 (integralClosure Rp L0)
  have : FaithfulSMul Rp (integralClosure Rp L0) :=
    (faithfulSMul_iff_algebraMap_injective Rp _).2 (algebraMap_S_injective L0 Rp)
  have : Module.IsTorsionFree Rp (integralClosure Rp L0) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_S_injective L0 Rp)
  have := isGaloisGroup_S L0 Rp
  refine stabilizer_eq_top_of_irreducible (L0 ≃ₐ[K] L0) p Q (F.map (algebraMap A Rp)) (hF.map _) ?_
    (iO L0 Rp θ) ?_ hirr
  · rw [hF.natDegree_map, IsGalois.card_aut_eq_finrank]
    exact hdeg
  · rw [← mk_aeval_map L0 Rp p Q (iO L0 Rp θ) (F.map (algebraMap A Rp)), ← iO_aeval, hθ, map_zero, map_zero]

end Instance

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

end Generic

section Theta

variable (K : Type) [Field K] [IsAlgClosed K] {M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K))}
  [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M]

  -- from Mathlib Algebra.Polynomial.AlgebraMap (`aeval_algHom_apply : aeval (f x) p = f (aeval x p)`)

theorem adjoin_theta_eq_top (θ : integralClosure (A2 K) M)
    (hfix : ∀ g : M ≃ₐ[FK2 K] M, g • θ = θ → g = 1) :
    IntermediateField.adjoin (FK2 K) {(θ : M)} = ⊤ := by
  have hfx : IntermediateField.fixingSubgroup (IntermediateField.adjoin (FK2 K) {(θ : M)}) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    refine hfix g (Subtype.ext ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg (θ : M)
      (IntermediateField.mem_adjoin_simple_self (FK2 K) (θ : M))
    -- from Mathlib FieldTheory.Galois.Basic (`IntermediateField.mem_fixingSubgroup_iff (K) (σ)`),
    -- Mathlib FieldTheory.IntermediateField.Adjoin.Defs (`mem_adjoin_simple_self (F) (α)`)
  rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin (FK2 K) {(θ : M)}), hfx,
    IntermediateField.fixedField_bot]
  -- from Mathlib FieldTheory.Galois.Basic (`IsGalois.fixedField_fixingSubgroup (K)`, `IntermediateField.fixedField_bot`)

theorem natDegree_minpoly_theta (θ : integralClosure (A2 K) M)
    (hfix : ∀ g : M ≃ₐ[FK2 K] M, g • θ = θ → g = 1) :
    (minpoly (A2 K) (θ : M)).natDegree = Module.finrank (FK2 K) M := by
  have hint : IsIntegral (A2 K) (θ : M) := θ.2
  have hintF : IsIntegral (FK2 K) (θ : M) := Algebra.IsIntegral.isIntegral _
  rw [← (minpoly.monic hint).natDegree_map (algebraMap (A2 K) (FK2 K)),
    ← minpoly.isIntegrallyClosed_eq_field_fractions' (FK2 K) hint, ← IntermediateField.adjoin.finrank hintF,
    adjoin_theta_eq_top K θ hfix, IntermediateField.finrank_top']
  -- from Mathlib FieldTheory.Minpoly.IsIntegrallyClosed (`minpoly.isIntegrallyClosed_eq_field_fractions' (K) (hs)`),
  -- Mathlib FieldTheory.IntermediateField.Adjoin.Basic (`adjoin.finrank (hx)`, `finrank_top'`)
  -- CHECK: `IsIntegrallyClosed (A2 K)` from Mathlib's UFD instance (`MvPolynomial` over a field is a UFD;
  -- `UniqueFactorizationMonoid.instIsIntegrallyClosed`, RingTheory.Polynomial.RationalRoot)

theorem noPMF_theta (θ : integralClosure (A2 K) M) :
    NoPMF ((minpoly (A2 K) (θ : M)).map (algebraMap (A2 K) (FK2 K))) := by
  have hint : IsIntegral (A2 K) (θ : M) := θ.2
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (FK2 K) hint]
  exact noPMF_of_irreducible (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
  -- from Def_RP_FibBound_B_NoPMF.lean (`NoPMF`, `noPMF_of_irreducible`)

end Theta

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Loc =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Loc: primes over a height-one prime after localization

* `locSub K 𝔮`: the localization `A_𝔮` inside `K = Frac A` (as in `exists_pullPt`);
* `O6Stmt` (proved in Def_RP_FibBound_B_O6.lean, `o6_holds`): a prime `P'` of `integralClosure A L0` over `ker f` is `Q.comap iO` for a maximal `Q` of
  `integralClosure (locSub K (ker f)) L0` over `pLoc`;
* `smul_comap_iO`, **`smul_comap_eq_of_stab_top`**: `iO` is equivariant, so a full stabilizer upstairs fixes
  `Q.comap iO`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

-- `RingHom.ker_isPrime` is a theorem, not an instance (Mathlib RingTheory.Ideal.Maps).
-- The statements below use `(RingHom.ker f).primeCompl` / `Localization.AtPrime (RingHom.ker _)`, which need it.
attribute [local instance] RingHom.ker_isPrime

open RamanujanPetersson.EtArithB3
open scoped Pointwise

  -- as in Def_RP_EtArith_B3_EmbW.lean (`exists_pullPt`)

-- O6 is PROVED in Def_RP_FibBound_B_O6.lean (`o6_holds`), by going up in
-- `integralClosure (locSub K (ker f)) L0` over the maximal `pLoc`, then Galois transitivity
-- (`Algebra.IsInvariant.exists_smul_of_under_eq`) on the primes of `integralClosure A L0` over `ker f`.
  -- from Def_RP_EtArith_B3_SepL.lean (`iO`); `pLoc` from Def_RP_FibBound_B_Res.lean
  -- CHECK: the instance `IsLocalization (ker f).primeCompl (locSub K (ker f))` is Mathlib's
  -- `Localization.isLocalization_ofField` (verified, v4.33); the prime instance comes from the local attribute

section Equiv

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

  -- CHECK: Mathlib `Ideal.mem_pointwise_smul_iff_inv_smul_mem : x ∈ a • S ↔ a⁻¹ • x ∈ S` (group action)

/-- **A full stabilizer upstairs fixes the contracted prime.** -/
theorem smul_comap_eq_of_stab_top {Q : Ideal (integralClosure Rp L0)}
    (hQ : MulAction.stabilizer (L0 ≃ₐ[K] L0) Q = ⊤) (g : L0 ≃ₐ[K] L0) :
    g • Q.comap (iO L0 Rp) = Q.comap (iO L0 Rp) := by
  have hg : g ∈ MulAction.stabilizer (L0 ≃ₐ[K] L0) Q := by
    rw [hQ]
    exact Subgroup.mem_top g
  rw [smul_comap_iO, MulAction.mem_stabilizer_iff.1 hg]

end Equiv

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

  -- as in Def_RP_EtArith_B3_SepL.lean (`algebraMap_S_injective`; same text)

  -- from Def_RP_EtArith_B3_SepL.lean (`iO`, `iO_algebraMap`)

variable {B : Type} [CommRing B] [IsDomain B] (f : A →+* B) [IsLocalization (RingHom.ker f).primeCompl Rp]

theorem comap_pLoc : (pLoc Rp f).comap (algebraMap A Rp) = RingHom.ker f := by
  -- from Def_RP_FibBound_B_Res.lean (`pLoc`)
  have disj : Disjoint ((RingHom.ker f).primeCompl : Set A) (RingHom.ker f) :=
    Set.disjoint_left.2 fun _ hx hx' => hx hx'
  -- CHECK: `hx : x ∈ ↑(ker f).primeCompl` unfolds to `x ∉ ker f` when applied. Fallback (Mathlib's own pattern in
  -- RingTheory.Localization.AtPrime.Basic): `by simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left]`
  exact IsLocalization.under_map_of_isPrime_disjoint (RingHom.ker f).primeCompl Rp (RingHom.ker_isPrime f) disj
  -- from Mathlib RingTheory.Localization.Ideal
  -- (`IsLocalization.under_map_of_isPrime_disjoint (M) (S) (hI : I.IsPrime) (hM : Disjoint ↑M ↑I) : (I.map _).under R = I`)

variable [FiniteDimensional K L0] [IsGalois K L0] [IsIntegrallyClosed A]

/-- **Generic O6.** -/
theorem exists_max_over_of_isLocalization (P' : Ideal (integralClosure A L0)) [P'.IsPrime]
    (hP : P'.comap (algebraMap A (integralClosure A L0)) = RingHom.ker f) :
    ∃ Q : Ideal (integralClosure Rp L0), Q.IsMaximal ∧ Q.LiesOver (pLoc Rp f) ∧ Q.comap (iO L0 Rp) = P' := by
  have := pLoc_isMaximal Rp f -- from Def_RP_FibBound_B_Res.lean
  obtain ⟨Q0, hQ0max, hQ0⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure Rp L0) (pLoc Rp f)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap_Rp_S_injective L0 Rp)]; exact bot_le)
  -- from Mathlib RingTheory.Ideal.GoingUp (`Ideal.exists_ideal_over_maximal_of_isIntegral [Algebra.IsIntegral R S]
  -- (P) [P.IsMaximal] (hP : ker (algebraMap R S) ≤ P) : ∃ Q, Q.IsMaximal ∧ Q.comap (algebraMap R S) = P`);
  -- `Algebra.IsIntegral Rp (integralClosure Rp L0)` is Mathlib's `integralClosure.AlgebraIsIntegral`
  have := hQ0max
  have hP0 : (Q0.comap (iO L0 Rp)).comap (algebraMap A (integralClosure A L0)) = RingHom.ker f := by
    rw [Ideal.comap_comap, iO_comp_algebraMap, ← Ideal.comap_comap, hQ0, comap_pLoc]
    -- from Mathlib RingTheory.Ideal.Maps (`Ideal.comap_comap (f) (g) : (I.comap g).comap f = I.comap (g.comp f)`)
  have : IsFractionRing (integralClosure A L0) L0 :=
    integralClosure.isFractionRing_of_finite_extension (A := A) K L0
  have := IsGaloisGroup.of_isFractionRing (L0 ≃ₐ[K] L0) A (integralClosure A L0) K L0
  -- as in Def_RP_GalCover.lean (`coverOf`); from Mathlib RingTheory.IsGaloisGroup.Basic
  -- (`IsGaloisGroup.of_isFractionRing [IsGaloisGroup G K L] [IsIntegrallyClosed A] [Algebra.IsIntegral A B]`)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A (integralClosure A L0) (L0 ≃ₐ[K] L0)
    (Q0.comap (iO L0 Rp)) P' (hP0.trans hP.symm)
  -- from Mathlib RingTheory.Invariant.Basic (`exists_smul_of_under_eq (A B G) [IsInvariant A B G] [Finite G]
  -- [SMulCommClass G A B] (P Q) [P.IsPrime] [Q.IsPrime] (hPQ : P.under A = Q.under A) : ∃ g, Q = g • P`)
  -- CHECK: `IsInvariant A B G` and `SMulCommClass G A B` come from the low-priority `IsGaloisGroup` instances;
  -- fallback: `have := IsGaloisGroup.isInvariant (G := L0 ≃ₐ[K] L0) (A := A) (B := integralClosure A L0)` first.
  have hcomap : (g • Q0).comap (algebraMap Rp (integralClosure Rp L0)) = pLoc Rp f :=
    (Ideal.under_smul Rp Q0 g).trans hQ0
    -- from Mathlib RingTheory.Ideal.Over (`Ideal.under_smul (A) (P) (g) [SMulCommClass G A B]`)
  have hmax : (g • Q0).IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := Rp) (g • Q0) (by rw [hcomap]; infer_instance)
    -- from Mathlib RingTheory.Ideal.GoingUp; `(g • Q0).IsPrime` is Mathlib's `Ideal.IsPrime.smul`
  exact ⟨g • Q0, hmax, ⟨hcomap.symm⟩, by rw [← smul_comap_iO, hg]⟩
  -- `smul_comap_iO` from Def_RP_FibBound_B_Loc.lean

end Generic

/-- **O6 holds.**
real mathematics assumed here: none (the statement is proved, generic form `exists_max_over_of_isLocalization`). -/
theorem o6_holds : O6Stmt := by
  intro A K _ _ _ _ _ _ L0 _ _ B _ _ f P' hP' hPA
  have := hP'
  exact exists_max_over_of_isLocalization L0 (locSub K (RingHom.ker f)) f P' hPA
  -- `locSub` from Def_RP_FibBound_B_Loc.lean; its `IsLocalization` instance is Mathlib's
  -- `Localization.isLocalization_ofField`

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_DVR =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step DVR: the line `X₀ = s0·X₁` is a regular height-one prime of `A²`

* `slopeHom_surjective`;
* `ker_slopeHom`: `ker (slopeHom s0) = (X₀ - s0·X₁)`, through the coordinate change `τ' : X₀ ↦ X₀ + s0·X₁` with
  `slopeHom = ev0 ∘ τ'` (`ev0 : X₀ ↦ 0, X₁ ↦ b`) and `ker ev0 = (X₀)` (`MvPolynomial.finSuccEquiv`);
* **`isDVR_line`**: `A2_(𝔮)` is a discrete valuation ring, `𝔮 = ker (slopeHom s0)` (maximal ideal principal).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

-- `RingHom.ker_isPrime` is a theorem, not an instance (Mathlib RingTheory.Ideal.Maps).
-- The statements below use `(RingHom.ker f).primeCompl` / `Localization.AtPrime (RingHom.ker _)`, which need it.
attribute [local instance] RingHom.ker_isPrime

variable (K : Type) [Field K]

/-- **`ker (slopeHom s0) = (X₀ - s0·X₁)`.** -/
theorem mem_ker_slopeHom_iff (s0 : K) (g : A2 K) : slopeHom K s0 g = 0 ↔ piLine K s0 ∣ g := by
  constructor
  · intro hg
    rw [← ev0_comp_tauInv, RingHom.comp_apply] at hg
    obtain ⟨q, hq⟩ := X0_dvd_of_ev0 K hg
    refine ⟨tau K s0 q, ?_⟩
    have h := congrArg (tau K s0) hq
    rw [← RingHom.comp_apply (tau K s0) (tauInv K s0), tau_comp_tauInv, RingHom.id_apply, map_mul, tau_X0] at h
    exact h
  · rintro ⟨q, rfl⟩
    rw [map_mul, piLine, map_sub, map_mul, slopeHom_X0, slopeHom_C, slopeHom_X1, sub_self, zero_mul]

theorem ker_slopeHom (s0 : K) : RingHom.ker (slopeHom K s0) = Ideal.span {piLine K s0} := by
  ext g
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, mem_ker_slopeHom_iff]

/-- **The local ring of `A²` at the line is a DVR.** -/
theorem isDVR_line (s0 : K) :
    IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker (slopeHom K s0))) := by
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker (slopeHom K s0))) =
      Ideal.span {algebraMap (A2 K) (Localization.AtPrime (RingHom.ker (slopeHom K s0))) (piLine K s0)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,
      congrArg (Ideal.map (algebraMap (A2 K) (Localization.AtPrime (RingHom.ker (slopeHom K s0)))))
        (ker_slopeHom K s0), Ideal.map_span, Set.image_singleton]
    -- CHECK: `Localization.AtPrime.map_eq_maximalIdeal` matched against `maximalIdeal (Localization.AtPrime _)`
    -- (the abbreviation unfolds reducibly); no `set`, so `ker_slopeHom` is not rewritten inside types
  have hinj : Function.Injective
      (algebraMap (A2 K) (Localization.AtPrime (RingHom.ker (slopeHom K s0)))) :=
    IsLocalization.injective _ (RingHom.ker (slopeHom K s0)).primeCompl_le_nonZeroDivisors
    -- CHECK: explicitness of `S` in `IsLocalization.injective`; fallback `IsLocalization.injective (M := _) ..`
  have hnf : ¬ IsField (Localization.AtPrime (RingHom.ker (slopeHom K s0))) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot, map_eq_zero_iff _ hinj]
    exact piLine_ne_zero K s0
  have hpr : (IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker (slopeHom K s0)))).IsPrincipal :=
    ⟨⟨_, hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 0 4).2 hpr
  -- CHECK: index 4 of Mathlib's `IsDiscreteValuationRing.TFAE` is `(maximalIdeal R).IsPrincipal`

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Main2 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B (route L): **one good line**, geometric form

Assembly of the unit: O1 by `o1_holds`, O2 by `o2_holds`, O5 by `o5_holds` (O5c), O6 by `o6_holds`, and the
decomposition-group step by `surjective_of_stab_s` (O3b), which needs `A → B` onto: here `A → B` is
`slopeHom K s0`, onto by `slopeHom_surjective` (DVR).

For `K` algebraically closed, `A2 K = K[X₀,X₁]`, and `M / Frac(A2 K)` finite Galois, unramified over `A2 K`, with
`M ≤ maxUnram`:
* **`surjective_resPt_iStar_main`**: on a good slope `s0`, for every pull point `w` of the line, `res_M ∘ i_*` is onto;
* **`goodLine_main`**: a good slope exists. **`goodLine_const_main`**: over `K = k̄` one exists defined over a finite field;
* `exists_pullPt_line2`: the line has pull points; `frob_line2`: Frobenius elements transport along the line.

The form over a finite field (line over `k'`, images of `π₁^geo`) is in Def_RP_FibBound_B_Arith.lean.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

attribute [local instance] RingHom.ker_isPrime
-- `RingHom.ker_isPrime` is a theorem, not an instance (Mathlib RingTheory.Ideal.Maps)

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3
open scoped Pointwise

variable {K : Type} [Field K] [IsAlgClosed K]

/-- The localization of `A2 K` at the line, inside `FK2 K`. -/
abbrev RpLine2 (s0 : K) : Subalgebra (A2 K) (FK2 K) := locSub (FK2 K) (RingHom.ker (slopeHom K s0))
-- `locSub` from Def_RP_FibBound_B_Loc.lean, `slopeHom` from Def_RP_FibBound_B_Slope.lean

instance isDVR_RpLine2 (s0 : K) : IsDiscreteValuationRing (RpLine2 s0) := by
  have := isDVR_line K s0 -- from Def_RP_FibBound_B_DVR.lean
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv (RingHom.ker (slopeHom K s0)).primeCompl
      (Localization.AtPrime (RingHom.ker (slopeHom K s0))) _)
  -- pattern from Def_RP_EtArith_B3_EmbW.lean (`exists_pullPt`)

/-- **On a good slope, `res_M ∘ i_*` is onto, for every pull point of the line**. Hypotheses `G`, `θ`, `hθ`, `hs` are the good-slope data that `goodLine_main` constructs. -/
theorem surjective_resPt_iStar_main (M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K)))
    [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M] (hU : IsUnramifiedSub (A2 K) (FK2 K) M)
    (hMU : M ≤ maxUnram (A2 K) (FK2 K)) (G : GoodGen K (Module.finrank (FK2 K) M))
    (θ : integralClosure (A2 K) M) (hθ : aeval θ G.P = 0) (hn : 0 < Module.finrank (FK2 K) M) (s0 : K)
    (hs : NoPMF (Qs0 G.P s0)) [Algebra (A2 K) K[X]] (hAB : algebraMap (A2 K) K[X] = slopeHom K s0)
    (w : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X]) (hw : IsPullPt w) :
    Function.Surjective ((resPt (A2 K) (FK2 K) hMU).comp (iStar w hw)) := by
  -- from Def_RP_Lefschetz_PtPro.lean (`resPt`), Def_RP_EtArith_B3_Act.lean (`iStar`, `IsPullPt`)
  have hdeg : 0 < G.P.natDegree := by rw [G.natDegree_eq]; exact hn
  have hP' : (ptM w M hMU).comap (algebraMap (A2 K) (integralClosure (A2 K) M)) =
      RingHom.ker (slopeHom K s0) := by
    rw [comap_ptM w hw M hMU, hAB] -- from Def_RP_FibBound_B_Pi.lean
  obtain ⟨Q, hQmax, hQlies, hQc⟩ :=
    o6_holds M K[X] (slopeHom K s0) (ptM w M hMU) (ptM_isPrime w M hMU) hP' -- from Def_RP_FibBound_B_O6.lean
  have := hQmax
  have := hQlies
  have : (pLoc (RpLine2 s0) (slopeHom K s0)).IsMaximal := pLoc_isMaximal (RpLine2 s0) (slopeHom K s0)
  have hirr : Irreducible (((G.P.map (algebraMap (A2 K) (RpLine2 s0))).map
      (Ideal.Quotient.mk (pLoc (RpLine2 s0) (slopeHom K s0))))) :=
    irreducible_reduction (L := RatFunc K) (RpLine2 s0) (slopeHom K s0) G.P G.monic hdeg
      (noPMF_of_irreducible (irreducible_Qs0_ratFunc G.monic hdeg hs))
    -- from Def_RP_FibBound_B_Res.lean (`irreducible_reduction`), Def_RP_FibBound_B_Fin.lean (`irreducible_Qs0_ratFunc`)
  have hst : MulAction.stabilizer (M ≃ₐ[FK2 K] M) Q = ⊤ :=
    stabilizer_eq_top_S M (RpLine2 s0) (pLoc (RpLine2 s0) (slopeHom K s0)) Q G.P G.monic G.natDegree_eq.symm.le
      θ hθ hirr -- from Def_RP_FibBound_B_Dec.lean
  have hsurj : Function.Surjective (algebraMap (A2 K) K[X]) := by
    rw [hAB]
    exact slopeHom_surjective K s0 -- from Def_RP_FibBound_B_DVR.lean
  refine surjective_of_stab_s w hw M hMU hsurj hU fun g => ?_ -- from Def_RP_FibBound_B_O3b.lean
  rw [← hQc]
  exact smul_comap_eq_of_stab_top M (RpLine2 s0) hst g -- from Def_RP_FibBound_B_Loc.lean

/-- **The line has pull points** -/
theorem exists_pullPt_line2 (s0 : K) :
    letI : Algebra (A2 K) K[X] := (slopeHom K s0).toAlgebra
    ∃ w : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X], IsPullPt w := by
  let : Algebra (A2 K) K[X] := (slopeHom K s0).toAlgebra
  have : IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker (algebraMap (A2 K) K[X]))) :=
    isDVR_line K s0
  exact exists_pullPt (slopeHom_surjective K s0) (RingHom.ker (algebraMap (A2 K) K[X]))
    (fun _ => RingHom.mem_ker) -- from Def_RP_EtArith_B3_EmbW.lean (`exists_pullPt`)

end RamanujanPetersson.FibBoundB

end

end


