-- Prove2me | Definitions.hex_ca.hex_32.Def_RPLib_FX_EtArithB3_006
-- name    : RPLib_FX_EtArithB3_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:00:02.166577+00:00
-- url     : https://prove2.me/theorems/ca3210ae-450b-58f0-a82d-6a0e7326d5ac
-- title:
--   Arithmetic monodromy along closed immersions: i_* on pi_1, Frobenius, pull-back of F_V, library file 006
-- statement:
--   File 006 of the library for arithmetic monodromy along closed immersions (the map i_* on pi_1, Frobenius elements, pull-back of F_V): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
--   * `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
--   * `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
--
--   **Formalization note.** One file of a library formalizing arithmetic monodromy along a closed immersion $i\colon \operatorname{Spec} B \to \operatorname{Spec} A$ of normal noetherian domains ($B = A/P$ with $A_P$ a discrete valuation ring): a ring map $w\colon O_A \to O_B$ between the integral closures of $A$ and $B$ in their maximal unramified extensions extending $A \to B$ (`IsPullPt w`, existence `exists_pullPt`, via separability and unramifiedness of residue extensions), the induced homomorphism `iStar w hw : Pi1 B L →* Pi1 A K` onto the decomposition group of `ker w` (`iStar_spec`, `continuous_iStar`), the transport of Frobenius elements (`isFrobAt_iStar`, `isFrobPt_iStar`) and the pull-back of the lisse sheaf $F_V(\rho)$ along $i$ (`pull_FV_iso`: $i^* F_V(\rho) \cong F_V(\rho_2)$ with monodromy $\rho \circ i_*$). It builds on the Galois cover, étale fundamental group and étale sheaf libraries (`RPLib_FX_EtP1_*`, `RPLib_FX_EtPBC_*`, `RPLib_FX_EtArithB1_*`, ...). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 1, Exposé V (decomposition and inertia groups, functoriality of the fundamental group); P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1; SGA 4, Exposé VIII (pull-back of étale sheaves); J. Neukirch, Algebraic Number Theory, Chapter I, §9 (Hilbert ramification theory)

import Mathlib
import Definitions.hex_03.hex_de.Def_RPLib_FX_EtArithB3_002
import Definitions.hex_ab.hex_80.Def_RPLib_FX_EtArithB3_003
import Definitions.hex_13.hex_eb.Def_RPLib_FX_EtArithB3_004

/-!
# Arithmetic monodromy along closed immersions (i_* on pi_1, Frobenius, pull-back of F_V), library file 006

Declarations of the formalization of arithmetic monodromy along a closed immersion Spec B → Spec A of
normal noetherian domains (B = A/P, A_P a discrete valuation ring): a point w : O_A → O_B of the
pro-charts over A → B (IsPullPt, exists_pullPt), the induced continuous map iStar w hw : Pi1 B L →* Pi1 A K
onto the decomposition group of ker w (iStar_spec, continuous_iStar), the transport of Frobenius elements
(isFrobAt_iStar, isFrobPt_iStar) and the pull-back of the lisse sheaf F_V along i (pull_FV_iso), re-hosted
declaration by declaration from the library modules below, on top of the Galois cover, étale fundamental
group and étale sheaf libraries RPLib_FX_EtP1_*, RPLib_FX_EtPBC* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
* `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
* `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
-/

set_option autoImplicit false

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

attribute [local instance] Ideal.Quotient.field in
/-- **Residue extensions of `integralClosure Rp L0` are Galois.** -/
theorem isGalois_quot_S (hU : IsUnramifiedSub A K L0) (p : Ideal Rp) [p.IsMaximal]
    (Q : Ideal (integralClosure Rp L0)) [Q.IsMaximal] [Q.LiesOver p] :
    IsGalois (Rp ⧸ p) (integralClosure Rp L0 ⧸ Q) := by
  haveI : Module.Finite Rp (integralClosure Rp L0) :=
    IsIntegralClosure.finite Rp K L0 (integralClosure Rp L0)
  haveI : FaithfulSMul Rp (integralClosure Rp L0) :=
    (faithfulSMul_iff_algebraMap_injective Rp _).2 (algebraMap_S_injective L0 Rp)
  haveI : Module.IsTorsionFree Rp (integralClosure Rp L0) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_S_injective L0 Rp)
  haveI := isGaloisGroup_S L0 Rp
  exact isGalois_quot_of_inertia_eq_bot (L0 ≃ₐ[K] L0) p Q (inertia_S_eq_bot L0 Rp hU Q)

/-- A lift `G'` of a separable residue polynomial with `G'(s) ∈ Q` (no quotient algebra in the statement). -/
theorem exists_sep_poly (hU : IsUnramifiedSub A K L0) (p : Ideal Rp) [p.IsMaximal]
    (Q : Ideal (integralClosure Rp L0)) [Q.IsMaximal] [Q.LiesOver p] (s : integralClosure Rp L0) :
    ∃ G' : Polynomial Rp, (G'.map (Ideal.Quotient.mk p)).Separable ∧ Polynomial.aeval s G' ∈ Q := by
  have hSep := (isGalois_quot_S L0 Rp hU p Q).to_isSeparable
  obtain ⟨G', hG'⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    (minpoly (Rp ⧸ p) (Ideal.Quotient.mk Q s))
  refine ⟨G', ?_, ?_⟩
  · rw [hG']
    exact hSep.isSeparable' (Ideal.Quotient.mk Q s)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, mk_aeval_map L0 Rp p Q s G', hG']
    exact minpoly.aeval _ _

end SepL

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_SepT =====
section

/-!
# S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover

`B = A/P` (`hP : a ∈ P ↔ a ↦ 0 in B`), `L = Frac B`, `Rp ⊂ K` the localization of `A` at `P`, assumed
Dedekind (a DVR in use). For `L0 ∈ unramSet A K` and a ring map `ψ : integralClosure A L0 → Ω` into a
field over `L`, compatible with `A → B → L` (`hψ`):
* `thetaP`: `A_P → L`, killing the maximal ideal (`thetaP_maximal`), `thetaBar : A_P/p → L`;
* `isSeparable_of_le_ker`: if `ker ψ ⊇ Q ∩ O_{L0}` for a maximal `Q ⊂ integralClosure Rp L0`, every `ψ y`
  is separable over `L` (SepL + clearing denominators: `integerNormalization`);
* **`isSeparable_psi`**: every `ψ y` is separable over `L` (translate `Q` by `Gal(L0/K)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section SepT

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp]

include hP

variable (L0 : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L0] [IsGalois K L0]
  [IsDedekindDomain Rp] {Ω : Type} [Field Ω] [Algebra L Ω]

/-- Separability of `ψ y` when `ker ψ` contains `Q ∩ O_{L0}`, `Q` over a maximal `p` killed by `thetaP`. -/
theorem isSeparable_of_le_ker (hU : IsUnramifiedSub A K L0) (ψ : integralClosure A L0 →+* Ω)
    (hψ : ∀ a, ψ (algebraMap A _ a) = algebraMap L Ω (algebraMap B L (algebraMap A B a)))
    (p : Ideal Rp) [p.IsMaximal] (hp : ∀ x ∈ p, thetaP (L := L) P hP Rp x = 0)
    (Q : Ideal (integralClosure Rp L0)) [Q.IsMaximal] [Q.LiesOver p]
    (hQ : Q.comap (iO L0 Rp) ≤ RingHom.ker ψ) (y : integralClosure A L0) : IsSeparable L (ψ y) := by
  obtain ⟨G', hsep, hGQ⟩ := exists_sep_poly L0 Rp hU p Q (iO L0 Rp y)
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec P.primeCompl G'
  have hiO : iO L0 Rp (aeval y (IsLocalization.integerNormalization P.primeCompl G')) =
      aeval (iO L0 Rp y) ((IsLocalization.integerNormalization P.primeCompl G').map (algebraMap A Rp)) := by
    rw [aeval_def, Polynomial.hom_eval₂, aeval_def, eval₂_map]
    congr 1
  have hker : aeval y (IsLocalization.integerNormalization P.primeCompl G') ∈ RingHom.ker ψ := by
    apply hQ
    rw [Ideal.mem_comap, hiO, hb, ← algebraMap_smul Rp b G', Polynomial.smul_eq_C_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hGQ
  rw [RingHom.mem_ker, aeval_def, Polynomial.hom_eval₂] at hker
  have hcomp : ψ.comp (algebraMap A (integralClosure A L0)) =
      (((algebraMap L Ω).comp (thetaBar P hP Rp p hp)).comp (Ideal.Quotient.mk p)).comp
        (algebraMap A Rp) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [hψ, thetaBar_mk_algebraMap]
  rw [hcomp, ← eval₂_map, hb, ← algebraMap_smul Rp b G', eval₂_smul, ← eval₂_map] at hker
  have hc : (((algebraMap L Ω).comp (thetaBar P hP Rp p hp)).comp (Ideal.Quotient.mk p))
      (algebraMap A Rp b) ≠ 0 := by
    simp only [RingHom.comp_apply]
    rw [thetaBar_mk_algebraMap, map_ne_zero_iff _ (algebraMap L Ω).injective]
    exact algebraMap_AL_ne_zero P hP hbM
  have hroot : aeval (ψ y) ((G'.map (Ideal.Quotient.mk p)).map (thetaBar P hP Rp p hp)) = 0 := by
    rw [aeval_def, eval₂_map]
    exact (mul_eq_zero.mp hker).resolve_left hc
  exact Polynomial.Separable.of_dvd hsep.map (minpoly.dvd L (ψ y) hroot)

include Rp in
/-- **Separability**: every `ψ y` is separable over `L`. -/
theorem isSeparable_psi [IsIntegrallyClosed A] [IsLocalRing Rp] (hU : IsUnramifiedSub A K L0)
    (ψ : integralClosure A L0 →+* Ω)
    (hψ : ∀ a, ψ (algebraMap A _ a) = algebraMap L Ω (algebraMap B L (algebraMap A B a)))
    (y : integralClosure A L0) : IsSeparable L (ψ y) := by
  haveI : FaithfulSMul Rp (integralClosure Rp L0) :=
    (faithfulSMul_iff_algebraMap_injective Rp _).2 (algebraMap_S_injective L0 Rp)
  obtain ⟨Q', hQ'max, hQ'lo⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := integralClosure Rp L0)
      (IsLocalRing.maximalIdeal Rp)
  have hu1 : (Q'.comap (iO L0 Rp)).under A = P := by
    ext a
    show a ∈ (Q'.comap (iO L0 Rp)).comap (algebraMap A _) ↔ a ∈ P
    rw [Ideal.mem_comap, Ideal.mem_comap, iO_algebraMap,
      ← IsLocalization.AtPrime.to_map_mem_maximal_iff Rp P a ‹_›, hQ'lo.over]
    exact Iff.rfl
  have hu2 : (RingHom.ker ψ).under A = P := by
    ext a
    show a ∈ (RingHom.ker ψ).comap (algebraMap A _) ↔ a ∈ P
    rw [Ideal.mem_comap, RingHom.mem_ker, hψ, hP a,
      map_eq_zero_iff _ (algebraMap L Ω).injective, map_eq_zero_iff _ (IsFractionRing.injective B L)]
  haveI : IsFractionRing (integralClosure A L0) L0 :=
    integralClosure.isFractionRing_of_finite_extension K L0
  haveI := IsGaloisGroup.of_isFractionRing (L0 ≃ₐ[K] L0) A (integralClosure A L0) K L0
  haveI : (Q'.comap (iO L0 Rp)).IsPrime := Ideal.comap_isPrime _ _
  haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A (integralClosure A L0)
    (L0 ≃ₐ[K] L0) (Q'.comap (iO L0 Rp)) (RingHom.ker ψ) (hu1.trans hu2.symm)
  let ψ' := ψ.comp (MulSemiringAction.toRingHom (L0 ≃ₐ[K] L0) (integralClosure A L0) g)
  have hψ' : ∀ a, ψ' (algebraMap A _ a) = algebraMap L Ω (algebraMap B L (algebraMap A B a)) := by
    intro a
    change ψ (g • algebraMap A _ a) = _
    rw [smul_algebraMap, hψ]
  have hQ : Q'.comap (iO L0 Rp) ≤ RingHom.ker ψ' := fun x hx => by
    rw [RingHom.mem_ker]
    change ψ (g • x) = 0
    rw [← RingHom.mem_ker, hg]
    exact Ideal.smul_mem_pointwise_smul g x _ hx
  have h := isSeparable_of_le_ker P hP Rp L0 hU ψ' hψ' (IsLocalRing.maximalIdeal Rp)
    (thetaP_maximal P hP Rp) Q' hQ (g⁻¹ • y)
  have h' : ψ' (g⁻¹ • y) = ψ y := by
    change ψ (g • g⁻¹ • y) = ψ y
    rw [smul_inv_smul]
  rwa [h'] at h

end SepT

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbU =====
section

/-!
# S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified

`L0 ∈ unramSet A K`, `ψ0 : integralClosure A L0 → L̄` compatible with `A → B → L` (`hψ0`).
`Lpsi ψ0 = L(ψ0(O_{L0}))`:
* `normal_Lpsi` (roots of `minpoly A y` lie in `range ψ0`), `isSeparable_Lpsi` (SepT, needs the
  Dedekind localization `Rp` of `A` at `P = ker (A → B)`), `finiteDimensional_Lpsi` (`A` noetherian);
* `psiL`, `psiB`: `ψ0` into `Lpsi ψ0` and into `integralClosure B (Lpsi ψ0)`;
* **`isUnramifiedSub_Lpsi`**: inertia of `Gal(Lpsi/L)` is trivial (lift to `Gal(L0/K)`, which lands in
  an inertia group of `L0`, trivial);
* **`mem_unramSet_Lpsi`**: `Lpsi ψ0 ∈ unramSet B L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section EmbU

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [Field L] [Algebra B L] [Algebra A B]
  (L0 : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L0] [IsGalois K L0]

variable (ψ0 : integralClosure A L0 →+* AlgebraicClosure L)
  (hψ0 : ∀ a, ψ0 (algebraMap A _ a) =
    algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))

include hψ0

variable [IsFractionRing B L] (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp] [IsLocalRing Rp] [IsDedekindDomain Rp]

include hP Rp in
theorem isSeparable_Lpsi (hU : IsUnramifiedSub A K L0) : Algebra.IsSeparable L (Lpsi L0 ψ0) := by
  refine (IntermediateField.isSeparable_adjoin_iff_isSeparable L _).2 ?_
  rintro _ ⟨y, rfl⟩
  exact isSeparable_psi P hP Rp L0 hU ψ0 hψ0 y

end EmbU

end RamanujanPetersson.EtArithB3

end

end


