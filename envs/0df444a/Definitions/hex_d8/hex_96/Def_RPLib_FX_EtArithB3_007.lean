-- Prove2me | Definitions.hex_d8.hex_96.Def_RPLib_FX_EtArithB3_007
-- name    : RPLib_FX_EtArithB3_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:02:12.743341+00:00
-- url     : https://prove2.me/theorems/d8966a5d-64ce-5146-92fc-422172ca09d7
-- title:
--   Arithmetic monodromy along closed immersions: i_* on pi_1, Frobenius, pull-back of F_V, library file 007
-- statement:
--   File 007 of the library for arithmetic monodromy along closed immersions (the map i_* on pi_1, Frobenius elements, pull-back of F_V): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
--   * `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
--   * `S4.Def_RP_EtArith_B3_Cont`: S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous
--
--   **Formalization note.** One file of a library formalizing arithmetic monodromy along a closed immersion $i\colon \operatorname{Spec} B \to \operatorname{Spec} A$ of normal noetherian domains ($B = A/P$ with $A_P$ a discrete valuation ring): a ring map $w\colon O_A \to O_B$ between the integral closures of $A$ and $B$ in their maximal unramified extensions extending $A \to B$ (`IsPullPt w`, existence `exists_pullPt`, via separability and unramifiedness of residue extensions), the induced homomorphism `iStar w hw : Pi1 B L →* Pi1 A K` onto the decomposition group of `ker w` (`iStar_spec`, `continuous_iStar`), the transport of Frobenius elements (`isFrobAt_iStar`, `isFrobPt_iStar`) and the pull-back of the lisse sheaf $F_V(\rho)$ along $i$ (`pull_FV_iso`: $i^* F_V(\rho) \cong F_V(\rho_2)$ with monodromy $\rho \circ i_*$). It builds on the Galois cover, étale fundamental group and étale sheaf libraries (`RPLib_FX_EtP1_*`, `RPLib_FX_EtPBC_*`, `RPLib_FX_EtArithB1_*`, ...). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 1, Exposé V (decomposition and inertia groups, functoriality of the fundamental group); P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1; SGA 4, Exposé VIII (pull-back of étale sheaves); J. Neukirch, Algebraic Number Theory, Chapter I, §9 (Hilbert ramification theory)

import Mathlib
import Definitions.hex_a8.hex_00.Def_RPLib_FX_EtArithB3_005
import Definitions.hex_ca.hex_32.Def_RPLib_FX_EtArithB3_006

/-!
# Arithmetic monodromy along closed immersions (i_* on pi_1, Frobenius, pull-back of F_V), library file 007

Declarations of the formalization of arithmetic monodromy along a closed immersion Spec B → Spec A of
normal noetherian domains (B = A/P, A_P a discrete valuation ring): a point w : O_A → O_B of the
pro-charts over A → B (IsPullPt, exists_pullPt), the induced continuous map iStar w hw : Pi1 B L →* Pi1 A K
onto the decomposition group of ker w (iStar_spec, continuous_iStar), the transport of Frobenius elements
(isFrobAt_iStar, isFrobPt_iStar) and the pull-back of the lisse sheaf F_V along i (pull_FV_iso), re-hosted
declaration by declaration from the library modules below, on top of the Galois cover, étale fundamental
group and étale sheaf libraries RPLib_FX_EtP1_*, RPLib_FX_EtPBC* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
* `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
* `S4.Def_RP_EtArith_B3_Cont`: S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous
-/

set_option autoImplicit false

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

/-- **Unramified**: every inertia group of `Gal(Lpsi/L)` on `integralClosure B (Lpsi ψ0)` is trivial. -/
theorem isUnramifiedSub_Lpsi (hU : IsUnramifiedSub A K L0) : IsUnramifiedSub B L (Lpsi L0 ψ0) := by
  intro N hN
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  haveI : IsFractionRing (integralClosure A L0) L0 :=
    integralClosure.isFractionRing_of_finite_extension K L0
  haveI := IsGaloisGroup.of_isFractionRing (L0 ≃ₐ[K] L0) A (integralClosure A L0) K L0
  have hA : ∀ a, τ.toRingEquiv (psiL L0 ψ0 (algebraMap A _ a)) = psiL L0 ψ0 (algebraMap A _ a) := by
    intro a
    have e : psiL L0 ψ0 (algebraMap A _ a) =
        algebraMap L (Lpsi L0 ψ0) (algebraMap B L (algebraMap A B a)) := Subtype.ext (hψ0 a)
    show τ (psiL L0 ψ0 (algebraMap A _ a)) = _
    rw [e, AlgEquiv.commutes]
  obtain ⟨g, hg⟩ := exists_lift_fin (A := A) (L0 ≃ₐ[K] L0) (psiL L0 ψ0) τ.toRingEquiv
    (fun y => galAut_mem_range L0 ψ0 hψ0 τ y) (fun y => galAut_mem_range L0 ψ0 hψ0 τ.symm y) hA
  have hg1 : g = 1 := by
    haveI : (N.comap (psiB L0 ψ0 hψ0)).IsPrime := Ideal.comap_isPrime _ _
    have hI := hU (N.comap (psiB L0 ψ0 hψ0)) inferInstance
    have hgI : g ∈ (N.comap (psiB L0 ψ0 hψ0)).inertia (L0 ≃ₐ[K] L0) := by
      refine AddSubgroup.mem_inertia.mpr fun y => ?_
      show psiB L0 ψ0 hψ0 (g • y - y) ∈ N
      have e : psiB L0 ψ0 hψ0 (g • y) = τ • psiB L0 ψ0 hψ0 y := Subtype.ext (hg y)
      rw [map_sub, e]
      exact AddSubgroup.mem_inertia.mp hτ _
    rw [hI] at hgI
    exact Subgroup.mem_bot.mp hgI
  have hfix : ∀ y, τ (psiL L0 ψ0 y) = psiL L0 ψ0 y := fun y => by
    have h := hg y
    rw [hg1, one_smul] at h
    exact h.symm
  have hext : (τ : Lpsi L0 ψ0 →ₐ[L] Lpsi L0 ψ0) = AlgHom.id L (Lpsi L0 ψ0) :=
    IntermediateField.adjoin_algHom_ext L (s := Set.range ψ0) fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact hfix y
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hext x

variable [IsFractionRing B L] (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp] [IsLocalRing Rp] [IsDedekindDomain Rp]

include hP Rp in
/-- **`L(ψ0(O_{L0}))` is a finite Galois extension of `L` unramified over `B`.** -/
theorem mem_unramSet_Lpsi [IsNoetherianRing A] (hU : L0 ∈ unramSet A K) : Lpsi L0 ψ0 ∈ unramSet B L := by
  haveI := normal_Lpsi L0 ψ0 hψ0
  haveI := isSeparable_Lpsi L0 ψ0 hψ0 P hP Rp hU.2.2
  exact ⟨finiteDimensional_Lpsi L0 ψ0 hψ0, IsGalois.mk, isUnramifiedSub_Lpsi L0 ψ0 hψ0 hU.2.2⟩

end EmbU

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbW =====
section

/-!
# S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`

`A → B` onto with kernel `P`, `A` a noetherian normal domain, `A_P` a DVR (consumers: `P = (f)` in
`k'[T₁, T₂]`).
* `exists_psi`: a ring map `ψ : O_A → L̄` compatible with `A → B → L` (a prime `Q₁` of `O_A` over `P`,
  then `IsAlgClosed.lift` of the integral `B`-domain `O_A ⧸ Q₁`);
* `psi_mem_maxUnram`: `ψ(O_A) ⊆ L_U = maxUnram B L` (each `x` lies in a finite level `L0`, and
  `L(ψ(O_{L0})) ∈ unramSet B L` by EmbU);
* `wOf`, **`exists_pullPt`**: a ring map `w : O_A → O_B` with `IsPullPt w` (the input of Act/Cont/Frob).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section EmbW

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra A B]

variable (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp] [IsLocalRing Rp] [IsDedekindDomain Rp]

include hP Rp in
/-- **`ψ(O_A) ⊆ maxUnram B L`.** -/
theorem psi_mem_maxUnram [IsNoetherianRing A] (ψ : proChart A K A →+* AlgebraicClosure L)
    (hψ : ∀ a, ψ (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))
    (x : proChart A K A) : ψ x ∈ maxUnram B L := by
  classical
  obtain ⟨L0, hL0, hle0⟩ := exists_unramSet_of_finite A K {((x : maxUnram A K) : AlgebraicClosure K)}
    (fun z hz => by
      rw [Finset.mem_singleton] at hz
      rw [hz]
      exact (x : maxUnram A K).2)
  have hx : ((x : maxUnram A K) : AlgebraicClosure K) ∈ L0 :=
    hle0 (IntermediateField.subset_adjoin K _ (by simp))
  haveI : FiniteDimensional K L0 := hL0.1
  haveI : IsGalois K L0 := hL0.2.1
  have hle : L0 ≤ maxUnram A K := by
    unfold maxUnram
    exact le_iSup (f := fun L : unramSet A K => (L : IntermediateField K (AlgebraicClosure K))) ⟨L0, hL0⟩
  let ψ0 := ψ.comp (jO L0 hle)
  have hψ0 : ∀ a, ψ0 (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)) := fun a => by
    rw [← hψ a]
    exact congrArg ψ (Subtype.ext (Subtype.ext rfl))
  have hmem := mem_unramSet_Lpsi L0 ψ0 hψ0 P hP Rp hL0
  have hxi : IsIntegral A (x : maxUnram A K) := x.2
  let x0 : integralClosure A L0 := ⟨⟨_, hx⟩,
    (isIntegral_algHom_iff ((IntermediateField.inclusion hle).restrictScalars A)
      (IntermediateField.inclusion_injective hle)).1 hxi⟩
  have e : ψ x = ψ0 x0 := congrArg ψ (Subtype.ext (Subtype.ext rfl))
  rw [e]
  have hL' : Lpsi L0 ψ0 ≤ maxUnram B L := by
    unfold maxUnram
    exact le_iSup (f := fun L' : unramSet B L => (L' : IntermediateField L (AlgebraicClosure L)))
      ⟨_, hmem⟩
  exact hL' (IntermediateField.subset_adjoin L _ ⟨x0, rfl⟩)

end EmbW

section Exists

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing B] [IsDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra A B]

/-- **(E) Existence of a pro-chart point** for a quotient `A → B` with kernel `P` whose localization is a DVR. -/
theorem exists_pullPt (hs : Function.Surjective (algebraMap A B)) (P : Ideal A) [P.IsPrime]
    (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0) [IsDiscreteValuationRing (Localization.AtPrime P)] :
    ∃ w : proChart A K A →+* proChart B L B, IsPullPt w := by
  haveI : IsDiscreteValuationRing (Localization.subalgebra.ofField K P.primeCompl
      P.primeCompl_le_nonZeroDivisors) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (IsLocalization.algEquiv P.primeCompl
      (Localization.AtPrime P) _)
  obtain ⟨ψ, hψ⟩ := exists_psi (K := K) (L := L) hs
  have hU : ∀ x, ψ x ∈ maxUnram B L := fun x =>
    psi_mem_maxUnram P hP (Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors)
      ψ hψ x
  exact ⟨wOf ψ hψ hU, isPullPt_wOf ψ hψ hU⟩

end Exists

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_Cont =====
section

/-!
# S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous

* `exists_open_res_eq_one`: for a finite unramified Galois level `L₀ ⊆ K_U` an open subgroup `V ⊆ π₁(B)` has
  `i_* σ|_{L₀} = 1` for `σ ∈ V` (witnesses `y_g` with `g • y_g - y_g ∉ Q₀` for `g ≠ 1`, `Q₀ = ker w ∩ O_{L₀}`,
  exist because the inertia at `Q₀` is trivial);
* `fixes_of_finiteDimensional`: hence for `E ⊆ K_U` finite over `K` some open `V` has `i_* V ⊆ Fix(E)`;
* **`continuous_iStar`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1 Lefschetz
open scoped Topology

section Cont

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

/-- For `E ⊆ K_U` finite over `K`, `i_*` maps an open subgroup of `π₁(B)` into `Fix(E)`. -/
theorem exists_open_le_fixing (E : IntermediateField K (maxUnram A K)) [FiniteDimensional K E] :
    ∃ V : Subgroup (Pi1 B L), IsOpen (V : Set (Pi1 B L)) ∧ ∀ σ ∈ V, iStar w hw σ ∈ E.fixingSubgroup := by
  classical
  let bE := Module.finBasis K E
  obtain ⟨L₀, hL, hle⟩ := exists_unramSet_of_finite A K
    (Finset.univ.image fun i => (((bE i : E) : maxUnram A K) : AlgebraicClosure K)) (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ((bE i : E) : maxUnram A K).2)
  have hLU : L₀ ≤ maxUnram A K := by
    unfold maxUnram
    exact le_iSup (f := fun L : unramSet A K => (L : IntermediateField K (AlgebraicClosure K))) ⟨L₀, hL⟩
  haveI : IsGalois K L₀ := hL.2.1
  obtain ⟨V, hVo, hV⟩ := exists_open_res_eq_one w hw hL hLU
  refine ⟨V, hVo, fun σ hσ => ?_⟩
  have hfix : ∀ i, iStar w hw σ ((bE i : E) : maxUnram A K) = ((bE i : E) : maxUnram A K) := by
    intro i
    have hmem : (((bE i : E) : maxUnram A K) : AlgebraicClosure K) ∈ L₀ :=
      hle (IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 (Finset.mem_image_of_mem
        (fun i => (((bE i : E) : maxUnram A K) : AlgebraicClosure K)) (Finset.mem_univ i))))
    have h := resPt_apply A K hLU (iStar w hw σ) ⟨_, hmem⟩
    rw [hV σ hσ, AlgEquiv.one_apply] at h
    have hinc : IntermediateField.inclusion hLU ⟨_, hmem⟩ = ((bE i : E) : maxUnram A K) := Subtype.ext rfl
    rw [hinc] at h
    exact Subtype.ext h.symm
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hsum := bE.sum_repr ⟨x, hx⟩
  have hx' : x = ∑ i, (bE.repr ⟨x, hx⟩ i) • ((bE i : E) : maxUnram A K) := by
    have h := congrArg (fun e : E => (e : maxUnram A K)) hsum
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    exact h.symm
  rw [hx', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hfix i]

/-- **`i_*` is continuous.** -/
theorem continuous_iStar : Continuous (iStar w hw) := by
  refine continuous_of_continuousAt_one (iStar w hw) ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff K (maxUnram A K) s).1 hs
  obtain ⟨V, hVo, hV⟩ := exists_open_le_fixing w hw E
  rw [Filter.mem_map]
  exact Filter.mem_of_superset (hVo.mem_nhds V.one_mem) fun σ hσ => hEs (hV σ hσ)

end Cont

end RamanujanPetersson.EtArithB3

end

end


