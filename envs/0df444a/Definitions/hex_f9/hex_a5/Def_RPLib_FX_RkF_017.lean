-- Prove2me | Definitions.hex_f9.hex_a5.Def_RPLib_FX_RkF_017
-- name    : RPLib_FX_RkF_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T00:15:55.932409+00:00
-- url     : https://prove2.me/theorems/f9a5d372-ce00-5502-acc8-0361465dac2e
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 017
-- statement:
--   File 017 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
--   * `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
--   * `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
--   * `S4.Def_RP_SpaceFill_A_CnDVR`: S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`
--   * `S4.Def_RP_SpaceFill_A_Points`: S4-SpaceFill-A, file Points: points of level `r` on `C_r` and their Frobenius elements
--   * `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
--   * `S4.Def_RP_EtArith_B3_Cont`: S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous
--   * `S4.Def_RP_SpaceFill_A_Cover`: S4-SpaceFill-A, file Cover: the two group-theoretic inputs of Jordan at level `r`
--   * `S4.Def_RP_SpaceFill_B_Cor7`: S4-SpaceFill-B, file Cor7: **Katz, Space filling curves, Lemma 6 case 2 and Cor. 7**
--   * `S4.Def_RP_RankinFamily_ChartF`: S4-RankinFamily, file ChartF: Frobenius points and the tower on the two charts of `C_r` (K10)
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_f6.hex_ec.Def_RPLib_FX_RkF_008
import Definitions.hex_b8.hex_f3.Def_RPLib_FX_RkF_011
import Definitions.hex_c0.hex_f5.Def_RPLib_FX_RkF_012
import Definitions.hex_3b.hex_a1.Def_RPLib_FX_RkF_013
import Definitions.hex_fd.hex_3d.Def_RPLib_FX_RkF_014

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 017

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
* `S4.Def_RP_EtArith_B3_EmbU`: S4-EtArith-B3 (E), step EmbU: the residue image of an unramified level is unramified
* `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
* `S4.Def_RP_SpaceFill_A_CnDVR`: S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`
* `S4.Def_RP_SpaceFill_A_Points`: S4-SpaceFill-A, file Points: points of level `r` on `C_r` and their Frobenius elements
* `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
* `S4.Def_RP_EtArith_B3_Cont`: S4-EtArith-B3 (a), step Cont: `i_* : π₁(C) → π₁(A)` is continuous
* `S4.Def_RP_SpaceFill_A_Cover`: S4-SpaceFill-A, file Cover: the two group-theoretic inputs of Jordan at level `r`
* `S4.Def_RP_SpaceFill_B_Cor7`: S4-SpaceFill-B, file Cor7: **Katz, Space filling curves, Lemma 6 case 2 and Cor. 7**
* `S4.Def_RP_RankinFamily_ChartF`: S4-RankinFamily, file ChartF: Frobenius points and the tower on the two charts of `C_r` (K10)
-/

set_option autoImplicit false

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

-- ===== S4.Def_RP_SpaceFill_A_CnDVR =====
section

/-!
# S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`

* `isDVR_FCn`: `𝔽_q[x,y]_(FCn)` is a DVR (`n ≥ 1`), via Mathlib's `IsDiscreteValuationRing.TFAE`
  (principal maximal ideal);
* `exists_wC`, `wC`, `hwC`: a pro-chart pull point `w_C : O(A²)^∼ → O(C_n)^∼` (B3 `exists_pullPt`).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB1 EtArithB3 FibBoundB Polynomial

section DVR

variable (Fq : Type) [Field Fq] [Fintype Fq]

/-- A pull point `w_C` for `𝔽_q[x,y] → B_n` exists (`n ≥ 1`). -/
theorem exists_wC {n : ℕ} (hn : 0 < n) :
    ∃ w : proChart Fq[X][X] (F2 Fq) Fq[X][X] →+* proChart (BCn Fq n) (LCn Fq n) (BCn Fq n),
      IsPullPt w := by
  haveI := isDVR_FCn Fq hn
  exact exists_pullPt (by rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective)
    (Ideal.span {FCn Fq n}) (fun a => by rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem])
  -- from Def_RP_EtArith_B3_EmbW.lean

/-- The chosen pull point of `C_n`. -/
def wC {n : ℕ} (hn : 0 < n) :
    proChart Fq[X][X] (F2 Fq) Fq[X][X] →+* proChart (BCn Fq n) (LCn Fq n) (BCn Fq n) :=
  (exists_wC Fq hn).choose

theorem hwC {n : ℕ} (hn : 0 < n) : IsPullPt (wC Fq hn) := (exists_wC Fq hn).choose_spec

end DVR

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_Points =====
section

/-!
# S4-SpaceFill-A, file Points: points of level `r` on `C_r` and their Frobenius elements

* `charP_BCn`, `charP_LCn`;
* `map_FCn_of_fix`: a point of `A²` of level `r` lies on `C_r` (`A²(𝔽_(q^r)) ⊂ C_r`);
* `exists_frob_on_Cn`: its lift to `C_r` has a degree-`fr (e * r)` Frobenius element (Lefschetz
  `exists_isFrobPt`, normality from `isIntegrallyClosed_BCn`);
* `pt00`, `exists_frob_deg1`, **`isFrobLift_deg1`**: the image under `i_*` of a Frobenius element at the
  `𝔽_q`-point `(0,0)` of `C_r` is a Frobenius lift of `A²`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB1 EtArithB3 Lefschetz Polynomial

section Points

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : FrobFam Ω p)

include Fr in
/-- **`i_*` of a degree-one Frobenius element of `C_r` is a Frobenius lift of `A²`.** -/
theorem isFrobLift_deg1 (ι : Fq →+* Ω) (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
    {r : ℕ} (hr : 0 < r) :
    ∃ F₀ : Pi1 (BCn Fq r) (LCn Fq r),
      IsFrobLift Fq[X][X] (F2 Fq) (Fintype.card Fq) (iStar (wC Fq hr) (hwC Fq hr) F₀) := by
  obtain ⟨F₀, hF₀⟩ := exists_frob_deg1 Fr ι hq he hr
  refine ⟨F₀, ?_⟩
  haveI := charP_F2 Fq p
  -- from Def_RP_EtArith_B1_InstA2.lean
  have h := isFrobPt_iStar (wC Fq hr) (hwC Fq hr) (Fr.fr e) _ hF₀
  rw [hq]
  exact isFrobLift_of_isFrobPt he Fr h

end Points

end RamanujanPetersson.SpaceFillA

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

-- `locSub` from Def_RP_FibBound_B_Loc.lean, `slopeHom` from Def_RP_FibBound_B_Slope.lean

  -- pattern from Def_RP_EtArith_B3_EmbW.lean (`exists_pullPt`)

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

-- ===== S4.Def_RP_SpaceFill_A_Cover =====
section

/-!
# S4-SpaceFill-A, file Cover: the two group-theoretic inputs of Jordan at level `r`

* `conj_iStar_of_frob`: a Frobenius element `E` of `A²` at a point of level `r` is `ρ.range`-conjugate
  (under `ρ`) to `ρ(i_* F')` for a Frobenius element `F'` of `C_r` at the lifted point;
* **`cover_step`**: under `ChebAt` every `t ∈ T` is `Γ`-conjugate into `H_r = ρ i_*(π₁^geo(C_r))`.
  Compare with the Frobenius `F₁` over `t = 1`; `F₁⁻¹ F'` lies in `π₁^geo(C_r)`;
* **`range_decomp`**: `Γ = T · H_f` with `H_f = ρ i_*(π₁(C_r))`, using the degree-one Frobenius lift
  `i_* F₀` and `exists_geo_zpow_of_mem_range`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB1 EtArithB3 Lefschetz FibBoundB Polynomial

section Cover

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : FrobFam Ω p)

theorem conj_iStar_of_frob (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
    {Gf : Type} [Group Gf] (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq))))
    {r : ℕ} (hr : 0 < r) (u : Fq[X][X] →+* Ω) (hu : ∀ a, Fr.fr (e * r) (u a) = u a)
    {E : Pi1 Fq[X][X] (F2 Fq)} (hE : IsFrobPt Fq[X][X] (F2 Fq) (Fr.fr (e * r)) u E) :
    ∃ (u' : BCn Fq r →+* Ω) (F' : Pi1 (BCn Fq r) (LCn Fq r)),
      IsFrobPt (BCn Fq r) (LCn Fq r) (Fr.fr (e * r)) u' F' ∧
        ∃ g ∈ ρ.range, g * ρ E * g⁻¹ = ρ (iStar (wC Fq hr) (hwC Fq hr) F') := by
  obtain ⟨F', hF'⟩ := exists_frob_on_Cn Fr hq he hr u hu
  refine ⟨_, F', hF', ?_⟩
  have hA := isFrobPt_iStar (wC Fq hr) (hwC Fq hr) (Fr.fr (e * r)) _ hF'
  rw [liftB_comp] at hA
  have hfin : (Set.range u).Finite := Fr.finite_range_of_fix (Nat.mul_pos he hr) hu
  have hker : IsOpen (ρ.rangeRestrict.ker : Set (Pi1 Fq[X][X] (F2 Fq))) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact hρ
  obtain ⟨g, hg⟩ := isConj_iff.1 (isConj_of_isFrobPt ρ.rangeRestrict hker (Fr.fr (e * r)) u hfin hE hA)
  refine ⟨g, g.2, ?_⟩
  have h := congrArg Subtype.val hg
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, MonoidHom.coe_rangeRestrict] using h

/-- **Cover**: every element of `T` is `Γ`-conjugate into `H_r`. -/
theorem cover_step (hq : Fintype.card Fq = p ^ e) (he : 0 < e) {Gf : Type}
    [Group Gf] (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq))))
    {r : ℕ} (hr : 0 < r) (hc : ChebAt p e Fq Fr ρ r) :
    ∀ t ∈ (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map ρ, ∃ γ ∈ ρ.range,
      γ * t * γ⁻¹ ∈ (pi1geo (BCn Fq r) (LCn Fq r) (p ^ e)).map (ρ.comp (iStar (wC Fq hr) (hwC Fq hr))) := by
  obtain ⟨u1, E1, hu1, hE1, hρE1⟩ := hc 1 (Subgroup.one_mem _)
  obtain ⟨u1', F1, hF1, g1, -, hg1⟩ := conj_iStar_of_frob Fr hq he ρ hρ hr u1 hu1 hE1
  have hI1 : ρ (iStar (wC Fq hr) (hwC Fq hr) F1) = 1 := by
    rw [← hg1, hρE1, mul_one, mul_inv_cancel]
  intro t ht
  obtain ⟨u, E, hu, hE, hct⟩ := hc t ht
  obtain ⟨u', F', hF', g, hgR, hg⟩ := conj_iStar_of_frob Fr hq he ρ hρ hr u hu hE
  have := charP_LCn Fq p r
  have hmem : F1⁻¹ * F' ∈ pi1geo (BCn Fq r) (LCn Fq r) (p ^ e) :=
    inv_mul_mem_pi1geo_of_isFrobPt he Fr hF1 hF'
  refine ⟨g, hgR, F1⁻¹ * F', hmem, ?_⟩
  simp only [MonoidHom.comp_apply, map_mul, map_inv, hI1, inv_one, one_mul]
  rw [← hg, hct]

include Fr in
/-- **`Γ = T · H_f`.** -/
theorem range_decomp (ι : Fq →+* Ω) (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
    {Gf : Type} [Group Gf] (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf)
    (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq)))) {r : ℕ} (hr : 0 < r) {γ : Gf} (hγ : γ ∈ ρ.range) :
    ∃ τ ∈ (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map ρ,
      ∃ h ∈ (ρ.comp (iStar (wC Fq hr) (hwC Fq hr))).range, γ = τ * h := by
  obtain ⟨F₀, hφ⟩ := isFrobLift_deg1 Fr ι he hq hr
  obtain ⟨g, hg, k, rfl⟩ := exists_geo_zpow_of_mem_range Fq ρ hρ hφ hγ
  rw [hq] at hg
  exact ⟨ρ g, ⟨g, hg, rfl⟩, ρ (iStar (wC Fq hr) (hwC Fq hr) F₀) ^ k,
    ⟨F₀ ^ k, by rw [MonoidHom.comp_apply, map_zpow, map_zpow]⟩, rfl⟩

end Cover

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_B_Cor7 =====
section

/-!
# S4-SpaceFill-B, file Cor7: **Katz, Space filling curves, Lemma 6 case 2 and Cor. 7**

For a lisse `O`-sheaf `F` on `A²` over `𝔽_q` (a `RepTower T (Pi1 𝔽_q[x][y] (F2 𝔽_q)) d`, `PinkTower T l`) and
`F|C_r = resCn F hr`, its pullback along `i : C_r → A²`, `C_r : y^(q^r) - y = x (x^(q^r) - x)`:
there are `r0` and `N > 0` such that for every `r ≥ r0` with `N ∣ r`
* `spaceFill_geo_eq_tower`: `F|C_r` and `F` have the same geometric monodromy group in `GL_d(O)`;
* `Ggeom_resCn`: the same Zariski closures `Ggeom` in `GL_d(E)`, for every field `E` over `O`;
* `katz_cor7`: if moreover `F(π₁(A²)) ⊆ Ggeom(F)` then `F|C_r(π₁(C_r)) ⊆ Ggeom(F|C_r)`.
"`r` large and divisible" is Gabber's correction to the statement of 1999.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped MatrixGroups

noncomputable section

namespace RamanujanPetersson.SpaceFillB

open RamanujanPetersson Lefschetz SpaceFillA GalCover CurveCoh EtArithB1 EtArithB3 FibBoundB AlgGrpA Polynomial

section Geo

end Geo

section Cn

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
  {O : Type} [CommRing O] {T : CoeffTower O} {l d : ℕ}

/-- `F|C_r`: the pullback of a lisse `O`-sheaf on `A²` to the space-filling curve `C_r`. -/
def resCn (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) {r : ℕ} (hr : 0 < r) : RepTower T (Pi1 (BCn Fq r) (LCn Fq r)) d :=
  compTower F (iStar (wC Fq hr) (hwC Fq hr)) (continuous_iStar (wC Fq hr) (hwC Fq hr))

theorem towerGL_resCn (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) {r : ℕ} (hr : 0 < r) :
    towerGL (resCn F hr) = (towerGL F).comp (iStar (wC Fq hr) (hwC Fq hr)) :=
  towerGL_compTower F _ _

/-- The same image of `π₁^geo` in `GL_d(O)` gives the same image at every level and the same `Ggeom`. -/
theorem Ggeom_eq_of_map_eq (E : Type*) [Field E] [Algebra O E] (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) {q r : ℕ}
    {hr : 0 < r} (h : (pi1geo (BCn Fq r) (LCn Fq r) q).map (towerGL (resCn F hr)) =
      (pi1geo Fq[X][X] (F2 Fq) q).map (towerGL F)) : Ggeom E (resCn F hr) q = Ggeom E F q := by
  rw [Ggeom, Ggeom, h]

end Cn

end RamanujanPetersson.SpaceFillB

end


end

-- ===== S4.Def_RP_RankinFamily_ChartF =====
section

/-!
# S4-RankinFamily, file ChartF: Frobenius points and the tower on the two charts of `C_r` (K10)

* `pi1Congr_symm_apply'`: `(pi1Congr h).symm σ = pi1Congr h.symm σ`;
* `isFrobPt_toBCn` / `isFrobPt_toRfin`: Frobenius points move between the charts `B_r` and `Rfin 𝔽_q L_r` along
  `eRfin` and `cgC`;
* `resC F`: `F` restricted to `C_r` on the chart `Rfin 𝔽_q L_r` (`F0inf_resC`);
* `map_glΩ_resC`, `map_glΩ_eq_of_map_towerGL_eq`: the geometric monodromy images agree.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh Lefschetz SpaceFillA SpaceFillB EtArithB1 EtArithB3 EtArithC2

section Congr

end Congr

section Tower

end Tower

variable (Fq : Type) [Field Fq] [Fintype Fq] (r : ℕ) [hr : Fact (0 < r)]

section Res

variable {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}

/-- `F` restricted to `C_r`, on the chart `Rfin 𝔽_q L_r`. -/
def resC (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) : RepTower T (Pi1 (Rfin Fq (LCn Fq r)) (LCn Fq r)) d :=
  compTower (resCn F hr.out) (cgC Fq r).symm.toMulEquiv.toMonoidHom (continuous_cgCm Fq r)

theorem F0inf_resC' (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) (τ : Pi1 (Rfin Fq (LCn Fq r)) (LCn Fq r)) :
    F0inf (resC Fq r F) τ = F0inf (resCn F hr.out) ((cgC Fq r).symm τ) := by
  rw [resC, F0inf_compTower, cgCm_apply]

theorem F0inf_resC (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) (τ : Pi1 (Rfin Fq (LCn Fq r)) (LCn Fq r)) :
    F0inf (resC Fq r F) τ = F0inf F (iStar (wC Fq hr.out) (hwC Fq hr.out) ((cgC Fq r).symm τ)) := by
  rw [F0inf_resC', resCn, F0inf_compTower]

theorem F0inf_resC_cgC (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) (F' : Pi1 (BCn Fq r) (LCn Fq r)) :
    F0inf (resC Fq r F) (cgC Fq r F') = F0inf F (iStar (wC Fq hr.out) (hwC Fq hr.out) F') := by
  rw [F0inf_resC, ContinuousMulEquiv.symm_apply_apply]

theorem glΩ_resC (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) (Ω : Type) [Field Ω] [Algebra O Ω]
    (τ : Pi1 (Rfin Fq (LCn Fq r)) (LCn Fq r)) :
    glΩ (resC Fq r F) Ω τ = glΩ (resCn F hr.out) Ω ((cgC Fq r).symm τ) :=
  Units.ext (by rw [glΩ_val, glΩ_val, F0inf_resC'])

/-- The geometric monodromy of `resC F` is that of `F` on the chart `B_r`. -/
theorem map_glΩ_resC (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) (Ω : Type) [Field Ω] [Algebra O Ω] (q : ℕ) :
    (pi1geo (Rfin Fq (LCn Fq r)) (LCn Fq r) q).map (glΩ (resC Fq r F) Ω) =
      (pi1geo (BCn Fq r) (LCn Fq r) q).map (glΩ (resCn F hr.out) Ω) := by
  ext x
  rw [Subgroup.mem_map, Subgroup.mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨(cgC Fq r).symm τ, ?_, (glΩ_resC Fq r F Ω τ).symm⟩
    rw [← pi1Congr_mem_pi1geo_iff (maxUnram_BCn_eq Fq r), ← cgC_apply', ContinuousMulEquiv.apply_symm_apply]
    exact hτ
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨cgC Fq r σ, ?_, ?_⟩
    · rw [cgC_apply']
      exact (pi1Congr_mem_pi1geo_iff _ q σ).2 hσ
    · rw [glΩ_resC, ContinuousMulEquiv.symm_apply_apply]

end Res

end

end RankinFamily
end RamanujanPetersson


end


