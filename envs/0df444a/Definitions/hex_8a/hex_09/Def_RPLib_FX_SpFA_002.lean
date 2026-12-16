-- Prove2me | Definitions.hex_8a.hex_09.Def_RPLib_FX_SpFA_002
-- name    : RPLib_FX_SpFA_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T18:26:42.446235+00:00
-- url     : https://prove2.me/theorems/8a09ba77-e3aa-56a0-8625-63620430194d
-- title:
--   Space-filling curves over finite fields, library file 002
-- statement:
--   File 002 of the library for space-filling curves over finite fields: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_PtExt`: S4-Lefschetz, L5b (part 1): points extend along integral extensions
--   * `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
--   * `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
--   * `S4.Def_RP_SpaceFill_A_ChebP`: S4-SpaceFill-A, file ChebP: from finite-field points to Frobenius elements of `π₁(A¹)`
--   * `S4.Def_RP_SpaceFill_A_Norm`: S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`
--   * `S4.Def_RP_SpaceFill_A_Frob`: S4-SpaceFill-A, file Frob: families of `p^m`-power Frobenius maps
--   * `S4.Def_RP_SpaceFill_A_ChebA1`: S4-SpaceFill-A, file ChebA1: **Chebotarev on `A¹` over a finite field**
--   * `S4.Def_RP_SpaceFill_A_ChebA2`: S4-SpaceFill-A, file ChebA2: **Chebotarev on `A²` over a finite field**
--   * `S4.Def_RP_SpaceFill_A_CnPoly`: S4-SpaceFill-A, file CnPoly: the curves `C_n : y^Q - y = x (x^Q - x)`, `Q = q^n`
--   * `S4.Def_RP_SpaceFill_A_CnPsi`: S4-SpaceFill-A, file CnPsi: the weighted substitution `x ↦ x t^Q`, `y ↦ y t^(Q+1)`
--   * `S4.Def_RP_SpaceFill_A_CnIrr`: S4-SpaceFill-A, file CnIrr: `C_n` is (geometrically) irreducible; its coordinate ring
--   * `S4.Def_RP_SpaceFill_A_CnDVR`: S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`
--   * `S4.Def_RP_SpaceFill_A_CnDeriv`: S4-SpaceFill-A, file CnDeriv: the curve equation is separable in `y`, and `𝔽_q[x] → B_n` is injective
--   * `S4.Def_RP_SpaceFill_A_NormGen`: S4-SpaceFill-A, file NormGen: a monogenic extension with derivative `-1` is integrally closed
--   * `S4.Def_RP_SpaceFill_A_CnNormal`: S4-SpaceFill-A, file CnNormal: **`C_n` is normal** (`cnNormal : CnNormalStmt Fq`)
--   * `S4.Def_RP_SpaceFill_A_Const`: S4-SpaceFill-A, file Const: Frobenius elements at points act as powers on constants
--   * `S4.Def_RP_SpaceFill_A_Points`: S4-SpaceFill-A, file Points: points of level `r` on `C_r` and their Frobenius elements
--   * `S4.Def_RP_SpaceFill_A_Dense`: S4-SpaceFill-A, file Dense: every element of a finite quotient is `ρ(geo) · ρ(φ)^k`
--   * `S4.Def_RP_SpaceFill_A_Cover`: S4-SpaceFill-A, file Cover: the two group-theoretic inputs of Jordan at level `r`
--   * `S4.Def_RP_SpaceFill_A_Lemma6`: S4-SpaceFill-A, file Lemma6: **Katz's Lemma 6, case 1** (space-filling curves, finite level)
--
--   **Formalization note.** One file of a library formalizing a theorem of Katz on space-filling curves over a finite field $\mathbb F_q$: for a homomorphism $\rho$ with open kernel from $\pi_1(\mathbb A^2)$ to a finite group, and for all large and sufficiently divisible $r$, the curve $C_r : y^{q^r} - y = x (x^{q^r} - x)$ in the affine plane has the same geometric monodromy group as the plane (`spaceFill_geo_eq`), together with Chebotarev's density theorem for $\mathbb A^2$ (`chebA2`) on which it rests. `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` is the Galois group of the maximal subextension of an algebraic closure of `K` that is unramified over `A`, and `pi1geo A K p` is its subgroup fixing the elements algebraic over the prime field. The coordinate ring of $C_r$ is `BCn Fq r` with fraction field `LCn Fq r`; it is proved to be an integrally closed domain. Chebotarev's theorem on the affine line is proved from the Stepanov-Bombieri point counts for twisted Frobenius maps on curves, and carried to the plane along a line with the same geometric monodromy. It builds on the fundamental group libraries `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_FibB_*` and on the function field libraries `RPLib_S3_Places*`, `RPLib_S3_RR*`, `RPLib_S3_SB*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624, and Corrections, Math. Res. Lett. 8 (2001), 689-691; E. Bombieri, Counting points on curves over finite fields (d'après S. A. Stepanov), Séminaire Bourbaki 430 (1973); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_ff.hex_37.Def_RPLib_FX_FibB_007
import Definitions.hex_84.hex_46.Def_RPLib_FX_SpFA_001

/-!
# Space-filling curves over finite fields, library file 002

Declarations of the formalization of Katz's theorem on space-filling curves over a finite field Fq: for a
homomorphism from pi_1(A^2) with open kernel to a finite group and for r large and divisible, the curve
C_r : y^(q^r) - y = x (x^(q^r) - x) has the same geometric monodromy group as the plane (spaceFill_geo_eq), and
Chebotarev's density theorem for A^2 (chebA2): point counts for twisted Frobenius maps on curves
(Stepanov-Bombieri), Chebotarev on the affine line, the irreducibility and normality of C_r and its
fundamental group, re-hosted declaration by declaration from the library modules below, on top of the
libraries RPLib_FX_FibB_*, RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB3_* and RPLib_S3_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_PtExt`: S4-Lefschetz, L5b (part 1): points extend along integral extensions
* `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
* `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
* `S4.Def_RP_SpaceFill_A_ChebP`: S4-SpaceFill-A, file ChebP: from finite-field points to Frobenius elements of `π₁(A¹)`
* `S4.Def_RP_SpaceFill_A_Norm`: S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`
* `S4.Def_RP_SpaceFill_A_Frob`: S4-SpaceFill-A, file Frob: families of `p^m`-power Frobenius maps
* `S4.Def_RP_SpaceFill_A_ChebA1`: S4-SpaceFill-A, file ChebA1: **Chebotarev on `A¹` over a finite field**
* `S4.Def_RP_SpaceFill_A_ChebA2`: S4-SpaceFill-A, file ChebA2: **Chebotarev on `A²` over a finite field**
* `S4.Def_RP_SpaceFill_A_CnPoly`: S4-SpaceFill-A, file CnPoly: the curves `C_n : y^Q - y = x (x^Q - x)`, `Q = q^n`
* `S4.Def_RP_SpaceFill_A_CnPsi`: S4-SpaceFill-A, file CnPsi: the weighted substitution `x ↦ x t^Q`, `y ↦ y t^(Q+1)`
* `S4.Def_RP_SpaceFill_A_CnIrr`: S4-SpaceFill-A, file CnIrr: `C_n` is (geometrically) irreducible; its coordinate ring
* `S4.Def_RP_SpaceFill_A_CnDVR`: S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`
* `S4.Def_RP_SpaceFill_A_CnDeriv`: S4-SpaceFill-A, file CnDeriv: the curve equation is separable in `y`, and `𝔽_q[x] → B_n` is injective
* `S4.Def_RP_SpaceFill_A_NormGen`: S4-SpaceFill-A, file NormGen: a monogenic extension with derivative `-1` is integrally closed
* `S4.Def_RP_SpaceFill_A_CnNormal`: S4-SpaceFill-A, file CnNormal: **`C_n` is normal** (`cnNormal : CnNormalStmt Fq`)
* `S4.Def_RP_SpaceFill_A_Const`: S4-SpaceFill-A, file Const: Frobenius elements at points act as powers on constants
* `S4.Def_RP_SpaceFill_A_Points`: S4-SpaceFill-A, file Points: points of level `r` on `C_r` and their Frobenius elements
* `S4.Def_RP_SpaceFill_A_Dense`: S4-SpaceFill-A, file Dense: every element of a finite quotient is `ρ(geo) · ρ(φ)^k`
* `S4.Def_RP_SpaceFill_A_Cover`: S4-SpaceFill-A, file Cover: the two group-theoretic inputs of Jordan at level `r`
* `S4.Def_RP_SpaceFill_A_Lemma6`: S4-SpaceFill-A, file Lemma6: **Katz's Lemma 6, case 1** (space-filling curves, finite level)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_PtExt =====
section

/-!
# S4-Lefschetz, L5b (part 1): points extend along integral extensions

`exists_hom_extend`: for an injective integral `C → B` and an algebraically closed field `Ω`, every ring hom
`v : C → Ω` extends to `w : B → Ω` (lying over + `IsAlgClosed.lift` on the residue rings).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtExt

/-- **Extension of points** along an injective integral extension, into an algebraically closed field. -/
theorem exists_hom_extend {C B Ω : Type} [CommRing C] [CommRing B] [Algebra C B] [Algebra.IsIntegral C B]
    [FaithfulSMul C B] [Field Ω] [IsAlgClosed Ω] (v : C →+* Ω) :
    ∃ w : B →+* Ω, w.comp (algebraMap C B) = v := by
  classical
  have hP : (RingHom.ker v).IsPrime := RingHom.ker_isPrime v
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker v) (⊥ : Ideal B)
    (Ideal.comap_bot_le_of_injective _ (FaithfulSMul.algebraMap_injective C B))
  have : Q.LiesOver (RingHom.ker v) := ⟨hQP.symm⟩
  have : IsDomain (C ⧸ RingHom.ker v) := Ideal.Quotient.isDomain _
  have : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain _
  let vb : C ⧸ RingHom.ker v →+* Ω := Ideal.Quotient.lift _ v fun c hc => RingHom.mem_ker.1 hc
  have hvb : Function.Injective vb := by
    refine (injective_iff_map_eq_zero vb).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 hx)
  letI : Algebra (C ⧸ RingHom.ker v) Ω := vb.toAlgebra
  have : Module.IsTorsionFree (C ⧸ RingHom.ker v) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hvb
  have hinj : Function.Injective (algebraMap (C ⧸ RingHom.ker v) (B ⧸ Q)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk Q (algebraMap C B c) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [← hQP]
    exact hx
  have : Module.IsTorsionFree (C ⧸ RingHom.ker v) (B ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Algebra.IsIntegral (C ⧸ RingHom.ker v) (B ⧸ Q) := inferInstance
  have : Algebra.IsAlgebraic (C ⧸ RingHom.ker v) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let ψ : (B ⧸ Q) →ₐ[C ⧸ RingHom.ker v] Ω := IsAlgClosed.lift
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun c => ?_⟩
  show ψ (algebraMap (C ⧸ RingHom.ker v) (B ⧸ Q) (Ideal.Quotient.mk _ c)) = v c
  rw [ψ.commutes]
  rfl

end PtExt

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtPro =====
section

/-!
# S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)

* `finite_setOf_pow_eq`, `finite_quot_ker`: points with values in a finite set have finite residue rings.
* `resPt`, `jPt`: restriction `π₁(U) → Gal(L/K)` and the inclusion `O_L → O_{K_U}` (the pro-chart over `A`) for a
  finite unramified Galois level `L`, with `resPt_surjective`, `jPt_smul`.
* `exists_frob_pro`: for a point `w` of the pro-chart with `Fr ∘ w = w` on `A` (finite image), some `F ∈ π₁(U)` has
  `w ∘ F = Fr ∘ w` (finite levels by `hom_smul_trans`, then compactness of `π₁(U)`).
* `IsFrobPt Fr u F` and `exists_isFrobPt`: every point `u` of `A` has a Frobenius element.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtProGen

/-- The solutions of `z ^ Q = z` in a field form a finite set. -/
theorem finite_setOf_pow_eq {F : Type} [Field F] {Q : ℕ} (hQ : 1 < Q) : {z : F | z ^ Q = z}.Finite := by
  classical
  have hne : (X ^ Q - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hQ
  refine (((X ^ Q - X : F[X]).roots.toFinset : Set F).toFinite).subset fun z hz => ?_
  have hz' : z ^ Q = z := hz
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X, hz', sub_self]

/-- A set stable under right multiplication by an open subgroup is closed. -/
theorem isClosed_of_mul_mem {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (U : Subgroup P)
    (hU : IsOpen (U : Set P)) (T : Set P) (hT : ∀ σ ∈ T, ∀ s ∈ U, σ * s ∈ T) : IsClosed T := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun σ hσ => ?_)
  refine ⟨(fun s => σ * s) '' U, ?_, isOpenMap_mul_left σ _ hU, ⟨1, U.one_mem, mul_one σ⟩⟩
  rintro _ ⟨s, hs, rfl⟩ hsT
  apply hσ
  have := hT _ hsT _ (U.inv_mem hs)
  rwa [mul_inv_cancel_right] at this

end PtProGen

section PtPro

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **Frobenius elements exist** at points of the pro-chart (finite levels, then compactness of `π₁(U)`). -/
theorem exists_frob_pro {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (w : proChart A K A →+* Ω)
    (hFr : ∀ a : A, Fr (w (algebraMap A _ a)) = w (algebraMap A _ a))
    (hfin : (Set.range (w.comp (algebraMap A (proChart A K A)))).Finite) :
    ∃ F : Pi1 A K, ∀ b, w (F • b) = Fr (w b) := by
  classical
  let t : proChart A K A → Set (Pi1 A K) := fun b => {σ | w (σ • b) = Fr (w b)}
  have hcl : ∀ b, IsClosed (t b) := by
    intro b
    refine isClosed_of_mul_mem (fixElt A K (b : maxUnram A K)) (fixElt_isOpen A K _) _ fun σ hσ s hs => ?_
    have hsb : s • b = b := Subtype.ext hs
    show w ((σ * s) • b) = Fr (w b)
    rw [mul_smul, hsb]
    exact hσ
  have hst : ∀ S : Finset (proChart A K A), (Set.univ ∩ ⋂ b ∈ S, t b).Nonempty := by
    intro S
    obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite A K
      (S.image fun b : proChart A K A => ((b : maxUnram A K) : AlgebraicClosure K)) (fun x hx => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
        exact (b : maxUnram A K).2)
    have hLU : L ≤ maxUnram A K := by
      unfold maxUnram
      exact le_iSup (f := fun L : unramSet A K => (L : IntermediateField K (AlgebraicClosure K))) ⟨L, hL⟩
    haveI := hL.1
    haveI := hL.2.1
    haveI : IsFractionRing (integralClosure A L) L :=
      integralClosure.isFractionRing_of_finite_extension (A := A) K L
    haveI : IsGaloisGroup (L ≃ₐ[K] L) A (integralClosure A L) :=
      IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) A (integralClosure A L) K L
    haveI : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A K L (integralClosure A L)
    let w' : integralClosure A L →+* Ω := w.comp (jPt A K hLU)
    have hww : w'.comp (algebraMap A _) = (Fr.comp w').comp (algebraMap A _) := RingHom.ext fun a => by
      show w (jPt A K hLU (algebraMap A _ a)) = Fr (w (jPt A K hLU (algebraMap A _ a)))
      rw [jPt_algebraMap, hFr]
    haveI : Finite (integralClosure A L ⧸ RingHom.ker (Fr.comp w')) := finite_quot_ker _ (by
      refine hfin.subset ?_
      rintro _ ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      show w (algebraMap A _ a) = Fr (w (jPt A K hLU (algebraMap A _ a)))
      rw [jPt_algebraMap, hFr])
    obtain ⟨g, hg⟩ := hom_smul_trans (A := A) (G := L ≃ₐ[K] L) w' (Fr.comp w') hww
    obtain ⟨F, rfl⟩ := resPt_surjective A K hLU g
    refine ⟨F, Set.mem_univ _, Set.mem_iInter₂.2 fun b hb => ?_⟩
    have hbL : ((b : maxUnram A K) : AlgebraicClosure K) ∈ L :=
      hle (IntermediateField.subset_adjoin K _ (Finset.mem_coe.2
        (Finset.mem_image_of_mem (fun b : proChart A K A => ((b : maxUnram A K) : AlgebraicClosure K)) hb)))
    have hint : IsIntegral A (⟨((b : maxUnram A K) : AlgebraicClosure K), hbL⟩ : L) := by
      have h1 : ((IntermediateField.inclusion hLU).restrictScalars A)
          (⟨((b : maxUnram A K) : AlgebraicClosure K), hbL⟩ : L) = (b : maxUnram A K) := Subtype.ext rfl
      have h2 : IsIntegral A (((IntermediateField.inclusion hLU).restrictScalars A)
          (⟨((b : maxUnram A K) : AlgebraicClosure K), hbL⟩ : L)) := by
        rw [h1]
        exact b.2
      exact (isIntegral_algHom_iff ((IntermediateField.inclusion hLU).restrictScalars A)
        (IntermediateField.inclusion hLU).toRingHom.injective).1 h2
    have hbb : b = jPt A K hLU ⟨⟨((b : maxUnram A K) : AlgebraicClosure K), hbL⟩, hint⟩ :=
      Subtype.ext (Subtype.ext rfl)
    show w (F • b) = Fr (w b)
    rw [hbb, ← jPt_smul]
    exact (hg _).symm
  obtain ⟨F, -, hF⟩ := isCompact_univ.inter_iInter_nonempty t hcl hst
  exact ⟨F, fun b => Set.mem_iInter.1 hF b⟩

/-- **Every point has a Frobenius element.** -/
theorem exists_isFrobPt {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω) (u : A →+* Ω)
    (hu : ∀ a, Fr (u a) = u a) (hfin : (Set.range u).Finite) : ∃ F : Pi1 A K, IsFrobPt A K Fr u F := by
  haveI := faithfulSMul_proChart A K
  obtain ⟨w, hw⟩ := exists_hom_extend (B := proChart A K A) u
  have hwa : ∀ a, w (algebraMap A _ a) = u a := fun a => RingHom.congr_fun hw a
  obtain ⟨F, hF⟩ := exists_frob_pro A K Fr w (fun a => by rw [hwa, hu]) (by rw [hw]; exact hfin)
  exact ⟨F, w, hw, hF⟩

end PtPro

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B3_Frob =====
section

/-!
# S4-EtArith-B3 (b) FROB and the geometric part

`B` a quotient of `A` (`algebraMap A B` onto), `w : O_A → O_B` with `IsPullPt w`, `i_* = iStar w hw`.
* **`isFrobAt_iStar`**: a Frobenius `F` at `M' ⊂ O_B` over `m ⊂ B` goes to the Frobenius at `w⁻¹ M'` over
  `m ∩ A` (`#(A/(m ∩ A)) = #(B/m)`, `card_quot_comap`);
* **`isConj_iStar_of_isFrobAt`**: every Frobenius of `π₁(A)` at a prime over `m ∩ A` is conjugate to `i_* F`;
* `isFrobPt_iStar`: the same for `Lefschetz.IsFrobPt` (points `u : B → Ω` pull back to `u ∘ (A → B)`);
* **`iStar_mem_pi1geo`**: `i_*(π₁geo(C)) ⊆ π₁geo(A)` (`q = p^e`, `e > 0`, `char K = p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1 Lefschetz

section Frob

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

/-- **`i_*(π₁geo(C)) ⊆ π₁geo(A)`**: a constant `x` of `K_U` and `y = i_* σ x` have `w`-images equal, and
`d = y - x` has `d ^ (q ^ n) = d`, so `d ≠ 0` would make `w d` a unit. -/
theorem iStar_mem_pi1geo {p e : ℕ} [hp : Fact p.Prime] [CharP K p] (he : 0 < e) {σ : Pi1 B L}
    (hσ : σ ∈ pi1geo B L (p ^ e)) : iStar w hw σ ∈ pi1geo A K (p ^ e) := by
  rw [mem_pi1geo]
  intro x hx
  obtain ⟨n, hn, hxn⟩ := hx
  haveI : CharP (maxUnram A K) p := charP_of_injective_algebraMap (algebraMap K (maxUnram A K)).injective p
  set N : ℕ := (p ^ e) ^ n with hN
  have hN1 : 1 < N := Nat.one_lt_pow hn.ne' (Nat.one_lt_pow he.ne' hp.out.one_lt)
  have hxi : IsIntegral A x := by
    refine ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_X, hxn, sub_self]
  let b : proChart A K A := ⟨x, hxi⟩
  have hbN : b ^ N = b := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hxn)
  have hwb : w (iStar w hw σ • b) = w b := by
    rw [iStar_spec]
    apply Subtype.ext
    show σ ((w b : proChart B L B) : maxUnram B L) = (w b : maxUnram B L)
    apply hσ
    refine ⟨n, hn, ?_⟩
    show ((w b : proChart B L B) : maxUnram B L) ^ N = (w b : maxUnram B L)
    rw [← SubmonoidClass.coe_pow, ← map_pow, hbN]
  by_contra hne
  set d : maxUnram A K := iStar w hw σ x - x with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hNp : N = p ^ (e * n) := by rw [hN, ← pow_mul]
  have hdN : d ^ N = d := by
    rw [hd, hNp, sub_pow_char_pow, ← hNp, ← map_pow, hxn]
  have hd1 : d ^ (N - 1) = 1 := by
    have h2 : d ^ (N - 1) * d = 1 * d := by
      rw [← pow_succ, Nat.sub_add_cancel hN1.le, one_mul, hdN]
    exact mul_right_cancel₀ hd0 h2
  have hD1 : (iStar w hw σ • b - b) ^ (N - 1) = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact hd1
  have hw1 := congrArg w hD1
  rw [map_pow, map_sub, hwb, sub_self, map_one, zero_pow (by omega)] at hw1
  exact zero_ne_one hw1

end Frob

end RamanujanPetersson.EtArithB3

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

-- ===== S4.Def_RP_SpaceFill_A_Norm =====
section

/-!
# S4-SpaceFill-A, file Norm: `H ≤ T`, and `H_f` normalises `H` and `T`

For a pull point `w` (B3) and `ρ : π₁(A) → G_f`:
* `map_iStar_geo_le`: `ρ i_*(π₁^geo(B)) ≤ ρ(π₁^geo(A))` (B3 `iStar_mem_pi1geo`);
* `inv_conj_mem_geoB`, `inv_conj_mem_geoA`: `ρ i_*(π₁(B))` normalises `ρ i_*(π₁^geo(B))` and
  `ρ(π₁^geo(A))` (`pi1geo_normal`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB3

section Norm

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

theorem map_iStar_geo_le {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e) {Gf : Type} [Group Gf]
    (ρ : Pi1 A K →* Gf) : (pi1geo B L (p ^ e)).map (ρ.comp (iStar w hw)) ≤ (pi1geo A K (p ^ e)).map ρ := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨iStar w hw σ, iStar_mem_pi1geo w hw he hσ, rfl⟩
  -- from Def_RP_EtArith_B3_Frob.lean

end Norm

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_Frob =====
section

/-!
# S4-SpaceFill-A, file Frob: families of `p^m`-power Frobenius maps

`FrobFam Ω p` packages ring maps `fr m : Ω →+* Ω` with `fr m z = z ^ p ^ m`. With `q = p ^ e`, a point
"of level `r`" is a ring map `u` whose values are fixed by `fr (e * r)`, i.e. lie in `𝔽_(q^r)`.
* `FrobFam.ofCharP`: the standard family on a field of characteristic `p`;
* `pow_eq_of_fix`, `finite_range_of_fix`: a point of level `m ≥ 1` has finitely many values;
* `fix_of_card`: `fr e` fixes the image of `𝔽_q`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson Lefschetz

/-- A family of `p^m`-power Frobenius maps of the field `Ω`. -/
structure FrobFam (Ω : Type) [Field Ω] (p : ℕ) where
  /-- the `p^m`-power map -/
  fr : ℕ → Ω →+* Ω
  fr_apply : ∀ (m : ℕ) (z : Ω), fr m z = z ^ p ^ m

namespace FrobFam

/-- The standard family on a field of characteristic `p`. -/
def ofCharP (Ω : Type) [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] : FrobFam Ω p :=
  haveI : ExpChar Ω p := ExpChar.prime hp.out
  { fr := fun m => iterateFrobenius Ω p m
    fr_apply := fun m z => iterateFrobenius_def p m z }

variable {Ω : Type} [Field Ω] {p : ℕ} (Fr : FrobFam Ω p)

theorem pow_eq_of_fix {R : Type} {u : R → Ω} {m : ℕ} (hu : ∀ a, Fr.fr m (u a) = u a) (a : R) :
    u a ^ p ^ m = u a := by
  rw [← Fr.fr_apply]
  exact hu a

/-- A point of level `m ≥ 1` has finitely many values. -/
theorem finite_range_of_fix [hp : Fact p.Prime] {R : Type} {u : R → Ω} {m : ℕ} (hm : 0 < m)
    (hu : ∀ a, Fr.fr m (u a) = u a) : (Set.range u).Finite := by
  refine (finite_setOf_pow_eq (F := Ω) (Nat.one_lt_pow hm.ne' hp.out.one_lt)).subset ?_
  -- from Def_RP_Lefschetz_PtPro.lean
  rintro _ ⟨a, rfl⟩
  exact Fr.pow_eq_of_fix hu a

/-- `fr e` fixes the image of `𝔽_q` when `q = p ^ e`. -/
theorem fix_of_card {Fq : Type} [Field Fq] [Fintype Fq] {e : ℕ} (hq : Fintype.card Fq = p ^ e)
    (ι : Fq →+* Ω) (c : Fq) : Fr.fr e (ι c) = ι c := by
  rw [Fr.fr_apply, ← map_pow, ← hq, FiniteField.pow_card]

end FrobFam

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_ChebA1 =====
section

/-!
# S4-SpaceFill-A, file ChebA1: **Chebotarev on `A¹` over a finite field**

`chebA1`: for `π : π₁(A¹_{k'}) → G` with open kernel there are `r₀` and `N > 0` such that for `r ≥ r₀` with `N ∣ r`
every `t ∈ π(π₁^geo)` is `π(F)` for a degree-`p^(e r)` Frobenius element `F` at a point of `A¹` with values in
`𝔽_(p^(e r))`. It rests on RH for curves through S3-ZetaSB only; no field or curve is twisted: the twisted point
counts of the Stepanov-Bombieri proof are used directly (`exists_twisted_pt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module

namespace RamanujanPetersson.SpaceFillA

noncomputable section

open GalCover CurveCoh Lefschetz

/-- **Chebotarev on `A¹_{k'}`** for `r` large and divisible, for classes in `π(π₁^geo)`. -/
theorem chebA1 {p e : ℕ} [hp : Fact p.Prime] (he : 0 < e) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p]
    (Fr : FrobFam Ω p) (k' : Type) [Field k'] [Fintype k'] [CharP k' p] {Gl : Type} [Group Gl]
    (π : Pi1 k'[X] (RatFunc k') →* Gl) (hπ : IsOpen (π.ker : Set (Pi1 k'[X] (RatFunc k')))) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ r : ℕ, r0 ≤ r → N ∣ r →
      ∀ t ∈ (pi1geo k'[X] (RatFunc k') (p ^ e)).map π,
        ∃ (u : k'[X] →+* Ω) (F : Pi1 k'[X] (RatFunc k')),
          (∀ b, Fr.fr (e * r) (u b) = u b) ∧ IsFrobPt k'[X] (RatFunc k') (Fr.fr (e * r)) u F ∧ π F = t := by
  obtain ⟨L, hL, -, hfix⟩ := exists_unramSet_fix k'[X] (RatFunc k') π.ker hπ ∅ (fun x hx => by simp at hx)
  have hLU : L ≤ maxUnram k'[X] (RatFunc k') := le_maxUnram_of_mem hL
  haveI := hL.1
  haveI := hL.2.1
  have hker : ∀ σ, resPt k'[X] (RatFunc k') hLU σ = 1 → π σ = 1 := fun σ hσ =>
    MonoidHom.mem_ker.1 (hfix σ (fix_of_resPt_eq_one hLU hσ))
  obtain ⟨f, -, hcard⟩ := FiniteField.card k' p
  obtain ⟨m0, D, hD, hT⟩ := cheb_level_fin k' he hLU
  refine ⟨(f : ℕ) * m0, (f : ℕ) * D, Nat.mul_pos f.pos hD, fun r hr hNr t ht => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := ht
  obtain ⟨s, rfl⟩ := hNr
  have hm0 : m0 ≤ D * s := by
    rw [mul_assoc] at hr
    exact Nat.le_of_mul_le_mul_left hr f.pos
  have hm : m0 ≤ D * (e * s) := by
    calc m0 ≤ D * s := hm0
      _ ≤ e * (D * s) := Nat.le_mul_of_pos_left _ he
      _ = _ := by ring
  obtain ⟨Lf, _, _, _, y, hy⟩ := hT _ hm (Dvd.intro _ rfl) γ hγ
  haveI : CharP Lf p := charP_of_injective_algebraMap (algebraMap k' Lf).injective p
  obtain ⟨τ⟩ := exists_hom_of_finite p Lf Ω
  have hQ : Fintype.card k' ^ (D * (e * s)) = p ^ (e * ((f : ℕ) * D * s)) := by
    rw [hcard, ← pow_mul]; congr 1; ring
  obtain ⟨u, F, hu, hF, hres⟩ := exists_isFrobPt_of_level (Fr.fr (e * ((f : ℕ) * D * s))) hL hLU γ (τ.comp y)
    ((Set.finite_range τ).subset (by
      rintro _ ⟨b, rfl⟩
      exact ⟨y b, rfl⟩)) (fun b => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hy, map_pow, Fr.fr_apply, hQ])
  exact ⟨u, F, hu, hF, pi_eq_of_resPt_eq hLU π hker hres⟩

end

end RamanujanPetersson.SpaceFillA


end

-- ===== S4.Def_RP_SpaceFill_A_ChebA2 =====
section

/-!
# S4-SpaceFill-A, file ChebA2: **Chebotarev on `A²` over a finite field**

* `ChebAt p e Fq Fr ρ r`: every `t ∈ ρ(π₁^geo(A²))` is `ρ(E)` for a degree-`p^(e r)` Frobenius element `E` at a point
  of `A²` with values in `𝔽_(p^(e r))`;
* **`chebA2`**: `ChebAt` holds for all `r ≥ r₀` with `N ∣ r`.

Proof: a good line `A¹_{k'} → A²` (S4-FibBound-B `exists_goodLineData`: the images of the two geometric fundamental
groups under `ρ` agree), Chebotarev on `A¹_{k'}` (`chebA1`) for `ρ ∘ i_*`, and `i_*` of a Frobenius element at a point of
the line is a Frobenius element at the image point (`GoodLineData.isFrobPt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB1 EtArithB3 Lefschetz FibBoundB Polynomial

/-- Chebotarev on `A²` at level `r`: every `t ∈ ρ(π₁^geo)` is `ρ(E)` for a degree-`fr (e * r)` Frobenius element `E`
at a point of level `r`. -/
def ChebAt (p e : ℕ) (Fq : Type) [Field Fq] {Ω : Type} [Field Ω] (Fr : FrobFam Ω p) {Gf : Type}
    [Group Gf] (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) (r : ℕ) : Prop :=
  ∀ t ∈ (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map ρ, ∃ (u : Fq[X][X] →+* Ω) (E : Pi1 Fq[X][X] (F2 Fq)),
    (∀ a, Fr.fr (e * r) (u a) = u a) ∧ IsFrobPt Fq[X][X] (F2 Fq) (Fr.fr (e * r)) u E ∧ ρ E = t

/-- **Chebotarev on `A²`** (`r` large and divisible). -/
theorem chebA2 {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ} (he : 0 < e)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p] (Fr : FrobFam Ω p) {Gf : Type} [Group Gf]
    (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq)))) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ r : ℕ, r0 ≤ r → N ∣ r → ChebAt p e Fq Fr ρ r := by
  obtain ⟨D⟩ := exists_goodLineData p Fq ρ hρ
  have hπ : IsOpen ((ρ.comp (iStar D.w D.hw)).ker : Set (Pi1 D.k'[X] (RatFunc D.k'))) := by
    rw [← MonoidHom.comap_ker, Subgroup.coe_comap]
    exact (continuous_iStar D.w D.hw).isOpen_preimage _ hρ
  obtain ⟨r0, N, hN, hc⟩ := chebA1 he Fr D.k' (ρ.comp (iStar D.w D.hw)) hπ
  refine ⟨r0, N, hN, fun r hr hNr t ht => ?_⟩
  rw [← D.image_eq_pow he he] at ht
  obtain ⟨u, F, hfix, hF, hct⟩ := hc r hr hNr t ht
  exact ⟨u.comp (lineAr Fq D.k' D.s), iStar D.w D.hw F, fun a => hfix _, D.isFrobPt _ u hF, hct⟩

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_CnPoly =====
section

/-!
# S4-SpaceFill-A, file CnPoly: the curves `C_n : y^Q - y = x (x^Q - x)`, `Q = q^n`

In `K0[X][X]` the outer variable `X` is `y` and the inner `C X` is `x` (as S4-EtArith-B1's `iotaA2_X`,
`iotaA2_CX`).
* `Fpoly K0 Q = y^Q - (y + (x^(Q+1) - x^2))`: monic of `y`-degree `Q` for `Q ≥ 2`;
* `map_Fpoly_eq_zero`: every point with `x^Q = x`, `y^Q = y` lies on the curve;
* `QCn Fq n = q^n`, `FCn Fq n = Fpoly Fq (q^n)`, `FCn_zero`, `two_le_QCn`, `map_FCn_eq_zero`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

section Poly

variable (K0 : Type) [Field K0] (Q : ℕ)

/-- `y^Q - (y + (x^(Q+1) - x^2))` with `y = X` (outer), `x = C X` (inner). -/
def Fpoly : K0[X][X] := X ^ Q - (X + C (X ^ (Q + 1) - X ^ 2))

theorem natDegree_lowFpoly : (X + C (X ^ (Q + 1) - X ^ 2) : K0[X][X]).natDegree = 1 :=
  natDegree_X_add_C _

theorem monic_Fpoly (hQ : 2 ≤ Q) : (Fpoly K0 Q).Monic := by
  refine monic_X_pow_sub ?_
  rw [degree_X_add_C]
  exact_mod_cast (by omega : 1 < Q)

theorem natDegree_Fpoly (hQ : 2 ≤ Q) : (Fpoly K0 Q).natDegree = Q := by
  rw [Fpoly, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow, natDegree_lowFpoly]
  omega

/-- **Points with `x^Q = x` and `y^Q = y` lie on the curve.** -/
theorem map_Fpoly_eq_zero {R : Type} [CommRing R] (u : K0[X][X] →+* R) (hx : u (C X) ^ Q = u (C X))
    (hy : u X ^ Q = u X) : u (Fpoly K0 Q) = 0 := by
  simp only [Fpoly, map_sub, map_add, map_pow]
  rw [hy, pow_succ (u (C X)) Q, hx]
  ring

end Poly

section Curve

variable (Fq : Type) [Field Fq] [Fintype Fq]

/-- `Q = q ^ n`. -/
def QCn (n : ℕ) : ℕ := Fintype.card Fq ^ n

/-- The equation of `C_n : y^(q^n) - y = x (x^(q^n) - x)`. -/
def FCn (n : ℕ) : Fq[X][X] := Fpoly Fq (QCn Fq n)

theorem two_le_QCn {n : ℕ} (hn : 0 < n) : 2 ≤ QCn Fq n :=
  Nat.one_lt_pow hn.ne' Fintype.one_lt_card

theorem QCn_pos (n : ℕ) : 0 < QCn Fq n := pow_pos Fintype.card_pos n

/-- For `n = 0` the equation degenerates to `0`. -/
theorem FCn_zero : FCn Fq 0 = 0 := by
  simp only [FCn, Fpoly, QCn, pow_zero, pow_one, one_add_one_eq_two, sub_self, map_zero, add_zero]

theorem map_FCn_eq_zero {n : ℕ} {R : Type} [CommRing R] (u : Fq[X][X] →+* R)
    (hx : u (C X) ^ QCn Fq n = u (C X)) (hy : u X ^ QCn Fq n = u X) : u (FCn Fq n) = 0 :=
  map_Fpoly_eq_zero Fq _ u hx hy

end Curve

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_CnPsi =====
section

/-!
# S4-SpaceFill-A, file CnPsi: the weighted substitution `x ↦ x t^Q`, `y ↦ y t^(Q+1)`

`wtSub K0 Q : K0[X][X] →+* K0[X][X][X]`, where the new variable `t` is the outermost `X`.
* `wtSub_monomial`: `x^i y^j ↦ x^i y^j t^(Q i + (Q+1) j)`;
* **`coeff3_wtSub`**: `[t^m][y^j][x^i] (wtSub P) = if Q i + (Q+1) j = m then [y^j][x^i] P else 0`;
* `wtSub_Fpoly`: explicit image of the curve equation, of `t`-degree `≤ Q(Q+1)` with top coefficient
  `y^Q - x^(Q+1)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

section Psi

variable (K0 : Type) [Field K0] (Q : ℕ)

/-- `x ↦ x t^Q` on the inner variable. -/
def wtSub0 : K0[X] →+* K0[X][X][X] :=
  eval₂RingHom (R := K0) (S := K0[X][X][X])
    ((C : K0[X][X] →+* K0[X][X][X]).comp ((C : K0[X] →+* K0[X][X]).comp (C : K0 →+* K0[X])))
    (C (C X) * X ^ Q)

/-- `x ↦ x t^Q`, `y ↦ y t^(Q+1)`. -/
def wtSub : K0[X][X] →+* K0[X][X][X] := 
  eval₂RingHom (R := K0[X]) (S := K0[X][X][X]) (wtSub0 K0 Q) (C X * X ^ (Q + 1))

theorem wtSub0_C (c : K0) : wtSub0 K0 Q (C c) = C (C (C c)) := by
  rw [wtSub0, coe_eval₂RingHom, eval₂_C]
  rfl

theorem wtSub0_X : wtSub0 K0 Q X = C (C X) * X ^ Q := by
  rw [wtSub0, coe_eval₂RingHom, eval₂_X]

theorem wtSub_C (g : K0[X]) : wtSub K0 Q (C g) = wtSub0 K0 Q g := by
  rw [wtSub, coe_eval₂RingHom, eval₂_C]

theorem wtSub_X : wtSub K0 Q X = C X * X ^ (Q + 1) := by
  rw [wtSub, coe_eval₂RingHom, eval₂_X]

/-- `x^i y^j ↦ x^i y^j t^(Q i + (Q+1) j)`. -/
theorem wtSub_monomial (j i : ℕ) (c : K0) :
    wtSub K0 Q (monomial j (monomial i c)) =
      monomial (Q * i + (Q + 1) * j) (monomial j (monomial i c)) := by
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, wtSub_C, wtSub_X, wtSub0_C, wtSub0_X]
  ring

theorem coeff3_monomial (n m : ℕ) (M : K0[X][X]) (j i : ℕ) :
    (((monomial n M : K0[X][X][X]).coeff m).coeff j).coeff i =
      if n = m then (M.coeff j).coeff i else 0 := by
  rw [coeff_monomial]
  split_ifs <;> simp

theorem coeff3_wtSub_monomial (j0 i0 : ℕ) (c : K0) (m j i : ℕ) :
    (((wtSub K0 Q (monomial j0 (monomial i0 c))).coeff m).coeff j).coeff i =
      if Q * i + (Q + 1) * j = m then ((monomial j0 (monomial i0 c) : K0[X][X]).coeff j).coeff i
      else 0 := by
  rw [wtSub_monomial, coeff3_monomial]
  by_cases hji : j0 = j ∧ i0 = i
  · obtain ⟨rfl, rfl⟩ := hji
    rfl
  · have h0 : ((monomial j0 (monomial i0 c) : K0[X][X]).coeff j).coeff i = 0 := by
      rw [coeff_monomial]
      split_ifs with h1
      · rw [coeff_monomial, if_neg (fun h2 => hji ⟨h1, h2⟩)]
      · rw [coeff_zero]
    rw [h0]
    simp only [ite_self]

/-- **Triple-coefficient formula** for the weighted substitution. -/
theorem coeff3_wtSub (P : K0[X][X]) (m j i : ℕ) :
    (((wtSub K0 Q P).coeff m).coeff j).coeff i =
      if Q * i + (Q + 1) * j = m then (P.coeff j).coeff i else 0 := by
  induction P using Polynomial.induction_on' with
  | add P R hP hR =>
    simp only [map_add, coeff_add, hP, hR]
    split_ifs <;> simp
  | monomial j0 g =>
    induction g using Polynomial.induction_on' with
    | add g1 g2 h1 h2 =>
      simp only [map_add, coeff_add, h1, h2]
      split_ifs <;> simp
    | monomial i0 c => exact coeff3_wtSub_monomial K0 Q j0 i0 c m j i

theorem wtSub_Fpoly : wtSub K0 Q (Fpoly K0 Q) =
    C (X ^ Q - C (X ^ (Q + 1))) * X ^ (Q * (Q + 1)) - C X * X ^ (Q + 1) + C (C (X ^ 2)) * X ^ (2 * Q) := by
  simp only [Fpoly, map_sub, map_add, map_pow, wtSub_X, wtSub_C, wtSub0_X]
  ring

theorem natDegree_wtSub_Fpoly_le (hQ : 2 ≤ Q) : (wtSub K0 Q (Fpoly K0 Q)).natDegree ≤ Q * (Q + 1) := by
  have h1 : Q + 1 ≤ Q * (Q + 1) := Nat.le_mul_of_pos_left (Q + 1) (by omega)
  have h2 : 2 * Q ≤ Q * (Q + 1) := by
    rw [mul_comm 2 Q]
    exact Nat.mul_le_mul_left Q (by omega)
  rw [wtSub_Fpoly]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact natDegree_C_mul_X_pow_le _ _
  · exact (natDegree_C_mul_X_pow_le _ _).trans h1
  · exact (natDegree_C_mul_X_pow_le _ _).trans h2

theorem coeff_wtSub_Fpoly_top (hQ : 2 ≤ Q) :
    (wtSub K0 Q (Fpoly K0 Q)).coeff (Q * (Q + 1)) = X ^ Q - C (X ^ (Q + 1)) := by
  have h1 : Q * (Q + 1) ≠ Q + 1 :=
    (lt_of_lt_of_le (by omega : Q + 1 < 2 * (Q + 1)) (Nat.mul_le_mul_right (Q + 1) hQ)).ne'
  have h2 : Q * (Q + 1) ≠ 2 * Q :=
    (lt_of_lt_of_le (by omega : 2 * Q < Q * 3) (Nat.mul_le_mul_left Q (by omega : 3 ≤ Q + 1))).ne'
  rw [wtSub_Fpoly, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    if_pos rfl, if_neg h1, if_neg h2, sub_zero, add_zero]

end Psi

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_CnIrr =====
section

/-!
# S4-SpaceFill-A, file CnIrr: `C_n` is (geometrically) irreducible; its coordinate ring

* `wt_eq_iff`, `coeff_wtSub_top`: for monic `G` of `y`-degree `a < Q` the top `t`-coefficient of `wtSub G`
  is `y^a`, in degree `(Q+1) a`;
* `no_monic_factor`, **`irreducible_Fpoly`**: `Fpoly K0 Q` is irreducible over every field `K0`.
  A splitting `F = G H` into monic factors of `y`-degrees `a, b > 0` would give
  `deg_t wtSub F = (Q+1)(a+b)` and top coefficient `y^a y^b = y^Q`, but the top coefficient is
  `y^Q - x^(Q+1)`. Over `K0 = 𝔽̄_q` this is geometric irreducibility;
* `prime_FCn`, instance `isPrime_spanFCn` (all `n`), `BCn Fq n` (a domain) and `LCn Fq n`;
* `liftB`: a point of `A²` killing `FCn` is a point of `C_n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

theorem wt_eq_iff {Q a i j : ℕ} (hQ : 0 < Q) (ha : a < Q) :
    Q * i + (Q + 1) * j = (Q + 1) * a ↔ j = a ∧ i = 0 := by
  constructor
  · intro h
    have hja : j ≤ a := by
      by_contra hlt
      push Not at hlt
      have h1 : (Q + 1) * (a + 1) ≤ (Q + 1) * j := Nat.mul_le_mul_left (Q + 1) hlt
      have h2 : (Q + 1) * j ≤ Q * i + (Q + 1) * j := Nat.le_add_left _ _
      rw [h] at h2
      have h3 : (Q + 1) * (a + 1) = (Q + 1) * a + (Q + 1) := by ring
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hja
    have hQd : Q * i = Q * d + d := by
      have h4 : (Q + 1) * (j + d) = (Q + 1) * j + (Q * d + d) := by ring
      omega
    have hdvd : Q ∣ d := (Nat.dvd_add_right (Nat.dvd_mul_right Q d)).1 ⟨i, hQd.symm⟩
    have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    subst hd0
    refine ⟨by omega, ?_⟩
    have h5 : Q * i = 0 := by omega
    exact (mul_eq_zero.1 h5).resolve_left hQ.ne'
  · rintro ⟨rfl, rfl⟩
    rw [mul_zero, zero_add]

/-- The top `t`-coefficient of `wtSub G` for monic `G` of `y`-degree `< Q` is `y ^ deg G`. -/
theorem coeff_wtSub_top (K0 : Type) [Field K0] (Q : ℕ) {G : K0[X][X]} (hG : G.Monic) (hQ : 0 < Q)
    (ha : G.natDegree < Q) : (wtSub K0 Q G).coeff ((Q + 1) * G.natDegree) = X ^ G.natDegree := by
  ext j i
  rw [coeff3_wtSub, coeff_X_pow]
  by_cases hw : Q * i + (Q + 1) * j = (Q + 1) * G.natDegree
  · obtain ⟨hj, hi⟩ := (wt_eq_iff hQ ha).1 hw
    subst hj hi
    rw [if_pos hw, if_pos rfl, hG.coeff_natDegree]
  · rw [if_neg hw]
    by_cases hj : j = G.natDegree
    · have hi : i ≠ 0 := fun hi => hw ((wt_eq_iff hQ ha).2 ⟨hj, hi⟩)
      rw [if_pos hj, ← C_1, coeff_C, if_neg hi]
    · rw [if_neg hj, coeff_zero]

theorem no_monic_factor (K0 : Type) [Field K0] (Q : ℕ) (hQ : 2 ≤ Q) {f g : K0[X][X]} (hf : f.Monic)
    (hg : g.Monic) (hfg : f * g = Fpoly K0 Q) (hf0 : f.natDegree ≠ 0) (hg0 : g.natDegree ≠ 0) : False := by
  have hdeg : f.natDegree + g.natDegree = Q := by
    rw [← hf.natDegree_mul hg, hfg, natDegree_Fpoly K0 Q hQ]
  have hQ0 : 0 < Q := by omega
  have htf := coeff_wtSub_top K0 Q hf hQ0 (by omega)
  have htg := coeff_wtSub_top K0 Q hg hQ0 (by omega)
  have hXf : (X ^ f.natDegree : K0[X][X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hXg : (X ^ g.natDegree : K0[X][X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hnf : (Q + 1) * f.natDegree ≤ (wtSub K0 Q f).natDegree :=
    le_natDegree_of_ne_zero (by rw [htf]; exact hXf)
  have hng : (Q + 1) * g.natDegree ≤ (wtSub K0 Q g).natDegree :=
    le_natDegree_of_ne_zero (by rw [htg]; exact hXg)
  have hf1 : wtSub K0 Q f ≠ 0 := fun h => hXf (by rw [← htf, h, coeff_zero])
  have hg1 : wtSub K0 Q g ≠ 0 := fun h => hXg (by rw [← htg, h, coeff_zero])
  have hle := natDegree_wtSub_Fpoly_le K0 Q hQ
  have hmul : (wtSub K0 Q (Fpoly K0 Q)).natDegree =
      (wtSub K0 Q f).natDegree + (wtSub K0 Q g).natDegree := by
    rw [← hfg, map_mul, natDegree_mul hf1 hg1]
  have hsum : (Q + 1) * f.natDegree + (Q + 1) * g.natDegree = Q * (Q + 1) := by
    rw [← mul_add, hdeg]
    ring
  have hdf : (wtSub K0 Q f).natDegree = (Q + 1) * f.natDegree := by omega
  have hdg : (wtSub K0 Q g).natDegree = (Q + 1) * g.natDegree := by omega
  have htop : (wtSub K0 Q (Fpoly K0 Q)).coeff (Q * (Q + 1)) = X ^ Q := by
    rw [← hsum, ← hdf, ← hdg, ← hfg, map_mul, coeff_mul_degree_add_degree, leadingCoeff, leadingCoeff, hdf, hdg,
      htf, htg, ← pow_add, hdeg]
  have hexp := coeff_wtSub_Fpoly_top K0 Q hQ
  rw [htop] at hexp
  have hC : C (X ^ (Q + 1) : K0[X]) = 0 := sub_eq_self.1 hexp.symm
  exact pow_ne_zero _ X_ne_zero (C_eq_zero.1 hC)

/-- **`y^Q - y - x(x^Q - x)` is irreducible over every field** (`Q ≥ 2`). -/
theorem irreducible_Fpoly (K0 : Type) [Field K0] (Q : ℕ) (hQ : 2 ≤ Q) : Irreducible (Fpoly K0 Q) := by
  have hm := monic_Fpoly K0 Q hQ
  rw [hm.irreducible_iff_natDegree]
  refine ⟨fun h => ?_, fun f g hf hg hfg => ?_⟩
  · have h1 := congrArg natDegree h
    rw [natDegree_Fpoly K0 Q hQ, natDegree_one] at h1
    omega
  · by_contra hcon
    push Not at hcon
    exact no_monic_factor K0 Q hQ hf hg hfg hcon.1 hcon.2

section Curve

variable (Fq : Type) [Field Fq] [Fintype Fq]

theorem irreducible_FCn {n : ℕ} (hn : 0 < n) : Irreducible (FCn Fq n) :=
  irreducible_Fpoly Fq _ (two_le_QCn Fq hn)

theorem FCn_ne_zero {n : ℕ} (hn : 0 < n) : FCn Fq n ≠ 0 := (irreducible_FCn Fq hn).ne_zero

theorem prime_FCn {n : ℕ} (hn : 0 < n) : Prime (FCn Fq n) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.1 (irreducible_FCn Fq hn)

/-- `(FCn)` is prime for every `n` (for `n = 0` it is the zero ideal of a domain). -/
instance isPrime_spanFCn (n : ℕ) : (Ideal.span {FCn Fq n}).IsPrime := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [FCn_zero, Ideal.span_singleton_eq_bot.2 rfl]
    exact Ideal.isPrime_bot
  · exact (Ideal.span_singleton_prime (FCn_ne_zero Fq hn)).2 (prime_FCn Fq hn)

/-- The coordinate ring of `C_n`. -/
abbrev BCn (n : ℕ) : Type := Fq[X][X] ⧸ Ideal.span {FCn Fq n}

/-- The function field of `C_n`. -/
abbrev LCn (n : ℕ) : Type := FractionRing (BCn Fq n)

/-- A point of `A²` killing `FCn` factors through `C_n`. -/
def liftB {n : ℕ} {R : Type} [CommRing R] (u : Fq[X][X] →+* R) (hu : u (FCn Fq n) = 0) :
    BCn Fq n →+* R :=
  Ideal.Quotient.lift _ u (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hu, mul_zero])

theorem liftB_mk {n : ℕ} {R : Type} [CommRing R] (u : Fq[X][X] →+* R) (hu : u (FCn Fq n) = 0)
    (a : Fq[X][X]) : liftB Fq u hu (Ideal.Quotient.mk _ a) = u a :=
  Ideal.Quotient.lift_mk _ _ _

theorem liftB_comp {n : ℕ} {R : Type} [CommRing R] (u : Fq[X][X] →+* R) (hu : u (FCn Fq n) = 0) :
    (liftB Fq u hu).comp (algebraMap Fq[X][X] (BCn Fq n)) = u :=
  RingHom.ext fun a => by
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_eq]
    exact liftB_mk Fq u hu a

end Curve

end RamanujanPetersson.SpaceFillA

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

/-- The `B_n`-algebra structure on `K_U(B_n)` (instance search does not find it for a `FractionRing`, as for
`algMU_F2` in Def_RP_FibBound_B_Mv.lean). -/
instance (priority := high) algMU_BCn (Fq : Type) [Field Fq] [Fintype Fq] (n : ℕ) :
    Algebra (BCn Fq n) (maxUnram (BCn Fq n) (LCn Fq n)) :=
  algMUgen (BCn Fq n) (LCn Fq n)

section DVR

variable (Fq : Type) [Field Fq] [Fintype Fq]

theorem isDVR_FCn {n : ℕ} (hn : 0 < n) :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {FCn Fq n})) := by
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {FCn Fq n})) =
      Ideal.span {algebraMap Fq[X][X] (Localization.AtPrime (Ideal.span {FCn Fq n})) (FCn Fq n)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have hinj : Function.Injective
      (algebraMap Fq[X][X] (Localization.AtPrime (Ideal.span {FCn Fq n}))) :=
    IsLocalization.injective (Localization.AtPrime (Ideal.span {FCn Fq n}))
      (Ideal.span {FCn Fq n}).primeCompl_le_nonZeroDivisors
  have hnf : ¬ IsField (Localization.AtPrime (Ideal.span {FCn Fq n})) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot,
      map_eq_zero_iff _ hinj]
    exact FCn_ne_zero Fq hn
  have hpr : (IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {FCn Fq n}))).IsPrincipal :=
    ⟨⟨_, hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 0 4).2 hpr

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

-- ===== S4.Def_RP_SpaceFill_A_CnDeriv =====
section

/-!
# S4-SpaceFill-A, file CnDeriv: the curve equation is separable in `y`, and `𝔽_q[x] → B_n` is injective

* `derivative_Fpoly`: `∂/∂y (y^Q - y - (x^(Q+1) - x^2)) = -1` when `Q = 0` in the field;
* `cast_QCn`, `derivative_FCn`, `monic_FCn`;
* `algebraMap_BCn_injective` (`0 < n`): `FCn` has `y`-degree `q^n ≥ 2`, so it divides no nonzero constant;
* `aeval_mk_X`, `adjoin_mk_X`, `aeval_mk_X_FCn`: `B_n = 𝔽_q[x][ȳ]` with `FCn(ȳ) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

theorem derivative_Fpoly (K0 : Type) [Field K0] (Q : ℕ) (hQ : (Q : K0) = 0) :
    derivative (Fpoly K0 Q) = -1 := by
  rw [Fpoly, derivative_sub, derivative_X_pow, derivative_add, derivative_X, derivative_C, add_zero,
    ← map_natCast (C : K0 →+* K0[X]) Q, hQ, map_zero, map_zero, zero_mul, zero_sub]

section Curve

variable (Fq : Type) [Field Fq] [Fintype Fq]

theorem cast_QCn {n : ℕ} (hn : 0 < n) : ((QCn Fq n : ℕ) : Fq) = 0 := by
  rw [QCn, Nat.cast_pow, FiniteField.cast_card_eq_zero, zero_pow hn.ne']

theorem derivative_FCn {n : ℕ} (hn : 0 < n) : derivative (FCn Fq n) = -1 :=
  derivative_Fpoly Fq _ (cast_QCn Fq hn)

theorem monic_FCn {n : ℕ} (hn : 0 < n) : (FCn Fq n).Monic :=
  monic_Fpoly Fq _ (two_le_QCn Fq hn)

theorem algebraMap_BCn_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (algebraMap Fq[X] (BCn Fq n) : Fq[X] →+* BCn Fq n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [IsScalarTower.algebraMap_apply Fq[X] Fq[X][X] (BCn Fq n), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.algebraMap_eq] at ha
  by_contra h0
  have h1 := natDegree_le_of_dvd ha (C_ne_zero.2 h0)
  rw [natDegree_C, FCn, natDegree_Fpoly Fq _ (two_le_QCn Fq hn)] at h1
  have h2 := two_le_QCn Fq hn
  omega

theorem aeval_mk_X (n : ℕ) (g : Fq[X][X]) :
    aeval (Ideal.Quotient.mk (Ideal.span {FCn Fq n}) X) g = Ideal.Quotient.mk (Ideal.span {FCn Fq n}) g := by
  rw [← Ideal.Quotient.mkₐ_eq_mk Fq[X], aeval_algHom_apply, aeval_X_left_apply]

theorem adjoin_mk_X (n : ℕ) :
    Algebra.adjoin Fq[X] {Ideal.Quotient.mk (Ideal.span {FCn Fq n}) X} = ⊤ := by
  rw [eq_top_iff]
  rintro b -
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h := Polynomial.aeval_mem_adjoin_singleton (R := Fq[X])
    (x := Ideal.Quotient.mk (Ideal.span {FCn Fq n}) X) (p := g)
  rwa [aeval_mk_X] at h

theorem aeval_mk_X_FCn (n : ℕ) :
    aeval (Ideal.Quotient.mk (Ideal.span {FCn Fq n}) X) (FCn Fq n) = 0 := by
  rw [aeval_mk_X, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

end Curve

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_NormGen =====
section

/-!
# S4-SpaceFill-A, file NormGen: a monogenic extension with derivative `-1` is integrally closed

Generic lemma first (rule 8). `R` integrally closed with fraction field `K`; `B = R[ζ]` a domain with fraction
field `L`; `f` monic, irreducible over `K`, `f' = -1`, `f(ζ) = 0`. Then `B` is integrally closed.
Proof: the discriminant `d` of the power basis of `ζ` over `K` is `±N(f'(ζ)) = ±1`, so `d * d = 1`
and `d ∈ R` is a unit. `Algebra.discr_mul_isIntegral_mem_adjoin` then puts every element of `L` integral over
`R` into `R[ζ] = B`. The argument is the one of Def_RP_EtPi1Geo_Disc.lean `mem_adjoin_of_pow_eq_self`
(copied structure, with the unit argument replaced).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial IntermediateField

theorem neg_one_pow_mul_self {K : Type} [Field K] (a b : ℕ) :
    ((-1 : K) ^ a * (-1) ^ b) * ((-1) ^ a * (-1) ^ b) = 1 := by
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, ← two_mul, ← two_mul, pow_mul, pow_mul, neg_one_sq,
    one_pow, one_pow, one_mul]

section Gen

variable {R K B L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [IsDomain B] [Algebra R B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra R L] [IsScalarTower R B L] [Algebra K L] [IsScalarTower R K L]

/-- `L = K⟮ζ⟯` when `B = R[ζ]`. -/
theorem mem_adjoin_of_gen {ζ : B} (hgen : Algebra.adjoin R {ζ} = ⊤) (z : L) :
    z ∈ K⟮algebraMap B L ζ⟯ := by
  have hB : ∀ b : B, algebraMap B L b ∈ K⟮algebraMap B L ζ⟯ := by
    intro b
    have hb : b ∈ Algebra.adjoin R {ζ} := by
      rw [hgen]
      exact Algebra.mem_top
    have hm : algebraMap B L b ∈ (Algebra.adjoin R {ζ}).map (IsScalarTower.toAlgHom R B L) :=
      Subalgebra.mem_map.2 ⟨b, hb, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_singleton, IsScalarTower.toAlgHom_apply] at hm
    have hle : Algebra.adjoin R {algebraMap B L ζ} ≤
        (K⟮algebraMap B L ζ⟯.toSubalgebra.restrictScalars R) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem_adjoin_simple_self K _))
    exact hle hm
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  exact div_mem (hB a) (hB b)

variable (K L) in
include K L in
/-- **Monogenic with `f' = -1` ⇒ integrally closed.** -/
theorem isIntegrallyClosed_of_derivative {f : R[X]} (hm : f.Monic)
    (hirr : Irreducible (f.map (algebraMap R K))) (hd : derivative f = -1) {ζ : B} (hζ : aeval ζ f = 0)
    (hgen : Algebra.adjoin R {ζ} = ⊤) : IsIntegrallyClosed B := by
  have hαf : aeval (algebraMap B L ζ) f = 0 := by rw [aeval_algebraMap_apply, hζ, map_zero]
  have hαR : IsIntegral R (algebraMap B L ζ) := ⟨f, hm, by rw [← aeval_def]; exact hαf⟩
  have hαi : IsIntegral K (algebraMap B L ζ) := hαR.tower_top
  have hfα : aeval (algebraMap B L ζ) (f.map (algebraMap R K)) = 0 := by
    rw [aeval_map_algebraMap, hαf]
  have hmin : minpoly K (algebraMap B L ζ) = f.map (algebraMap R K) :=
    (minpoly.eq_of_irreducible_of_monic hirr hfα (hm.map _)).symm
  have hdK : derivative (f.map (algebraMap R K)) = -1 := by
    rw [derivative_map, hd, Polynomial.map_neg, Polynomial.map_one]
  have hsep : IsSeparable K (algebraMap B L ζ) := by
    show (minpoly K (algebraMap B L ζ)).Separable
    rw [hmin, separable_def, hdK]
    exact isCoprime_one_right.neg_right
  have : Algebra.IsSeparable K K⟮algebraMap B L ζ⟯ := (isSeparable_adjoin_simple_iff_isSeparable K L).2 hsep
  have : FiniteDimensional K K⟮algebraMap B L ζ⟯ := adjoin.finiteDimensional hαi
  set pb := adjoin.powerBasis hαi with hpb
  have hgenpb : pb.gen = AdjoinSimple.gen K (algebraMap B L ζ) := adjoin.powerBasis_gen hαi
  let g : K⟮algebraMap B L ζ⟯ →ₐ[R] L := (K⟮algebraMap B L ζ⟯).val.restrictScalars R
  have hg : Function.Injective g := (K⟮algebraMap B L ζ⟯).val.toRingHom.injective
  have hgi : IsIntegral R pb.gen := by
    rw [← isIntegral_algHom_iff g hg, hgenpb]
    exact hαR
  -- the discriminant squares to `1`
  have hminpb : minpoly K pb.gen = f.map (algebraMap R K) := by
    rw [hgenpb, minpoly_gen, hmin]
  have hdd : Algebra.discr K pb.basis * Algebra.discr K pb.basis = 1 := by
    rw [Algebra.discr_powerBasis_eq_norm, hminpb, hdK, map_neg, map_one,
      ← map_one (algebraMap K K⟮algebraMap B L ζ⟯), ← map_neg (algebraMap K K⟮algebraMap B L ζ⟯),
      Algebra.norm_algebraMap]
    exact neg_one_pow_mul_self _ _
  have hdi : IsIntegral R (Algebra.discr K pb.basis) := Algebra.discr_isIntegral K fun i => by
    rw [PowerBasis.coe_basis]
    exact hgi.pow _
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hdi
  have hinv : algebraMap R K r * Algebra.discr K pb.basis = 1 := by rw [hr, hdd]
  -- every `x ∈ L` integral over `B` lies in `B`
  have hBint : Algebra.IsIntegral R B := ⟨fun b => by
    have hb : b ∈ Algebra.adjoin R {ζ} := by
      rw [hgen]
      exact Algebra.mem_top
    have hζi : ζ ∈ integralClosure R B := ⟨f, hm, by rw [← aeval_def]; exact hζ⟩
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 hζi)) hb⟩
  refine (isIntegrallyClosed_iff L).2 fun {x} hx => ?_
  have hxR : IsIntegral R x := isIntegral_trans (A := B) x hx
  -- from the library usage pattern Def_RP_EtPBC_A_NagC.lean `isIntegral_trans (A := D) x hx`
  have hxK : x ∈ K⟮algebraMap B L ζ⟯ := mem_adjoin_of_gen hgen x
  have hzi : IsIntegral R (⟨x, hxK⟩ : K⟮algebraMap B L ζ⟯) := by
    rw [← isIntegral_algHom_iff g hg]
    exact hxR
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgi hzi
  have hx' : (⟨x, hxK⟩ : K⟮algebraMap B L ζ⟯) ∈ Algebra.adjoin R {pb.gen} := by
    have h := Subalgebra.smul_mem _ hmem r
    rwa [← algebraMap_smul K, smul_smul, hinv, one_smul] at h
  have hmap : x ∈ (Algebra.adjoin R {pb.gen}).map g := Subalgebra.mem_map.2 ⟨_, hx', rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton, hgenpb] at hmap
  have hmap' : x ∈ Algebra.adjoin R {algebraMap B L ζ} := hmap
  have hB' : Algebra.adjoin R {algebraMap B L ζ} = (Algebra.adjoin R {ζ}).map (IsScalarTower.toAlgHom R B L) := by
    rw [AlgHom.map_adjoin, Set.image_singleton, IsScalarTower.toAlgHom_apply]
  rw [hB', hgen] at hmap'
  obtain ⟨y, -, hy⟩ := Subalgebra.mem_map.1 hmap'
  exact ⟨y, hy⟩

end Gen

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_CnNormal =====
section

/-!
# S4-SpaceFill-A, file CnNormal: **`C_n` is normal** (`cnNormal : CnNormalStmt Fq`)

Instance of NormGen with `R = 𝔽_q[x]`, `K = Frac 𝔽_q[x]`, `B = B_n`, `L = Frac B_n`, `ζ = ȳ`, `f = FCn`:
monic (`monic_FCn`), irreducible over `K` by Gauss (`irreducible_FCn` and
`Monic.irreducible_iff_irreducible_map_fraction_map`), `f' = -1` (`derivative_FCn`), `B_n = 𝔽_q[x][ȳ]`.
This replaces part 2's planned route through `isRegularRing_of_etale`; no library lemma beyond Mathlib is used.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

/-- **`C_n` is normal** (`n ≥ 1`). -/
theorem isIntegrallyClosed_BCn (Fq : Type) [Field Fq] [Fintype Fq] {n : ℕ} (hn : 0 < n) :
    IsIntegrallyClosed (BCn Fq n) := by
  haveI : FaithfulSMul Fq[X] (LCn Fq n) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq Fq[X] (BCn Fq n) (LCn Fq n)]
    exact (IsFractionRing.injective (BCn Fq n) (LCn Fq n)).comp (algebraMap_BCn_injective Fq hn))
  letI : Algebra (FractionRing Fq[X]) (LCn Fq n) := FractionRing.liftAlgebra Fq[X] (LCn Fq n)
  haveI : IsScalarTower Fq[X] (FractionRing Fq[X]) (LCn Fq n) :=
    FractionRing.isScalarTower_liftAlgebra Fq[X] (LCn Fq n)
  -- pattern from Def_RP_EtPBC_A_NagB.lean (`FractionRing.liftAlgebra`, `faithfulSMul_iff_algebraMap_injective`)
  have hm := monic_FCn Fq hn
  have hirr : Irreducible ((FCn Fq n).map (algebraMap Fq[X] (FractionRing Fq[X]))) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := FractionRing Fq[X])).1 (irreducible_FCn Fq hn)
  exact isIntegrallyClosed_of_derivative (K := FractionRing Fq[X]) (L := LCn Fq n) hm hirr
    (derivative_FCn Fq hn) (aeval_mk_X_FCn Fq n) (adjoin_mk_X Fq n)

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_Const =====
section

/-!
# S4-SpaceFill-A, file Const: Frobenius elements at points act as powers on constants

* **`isFrobPt_apply_const`**: if `F` is a Frobenius element (`IsFrobPt`) for `Fr.fr m` at some point and
  `char K = p`, then `F x = x ^ p ^ m` for every constant `x` (`x^((p^e)^n) = x`). The proof is the
  root-of-unity argument of B3 `iStar_mem_pi1geo`;
* `inv_mul_mem_pi1geo_of_isFrobPt`: two Frobenius elements of the same degree differ by `π₁^geo`;
* `isFrobLift_of_isFrobPt`: a degree-`e` Frobenius at a point is a Frobenius lift for `q = p ^ e`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh Lefschetz Polynomial

section Const

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- **A Frobenius element of degree `m` at a point acts as `x ↦ x ^ p ^ m` on constants.** -/
theorem isFrobPt_apply_const {p e m : ℕ} [hp : Fact p.Prime] [CharP K p] (he : 0 < e) {Ω : Type}
    [Field Ω] (Fr : FrobFam Ω p) {u : A →+* Ω} {F : Pi1 A K} (hF : IsFrobPt A K (Fr.fr m) u F)
    (x : maxUnram A K) (hx : IsConst (p ^ e) x) : F x = x ^ p ^ m := by
  -- `IsFrobPt` from Def_RP_Lefschetz_PtPro.lean; `Pi1`, `maxUnram` from Def_RP_GalCover.lean;
  -- `IsConst` from Def_RP_CurveCoh_Curve.lean
  obtain ⟨w, -, hwF⟩ := hF
  obtain ⟨n, hn, hxn⟩ := hx
  haveI : CharP (maxUnram A K) p :=
    charP_of_injective_algebraMap (algebraMap K (maxUnram A K)).injective p
  set N : ℕ := (p ^ e) ^ n with hN
  have hN1 : 1 < N := Nat.one_lt_pow hn.ne' (Nat.one_lt_pow he.ne' hp.out.one_lt)
  haveI : Nontrivial A := (algebraMap A K).domain_nontrivial
  have hxi : IsIntegral A x := by
    refine ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_X, hxn, sub_self]
  let b : proChart A K A := ⟨x, hxi⟩
  have hwb : w (F • b) = w b ^ p ^ m := by rw [hwF, Fr.fr_apply]
  by_contra hne
  set d : maxUnram A K := F x - x ^ p ^ m with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hNp : N = p ^ (e * n) := by rw [hN, ← pow_mul]
  have hxpow : (x ^ p ^ m) ^ N = x ^ p ^ m := by
    rw [← pow_mul, mul_comm, pow_mul, hxn]
  have hdN : d ^ N = d := by
    rw [hd, hNp, sub_pow_char_pow, ← hNp, ← map_pow, hxn, hxpow]
  have hd1 : d ^ (N - 1) = 1 := by
    have h2 : d ^ (N - 1) * d = 1 * d := by
      rw [← pow_succ, Nat.sub_add_cancel hN1.le, one_mul, hdN]
    exact mul_right_cancel₀ hd0 h2
  have hcoe : ((F • b - b ^ p ^ m : proChart A K A) : maxUnram A K) = d := by
    rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]
    rfl
  have hD1 : (F • b - b ^ p ^ m) ^ (N - 1) = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hcoe, OneMemClass.coe_one]
    exact hd1
  have hw1 := congrArg w hD1
  simp only [map_pow, map_sub, map_one] at hw1
  rw [hwb, sub_self, zero_pow (by omega)] at hw1
  exact zero_ne_one hw1

/-- Two Frobenius elements of the same degree (at possibly different points) differ by `π₁^geo`. -/
theorem inv_mul_mem_pi1geo_of_isFrobPt {p e m : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e) {Ω : Type}
    [Field Ω] (Fr : FrobFam Ω p) {u u' : A →+* Ω} {F F' : Pi1 A K} (hF : IsFrobPt A K (Fr.fr m) u F)
    (hF' : IsFrobPt A K (Fr.fr m) u' F') : F⁻¹ * F' ∈ pi1geo A K (p ^ e) := by
  refine (mem_pi1geo A K (p ^ e) _).2 fun x hx => ?_
  -- from Def_RP_CurveCoh_Curve.lean
  show F.symm (F' x) = x
  rw [isFrobPt_apply_const he Fr hF' x hx, ← isFrobPt_apply_const he Fr hF x hx,
    AlgEquiv.symm_apply_apply]

/-- A degree-`e` Frobenius element at a point is a Frobenius lift for `q = p ^ e`. -/
theorem isFrobLift_of_isFrobPt {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e) {Ω : Type} [Field Ω]
    (Fr : FrobFam Ω p) {u : A →+* Ω} {F : Pi1 A K} (hF : IsFrobPt A K (Fr.fr e) u F) :
    IsFrobLift A K (p ^ e) F :=
  -- `IsFrobLift` from Def_RP_CurveCoh_Curve.lean
  fun x hx => isFrobPt_apply_const he Fr hF x hx

end Const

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

theorem charP_BCn (Fq : Type) [Field Fq] [Fintype Fq] (p : ℕ) [CharP Fq p] (n : ℕ) : CharP (BCn Fq n) p :=
  charP_of_injective_algebraMap (algebraMap Fq (BCn Fq n)).injective p

theorem charP_LCn (Fq : Type) [Field Fq] [Fintype Fq] (p : ℕ) [CharP Fq p] (n : ℕ) : CharP (LCn Fq n) p :=
  haveI := charP_BCn Fq p n
  charP_of_injective_algebraMap (IsFractionRing.injective (BCn Fq n) (LCn Fq n)) p

section Points

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : FrobFam Ω p)

/-- **`A²(𝔽_(q^r)) ⊂ C_r`.** -/
theorem map_FCn_of_fix (hq : Fintype.card Fq = p ^ e) {r : ℕ} {u : Fq[X][X] →+* Ω}
    (hu : ∀ a, Fr.fr (e * r) (u a) = u a) : u (FCn Fq r) = 0 := by
  have hQ : QCn Fq r = p ^ (e * r) := by rw [QCn, hq, ← pow_mul]
  refine map_FCn_eq_zero Fq u ?_ ?_
  · rw [hQ]
    exact Fr.pow_eq_of_fix hu _
  · rw [hQ]
    exact Fr.pow_eq_of_fix hu _

/-- The lift to `C_r` of a point of level `r` has a Frobenius element. -/
theorem exists_frob_on_Cn (hq : Fintype.card Fq = p ^ e) (he : 0 < e) {r : ℕ}
    (hr : 0 < r) (u : Fq[X][X] →+* Ω) (hu : ∀ a, Fr.fr (e * r) (u a) = u a) :
    ∃ F : Pi1 (BCn Fq r) (LCn Fq r),
      IsFrobPt (BCn Fq r) (LCn Fq r) (Fr.fr (e * r)) (liftB Fq u (map_FCn_of_fix Fr hq hu)) F := by
  haveI := isIntegrallyClosed_BCn Fq hr
  apply exists_isFrobPt
  -- from Def_RP_Lefschetz_PtPro.lean
  · intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [liftB_mk]
    exact hu a
  · refine (Fr.finite_range_of_fix (Nat.mul_pos he hr) hu).subset ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, (liftB_mk Fq u _ a).symm⟩

/-- The `𝔽_q`-point `(0,0)` of `A²`. -/
def pt00 (ι : Fq →+* Ω) : Fq[X][X] →+* Ω := eval₂RingHom (eval₂RingHom ι 0) 0

theorem pt00_apply (ι : Fq →+* Ω) (a : Fq[X][X]) : pt00 ι a = ι ((a.coeff 0).coeff 0) := by
  rw [pt00, coe_eval₂RingHom, eval₂_at_zero, coe_eval₂RingHom, eval₂_at_zero]

/-- `(0,0)` lies on every `C_n`. -/
theorem pt00_FCn (ι : Fq →+* Ω) (n : ℕ) : pt00 ι (FCn Fq n) = 0 := by
  have hQ : QCn Fq n ≠ 0 := (QCn_pos Fq n).ne'
  refine map_FCn_eq_zero Fq (pt00 ι) ?_ ?_
  · rw [pt00_apply, coeff_C_zero, coeff_X_zero, map_zero, zero_pow hQ]
  · rw [pt00_apply, coeff_X_zero, coeff_zero, map_zero, zero_pow hQ]

theorem pt00_fix (hq : Fintype.card Fq = p ^ e) (ι : Fq →+* Ω) (a : Fq[X][X]) :
    Fr.fr e (pt00 ι a) = pt00 ι a := by
  rw [pt00_apply]
  exact Fr.fix_of_card hq ι _

/-- A degree-one Frobenius element of `C_r` at `(0,0)`. -/
theorem exists_frob_deg1 (ι : Fq →+* Ω) (hq : Fintype.card Fq = p ^ e)
    (he : 0 < e) {r : ℕ} (hr : 0 < r) :
    ∃ F₀ : Pi1 (BCn Fq r) (LCn Fq r),
      IsFrobPt (BCn Fq r) (LCn Fq r) (Fr.fr e) (liftB Fq (pt00 ι) (pt00_FCn ι r)) F₀ := by
  haveI := isIntegrallyClosed_BCn Fq hr
  apply exists_isFrobPt
  · intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [liftB_mk]
    exact pt00_fix Fr hq ι a
  · refine (Fr.finite_range_of_fix he (pt00_fix Fr hq ι)).subset ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, (liftB_mk Fq (pt00 ι) _ a).symm⟩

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

-- ===== S4.Def_RP_SpaceFill_A_Lemma6 =====
section

/-!
# S4-SpaceFill-A, file Lemma6: **Katz's Lemma 6, case 1** (space-filling curves, finite level)

For every `ρ : π₁(A²_{𝔽_q}) → G_f` with open kernel and finite target there are `r0`, `N > 0` such that for
all `r ≥ r0` with `N ∣ r`:
  `ρ(i_* π₁^geo(C_r)) = ρ(π₁^geo(A²))`,
where `C_r : y^(q^r) - y = x (x^(q^r) - x)` and `i_* = iStar (wC Fq hr) (hwC Fq hr)`. "Large and divisible"
is Gabber's correction to Katz Cor. 7.

No open hypothesis is left: Chebotarev on `A²` is `chebA2` (RH for curves from S3-ZetaSB and the good line of
S4-FibBound-B), normality of `C_r` is `isIntegrallyClosed_BCn`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB1 EtArithB3 Lefschetz FibBoundB Polynomial

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p] (Fr : FrobFam Ω p)

include Fr in
/-- **Lemma 6, case 1.** -/
theorem spaceFill_geo_eq (ι : Fq →+* Ω) (he : 0 < e)
    (hq : Fintype.card Fq = p ^ e) {Gf : Type} [Group Gf] [Finite Gf] (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf)
    (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq)))) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ (r : ℕ) (hr : 0 < r), r0 ≤ r → N ∣ r →
      (pi1geo (BCn Fq r) (LCn Fq r) (p ^ e)).map (ρ.comp (iStar (wC Fq hr) (hwC Fq hr))) =
        (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map ρ := by
  obtain ⟨r0, N, hN0, hc⟩ := chebA2 he Fr ρ hρ
  refine ⟨r0, N, hN0, fun r hr hr0 hNr => ?_⟩
  have := charP_F2 Fq p
  refine jordan_cover _ _ (ρ.comp (iStar (wC Fq hr) (hwC Fq hr))).range
    (map_iStar_geo_le (wC Fq hr) (hwC Fq hr) he ρ)
    (inv_conj_mem_geoB (wC Fq hr) (hwC Fq hr) (p ^ e) ρ)
    (inv_conj_mem_geoA (wC Fq hr) (hwC Fq hr) (p ^ e) ρ) ?_
  intro t ht
  obtain ⟨γ, hγ, hγt⟩ := cover_step Fr hq he ρ hρ hr (hc r hr0 hNr) t ht
  obtain ⟨τ, hτ, h, hh, rfl⟩ := range_decomp Fr ι he hq ρ hρ hr hγ
  exact ⟨τ, hτ, h, hh, hγt⟩

/-- **Lemma 6, case 1**, with the auxiliary field of points chosen as `𝔽̄_q`. -/
theorem spaceFill_geo_eq_closure (p : ℕ) [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
    (he : 0 < e) (hq : Fintype.card Fq = p ^ e) {Gf : Type} [Group Gf] [Finite Gf]
    (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq)))) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ (r : ℕ) (hr : 0 < r), r0 ≤ r → N ∣ r →
      (pi1geo (BCn Fq r) (LCn Fq r) (p ^ e)).map (ρ.comp (iStar (wC Fq hr) (hwC Fq hr))) =
        (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map ρ :=
  have : CharP (AlgebraicClosure Fq) p :=
    charP_of_injective_algebraMap (algebraMap Fq (AlgebraicClosure Fq)).injective p
  spaceFill_geo_eq (FrobFam.ofCharP (AlgebraicClosure Fq) p) (algebraMap Fq (AlgebraicClosure Fq)) he hq ρ hρ

end RamanujanPetersson.SpaceFillA

end


end


