-- Prove2me | solution 1 for GlobalTheory.UnramAdm.admissible_crystallineCharacterQuotient
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:25:01.47769+00:00
-- url     : https://prove2.me/submissions/ce6e24c0-cfa0-40f4-aedd-866f480034cb

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_72.hex_a5.Thm_GlobalTheory_UnramAdm_admissible_quotient_of_fullRepresentation
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_UnramAdm_crysChar_mul
import Theorems.hex_58.hex_f9.Thm_GlobalTheory_UnramAdm_crys_sumLat
import Theorems.hex_ee.hex_aa.Thm_GlobalTheory_UnramAdm_sameSS_sumLat
import Theorems.hex_d2.hex_31.Thm_GlobalTheory_UnramAdm_sumLat_equiv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdmLoc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 B1 H1 d0 d1 C1)
open scoped Pointwise
namespace GalData
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
end GalData
end GlobalTheory.AdmLoc
end
end
section
noncomputable section
namespace GlobalTheory.AdmLoc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 B1 H1 d0 d1 C1)
open scoped Pointwise
namespace GalData
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
end GalData
end GlobalTheory.AdmLoc
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] {n : ℕ} (emb : ZMod n → (K₀ →ₐ[Qp] LL))
variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL] (Γ : GalData G Qp LL O)
theorem solution {r : ℕ} (D : TopData n r) (hl : Irreducible Γ.lam) (hG : IsTopGal PD emb D Γ)
    (hsum : ∀ (T T' T'' : LocLat G Qp LL O) (U U' : ZMod n → Multiset ℤ) (e : T''.V ≃ₗ[LL] (T.V × T'.V)),
      (∀ σ x, e (T''.ρ σ x) = (T.ρ σ (e x).1, T'.ρ σ (e x).2)) → CrysWith PD emb T.ρ U →
      CrysWith PD emb T'.ρ U' → CrysWith PD emb T''.ρ (fun i => U i + U' i))
    (htw : ∀ (T : LocLat G Qp LL O) (U : ZMod n → Multiset ℤ) (θ : G →* Oˣ) (a : ZMod n → ℤ),
      CrysWith PD emb T.ρ U → IsCrysChar PD emb θ a →
      CrysWith PD emb (twistRep T.ρ (chiLL LL θ)) (fun i => (U i).map (· + a i)) ∧
      IsCrysChar PD emb θ⁻¹ (fun i => -a i))
    (hε : IsCrysChar PD emb Γ.ε (fun _ => -1)) (μ : G →* Oˣ) (hμ : IsCrysChar PD emb μ (fun _ => 0))
    (hμ1 : ∀ g, Γ.lam ∣ (μ g : O) - 1) {c : O} (hc : c ≠ 0) [Finite (O ⧸ Ideal.span {c})] :
    Admissible PD emb Γ D.t D.Ut (scalRep (O ⧸ Ideal.span {c}) (Γ.χ₁ * μ)) := by
  have hinj : Function.Injective (algebraMap O LL) := IsFractionRing.injective O LL
  have h1 : ∀ c : ℕ, IsCrysChar PD emb (Γ.chi (c + 1)) (fun i => D.w i + c) := by
    intro c
    induction c with
    | zero => simpa using hG.2.2.1
    | succ c ih =>
      rw [GalData.chi_succ]
      have := crysChar_mul PD emb htw hinj ih (htw _ _ _ _ hG.2.1 hε).2
      simpa [add_assoc] using this
  have h2 : ∀ c : ℕ, IsCrysChar PD emb (Γ.chi (c + 1) * μ) (fun i => D.w i + c) := fun c => by
    simpa using crysChar_mul PD emb htw hinj (h1 c) hμ
  obtain ⟨t, ht⟩ : ∃ t, D.t = t + 1 := ⟨D.t - 1, by have := D.one_le_letterBlockLength; omega⟩
  have hF : Full PD emb Γ D.t D.Ut (sumLat hinj Γ.T₀ (fun c => Γ.chi (c + 1) * μ) (fun c => (h2 c).1) (t + 1)) := by
    refine ⟨?_, fun L => ?_⟩
    · have := crys_sumLat PD emb hsum hinj Γ.T₀ D.U hG.2.1 D.w _ h2 t
      convert this using 2 with i
      rw [TopData.Ut, TopData.B, ht]
    · rw [ht]
      refine sameSS_sumLat Γ hl hinj _ _ _ (fun c g => ?_) L
      have : ((Γ.chi (c + 1) * μ) g : O) - Γ.chi (c + 1) g = Γ.chi (c + 1) g * (μ g - 1) := by
        simp [mul_sub]
      rw [this]
      exact (hμ1 g).mul_left _
  obtain ⟨e, he⟩ := sumLat_equiv hinj Γ.T₀ (fun c => Γ.chi (c + 1) * μ) (fun c => (h2 c).1) (t + 1)
  let q : (↥Γ.T₀.L.T × (Fin (t + 1) → O)) →ₗ[O] (O ⧸ Ideal.span {c}) :=
    (Submodule.mkQ _) ∘ₗ (LinearMap.proj 0) ∘ₗ LinearMap.snd O _ _
  refine admissible_quotient_of_fullRepresentation PD emb Γ hF _ (q ∘ₗ e.toLinearMap) ?_ ?_ hc ?_
  · refine Function.Surjective.comp (g := q) ?_ e.surjective
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨(0, fun _ => x), rfl⟩
  · intro g x
    change q (e _) = scalRep _ (Γ.χ₁ * μ) g (q (e x))
    rw [he, ← GalData.chi_one]
    rfl
  · intro m
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
