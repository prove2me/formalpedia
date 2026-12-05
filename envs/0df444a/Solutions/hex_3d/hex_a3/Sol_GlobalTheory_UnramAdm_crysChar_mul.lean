-- Prove2me | solution 1 for GlobalTheory.UnramAdm.crysChar_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:42:56.995511+00:00
-- url     : https://prove2.me/submissions/6f7a2af1-60c7-4f44-aa2d-bd4c8646138b

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation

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
theorem solution
    (htw : ∀ (T : LocLat G Qp LL O) (U : ZMod n → Multiset ℤ) (θ : G →* Oˣ) (a : ZMod n → ℤ),
      CrysWith PD emb T.ρ U → IsCrysChar PD emb θ a →
      CrysWith PD emb (twistRep T.ρ (chiLL LL θ)) (fun i => (U i).map (· + a i)) ∧
      IsCrysChar PD emb θ⁻¹ (fun i => -a i))
    (hinj : Function.Injective (algebraMap O LL)) {χ θ : G →* Oˣ} {a b : ZMod n → ℤ}
    (hχ : IsCrysChar PD emb χ a) (hθ : IsCrysChar PD emb θ b) : IsCrysChar PD emb (χ * θ) (fun i => a i + b i) := by
  refine ⟨(hχ.1.mul hθ.1).congr fun g => by simp, ?_⟩
  have h := (htw (charLat Qp hinj χ hχ.1) _ θ b hχ.2 hθ).1
  have h2 : twistRep (charRep (chiLL LL χ)) (chiLL LL θ) = charRep (chiLL LL (χ * θ)) := by
    refine MonoidHom.ext fun g => LinearMap.ext fun x => ?_
    change algebraMap O LL (θ g) • algebraMap O LL (χ g) • x = algebraMap O LL ((χ * θ) g) • x
    simp [mul_assoc, mul_left_comm]
  rw [← h2]
  simp only [Multiset.map_singleton] at h
  exact h
