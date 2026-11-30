-- Prove2me | solution 1 for GlobalTheory.BasePairs.exists_quot_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:49:11.862122+00:00
-- url     : https://prove2.me/submissions/b3174b2c-bd7a-4b53-ae1c-a1cb886fdaa1

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_81.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsQuotOfAdmissible
import Theorems.hex_5f.hex_9b.Thm_GlobalTheory_BasePairs_latRep_twLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_05.hex_3f.Thm_GlobalTheory_BasePairs_IsTrace_trans
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_BasePairs_exists_descend


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {k : Type} [Field k] [Algebra O k]
namespace GlobalTheory.BasePairs
theorem _root_.solution (hs : Function.Surjective (algebraMap O k)) (h0 : algebraMap O k Γ.lam = 0)
    (hθ : Continuous fun g => algebraMap O LL (Γ.χ₁⁻¹ g)) {t : ℕ} {U : ZMod n → Multiset ℤ}
    (A : Ob k G) (N : Type) [AddCommGroup N] [Module O N] (π : Representation O G N)
    (e : N ≃ₗ[O] (Fin A.m → k)) (hπ : Admissible PD emb Γ t U π)
    (he : ∀ σ x, e (twistRep π Γ.χ₁⁻¹ σ x) = A.ρ σ (e x)) :
    ∃ (μ : ℕ) (T : LocLat G Qp LL O), SumFull PD emb Γ t U μ T ∧
      ∀ (C : Ob k G) (q : ↥(twLat T Γ.χ₁⁻¹ hθ).L.T →ₗ[O] (Fin C.m → k)), Onto (twLat T Γ.χ₁⁻¹ hθ) C q →
        KerIs Γ.lam q → ∃ a, IsHom C A a ∧ Function.Surjective a := by
  obtain ⟨-, μ, T, hT, L₂, s, -, hs', hg, -⟩ := hπ
  refine ⟨μ, T, hT, fun C q hq hK => ?_⟩
  obtain ⟨a, ha⟩ := exists_descend (M := ↥T.L.T) hs h0 q hq.1 hK (e.toLinearMap ∘ₗ s)
  refine ⟨a, fun g y => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := hq.1 y
    have h1 : C.ρ g (q x) = q (twistRep (latRep T.L) Γ.χ₁⁻¹ g x) :=
      (hq.2 g x).symm.trans (congrArg q (latRep_twLat T _ hθ g x))
    have h2 : s (twistRep (latRep T.L) Γ.χ₁⁻¹ g x) = twistRep π Γ.χ₁⁻¹ g (s x) :=
      (map_smul s _ _).trans (congrArg (((Γ.χ₁⁻¹ g : Oˣ) : O) • ·) (hg g x))
    exact (congrArg a h1).trans ((ha _).trans ((congrArg e h2).trans ((he g _).trans
      (congrArg (A.ρ g) (ha x).symm))))
  · obtain ⟨x, hx⟩ := (e.surjective.comp hs') y
    exact ⟨q x, (ha x).trans hx⟩
end GlobalTheory.BasePairs
